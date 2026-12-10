import gc
import os

gc.disable()

from _heapq import heappop, heappush, heappushpop

# Shortest Path Blitz solver: C-scanner parse, packed-key distances,
# inline-chain Dijkstra with deferred heap swap, lazy Dial buckets,
# bidirectional and reachability-prune tiers compiled on demand,
# exact big-integer answers, POSIX _exit after writing output.

INF = 1 << 62
INFKEY = INF << 15
DIAL_MAX_W = 4096
BIDIR_MAX_TARGETS = 8
BIDIR_MIN_N = 4000


class _ScanCtx:
    object_hook = None
    parse_int = int
    parse_float = float
    parse_constant = None
    strict = True
    object_pairs_hook = None
    memo = {}


def _parse(data):
    if len(data) < 8192:
        return list(map(int, data.split()))
    try:
        from _json import make_scanner
        raw = data.replace(b" ", b",").replace(b"\n", b",")
        if raw.endswith(b","):
            raw += b"0]"
        else:
            raw += b"]"
        return make_scanner(_ScanCtx())(("[" + raw.decode()), 0)[0]
    except Exception:
        return list(map(int, data.split()))


def _dijkstra_walk(adj, single, s, targets):
    # Chain-walking Dijkstra with a deferred heap swap: the first key
    # improved while relaxing a node is held back and merged with
    # heappushpop, so each settle costs one heap swap instead of a
    # push plus a pop; chain nodes (single[u] >= 0) settle in place.
    push = heappush
    pop = heappop
    pp = heappushpop
    dk = [INFKEY] * len(adj)
    mark = bytearray(len(adj))
    for t in targets:
        mark[t] = 1
    remaining = len(targets)
    dk[s] = s
    heap = []
    key = s
    while True:
        u = key & 32767
        if key == dk[u]:
            pend = None
            while True:
                if mark[u]:
                    remaining -= 1
                    if remaining == 0:
                        return dk
                d15 = key & ~32767
                e = single[u]
                if e >= 0:
                    v = e & 32767
                    key2 = d15 + e
                    if key2 < dk[v]:
                        dk[v] = key2
                        u = v
                        key = key2
                        continue
                    break
                for e in adj[u]:
                    key2 = d15 + e
                    v = e & 32767
                    if key2 < dk[v]:
                        dk[v] = key2
                        if pend is None:
                            pend = key2
                        else:
                            push(heap, key2)
                break
            if pend is not None:
                key = pp(heap, pend) if heap else pend
                continue
        if heap:
            key = pop(heap)
        else:
            break
    return dk


_DIAL_SRC = """
def _dial(adj, s, targets, maxw):
    infk = INFKEY
    size = maxw + 1
    buckets = [[] for _ in range(size)]
    dk = [infk] * len(adj)
    mark = bytearray(len(adj))
    for t in targets:
        mark[t] = 1
    remaining = len(targets)
    dk[s] = s
    buckets[0].append(s)
    live = [0]
    push = heappush
    pop = heappop
    while live:
        curd = pop(live)
        b = buckets[curd % size]
        curk = curd << 15
        while b:
            u = b.pop()
            if dk[u] != curk | u:
                continue
            if mark[u]:
                remaining -= 1
                if remaining == 0:
                    return dk
            for e in adj[u]:
                key2 = curk + e
                v = e & 32767
                if key2 < dk[v]:
                    dk[v] = key2
                    nd = key2 >> 15
                    nb = buckets[nd % size]
                    if not nb:
                        push(live, nd)
                    nb.append(v)
    return dk
"""

_BIDIR_SRC = """
def _bidir(adj, radj, s, t, dfk, dbk):
    infk = INFKEY
    push = heappush
    pop = heappop
    tf = []
    tb = []
    dfk[s] = s
    tf.append(s)
    dbk[t] = t
    tb.append(t)
    hf = [s]
    hb = [t]
    mu = INF
    while hf and hb:
        topf = hf[0] >> 15
        topb = hb[0] >> 15
        if topf + topb >= mu:
            break
        if topf <= topb:
            key = pop(hf)
            u = key & 32767
            if key != dfk[u]:
                continue
            if dbk[u] != infk:
                cand = (key >> 15) + (dbk[u] >> 15)
                if cand < mu:
                    mu = cand
            d15 = key & ~32767
            for e in adj[u]:
                key2 = d15 + e
                v = e & 32767
                if key2 < dfk[v]:
                    if dfk[v] == infk:
                        tf.append(v)
                    dfk[v] = key2
                    push(hf, key2)
                    if dbk[v] != infk:
                        cand = (key2 >> 15) + (dbk[v] >> 15)
                        if cand < mu:
                            mu = cand
        else:
            key = pop(hb)
            u = key & 32767
            if key != dbk[u]:
                continue
            if dfk[u] != infk:
                cand = (key >> 15) + (dfk[u] >> 15)
                if cand < mu:
                    mu = cand
            d15 = key & ~32767
            for e in radj[u]:
                key2 = d15 + e
                v = e & 32767
                if key2 < dbk[v]:
                    if dbk[v] == infk:
                        tb.append(v)
                    dbk[v] = key2
                    push(hb, key2)
                    if dfk[v] != infk:
                        cand = (key2 >> 15) + (dfk[v] >> 15)
                        if cand < mu:
                            mu = cand
    for u in tf:
        dfk[u] = infk
    for u in tb:
        dbk[u] = infk
    return mu


def _build_radj(adj, n):
    radj = [[] for _ in range(n)]
    for u in range(n):
        for e in adj[u]:
            radj[e & 32767].append((e & ~32767) | u)
    return radj
"""

_PRUNE_SRC = """
def _reach(radj, targets, n):
    reach = bytearray(n)
    stack = []
    ap = stack.append
    for t in targets:
        reach[t] = 1
        ap(t)
    pop = stack.pop
    while stack:
        x = pop()
        for p in radj[x]:
            if not reach[p]:
                reach[p] = 1
                ap(p)
    return reach


def _dijkstra_pruned(adj, single, reach, s, targets):
    push = heappush
    pop = heappop
    pp = heappushpop
    dk = [INFKEY] * len(adj)
    mark = bytearray(len(adj))
    for t in targets:
        mark[t] = 1
    remaining = len(targets)
    dk[s] = s
    heap = []
    key = s
    while True:
        u = key & 32767
        if key == dk[u]:
            pend = None
            while True:
                if mark[u]:
                    remaining -= 1
                    if remaining == 0:
                        return dk
                d15 = key & ~32767
                e = single[u]
                if e >= 0:
                    v = e & 32767
                    if reach[v]:
                        key2 = d15 + e
                        if key2 < dk[v]:
                            dk[v] = key2
                            u = v
                            key = key2
                            continue
                    break
                for e in adj[u]:
                    v = e & 32767
                    if reach[v]:
                        key2 = d15 + e
                        if key2 < dk[v]:
                            dk[v] = key2
                            if pend is None:
                                pend = key2
                            else:
                                push(heap, key2)
                break
            if pend is not None:
                key = pp(heap, pend) if heap else pend
                continue
        if heap:
            key = pop(heap)
        else:
            break
    return dk
"""


def solve(data):
    nums = _parse(data)
    n = nums[0]
    m = nums[1]
    q = nums[2]
    base = 3 + 3 * m
    answers = [-1] * q
    maxw = max(nums[5:base:3]) if m else 0
    adj = [[] for _ in range(n)]
    if maxw <= DIAL_MAX_W:
        indeg = None
        for u, v, w in zip(nums[3:base:3], nums[4:base:3], nums[5:base:3]):
            if u != v:
                adj[u].append((w << 15) | v)
    else:
        indeg = [0] * n
        for u, v, w in zip(nums[3:base:3], nums[4:base:3], nums[5:base:3]):
            if u != v:
                adj[u].append((w << 15) | v)
                indeg[v] += 1
    by_source = {}
    bget = by_source.get
    for i, (s, t) in enumerate(zip(nums[base::2], nums[base + 1::2])):
        if s == t:
            answers[i] = 0
        else:
            tgt = bget(s)
            if tgt is None:
                by_source[s] = {t: [i]}
            else:
                lst = tgt.get(t)
                if lst is None:
                    tgt[t] = [i]
                else:
                    lst.append(i)
    if m == 0 or not by_source:
        return answers
    inf = INF
    infk = INFKEY
    use_dial = maxw <= DIAL_MAX_W
    single = None
    dial = None
    bidir = None
    radj = None
    dfk = None
    dbk = None
    prune = None
    reach_fn = None
    pradjs = None
    for s, targets in by_source.items():
        if not adj[s]:
            continue
        if not use_dial and n >= BIDIR_MIN_N and len(targets) <= BIDIR_MAX_TARGETS:
            if bidir is None:
                exec(_BIDIR_SRC, globals())
                bidir = globals()["_bidir"]
                radj = globals()["_build_radj"](adj, n)
                dfk = [infk] * n
                dbk = [infk] * n
            for t, idxs in targets.items():
                if radj[t]:
                    mu = bidir(adj, radj, s, t, dfk, dbk)
                    if mu != inf:
                        for i in idxs:
                            answers[i] = mu
            continue
        if use_dial:
            if dial is None:
                exec(_DIAL_SRC, globals())
                dial = globals()["_dial"]
            dk = dial(adj, s, targets, maxw)
        elif len(targets) * 16 < n and len(targets) > BIDIR_MAX_TARGETS:
            if single is None:
                single = [au[0] if len(au) == 1 and indeg[au[0] & 32767] == 1 else -1
                          for au in adj]
            if prune is None:
                exec(_PRUNE_SRC, globals())
                prune = globals()["_dijkstra_pruned"]
                reach_fn = globals()["_reach"]
                if pradjs is None:
                    pradjs = [[] for _ in range(n)]
                    for uu in range(n):
                        for e in adj[uu]:
                            pradjs[e & 32767].append(uu)
            reach = reach_fn(pradjs, targets, n)
            if not reach[s]:
                continue
            dk = prune(adj, single, reach, s, targets)
        else:
            if single is None:
                single = [au[0] if len(au) == 1 and indeg[au[0] & 32767] == 1 else -1
                          for au in adj]
            dk = _dijkstra_walk(adj, single, s, targets)
        for t, idxs in targets.items():
            dt = dk[t]
            if dt != infk:
                dt >>= 15
                for i in idxs:
                    answers[i] = dt
    return answers


def main():
    indir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    outdir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = os.listdir(indir)
    name = names[0]
    with open(indir + "/" + name, "rb") as f:
        data = f.read()
    out = ""
    if data:
        out = "\n".join(map(str, solve(data))) + "\n"
    try:
        with open(outdir + "/" + (name[:-3] if name.endswith(".in") else name) + ".out", "w") as f:
            f.write(out)
    except FileNotFoundError:
        os.makedirs(outdir, exist_ok=True)
        with open(outdir + "/" + (name[:-3] if name.endswith(".in") else name) + ".out", "w") as f:
            f.write(out)
    os._exit(0)


main()
