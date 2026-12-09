import gc
import os

gc.disable()

try:
    from _heapq import heappop, heappush
except ImportError:
    from heapq import heappop, heappush

# Shortest Path Blitz solver.
#
# One case per run: /input/<id>.in holds "N M Q", then M directed edges
# "u v w" (0 <= w <= 10^12), then Q queries "s t". The answer for each
# query is the exact least total weight of a directed s->t path, or -1.
#
# Method: stream the ints once (map + zip over one iterator), building
# packed adjacency (w << 15 | v; v < 25000 < 2^15) and grouping queries
# by source. Each source runs one search that stops when every target
# asked from it is settled: Dial's circular buckets when every weight
# is small (with a step limit that falls back to the heap search),
# bidirectional Dijkstra per pair when a large graph asks few targets
# from a source, otherwise binary-heap Dijkstra. Distances are stored
# as packed keys (dist << 15 | node) in one list, so the relax step is
# a single key addition and comparison: relaxing edge e from a node
# settled with key k pushes k - (k & 32767) + e, exactly the packed
# key of the improved distance. Each search gets a fresh key list (a
# C-speed fill beats tracking touched nodes in Python). The Dial and
# bidirectional tiers live in strings compiled only when a case
# selects them, so heap-only cases never pay to compile them. All
# arithmetic is exact Python int, so answers past 2^53 stay exact.

INF = 1 << 62
INFKEY = INF << 15
DIAL_MAX_W = 4096
BIDIR_MAX_TARGETS = 8
BIDIR_MIN_N = 4000


def _dijkstra(adj, s, targets):
    push = heappush
    pop = heappop
    distk = [INFKEY] * len(adj)
    mark = bytearray(len(adj))
    for t in targets:
        mark[t] = 1
    remaining = len(targets)
    distk[s] = s
    heap = [s]
    while True:
        try:
            key = pop(heap)
        except IndexError:
            break
        u = key & 32767
        if key == distk[u]:
            if mark[u]:
                remaining -= 1
                if remaining == 0:
                    break
            d15 = key & ~32767
            for e in adj[u]:
                key2 = d15 + e
                if key2 < distk[key2 & 32767]:
                    distk[key2 & 32767] = key2
                    push(heap, key2)
    return distk


_WALK_SRC = """
def _dijkstra_walk(adj, s, targets, indeg):
    push = heappush
    pop = heappop
    distk = [INFKEY] * len(adj)
    mark = bytearray(len(adj))
    for t in targets:
        mark[t] = 1
    remaining = len(targets)
    distk[s] = s
    heap = [s]
    while True:
        try:
            key = pop(heap)
        except IndexError:
            break
        u = key & 32767
        if key == distk[u]:
            while True:
                if mark[u]:
                    remaining -= 1
                    if remaining == 0:
                        return distk
                d15 = key & ~32767
                au = adj[u]
                if len(au) == 1:
                    e = au[0]
                    key2 = d15 + e
                    v = e & 32767
                    if key2 < distk[v]:
                        distk[v] = key2
                        if indeg[v] == 1:
                            u = v
                            key = key2
                            continue
                        push(heap, key2)
                    break
                for e in au:
                    key2 = d15 + e
                    v = e & 32767
                    if key2 < distk[v]:
                        distk[v] = key2
                        push(heap, key2)
                break
    return distk
"""

_DIAL_SRC = """
def _dial(adj, s, targets, maxw):
    infk = INFKEY
    size = maxw + 1
    buckets = [[] for _ in range(size)]
    distk = [infk] * len(adj)
    mark = bytearray(len(adj))
    for t in targets:
        mark[t] = 1
    remaining = len(targets)
    distk[s] = s
    buckets[0].append(s)
    inq = 1
    curd = 0
    bi = 0
    steps = 0
    while inq:
        b = buckets[bi]
        while not b:
            curd += 1
            bi += 1
            if bi == size:
                bi = 0
            steps += 1
            if steps > 250000:
                return None
            b = buckets[bi]
        curk = curd << 15
        while b:
            u = b.pop()
            inq -= 1
            if distk[u] != curk | u:
                continue
            if mark[u]:
                remaining -= 1
                if remaining == 0:
                    break
            for e in adj[u]:
                key2 = curk + e
                v = e & 32767
                if key2 < distk[v]:
                    distk[v] = key2
                    nb = bi + (e >> 15)
                    if nb >= size:
                        nb -= size
                    buckets[nb].append(v)
                    inq += 1
        if remaining == 0:
            break
        curd += 1
        bi += 1
        if bi == size:
            bi = 0
        steps += 1
    return distk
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


def solve(data):
    nums = list(map(int, data.split()))
    n = nums[0]
    m = nums[1]
    q = nums[2]
    base = 3 + 3 * m
    answers = [-1] * q
    adj = [[] for _ in range(n)]
    maxw = 0
    for u, v, w in zip(nums[3:base:3], nums[4:base:3], nums[5:base:3]):
        adj[u].append((w << 15) | v)
        if w > maxw:
            maxw = w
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
    dial = None
    bidir = None
    radj = None
    dfk = None
    dbk = None
    walk = None
    indeg = None
    # Chain-walking pays only on sparse, chain-like graphs (long
    # indegree-1/outdegree-1 chains): there it settles chain nodes
    # without heap traffic. On denser graphs the indegree pass and
    # per-settle length check cost more than the walk saves, so the
    # density gate keeps those cases on the plain heap search.
    sparse = m * 5 < n * 8
    if sparse and not use_dial and not (n >= BIDIR_MIN_N and all(
            len(t) <= BIDIR_MAX_TARGETS for t in by_source.values())):
        indeg = [0] * n
        for lst in adj:
            for e in lst:
                indeg[e & 32767] += 1
        exec(_WALK_SRC, globals())
        walk = globals()["_dijkstra_walk"]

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
            distk = dial(adj, s, targets, maxw)
            if distk is None:
                if walk is None and sparse:
                    indeg = [0] * n
                    for lst in adj:
                        for e in lst:
                            indeg[e & 32767] += 1
                    exec(_WALK_SRC, globals())
                    walk = globals()["_dijkstra_walk"]
                if walk is not None:
                    distk = walk(adj, s, targets, indeg)
                else:
                    distk = _dijkstra(adj, s, targets)
        elif walk is not None:
            distk = walk(adj, s, targets, indeg)
        else:
            distk = _dijkstra(adj, s, targets)
        for t, idxs in targets.items():
            dt = distk[t]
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
    os.makedirs(outdir, exist_ok=True)
    stem = name[:-3] if name.endswith(".in") else name
    with open(outdir + "/" + stem + ".out", "w") as f:
        f.write(out)


main()
