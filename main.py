import os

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
# from a source, otherwise binary-heap Dijkstra. Heap keys are packed
# ints (dist << 15 | node); relaxing edge e from a node settled at
# distance d pushes key (d << 15) + e, which is exactly the packed key
# of the improved distance, so the relax step needs no repacking.
# Each search gets a fresh distance list (a C-speed fill beats
# tracking touched nodes in Python). The Dial and bidirectional tiers
# live in strings compiled only when a case selects them, so heap-only
# cases never pay to compile them. All arithmetic is exact Python int,
# so answers past 2^53 stay exact.

INF = 1 << 62
DIAL_MAX_W = 4096
BIDIR_MAX_TARGETS = 4
BIDIR_MIN_N = 4000


def _dijkstra(adj, s, targets):
    inf = INF
    push = heappush
    pop = heappop
    dist = [inf] * len(adj)
    mark = bytearray(len(adj))
    for t in targets:
        mark[t] = 1
    remaining = len(targets)
    dist[s] = 0
    heap = [s]
    while heap:
        key = pop(heap)
        d = key >> 15
        u = key & 32767
        if d == dist[u]:
            if mark[u]:
                remaining -= 1
                if remaining == 0:
                    break
            d15 = d << 15
            for e in adj[u]:
                key2 = d15 + e
                v = e & 32767
                nd = key2 >> 15
                if nd < dist[v]:
                    dist[v] = nd
                    push(heap, key2)
    return dist


_DIAL_SRC = """
def _dial(adj, s, targets, maxw):
    inf = INF
    size = maxw + 1
    buckets = [[] for _ in range(size)]
    dist = [inf] * len(adj)
    mark = bytearray(len(adj))
    for t in targets:
        mark[t] = 1
    remaining = len(targets)
    dist[s] = 0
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
        while b:
            u = b.pop()
            inq -= 1
            if dist[u] != curd:
                continue
            if mark[u]:
                remaining -= 1
                if remaining == 0:
                    break
            for e in adj[u]:
                v = e & 32767
                w = e >> 15
                nd = curd + w
                if nd < dist[v]:
                    dist[v] = nd
                    nb = bi + w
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
    return dist
"""

_BIDIR_SRC = """
def _bidir(adj, radj, s, t, df, db):
    inf = INF
    push = heappush
    pop = heappop
    tf = []
    tb = []
    df[s] = 0
    tf.append(s)
    db[t] = 0
    tb.append(t)
    hf = [s]
    hb = [t]
    mu = inf
    while hf and hb:
        topf = hf[0] >> 15
        topb = hb[0] >> 15
        if topf + topb >= mu:
            break
        if topf <= topb:
            key = pop(hf)
            d = key >> 15
            u = key & 32767
            if d != df[u]:
                continue
            if db[u] != inf and d + db[u] < mu:
                mu = d + db[u]
            d15 = d << 15
            for e in adj[u]:
                key2 = d15 + e
                v = e & 32767
                nd = key2 >> 15
                if nd < df[v]:
                    if df[v] == inf:
                        tf.append(v)
                    df[v] = nd
                    push(hf, key2)
                    if db[v] != inf and nd + db[v] < mu:
                        mu = nd + db[v]
        else:
            key = pop(hb)
            d = key >> 15
            u = key & 32767
            if d != db[u]:
                continue
            if df[u] != inf and d + df[u] < mu:
                mu = d + df[u]
            d15 = d << 15
            for e in radj[u]:
                key2 = d15 + e
                v = e & 32767
                nd = key2 >> 15
                if nd < db[v]:
                    if db[v] == inf:
                        tb.append(v)
                    db[v] = nd
                    push(hb, key2)
                    if df[v] != inf and nd + df[v] < mu:
                        mu = nd + df[v]
    for u in tf:
        df[u] = inf
    for u in tb:
        db[u] = inf
    return mu
"""


def solve(data):
    it = map(int, data.split())
    n = next(it)
    m = next(it)
    q = next(it)
    answers = [-1] * q
    adj = [[] for _ in range(n)]
    maxw = 0
    cnt = 0
    if m:
        for u, v, w in zip(it, it, it):
            if u != v:
                adj[u].append((w << 15) | v)
                if w > maxw:
                    maxw = w
            cnt += 1
            if cnt == m:
                break
    by_source = {}
    bget = by_source.get
    for i, (s, t) in enumerate(zip(it, it)):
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
    use_dial = maxw <= DIAL_MAX_W
    dial = None
    bidir = None
    radj = None
    df = None
    db = None

    for s, targets in by_source.items():
        if not adj[s]:
            continue
        if not use_dial and n >= BIDIR_MIN_N and len(targets) <= BIDIR_MAX_TARGETS:
            if bidir is None:
                radj = [[] for _ in range(n)]
                for u in range(n):
                    for e in adj[u]:
                        radj[e & 32767].append((e & ~32767) | u)
                exec(_BIDIR_SRC, globals())
                bidir = globals()["_bidir"]
                df = [inf] * n
                db = [inf] * n
            for t, idxs in targets.items():
                if radj[t]:
                    mu = bidir(adj, radj, s, t, df, db)
                    if mu != inf:
                        for i in idxs:
                            answers[i] = mu
            continue
        if use_dial:
            if dial is None:
                exec(_DIAL_SRC, globals())
                dial = globals()["_dial"]
            dist = dial(adj, s, targets, maxw)
            if dist is None:
                dist = _dijkstra(adj, s, targets)
        else:
            dist = _dijkstra(adj, s, targets)
        for t, idxs in targets.items():
            dt = dist[t]
            if dt != inf:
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
    out = []
    if data:
        out = [str(a) for a in solve(data)]
    os.makedirs(outdir, exist_ok=True)
    stem = name[:-3] if name.endswith(".in") else name
    with open(outdir + "/" + stem + ".out", "w") as f:
        f.write("\n".join(out) + "\n")


main()
