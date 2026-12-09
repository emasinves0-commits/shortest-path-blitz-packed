import os
from heapq import heappop, heappush

# Shortest Path Blitz solver.
#
# One case per run: /input/<id>.in holds "N M Q", then M directed edges
# "u v w" (0 <= w <= 10^12), then Q queries "s t". The answer for each
# query is the exact least total weight of a directed s->t path, or -1.
#
# Method: group the queries by source (repeated pairs collapse), then run
# one search per distinct source that stops as soon as every target asked
# from that source is settled. The search is chosen per case: Dial's
# circular bucket queue when every weight is small (with a step limit
# that falls back to the heap search if distances turn out huge), a
# bidirectional Dijkstra per pair when a large graph asks few targets
# from a source, and otherwise a binary-heap Dijkstra. Edges are packed
# into single ints (v << 40 | w; w < 2^40) in per-node lists, self-loops
# are dropped (a non-negative self-loop can never shorten a path), and
# heap entries are packed ints (dist << 15 | node; node < 25000 < 2^15)
# so pushes and pops avoid tuple allocation. Distances live in one
# reused list; only touched nodes are reset between sources, so
# many-source cases never pay for fresh N-sized lists. All arithmetic is
# exact Python int, so answers past 2^53 stay exact.

INF = 1 << 62


WMASK = (1 << 40) - 1
DIAL_MAX_W = 4096
DIAL_STEP_LIMIT = 250000
BIDIR_MAX_TARGETS = 4
BIDIR_MIN_N = 4000


def _dijkstra(adj, s, targets, dist, mark, touched):
    wmask = WMASK
    inf = INF
    for t in targets:
        mark[t] = 1
    remaining = len(targets)
    touched.clear()
    dist[s] = 0
    touched.append(s)
    heap = [s]
    push = heappush
    pop = heappop
    while heap:
        key = pop(heap)
        d = key >> 15
        u = key & 32767
        if d != dist[u]:
            continue
        if mark[u]:
            remaining -= 1
            if remaining == 0:
                break
        for e in adj[u]:
            v = e >> 40
            nd = d + (e & wmask)
            if nd < dist[v]:
                if dist[v] == inf:
                    touched.append(v)
                dist[v] = nd
                push(heap, (nd << 15) | v)
    for t in targets:
        mark[t] = 0


def _dial(adj, s, targets, dist, mark, touched, maxw):
    # Dial's algorithm: circular buckets of width maxw + 1. Distances in
    # the frontier span at most maxw, so bucket (dist % (maxw + 1)) is
    # unambiguous. Returns False if the empty-bucket advance runs too
    # long (a case whose distances are huge despite small weights); the
    # caller then resets and falls back to the heap search.
    wmask = WMASK
    inf = INF
    size = maxw + 1
    buckets = [[] for _ in range(size)]
    for t in targets:
        mark[t] = 1
    remaining = len(targets)
    touched.clear()
    dist[s] = 0
    touched.append(s)
    buckets[0].append(s)
    inq = 1
    curd = 0
    steps = 0
    while inq:
        b = buckets[curd % size]
        while not b:
            curd += 1
            steps += 1
            if steps > DIAL_STEP_LIMIT:
                for t in targets:
                    mark[t] = 0
                return False
            b = buckets[curd % size]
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
                v = e >> 40
                nd = curd + (e & wmask)
                if nd < dist[v]:
                    if dist[v] == inf:
                        touched.append(v)
                    dist[v] = nd
                    buckets[nd % size].append(v)
                    inq += 1
        if remaining == 0:
            break
        curd += 1
        steps += 1
    for t in targets:
        mark[t] = 0
    return True


def _bidir(adj, radj, s, t, df, db):
    # Bidirectional Dijkstra for one pair; exact with the standard
    # stopping rule (forward top + backward top >= best meeting total).
    # Meeting totals are checked both when a node is settled and when
    # it is first reached from the other side, which the stopping rule
    # needs with zero-weight edges in play.
    wmask = WMASK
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
            for e in adj[u]:
                v = e >> 40
                nd = d + (e & wmask)
                if nd < df[v]:
                    if df[v] == inf:
                        tf.append(v)
                    df[v] = nd
                    push(hf, (nd << 15) | v)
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
            for e in radj[u]:
                v = e >> 40
                nd = d + (e & wmask)
                if nd < db[v]:
                    if db[v] == inf:
                        tb.append(v)
                    db[v] = nd
                    push(hb, (nd << 15) | v)
                    if df[v] != inf and nd + df[v] < mu:
                        mu = nd + df[v]
    for u in tf:
        df[u] = inf
    for u in tb:
        db[u] = inf
    return mu


def solve(nums):
    n = nums[0]
    m = nums[1]
    q = nums[2]
    answers = [-1] * q

    # Group queries by source: source -> {target: [query indices]}.
    # s == t is 0 by definition and needs no search.
    by_source = {}
    base = 3 + 3 * m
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

    # Packed adjacency; drop self-loops. Sliced zip beats index arithmetic.
    adj = [[] for _ in range(n)]
    maxw = 0
    for u, v, w in zip(nums[3:base:3], nums[4:base:3], nums[5:base:3]):
        if u != v:
            adj[u].append((v << 40) | w)
            if w > maxw:
                maxw = w

    dist = [INF] * n
    mark = bytearray(n)
    touched = []
    use_dial = maxw <= DIAL_MAX_W
    radj = None
    df = None
    db = None

    for s, targets in by_source.items():
        if not adj[s]:
            continue
        if not use_dial and n >= BIDIR_MIN_N and len(targets) <= BIDIR_MAX_TARGETS:
            # Few targets on a large graph: meeting in the middle beats
            # settling the whole reach from s for each source.
            if radj is None:
                radj = [[] for _ in range(n)]
                for u, v, w in zip(nums[3:base:3], nums[4:base:3], nums[5:base:3]):
                    if u != v:
                        radj[v].append((u << 40) | w)
                df = [INF] * n
                db = [INF] * n
            for t, idxs in targets.items():
                if radj[t]:
                    mu = _bidir(adj, radj, s, t, df, db)
                    if mu != INF:
                        for i in idxs:
                            answers[i] = mu
            continue
        if use_dial and not _dial(adj, s, targets, dist, mark, touched, maxw):
            for u in touched:
                dist[u] = INF
            _dijkstra(adj, s, targets, dist, mark, touched)
        elif not use_dial:
            _dijkstra(adj, s, targets, dist, mark, touched)
        for t, idxs in targets.items():
            dt = dist[t]
            if dt != INF:
                for i in idxs:
                    answers[i] = dt
        for u in touched:
            dist[u] = INF

    return answers


def main():
    indir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    outdir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = os.listdir(indir)
    name = names[0]
    with open(indir + "/" + name, "rb") as f:
        data = f.read()
    nums = list(map(int, data.split()))
    out = []
    if nums:
        out = [str(a) for a in solve(nums)]
    os.makedirs(outdir, exist_ok=True)
    stem = name[:-3] if name.endswith(".in") else name
    with open(outdir + "/" + stem + ".out", "w") as f:
        f.write("\n".join(out) + "\n")


main()
