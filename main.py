import os
from heapq import heappop, heappush

# Shortest Path Blitz solver.
#
# One case per run: /input/<id>.in holds "N M Q", then M directed edges
# "u v w" (0 <= w <= 10^12), then Q queries "s t". The answer for each
# query is the exact least total weight of a directed s->t path, or -1.
#
# Method: group the queries by source (repeated pairs collapse), then run
# one Dijkstra search per distinct source that stops as soon as every
# target asked from that source is settled. Edges are packed into single
# ints (v << 40 | w; w < 2^40) in per-node lists, self-loops are dropped
# (a non-negative self-loop can never shorten a path), and heap entries
# are packed ints (dist << 15 | node; node < 25000 < 2^15) so pushes and
# pops avoid tuple allocation. Distances live in one reused list; only
# touched nodes are reset between sources, so many-source cases never pay
# for fresh N-sized lists. All arithmetic is exact Python int, so answers
# past 2^53 stay exact.

INF = 1 << 62


def solve(nums):
    n = nums[0]
    m = nums[1]
    q = nums[2]
    answers = [-1] * q

    # Group queries by source: source -> {target: [query indices]}.
    # s == t is 0 by definition and needs no search.
    by_source = {}
    base = 3 + 3 * m
    for i in range(q):
        s = nums[base + 2 * i]
        t = nums[base + 2 * i + 1]
        if s == t:
            answers[i] = 0
        else:
            tgt = by_source.get(s)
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

    # Packed adjacency; drop self-loops.
    adj = [[] for _ in range(n)]
    for i in range(3, base, 3):
        u = nums[i]
        v = nums[i + 1]
        if u != v:
            adj[u].append((v << 40) | nums[i + 2])

    dist = [INF] * n
    mark = bytearray(n)
    touched = []

    for s, targets in by_source.items():
        if not adj[s]:
            continue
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
                nd = d + (e & 1099511627775)
                if nd < dist[v]:
                    if dist[v] == INF:
                        touched.append(v)
                    dist[v] = nd
                    push(heap, (nd << 15) | v)

        for t, idxs in targets.items():
            mark[t] = 0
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
