#!/usr/bin/env python3
"""Shortest Path Blitz solver.

One Dijkstra run per distinct query source, with distances and heap
entries packed into single integers: a heap key is (dist << 15) | node
(node ids stay below 2**15), and an adjacency entry is (w << 15) | v,
so relaxing an edge is one mask, one add and one compare.  Extra
tiers, each gated on the graph shape so plain graphs pay nothing:

* indeg1 walk -- a node with exactly one incoming edge has its final
  distance the moment its sole predecessor settles, so it is settled
  in place instead of round-tripping through the heap;
* outdeg1 chain -- when the single successor of a settled node is
  already the frontier minimum, the chain is followed in a tight
  loop instead of heap push/pop pairs;
* Dial buckets with an active-distance heap when every weight is at
  most 4096;
* bidirectional search for source groups with few targets on large
  graphs;
* sink nodes that are not targets are never pushed (they relax
  nothing and nobody asks for their distance).

Input is parsed by turning the byte separators into commas and
handing the result to the C JSON scanner as one array of ints.
"""

import gc
import os
from _heapq import heappop, heappush

gc.disable()

MASK = ~32767          # clears the low 15 node bits of a packed key
BIG = 1 << 72          # packed-key infinity: above any reachable key
BIGD = 1 << 62         # plain-distance infinity for bidirectional mu

_SEP_TABLE = bytes.maketrans(b" \t\r\n", b",,,,")


def read_numbers(path):
    """Parse every integer in the case file into one list of ints."""
    with open(path, "rb") as fh:
        raw = fh.read()
    if not raw:
        return []
    text = raw.translate(_SEP_TABLE).decode()
    # A trailing separator became a trailing comma; close the array
    # with a dummy 0 then, otherwise the last integer would merge
    # with the bracket.  Without a trailing separator the bracket
    # closes the last integer directly.
    if text.endswith(","):
        text = "[" + text + "0]"
    else:
        text = "[" + text + "]"
    try:
        from _json import make_scanner

        nums, _end = make_scanner(_ScanContext())(text, 0)
        return nums
    except Exception:
        return list(map(int, raw.split()))


class _ScanContext:
    """The attributes _json.make_scanner reads, without importing json.

    The case text only ever holds digits, commas and brackets, so
    plain int/float conversion is all the scanner needs.
    """

    object_hook = None
    object_pairs_hook = None
    parse_int = int
    parse_float = float
    parse_constant = float
    strict = True
    memo = {}


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"

    case_name = None
    for name in os.listdir(in_dir):
        if name.endswith(".in"):
            case_name = name
            break
    if case_name is None:
        case_name = os.listdir(in_dir)[0]
    case_id = case_name[:-3] if case_name.endswith(".in") else case_name

    nums = read_numbers(os.path.join(in_dir, case_name))
    n = nums[0]
    m = nums[1]
    q = nums[2]
    edge_base = 3 + 3 * m

    answers = [-1] * q

    # Group queries by source; s == t is answered on the spot and
    # repeated (s, t) pairs share one answer slot.
    by_source = {}
    src_get = by_source.get
    j = edge_base
    for i in range(q):
        s = nums[j]
        t = nums[j + 1]
        j += 2
        if s == t:
            answers[i] = 0
        else:
            group = src_get(s)
            if group is None:
                by_source[s] = {t: [i]}
            else:
                slots = group.get(t)
                if slots is None:
                    group[t] = [i]
                else:
                    slots.append(i)

    if m and by_source:
        # Bidirectional search needs the reversed graph; only build
        # it when some group could actually use it.
        need_reverse = False
        if n >= 4000:
            for group in by_source.values():
                if len(group) <= 8:
                    need_reverse = True
                    break

        # Packed adjacency: (w << 15) | v per edge.  Self-loops are
        # dropped (they can never shorten a path), parallel edges
        # are all kept, indegree is counted inline.
        adj = [[] for _ in range(n)]
        radj = [[] for _ in range(n)] if need_reverse else None
        indeg = [0] * n
        maxw = 0
        triple = iter(nums[3:edge_base])
        if need_reverse:
            for u, v, w in zip(triple, triple, triple):
                if u != v:
                    adj[u].append((w << 15) | v)
                    radj[v].append((w << 15) | u)
                    indeg[v] += 1
                    if w > maxw:
                        maxw = w
        else:
            for u, v, w in zip(triple, triple, triple):
                if u != v:
                    adj[u].append((w << 15) | v)
                    indeg[v] += 1
                    if w > maxw:
                        maxw = w

        # Tier gates from the graph shape.
        indeg1 = bytearray(n)
        indeg1_count = 0
        for node, deg in enumerate(indeg):
            if deg == 1:
                indeg1[node] = 1
                indeg1_count += 1
        walk_on = indeg1_count * 5 >= n * 2        # at least 40%
        kind = bytearray(n)     # 0 general, 1 outdeg1, 2 sink
        outdeg1_count = 0
        for node, lst in enumerate(adj):
            if not lst:
                kind[node] = 2
            elif len(lst) == 1:
                kind[node] = 1
                outdeg1_count += 1
        chain_on = outdeg1_count * 10 >= n * 3     # at least 30%
        dial_on = maxw <= 4096

        # ---- search tiers are appended below this line ----
        solve_all(adj, radj, indeg1, kind, walk_on, chain_on, dial_on,
                  maxw, n, by_source, answers)

    if q:
        if q >= 10000:
            cache = {}
            parts = []
            cache_get = cache.get
            for value in answers:
                rendered = cache_get(value)
                if rendered is None:
                    rendered = str(value)
                    cache[value] = rendered
                parts.append(rendered)
            payload = "\n".join(parts) + "\n"
        else:
            payload = "\n".join(map(str, answers)) + "\n"
    else:
        payload = ""

    with open(os.path.join(out_dir, case_id + ".out"), "w") as fh:
        fh.write(payload)
    os._exit(0)


def solve_all(adj, radj, indeg1, kind, walk_on, chain_on, dial_on,
              maxw, n, by_source, answers):
    """Dispatch every source group to the tier its shape calls for."""
    if dial_on:
        for s, group in by_source.items():
            dial_search(adj, kind, maxw, n, s, group, answers)
        return

    fwd_key = [BIG] * n if radj is not None else None
    bwd_key = [BIG] * n if radj is not None else None

    for s, group in by_source.items():
        if radj is not None and len(group) <= 8:
            if not adj[s]:
                continue
            for t, slots in group.items():
                dist = bidir_search(adj, radj, fwd_key, bwd_key, s, t)
                if dist >= 0:
                    for i in slots:
                        answers[i] = dist
        else:
            heap_search(adj, indeg1, kind, walk_on, chain_on, n,
                        s, group, answers)


def heap_search(adj, indeg1, kind, walk_on, chain_on, n, s, group, answers):
    """Packed-key Dijkstra from one source, stopping at its targets.

    ``dk`` holds the packed key (dist << 15) | node per node.  One
    frontier minimum is held in ``pend`` outside the heap: a fresh
    key smaller than ``pend`` swaps with it, so the next settle often
    needs no heap operation at all.  ``kind`` classifies nodes:
    0 general, 1 single outgoing edge, 2 sink.  A node is settled
    exactly when its key still equals ``dk[node]`` at pick time (or
    when the indeg1 walk / outdeg1 chain settles it in place, both
    guarded by a strict ``key2 < dk[v]`` improvement), so no
    separate settled set is kept.
    """
    if not adj[s]:
        return
    mark = bytearray(n)
    for t in group:
        mark[t] = 1
    remaining = len(group)

    mask = MASK
    big = BIG
    dk = [big] * n
    dk[s] = s
    heap = []
    pend = big
    push = heappush
    pop = heappop
    stack = []
    stack_pop = stack.pop
    stack_append = stack.append

    x = s
    while True:
        # Relax x, then any walk successors it spawned.  Settled
        # nodes are relaxed only from this inner loop, so when it
        # ends every settled node's edges have been relaxed and the
        # frontier minimum is safe to settle next.  Settling a
        # chain successor as that minimum is sound only while the
        # stack is empty: a settled node still waiting there might
        # yet offer it a smaller key.  The indeg1 walk needs no
        # such guard -- that node's distance is already final.
        while True:
            base = dk[x] & mask
            lst = adj[x]
            nxt = -1
            if chain_on and kind[x] == 1:
                e = lst[0]
                v = e & 32767
                key2 = base + e
                if key2 < dk[v]:
                    dk[v] = key2
                    if kind[v] != 2 or mark[v]:
                        if walk_on and indeg1[v]:
                            if mark[v]:
                                remaining -= 1
                            if not stack:
                                nxt = v
                            else:
                                stack_append(v)
                        elif (not stack and key2 <= pend
                              and (not heap or key2 <= heap[0])):
                            if mark[v]:
                                remaining -= 1
                            nxt = v
                        elif key2 < pend:
                            if pend != big:
                                push(heap, pend)
                            pend = key2
                        else:
                            push(heap, key2)
            else:
                for e in lst:
                    v = e & 32767
                    key2 = base + e
                    if key2 < dk[v]:
                        dk[v] = key2
                        if kind[v] == 2 and not mark[v]:
                            continue
                        if walk_on and indeg1[v]:
                            if mark[v]:
                                remaining -= 1
                                if remaining == 0:
                                    break
                            if nxt < 0 and not stack:
                                nxt = v
                            else:
                                stack_append(v)
                        elif key2 < pend:
                            if pend != big:
                                push(heap, pend)
                            pend = key2
                        else:
                            push(heap, key2)
            if remaining == 0:
                break
            if nxt >= 0:
                x = nxt
                continue
            if stack:
                x = stack_pop()
                continue
            break
        if remaining == 0:
            break
        # Pick the frontier minimum: pend when it beats the heap
        # top, else the heap top.  Stale keys, whose node has since
        # improved, are skipped.
        u = -1
        while True:
            if pend != big and (not heap or pend <= heap[0]):
                key = pend
                pend = big
            elif heap:
                key = pop(heap)
            else:
                break
            if dk[key & 32767] == key:
                u = key & 32767
                break
        if u < 0:
            break
        if mark[u]:
            remaining -= 1
            if remaining == 0:
                break
        x = u

    for t, slots in group.items():
        key = dk[t]
        if key != big:
            dist = key >> 15
            for i in slots:
                answers[i] = dist


def dial_search(adj, kind, maxw, n, s, group, answers):
    """Dial's algorithm: circular buckets, active distances in a heap.

    Every tentative distance lies within maxw of the frontier
    minimum, so bucket ``dist % (maxw + 1)`` holds exactly the nodes
    at that distance.  A small heap of active distances replaces the
    usual linear scan over empty buckets.
    """
    if not adj[s]:
        return
    mark = bytearray(n)
    for t in group:
        mark[t] = 1
    remaining = len(group)

    size = maxw + 1
    buckets = [[] for _ in range(size)]
    dk = [BIG] * n
    settled = bytearray(n)
    dk[s] = s
    buckets[0].append(s)
    active = [0]
    push = heappush
    pop = heappop

    while active:
        dist = pop(active)
        bucket = buckets[dist % size]
        while bucket:
            v = bucket.pop()
            if settled[v] or (dk[v] >> 15) != dist:
                continue
            settled[v] = 1
            if mark[v]:
                remaining -= 1
                if remaining == 0:
                    break
            base = dk[v] & MASK
            for e in adj[v]:
                to = e & 32767
                key2 = base + e
                if key2 < dk[to]:
                    dk[to] = key2
                    if kind[to] == 2 and not mark[to]:
                        continue
                    ndist = key2 >> 15
                    target_bucket = buckets[ndist % size]
                    target_bucket.append(to)
                    if ndist != dist and len(target_bucket) == 1:
                        push(active, ndist)
        if remaining == 0:
            break

    for t, slots in group.items():
        key = dk[t]
        if key != BIG:
            dist = key >> 15
            for i in slots:
                answers[i] = dist


def bidir_search(adj, radj, fwd_key, bwd_key, s, t):
    """Bidirectional Dijkstra for one (s, t) pair; -1 if unreachable."""
    if s == t:
        return 0
    fwd_touched = [s]
    bwd_touched = [t]
    fwd_key[s] = s
    bwd_key[t] = t
    fheap = [s]
    bheap = [t]
    mu = BIGD
    push = heappush
    pop = heappop

    while fheap and bheap:
        if (fheap[0] >> 15) + (bheap[0] >> 15) >= mu:
            break
        if fheap[0] <= bheap[0]:
            key = pop(fheap)
            u = key & 32767
            if fwd_key[u] != key:
                continue
            other = bwd_key[u]
            if other != BIG:
                total = (key >> 15) + (other >> 15)
                if total < mu:
                    mu = total
            base = key & MASK
            for e in adj[u]:
                v = e & 32767
                key2 = base + e
                if key2 < fwd_key[v]:
                    if fwd_key[v] == BIG:
                        fwd_touched.append(v)
                    fwd_key[v] = key2
                    push(fheap, key2)
                    other = bwd_key[v]
                    if other != BIG:
                        total = (key2 >> 15) + (other >> 15)
                        if total < mu:
                            mu = total
        else:
            key = pop(bheap)
            u = key & 32767
            if bwd_key[u] != key:
                continue
            other = fwd_key[u]
            if other != BIG:
                total = (key >> 15) + (other >> 15)
                if total < mu:
                    mu = total
            base = key & MASK
            for e in radj[u]:
                v = e & 32767
                key2 = base + e
                if key2 < bwd_key[v]:
                    if bwd_key[v] == BIG:
                        bwd_touched.append(v)
                    bwd_key[v] = key2
                    push(bheap, key2)
                    other = fwd_key[v]
                    if other != BIG:
                        total = (key2 >> 15) + (other >> 15)
                        if total < mu:
                            mu = total

    for u in fwd_touched:
        fwd_key[u] = BIG
    for u in bwd_touched:
        bwd_key[u] = BIG
    return mu if mu != BIGD else -1


main()
