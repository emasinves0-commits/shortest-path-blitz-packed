# Packed-Key Grouped Dijkstra with Dial Buckets: one search per source, exact big-integer distances

[![make.fun](https://make.fun/badge/u-hamsyh-shortest-path-blitz-fastest-solver-wins-2c8a95d6.svg)](https://make.fun/bounty/u-hamsyh-shortest-path-blitz-fastest-solver-wins-2c8a95d6)
[![rank](https://make.fun/badge/u-hamsyh-shortest-path-blitz-fastest-solver-wins-2c8a95d6/emasinves0-commits/shortest-path-blitz-packed/rank.svg)](https://make.fun/bounty/u-hamsyh-shortest-path-blitz-fastest-solver-wins-2c8a95d6)
[![reward](https://make.fun/badge/u-hamsyh-shortest-path-blitz-fastest-solver-wins-2c8a95d6/emasinves0-commits/shortest-path-blitz-packed/reward.svg)](https://make.fun/bounty/u-hamsyh-shortest-path-blitz-fastest-solver-wins-2c8a95d6)

A make.fun entry for [Shortest Path Blitz: Fastest Solver Wins](https://make.fun/bounty/u-hamsyh-shortest-path-blitz-fastest-solver-wins-2c8a95d6).

`main.py` (Python 3.13, standard library only, no network) reads one case from the only file in `/input` — `N M Q`, then `M` directed edges `u v w` with `0 <= w <= 10^12`, then `Q` queries `s t` — and writes the exact least total weight of a directed `s` to `t` path per query to `/output/<id>.out`, or `-1` when `t` is unreachable.

How it stays fast while staying exact:

- The case is streamed once (`map` + `zip` over one int iterator): packed adjacency and per-source query groups are built in the same pass that converts the input ints, with no intermediate token list. Repeated query pairs collapse into one answer slot, a query with `s == t` is answered `0` without a search, and a case with no edges never builds a graph.
- One search per distinct source, stopping the moment every target asked from that source is settled — the search never walks past the last answer it owes. Targets are tracked with a bytearray mark plus a remaining counter.
- Edges are packed into single ints (`w << 15 | v`) and heap keys are packed ints (`dist << 15 | node`): relaxing edge `e` from a node settled at distance `d` pushes `(d << 15) + e`, which is exactly the packed key of the improved distance, so the hot loop repacks nothing and allocates no tuples. Parallel edges are all kept, so the lightest of them wins naturally; self-loops relax to a non-improvement and cost one comparison.
- Each search gets a fresh distance list — a C-speed fill that beats tracking touched nodes in Python. All arithmetic is exact Python `int`, so path totals past 2^53 (the rules allow about 10^16) stay exact.
- When every edge weight is small (the many-ties shape: weights 0, 1, 2 plus a few shortcuts), the search switches to Dial's circular bucket queue with a cycling bucket index (no modulo in the hot loop) and a step limit that falls back to the heap search if distances turn out huge. When a large graph asks few targets from a source, a bidirectional Dijkstra meets in the middle per pair instead. Both tiers live in strings compiled only when a case selects them, so heap-only cases never pay to compile them.

Every answer is the exact optimum; the solver is verified against an independent reference Dijkstra on the public examples and on generated suites shaped like the hidden tests (random sparse, long chain with shortcuts, hub fan-out, repeated pairs, many ties, road grid, many small sources, small graphs with zero weights, self-loops and parallel edges).
