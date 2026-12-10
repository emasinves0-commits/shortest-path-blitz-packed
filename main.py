import gc

gc.disable()

try:
    import posix as _os
except ImportError:
    import os as _os


# Shortest Path Blitz solver v18: packed-key Dijkstra tiers.
# v17 search core unchanged (measured floor: pend2/hold/CSR/
# contraction all lose); v18 trims parse (single decode) and
# grouping (plain loop). C JSON scanner parse, identity stale
# check, pending-key heappushpop merge, indegree-1 stack
# settle, sink sentinel. Lazy tiers: tiny, Dial, bidir,
# contraction, reuse.

INF = 1 << 62
INFKEY = INF << 15


class _ScanCtx:
    object_hook = None
    parse_int = int
    parse_float = float
    parse_constant = None
    strict = True
    object_pairs_hook = None
    memo = {}


_TABLE = bytes.maketrans(b" \n", b",,")


def _load_heapq():
    global heappop, heappush, heappushpop, heapify
    from _heapq import heappop, heappush, heappushpop, heapify


def _parse(data):
    if len(data) < 8192:
        return list(map(int, data.split()))
    try:
        from _json import make_scanner
        s = data.translate(_TABLE).decode()
        raw = "[" + s + ("0]" if s.endswith(",") else "]")
        return make_scanner(_ScanCtx())(raw, 0)[0]
    except Exception:
        return list(map(int, data.split()))


def _group(nums, base, q, answers, dict_mode):
    by_source = {}
    if dict_mode:
        bget = by_source.get
        for i, (s, t) in enumerate(zip(nums[base::2], nums[base + 1::2])):
            tgt = bget(s)
            if tgt is None:
                by_source[s] = {t: [i]}
            else:
                lst = tgt.get(t)
                if lst is None:
                    tgt[t] = [i]
                else:
                    lst.append(i)
    else:
        bget = by_source.get
        for i, (s, t) in enumerate(zip(nums[base::2], nums[base + 1::2])):
            lst = bget(s)
            if lst is None:
                by_source[s] = [(t, i)]
            else:
                lst.append((t, i))
    return by_source


_WALK_E_SRC = '''
def _walk_e(adj, single, indeg, s, targets, sinks):
    push = heappush; pop = heappop; pp = heappushpop
    infk = INFKEY
    dk = [infk] * len(adj)
    mark = bytearray(len(adj))
    for t in targets:
        mark[t] = 1
    for v in sinks:
        if not mark[v]:
            dk[v] = -1
    remaining = len(targets)
    dk[s] = s
    heap = [infk]
    key = s
    stack = []
    sapp = stack.append
    while True:
        u = key & 32767
        if key is dk[u]:
            pend = None
            while True:
                if mark[u]:
                    remaining -= 1
                    if remaining == 0:
                        return dk
                d15 = key - u
                e = single[u]
                if e >= 0:
                    v = e & 32767
                    key2 = d15 + e
                    if key2 < dk[v]:
                        dk[v] = key2
                        u = v
                        key = key2
                        continue
                    if stack:
                        key = stack.pop()
                        u = key & 32767
                        continue
                    break
                for e in adj[u]:
                    key2 = d15 + e
                    v = e & 32767
                    if key2 < dk[v]:
                        dk[v] = key2
                        if indeg[v] == 1:
                            sapp(key2)
                        elif pend is None or key2 < pend:
                            if pend is not None:
                                push(heap, pend)
                            pend = key2
                        else:
                            push(heap, key2)
                if stack:
                    key = stack.pop()
                    u = key & 32767
                    continue
                if pend is not None and pend <= heap[0]:
                    key = pend
                    pend = None
                    u = key & 32767
                    continue
                break
            if pend is not None:
                key = pp(heap, pend)
                continue
        key = pop(heap)
        if key is infk:
            break
    return dk
'''


def _get_walk(mode):
    name = "_walk_" + mode
    fn = globals().get(name)
    if fn is None:
        exec(globals()["_WALK_" + mode.upper() + "_SRC"], globals())
        fn = globals()[name]
    return fn


def _ext(nums, n, m, q, base, answers, maxw, dict_mode, adj=None,
         indeg=None, by_source=None, pushable=None, single=None):
    if "_walk" not in globals():
        globals()["_walk"] = _get_walk("chain")
    exec(_EXT_SRC, globals())
    return globals()["_solve_ext"](nums, n, m, q, base, answers, maxw,
                                   dict_mode, adj, indeg, by_source,
                                   pushable, single)


def solve(data):
    nums = _parse(data)
    n = nums[0]
    m = nums[1]
    q = nums[2]
    base = 3 + 3 * m
    answers = [-1] * q
    if len(data) < 8192 and n <= 256:
        if "_solve_tiny" not in globals():
            exec(_TINY_SRC, globals())
        tiny = globals()["_solve_tiny"](nums, n, m, q, base, answers)
        if tiny is not None:
            return tiny
    _load_heapq()
    ws = nums[5:base:3]
    maxw = max(ws) if m else 0
    dict_mode = q > 20000
    if m and maxw <= 4096 and m >= 15000:
        return _ext(nums, n, m, q, base, answers, maxw, dict_mode)
    adj = [[] for _ in range(n)]
    indeg = [0] * n
    for u, v, w in zip(nums[3:base:3], nums[4:base:3], ws):
        adj[u].append((w << 15) | v)
        indeg[v] += 1
    by_source = _group(nums, base, q, answers, dict_mode)
    if m == 0:
        for s, lst in by_source.items():
            if dict_mode:
                idxs = lst.get(s)
                if idxs:
                    for i in idxs:
                        answers[i] = 0
            else:
                for t, i in lst:
                    if t == s:
                        answers[i] = 0
        return answers
    if not by_source:
        return answers
    if len(by_source) > 32:
        return _ext(nums, n, m, q, base, answers, maxw, dict_mode, adj,
                    indeg, by_source)
    if n >= 4000:
        for s, lst in by_source.items():
            if not adj[s]:
                continue
            if len(lst) <= 8:
                few = True
            elif dict_mode:
                few = False
            else:
                few = len({t for t, i in lst}) <= 8
            if few:
                return _ext(nums, n, m, q, base, answers, maxw, dict_mode,
                            adj, indeg, by_source)
    single = [-1] * n
    sinks = []
    cnt_chain = 0
    out1 = 0
    indeg1 = 0
    for i, au in enumerate(adj):
        if indeg[i] == 1:
            indeg1 += 1
        if au:
            if len(au) == 1:
                out1 += 1
                e = au[0]
                if indeg[e & 32767] == 1:
                    single[i] = e
                if indeg[i] > 1:
                    cnt_chain += 1
        else:
            sinks.append(i)
    if cnt_chain > 3000 and m >= 20000:
        return _ext(nums, n, m, q, base, answers, maxw, dict_mode, adj,
                    indeg, by_source, None, single)
    infk = INFKEY
    if len(sinks) * len(by_source) > 200000:
        sinks = []
    if indeg1 * 10 >= n * 4:
        walk = _get_walk("e")
    elif out1 * 10 >= n * 3:
        walk = _get_walk("chain")
    else:
        walk = _get_walk("ns")
    for s, lst in by_source.items():
        if not adj[s]:
            if dict_mode:
                idxs = lst.get(s)
                if idxs:
                    for i in idxs:
                        answers[i] = 0
            else:
                for t, i in lst:
                    if t == s:
                        answers[i] = 0
            continue
        targets = lst if dict_mode else {t for t, i in lst}
        dk = walk(adj, single, indeg, s, targets, sinks)
        if dict_mode:
            for t, idxs in lst.items():
                dt = dk[t]
                if dt != infk:
                    dt >>= 15
                    for i in idxs:
                        answers[i] = dt
        elif len(lst) >= 4 * len(targets) and len(lst) > 64:
            dmap = {}
            for t in targets:
                dt = dk[t]
                dmap[t] = dt >> 15 if dt != infk else -1
            for t, i in lst:
                answers[i] = dmap[t]
        else:
            for t, i in lst:
                dt = dk[t]
                if dt != infk:
                    answers[i] = dt >> 15
    return answers


_WALK_CHAIN_SRC = """
def _walk_chain(adj, single, indeg, s, targets, sinks):
    push = heappush
    pop = heappop
    pp = heappushpop
    infk = INFKEY
    dk = [infk] * len(adj)
    mark = bytearray(len(adj))
    for t in targets:
        mark[t] = 1
    for v in sinks:
        if not mark[v]:
            dk[v] = -1
    remaining = len(targets)
    dk[s] = s
    heap = [infk]
    key = s
    while True:
        u = key & 32767
        if key is dk[u]:
            pend = None
            while True:
                if mark[u]:
                    remaining -= 1
                    if remaining == 0:
                        return dk
                d15 = key - u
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
                        if pend is None or key2 < pend:
                            if pend is not None:
                                push(heap, pend)
                            pend = key2
                        else:
                            push(heap, key2)
                break
            if pend is not None:
                key = pp(heap, pend)
                continue
        key = pop(heap)
        if key is infk:
            break
    return dk
"""

_WALK_NS_SRC = """
def _walk_ns(adj, single, indeg, s, targets, sinks):
    push = heappush
    pop = heappop
    pp = heappushpop
    infk = INFKEY
    dk = [infk] * len(adj)
    mark = bytearray(len(adj))
    for t in targets:
        mark[t] = 1
    for v in sinks:
        if not mark[v]:
            dk[v] = -1
    remaining = len(targets)
    dk[s] = s
    heap = [infk]
    key = s
    while True:
        u = key & 32767
        if key is dk[u]:
            pend = None
            if mark[u]:
                remaining -= 1
                if remaining == 0:
                    return dk
            d15 = key - u
            for e in adj[u]:
                key2 = d15 + e
                v = e & 32767
                if key2 < dk[v]:
                    dk[v] = key2
                    if pend is None or key2 < pend:
                        if pend is not None:
                            push(heap, pend)
                        pend = key2
                    else:
                        push(heap, key2)
            if pend is not None:
                key = pp(heap, pend)
                continue
        key = pop(heap)
        if key is infk:
            break
    return dk
"""

_TINY_SRC = """
def _solve_tiny(nums, n, m, q, base, answers):
    adj = [[] for _ in range(n)]
    for u, v, w in zip(nums[3:base:3], nums[4:base:3], nums[5:base:3]):
        adj[u].append((w << 15) | v)
    by_source = _group(nums, base, q, answers, False)
    if len(by_source) * n * n > 4000000:
        return None
    for s, lst in by_source.items():
        targets = {t for t, i in lst}
        dist = [INF] * n
        ans = [INF] * n
        dist[s] = 0
        rem = len(targets)
        for _ in range(n):
            du = min(dist)
            if du == INF:
                break
            u = dist.index(du)
            dist[u] = INF
            ans[u] = du
            if u in targets:
                rem -= 1
                if rem == 0:
                    break
            for e in adj[u]:
                nd = du + (e >> 15)
                v = e & 32767
                if nd < dist[v] and nd < ans[v]:
                    dist[v] = nd
        for t, i in lst:
            if ans[t] != INF:
                answers[i] = ans[t]
    return answers
"""

_EXT_SRC = """
def _solve_ext(nums, n, m, q, base, answers, maxw, dict_mode, adj=None,
               indeg=None, by_source=None, pushable=None, single=None):
    inf = INF
    infk = INFKEY
    if adj is None:
        adj = [[] for _ in range(n)]
        if maxw <= 4096:
            for u, v, w in zip(nums[3:base:3], nums[4:base:3], nums[5:base:3]):
                adj[u].append((w << 15) | v)
        else:
            indeg = [0] * n
            for u, v, w in zip(nums[3:base:3], nums[4:base:3], nums[5:base:3]):
                adj[u].append((w << 15) | v)
                indeg[v] += 1
        by_source = _group(nums, base, q, answers, dict_mode)
        if m == 0 or not by_source:
            return answers
    use_dial = maxw <= 4096 and len(by_source) <= 64
    contract = None
    if not use_dial and m >= 20000 and len(by_source) <= 64:
        if indeg is None:
            indeg = [0] * n
            for u, v, w in zip(nums[3:base:3], nums[4:base:3], nums[5:base:3]):
                if u != v:
                    indeg[v] += 1
        exec(_CONTRACT_SRC, globals())
        contract = globals()["_contract_gate"](adj, indeg, n)
    dial = None
    dial_buckets = None
    bidir = None
    radj = None
    dfk = None
    dbk = None
    reuse = len(by_source) > 32
    sinks = None
    stamp = 0
    dk_r = None
    mark_r = None
    touched = None
    for s, lst in by_source.items():
        if not adj[s]:
            if dict_mode:
                idxs = lst.get(s)
                if idxs:
                    for i in idxs:
                        answers[i] = 0
            else:
                for t, i in lst:
                    if t == s:
                        answers[i] = 0
            continue
        if dict_mode:
            targets = lst
        else:
            targets = {t for t, i in lst}
        if use_dial:
            if dial is None:
                exec(_DIAL_SRC, globals())
                dial = globals()["_dial"]
                dial_buckets = [[] for _ in range(maxw + 1)]
            dk = dial(adj, s, targets, maxw, dial_buckets)
        elif len(targets) <= 8 and n >= 4000 and contract is None:
            if bidir is None:
                exec(_BIDIR_SRC, globals())
                bidir = globals()["_bidir"]
                radj = globals()["_build_radj"](adj, n)
                dfk = [infk] * n
                dbk = [infk] * n
            if dict_mode:
                tmap = lst
            else:
                tmap = {}
                for t, i in lst:
                    tl = tmap.get(t)
                    if tl is None:
                        tmap[t] = [i]
                    else:
                        tl.append(i)
            for t, idxs in tmap.items():
                if radj[t] or t == s:
                    mu = bidir(adj, radj, s, t, dfk, dbk)
                    if mu != inf:
                        for i in idxs:
                            answers[i] = mu
            continue
        elif contract is not None:
            if sinks is None:
                sinks = [i for i, au in enumerate(adj) if not au]
            (cadj, csingle, cpush, internal, seg_head, seg_pref, seg_exit,
             seg_exit_pref, seg_cyc, seg_id, entries) = contract
            if internal[s] and seg_head[s] == -1:
                if pushable is None:
                    pushable = bytearray(n)
                    sinks = []
                    for i, au in enumerate(adj):
                        if au:
                            pushable[i] = 1
                        else:
                            sinks.append(i)
                if single is None:
                    single = [au[0] if len(au) == 1 and indeg[au[0] & 32767] == 1 else -1
                              for au in adj]
                dk = _walk(adj, single, indeg, s, targets, sinks)
            else:
                dk = globals()["_search_contracted"](
                    cadj, csingle, cpush, internal, seg_head, seg_pref,
                    seg_exit, seg_exit_pref, seg_cyc, seg_id, entries, s,
                    targets)
        else:
            if pushable is None:
                pushable = bytearray(n)
                sinks = []
                for i, au in enumerate(adj):
                    if au:
                        pushable[i] = 1
                    else:
                        sinks.append(i)
            if single is None:
                if indeg is None:
                    indeg = [0] * n
                    for u, v, w in zip(nums[3:base:3], nums[4:base:3], nums[5:base:3]):
                        if u != v:
                            indeg[v] += 1
                single = [au[0] if len(au) == 1 and indeg[au[0] & 32767] == 1 else -1
                          for au in adj]
            if reuse:
                if dk_r is None:
                    exec(_REUSE_SRC, globals())
                    dk_r = [infk] * n
                    mark_r = [0] * n
                    touched = []
                stamp += 1
                dk = globals()["_walk_reuse"](adj, single, s, targets,
                                              pushable, dk_r, mark_r, stamp,
                                              touched)
            else:
                dk = _walk(adj, single, indeg, s, targets, sinks)
        if dict_mode:
            for t, idxs in lst.items():
                dt = dk[t]
                if dt != infk:
                    dt >>= 15
                    for i in idxs:
                        answers[i] = dt
        elif len(lst) >= 4 * len(targets) and len(lst) > 64:
            dmap = {}
            for t in targets:
                dt = dk[t]
                dmap[t] = dt >> 15 if dt != infk else -1
            for t, i in lst:
                answers[i] = dmap[t]
        else:
            for t, i in lst:
                dt = dk[t]
                if dt != infk:
                    answers[i] = dt >> 15
        if reuse and touched:
            for v in touched:
                dk_r[v] = infk
            touched.clear()
    return answers
"""

_DIAL_SRC = """
def _dial(adj, s, targets, maxw, buckets):
    infk = INFKEY
    size = maxw + 1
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
                    for bb in buckets:
                        bb.clear()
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
            if key is not dfk[u]:
                continue
            if dbk[u] != infk:
                cand = (key >> 15) + (dbk[u] >> 15)
                if cand < mu:
                    mu = cand
            d15 = key - u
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
            if key is not dbk[u]:
                continue
            if dfk[u] != infk:
                cand = (key >> 15) + (dfk[u] >> 15)
                if cand < mu:
                    mu = cand
            d15 = key - u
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

_REUSE_SRC = """
def _walk_reuse(adj, single, s, targets, pushable, dk, mark, stamp, touched):
    push = heappush
    pop = heappop
    pp = heappushpop
    infk = INFKEY
    for t in targets:
        mark[t] = stamp
    remaining = len(targets)
    dk[s] = s
    touched.append(s)
    heap = [infk]
    key = s
    while True:
        u = key & 32767
        if key is dk[u]:
            pend = None
            while True:
                if mark[u] == stamp:
                    remaining -= 1
                    if remaining == 0:
                        return dk
                d15 = key - u
                e = single[u]
                if e >= 0:
                    v = e & 32767
                    key2 = d15 + e
                    if key2 < dk[v]:
                        if dk[v] == infk:
                            touched.append(v)
                        dk[v] = key2
                        u = v
                        key = key2
                        continue
                    break
                for e in adj[u]:
                    key2 = d15 + e
                    v = e & 32767
                    if key2 < dk[v]:
                        if dk[v] == infk:
                            touched.append(v)
                        dk[v] = key2
                        if pushable[v] or mark[v] == stamp:
                            if pend is None or key2 < pend:
                                if pend is not None:
                                    push(heap, pend)
                                pend = key2
                            else:
                                push(heap, key2)
                break
            if pend is not None:
                key = pp(heap, pend)
                continue
        key = pop(heap)
        if key is infk:
            break
    return dk
"""

_CONTRACT_SRC = """
def _contract_gate(adj, indeg, n):
    cnt = 0
    for i, au in enumerate(adj):
        if len(au) == 1 and indeg[i] > 1:
            cnt += 1
    if cnt <= 3000:
        return None
    return _contract(adj, n)


def _contract(adj, n):
    pradj = [[] for _ in range(n)]
    for u in range(n):
        for e in adj[u]:
            pradj[e & 32767].append(u)
    c1 = bytearray(n)
    for i in range(n):
        if len(adj[i]) == 1:
            c1[i] = 1
    internal = bytearray(n)
    n_internal = 0
    for i in range(n):
        if c1[i]:
            ok = 1
            for p in pradj[i]:
                if not c1[p]:
                    ok = 0
                    break
            if ok:
                internal[i] = 1
                n_internal += 1
    if n_internal < 4000 or n_internal * 3 < n:
        return None
    seg_head = [-1] * n
    seg_pref = [0] * n
    seg_exit = [-1] * n
    seg_exit_pref = [0] * n
    seg_cyc = [-1] * n
    seg_id = [-1] * n
    entries = []
    cadj = [[] for _ in range(n)]
    cindeg = [0] * n
    for u in range(n):
        if internal[u]:
            continue
        cu = cadj[u]
        ap = cu.append
        for e in adj[u]:
            v = e & 32767
            w = e >> 15
            if not internal[v]:
                ap(e)
                cindeg[v] += 1
            elif seg_head[v] == -1:
                sid = len(entries)
                entries.append([(u, v, w)])
                pref = w
                x = v
                nodes = []
                in_walk = {}
                while internal[x] and seg_head[x] == -1:
                    seg_head[x] = u
                    seg_pref[x] = pref
                    seg_id[x] = sid
                    in_walk[x] = 1
                    nodes.append(x)
                    e2 = adj[x][0]
                    pref += e2 >> 15
                    x = e2 & 32767
                if not internal[x]:
                    for y in nodes:
                        seg_exit[y] = x
                        seg_exit_pref[y] = pref
                    if x != u:
                        ap((pref << 15) | x)
                        cindeg[x] += 1
                elif x in in_walk:
                    cyc = pref - seg_pref[x]
                    for y in nodes:
                        seg_cyc[y] = cyc
                        seg_exit[y] = -1
                else:
                    ex = seg_exit[x]
                    entries[seg_id[x]].append((u, x, pref))
                    if ex >= 0:
                        ep = pref + seg_exit_pref[x] - seg_pref[x]
                        for y in nodes:
                            seg_exit[y] = ex
                            seg_exit_pref[y] = ep
                        if ex != u:
                            ap((ep << 15) | ex)
                            cindeg[ex] += 1
                    else:
                        for y in nodes:
                            seg_cyc[y] = seg_cyc[x]
                            seg_exit[y] = -1
            else:
                entries[seg_id[v]].append((u, v, w))
                ex = seg_exit[v]
                if ex >= 0 and ex != u:
                    ap((((w + seg_exit_pref[v] - seg_pref[v]) << 15) | ex))
                    cindeg[ex] += 1
    if not entries or n_internal < 3 * len(entries):
        return None
    csingle = [au[0] if len(au) == 1 and cindeg[au[0] & 32767] == 1 else -1
               for au in cadj]
    cpush = bytearray(n)
    for i, au in enumerate(cadj):
        if au:
            cpush[i] = 1
    return (cadj, csingle, cpush, internal, seg_head, seg_pref, seg_exit,
            seg_exit_pref, seg_cyc, seg_id, entries)


def _search_contracted(cadj, csingle, cpush, internal, seg_head, seg_pref,
                       seg_exit, seg_exit_pref, seg_cyc, seg_id,
                       entries, s, targets):
    push = heappush
    pop = heappop
    pp = heappushpop
    infk = INFKEY
    dk = [infk] * len(cadj)
    mark = bytearray(len(cadj))
    need = 0
    for t in targets:
        if internal[t]:
            if seg_head[t] == -1:
                continue
            for (u, v, w) in entries[seg_id[t]]:
                if not mark[u]:
                    mark[u] = 1
                    need += 1
        elif not mark[t]:
            mark[t] = 1
            need += 1
    remaining = need
    heap = [infk]
    dk[s] = s
    if internal[s]:
        ex = seg_exit[s]
        if ex >= 0:
            key = ((seg_exit_pref[s] - seg_pref[s]) << 15) | ex
            dk[ex] = key
        else:
            key = infk
    else:
        key = s
    while key is not infk:
        u = key & 32767
        if key is dk[u]:
            pend = None
            while True:
                if mark[u]:
                    mark[u] = 0
                    remaining -= 1
                    if remaining == 0:
                        pend = -1
                        break
                d15 = key - u
                e = csingle[u]
                if e >= 0:
                    v = e & 32767
                    key2 = d15 + e
                    if key2 < dk[v]:
                        dk[v] = key2
                        u = v
                        key = key2
                        continue
                    break
                for e in cadj[u]:
                    key2 = d15 + e
                    v = e & 32767
                    if key2 < dk[v]:
                        dk[v] = key2
                        if cpush[v] or mark[v]:
                            if pend is None or key2 < pend:
                                if pend is not None:
                                    push(heap, pend)
                                pend = key2
                            else:
                                push(heap, key2)
                break
            if pend == -1:
                break
            if pend is not None:
                key = pp(heap, pend)
                continue
        key = pop(heap)
    s_in = internal[s]
    s_sid = seg_id[s] if s_in else -1
    for t in targets:
        if not internal[t] or t == s or seg_head[t] == -1:
            continue
        best = INF
        cyc = seg_cyc[t]
        pt = seg_pref[t]
        for (u, v, w) in entries[seg_id[t]]:
            du = dk[u]
            if du == infk:
                continue
            if cyc >= 0:
                cand = (du >> 15) + w + ((pt - seg_pref[v]) % cyc if cyc else 0)
            elif pt >= seg_pref[v]:
                cand = (du >> 15) + w + pt - seg_pref[v]
            else:
                continue
            if cand < best:
                best = cand
        if s_in and seg_id[t] == s_sid:
            if cyc >= 0:
                cand = (pt - seg_pref[s]) % cyc if cyc else 0
            elif pt >= seg_pref[s]:
                cand = pt - seg_pref[s]
            else:
                cand = INF
            if cand < best:
                best = cand
        if best != INF:
            dk[t] = (best << 15) | t
    return dk
"""


def _env(name):
    v = _os.environ.get(name)
    if v is None:
        v = _os.environ.get(name.encode())
    if isinstance(v, bytes):
        v = v.decode()
    return v


def main():
    indir = _env("MAKEFUN_INPUT_DIR") or "/input"
    outdir = _env("MAKEFUN_OUTPUT_DIR") or "/output"
    names = _os.listdir(indir)
    name = names[0]
    with open(indir + "/" + name, "rb") as f:
        data = f.read()
    out = ""
    if data:
        ans = solve(data)
        if len(ans) > 64:
            distinct = set(ans)
            if len(distinct) * 4 < len(ans):
                cache = {v: str(v) for v in distinct}
                out = "\n".join(map(cache.get, ans)) + "\n"
            else:
                out = "\n".join(map(str, ans)) + "\n"
        else:
            out = "\n".join(map(str, ans)) + "\n"
    outpath = outdir + "/" + (name[:-3] if name.endswith(".in") else name) + ".out"
    try:
        with open(outpath, "w") as f:
            f.write(out)
    except FileNotFoundError:
        _os.makedirs(outdir, exist_ok=True)
        with open(outpath, "w") as f:
            f.write(out)
    _os._exit(0)


main()
