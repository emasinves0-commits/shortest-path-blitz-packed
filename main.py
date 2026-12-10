import gc

gc.disable()

try:
    import posix as _os
except ImportError:
    import os as _os

INF = 1 << 62
INFKEY = INF << 15
_TRANS = bytes.maketrans(b" \n", b",,")
_CACHE = {}


class _JCtx:
    object_hook = None
    parse_float = float
    parse_int = int
    parse_constant = None
    strict = True
    object_pairs_hook = None
    memo = {}


def _parse(data):
    if len(data) < 8192:
        return list(map(int, data.split()))
    try:
        from _json import make_scanner

        tr = data.translate(_TRANS)
        if tr.endswith(b","):
            buf = b"[" + tr + b"0]"
        else:
            buf = b"[" + tr + b"]"
        ctx = _JCtx()
        ctx.memo = {}
        nums, _end = make_scanner(ctx)(buf.decode(), 0)
        return nums
    except Exception:
        return list(map(int, data.split()))


def _group(nums, base, q, dict_mode):
    answers = [-1] * q
    by = {}
    ss = nums[base::2]
    ts = nums[base + 1::2]
    if dict_mode:
        [by.setdefault(s, {}).setdefault(t, []).append(i) for s, t, i in zip(ss, ts, range(q))]
    else:
        [by.setdefault(s, []).append((t, i)) for s, t, i in zip(ss, ts, range(q))]
    return answers, by


def _tiny(nums, n, m, q, base, by, answers, dict_mode):
    if len(by) * n * n > 4000000:
        return None
    adj = [[] for _ in range(n)]
    for u, v, w in zip(nums[3:base:3], nums[4:base:3], nums[5:base:3]):
        adj[u].append((v, w))
    for s, payload in by.items():
        if dict_mode:
            targets = payload
        else:
            targets = {t for t, _i in payload}
        dist = [INF] * n
        dist[s] = 0
        done = [INF] * n
        remaining = len(targets)
        while remaining:
            d = min(dist)
            if d == INF:
                break
            u = dist.index(d)
            dist[u] = INF
            done[u] = d
            if u in targets:
                remaining -= 1
                if remaining == 0:
                    break
            for v, w in adj[u]:
                if done[v] == INF:
                    nd = d + w
                    if nd < dist[v]:
                        dist[v] = nd
        if dict_mode:
            for t, idxs in payload.items():
                dt = done[t]
                if dt != INF:
                    for i in idxs:
                        answers[i] = dt
        else:
            for t, i in payload:
                dt = done[t]
                if dt != INF:
                    answers[i] = dt
    return answers


def _extract(answers, payload, targets, dk, dict_mode):
    if dict_mode:
        for t, idxs in payload.items():
            dt = dk[t]
            if dt != INFKEY:
                val = dt >> 15
                for i in idxs:
                    answers[i] = val
    elif len(payload) >= 4 * len(targets) and len(payload) > 64:
        dmap = {}
        for t in targets:
            dt = dk[t]
            dmap[t] = dt >> 15 if dt != INFKEY else -1
        for t, i in payload:
            answers[i] = dmap[t]
    else:
        for t, i in payload:
            dt = dk[t]
            if dt != INFKEY:
                answers[i] = dt >> 15


def _noedge(answers, payload, s, dict_mode):
    if dict_mode:
        idxs = payload.get(s)
        if idxs:
            for i in idxs:
                answers[i] = 0
    else:
        for t, i in payload:
            if t == s:
                answers[i] = 0


_WALK_NS_SRC = """
from _heapq import heappop, heappush, heappushpop


def walk(adj, single, indeg, s, targets, sinks, n):
    dk = [INFKEY] * n
    mark = bytearray(n)
    for t in targets:
        mark[t] = 1
    for v in sinks:
        if not mark[v]:
            dk[v] = -1
    remaining = len(targets)
    dk[s] = s
    heap = [INFKEY]
    key = s
    pend = None
    push = heappush
    pop = heappop
    pushpop = heappushpop
    while True:
        u = key & 32767
        if key is dk[u]:
            if mark[u]:
                remaining -= 1
                if remaining == 0:
                    return dk
            d15 = key - u
            for e in adj[u]:
                v = e & 32767
                key2 = d15 + e
                if key2 < dk[v]:
                    dk[v] = key2
                    if pend is None or key2 < pend:
                        if pend is not None:
                            push(heap, pend)
                        pend = key2
                    else:
                        push(heap, key2)
            if pend is not None:
                if pend <= heap[0]:
                    key = pend
                    pend = None
                    continue
                key = pushpop(heap, pend)
                pend = None
                continue
        key = pop(heap)
        if key is INFKEY:
            return dk
"""

_WALK_CHAIN_SRC = """
from _heapq import heappop, heappush, heappushpop


def walk(adj, single, indeg, s, targets, sinks, n):
    dk = [INFKEY] * n
    mark = bytearray(n)
    for t in targets:
        mark[t] = 1
    for v in sinks:
        if not mark[v]:
            dk[v] = -1
    remaining = len(targets)
    dk[s] = s
    heap = [INFKEY]
    key = s
    pend = None
    push = heappush
    pop = heappop
    pushpop = heappushpop
    while True:
        u = key & 32767
        if key is dk[u]:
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
                    v = e & 32767
                    key2 = d15 + e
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
                if pend <= heap[0]:
                    key = pend
                    pend = None
                    continue
                key = pushpop(heap, pend)
                pend = None
                continue
        key = pop(heap)
        if key is INFKEY:
            return dk
"""

_WALK_E_SRC = """
from _heapq import heappop, heappush, heappushpop


def walk(adj, single, indeg, s, targets, sinks, n):
    dk = [INFKEY] * n
    mark = bytearray(n)
    for t in targets:
        mark[t] = 1
    for v in sinks:
        if not mark[v]:
            dk[v] = -1
    remaining = len(targets)
    dk[s] = s
    heap = [INFKEY]
    key = s
    pend = None
    stack = []
    push = heappush
    pop = heappop
    pushpop = heappushpop
    while True:
        u = key & 32767
        if key is dk[u]:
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
                else:
                    for e in adj[u]:
                        v = e & 32767
                        key2 = d15 + e
                        if key2 < dk[v]:
                            dk[v] = key2
                            if indeg[v] == 1:
                                stack.append(key2)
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
                break
            if pend is not None:
                if pend <= heap[0]:
                    key = pend
                    pend = None
                    continue
                key = pushpop(heap, pend)
                pend = None
                continue
        key = pop(heap)
        if key is INFKEY:
            return dk
"""

_WALK_SRCS = {"ns": _WALK_NS_SRC, "chain": _WALK_CHAIN_SRC, "e": _WALK_E_SRC}


def _get_walk(kind):
    fn = _CACHE.get(kind)
    if fn is None:
        ns = {"INFKEY": INFKEY}
        exec(_WALK_SRCS[kind], ns)
        fn = ns["walk"]
        _CACHE[kind] = fn
    return fn


_DIAL_SRC = """
from _heapq import heappop, heappush


def dial_walk(adj, s, targets, sinks, n, maxw):
    size = maxw + 1
    buckets = [[] for _ in range(size)]
    dk = [INFKEY] * n
    mark = bytearray(n)
    for t in targets:
        mark[t] = 1
    for v in sinks:
        if not mark[v]:
            dk[v] = -1
    remaining = len(targets)
    dk[s] = s
    buckets[0].append(s)
    live = []
    push = heappush
    pop = heappop
    curd = 0
    idx = 0
    pending = 1
    while pending:
        b = buckets[idx]
        if not b:
            steps = 0
            while not b and steps < 128:
                curd += 1
                steps += 1
                idx += 1
                if idx == size:
                    idx = 0
                b = buckets[idx]
            if not b:
                jumped = False
                while live:
                    nd = pop(live)
                    if nd > curd and buckets[nd % size]:
                        curd = nd
                        idx = nd % size
                        b = buckets[idx]
                        jumped = True
                        break
                if not jumped:
                    break
        curk = curd << 15
        for key in b:
            u = key & 32767
            if key is not dk[u]:
                continue
            if mark[u]:
                remaining -= 1
                if remaining == 0:
                    return dk
            for e in adj[u]:
                v = e & 32767
                key2 = curk + e
                if key2 < dk[v]:
                    dk[v] = key2
                    w = e >> 15
                    ni = idx + w
                    if ni >= size:
                        ni -= size
                    nb = buckets[ni]
                    if not nb and w > 128:
                        push(live, curd + w)
                    nb.append(key2)
                    pending += 1
        pending -= len(b)
        del b[:]
    return dk
"""

_BIDIR_SRC = """
from _heapq import heappop, heappush


def bidir_pair(adj, radj, s, t, dfk, dbk):
    if s == t:
        return 0
    if not adj[s] or not radj[t]:
        return -1
    tf = [s]
    tb = [t]
    dfk[s] = s
    dbk[t] = t
    hf = [s]
    hb = [t]
    mu = INF
    push = heappush
    pop = heappop
    while hf and hb:
        while hf and hf[0] is not dfk[hf[0] & 32767]:
            pop(hf)
        while hb and hb[0] is not dbk[hb[0] & 32767]:
            pop(hb)
        if not hf or not hb:
            break
        topf = hf[0] >> 15
        topb = hb[0] >> 15
        if topf + topb >= mu:
            break
        if topf <= topb:
            key = pop(hf)
            u = key & 32767
            d15 = key - u
            ob = dbk[u]
            if ob != INFKEY:
                cand = (d15 >> 15) + (ob >> 15)
                if cand < mu:
                    mu = cand
            for e in adj[u]:
                v = e & 32767
                key2 = d15 + e
                if key2 < dfk[v]:
                    if dfk[v] is INFKEY:
                        tf.append(v)
                    dfk[v] = key2
                    push(hf, key2)
                    ob = dbk[v]
                    if ob != INFKEY:
                        cand = (key2 >> 15) + (ob >> 15)
                        if cand < mu:
                            mu = cand
        else:
            key = pop(hb)
            u = key & 32767
            d15 = key - u
            ob = dfk[u]
            if ob != INFKEY:
                cand = (d15 >> 15) + (ob >> 15)
                if cand < mu:
                    mu = cand
            for e in radj[u]:
                v = e & 32767
                key2 = d15 + e
                if key2 < dbk[v]:
                    if dbk[v] is INFKEY:
                        tb.append(v)
                    dbk[v] = key2
                    push(hb, key2)
                    ob = dfk[v]
                    if ob != INFKEY:
                        cand = (key2 >> 15) + (ob >> 15)
                        if cand < mu:
                            mu = cand
    for v in tf:
        dfk[v] = INFKEY
    for v in tb:
        dbk[v] = INFKEY
    return mu if mu != INF else -1
"""

_EXT_DISPATCH_SRC = """
from _heapq import heappop, heappush, heappushpop


def walk_all(adj, indeg, single, sinks, src_items, answers, dict_mode, n, get_walk, indeg1, out1):
    sinks_use = sinks if len(sinks) * len(src_items) <= 200000 else []
    if indeg1 * 10 >= n * 4:
        kind = "e"
    elif out1 * 10 >= n * 3:
        kind = "chain"
    else:
        kind = "ns"
    wf = get_walk(kind)
    for s, targets, payload in src_items:
        if not adj[s]:
            _noedge(answers, payload, s, dict_mode)
            continue
        dk = wf(adj, single, indeg, s, targets, sinks_use, n)
        _extract(answers, payload, targets, dk, dict_mode)
"""

_REUSE_SRC = """
from _heapq import heappop, heappush, heappushpop


def reuse_all(adj, single, sinks, src_items, answers, dict_mode, n):
    is_sink = bytearray(n)
    for v in sinks:
        is_sink[v] = 1
    dk = [INFKEY] * n
    mark = bytearray(n)
    touched = []
    push = heappush
    pop = heappop
    pushpop = heappushpop
    for s, targets, payload in src_items:
        if not adj[s]:
            _noedge(answers, payload, s, dict_mode)
            continue
        for t in targets:
            mark[t] = 1
        remaining = len(targets)
        dk[s] = s
        touched.append(s)
        heap = [INFKEY]
        key = s
        pend = None
        while True:
            u = key & 32767
            if key is dk[u]:
                while True:
                    if mark[u]:
                        remaining -= 1
                        if remaining == 0:
                            break
                    d15 = key - u
                    e = single[u]
                    if e >= 0:
                        v = e & 32767
                        key2 = d15 + e
                        if key2 < dk[v]:
                            if dk[v] is INFKEY:
                                touched.append(v)
                            dk[v] = key2
                            if is_sink[v] and not mark[v]:
                                break
                            u = v
                            key = key2
                            continue
                        break
                    for e in adj[u]:
                        v = e & 32767
                        key2 = d15 + e
                        if key2 < dk[v]:
                            if dk[v] is INFKEY:
                                touched.append(v)
                            dk[v] = key2
                            if is_sink[v] and not mark[v]:
                                continue
                            if pend is None or key2 < pend:
                                if pend is not None:
                                    push(heap, pend)
                                pend = key2
                            else:
                                push(heap, key2)
                    break
                if remaining == 0:
                    break
                if pend is not None:
                    if pend <= heap[0]:
                        key = pend
                        pend = None
                        continue
                    key = pushpop(heap, pend)
                    pend = None
                    continue
            key = pop(heap)
            if key is INFKEY:
                break
        _extract(answers, payload, targets, dk, dict_mode)
        for v in touched:
            dk[v] = INFKEY
        del touched[:]
        for t in targets:
            mark[t] = 0
"""

_CONTRACT_SRC = """

def contraction_solve(adj, indeg, single, sinks, src_items, answers, dict_mode, n, get_walk, indeg1, out1):
    outdeg = [len(a) for a in adj]
    succ = [-1] * n
    succw = [0] * n
    for u in range(n):
        if outdeg[u] == 1:
            e = adj[u][0]
            succ[u] = e & 32767
            succw[u] = e >> 15
    preds = [[] for _ in range(n)]
    for u in range(n):
        for e in adj[u]:
            preds[e & 32767].append(u)
    internal = bytearray(n)
    icnt = 0
    for v in range(n):
        if outdeg[v] == 1 and indeg[v] >= 1:
            ok = True
            for p in preds[v]:
                if outdeg[p] != 1:
                    ok = False
                    break
            if ok:
                internal[v] = 1
                icnt += 1
    if icnt < 4000 or icnt * 3 < n:
        return False
    seg = [-1] * n
    seg_exit = []
    seg_cyc = []
    seg_entries = []
    is_cyc_node = bytearray(n)
    for start in range(n):
        if not internal[start] or seg[start] >= 0:
            continue
        path = []
        pos = {}
        cur = start
        while True:
            if not internal[cur]:
                sid = len(seg_exit)
                for x in path:
                    seg[x] = sid
                seg_exit.append(cur)
                seg_cyc.append(0)
                seg_entries.append([])
                break
            if seg[cur] >= 0:
                sid = seg[cur]
                for x in path:
                    seg[x] = sid
                break
            if cur in pos:
                sid = len(seg_exit)
                for x in path:
                    seg[x] = sid
                seg_exit.append(-1)
                seg_cyc.append(0)
                seg_entries.append([])
                for x in path[pos[cur]:]:
                    is_cyc_node[x] = 1
                break
            pos[cur] = len(path)
            path.append(cur)
            cur = succ[cur]
    nseg = len(seg_exit)
    members = [[] for _ in range(nseg)]
    for v in range(n):
        if internal[v]:
            members[seg[v]].append(v)
    down = [0] * n
    cyc_entry = [-1] * n
    pref_c = [0] * n
    tin = [0] * n
    tout = [0] * n
    timer = 0
    for sid in range(nseg):
        mem = members[sid]
        children = {}
        for v in mem:
            for p in preds[v]:
                if internal[p] and seg[p] == sid:
                    children.setdefault(v, []).append(p)
        ex = seg_exit[sid]
        if ex >= 0:
            roots = [v for v in mem if succ[v] == ex]
            down[ex] = 0
            tin[ex] = timer
            timer += 1
            stack = [[ex, roots, 0]]
            while stack:
                frame = stack[-1]
                node = frame[0]
                childs = frame[1]
                if frame[2] < len(childs):
                    c = childs[frame[2]]
                    frame[2] += 1
                    down[c] = down[node] + succw[c]
                    tin[c] = timer
                    timer += 1
                    stack.append([c, children.get(c, []), 0])
                else:
                    tout[node] = timer - 1
                    stack.pop()
        else:
            cyc_nodes = [v for v in mem if is_cyc_node[v]]
            order = []
            cur = cyc_nodes[0]
            while True:
                order.append(cur)
                cur = succ[cur]
                if cur == cyc_nodes[0]:
                    break
            pref = 0
            for cn in order:
                pref_c[cn] = pref
                pref += succw[cn]
            seg_cyc[sid] = pref
            for root in order:
                down[root] = 0
                cyc_entry[root] = root
                tin[root] = timer
                timer += 1
                root_childs = [p for p in children.get(root, []) if not is_cyc_node[p]]
                stack = [[root, root_childs, 0]]
                while stack:
                    frame = stack[-1]
                    node = frame[0]
                    childs = frame[1]
                    if frame[2] < len(childs):
                        c = childs[frame[2]]
                        frame[2] += 1
                        down[c] = down[node] + succw[c]
                        cyc_entry[c] = root
                        tin[c] = timer
                        timer += 1
                        stack.append([c, children.get(c, []), 0])
                    else:
                        tout[node] = timer - 1
                        stack.pop()
    cadj = [[] for _ in range(n)]
    for u in range(n):
        if internal[u]:
            continue
        for e in adj[u]:
            v = e & 32767
            if not internal[v]:
                cadj[u].append(e)
            else:
                sid = seg[v]
                seg_entries[sid].append((u, e >> 15, v))
                ex = seg_exit[sid]
                if ex >= 0:
                    cadj[u].append((((e >> 15) + down[v]) << 15) | ex)
    cindeg = [0] * n
    for u in range(n):
        for e in cadj[u]:
            cindeg[e & 32767] += 1
    csingle = [-1] * n
    cindeg1 = 0
    for u in range(n):
        if cindeg[u] == 1:
            cindeg1 += 1
        if len(cadj[u]) == 1:
            e = cadj[u][0]
            if cindeg[e & 32767] == 1:
                csingle[u] = e
    csinks = [u for u in range(n) if not cadj[u]]
    cwalk = get_walk("e" if cindeg1 * 10 >= n * 4 else "chain")
    if indeg1 * 10 >= n * 4:
        okind = "e"
    elif out1 * 10 >= n * 3:
        okind = "chain"
    else:
        okind = "ns"
    owalk = get_walk(okind)
    sinks_use = sinks if len(sinks) * len(src_items) <= 200000 else []

    def along(v, t):
        sid = seg[t]
        if seg_exit[sid] >= 0:
            if tin[t] <= tin[v] and tout[v] <= tout[t]:
                return down[v] - down[t]
            return None
        if is_cyc_node[t]:
            total = seg_cyc[sid]
            if total == 0:
                return down[v]
            return down[v] + (pref_c[t] - pref_c[cyc_entry[v]]) % total
        if tin[t] <= tin[v] and tout[v] <= tout[t]:
            return down[v] - down[t]
        return None

    for s, targets, payload in src_items:
        if not adj[s]:
            _noedge(answers, payload, s, dict_mode)
            continue
        if internal[s]:
            dk = owalk(adj, single, indeg, s, targets, sinks_use, n)
            _extract(answers, payload, targets, dk, dict_mode)
            continue
        ctargets = set()
        has_internal = False
        for t in targets:
            if not internal[t]:
                ctargets.add(t)
            else:
                has_internal = True
                for u, w, v in seg_entries[seg[t]]:
                    ctargets.add(u)
        if ctargets:
            dkc = cwalk(cadj, csingle, cindeg, s, ctargets, csinks, n)
        else:
            dkc = [INFKEY] * n
        _extract(answers, payload, targets, dkc, dict_mode)
        if not has_internal:
            continue
        idx_map = None
        if not dict_mode:
            idx_map = {}
            for t, i in payload:
                if internal[t]:
                    idx_map.setdefault(t, []).append(i)
        for t in targets:
            if not internal[t]:
                continue
            best = INF
            for u, w, v in seg_entries[seg[t]]:
                du = dkc[u]
                if du == INFKEY or du < 0:
                    continue
                a = along(v, t)
                if a is not None:
                    cand = (du >> 15) + w + a
                    if cand < best:
                        best = cand
            if best != INF:
                if dict_mode:
                    for i in payload[t]:
                        answers[i] = best
                else:
                    for i in idx_map[t]:
                        answers[i] = best
    return True
"""

_EXT_DISPATCH_SRC += """

def ext_solve(adj, indeg, single, sinks, src_items, answers, dict_mode, n, m, maxw, cnt_chain, get_walk, indeg1, out1):
    nsrc = len(src_items)
    if maxw <= 4096 and m >= 15000 and nsrc <= 64:
        dial_walk = _get_tier("dial")
        for s, targets, payload in src_items:
            if not adj[s]:
                _noedge(answers, payload, s, dict_mode)
                continue
            dk = dial_walk(adj, s, targets, sinks, n, maxw)
            _extract(answers, payload, targets, dk, dict_mode)
        return answers
    if nsrc > 32:
        _get_tier("reuse")(adj, single, sinks, src_items, answers, dict_mode, n)
        return answers
    if cnt_chain > 3000 and m >= 20000 and nsrc <= 64:
        if _get_tier("contract")(adj, indeg, single, sinks, src_items, answers, dict_mode, n, get_walk, indeg1, out1):
            return answers
    if n >= 4000:
        has_small = False
        for s, targets, payload in src_items:
            if len(targets) <= 8:
                has_small = True
                break
        if has_small:
            radj = [[] for _ in range(n)]
            for u in range(n):
                for e in adj[u]:
                    v = e & 32767
                    radj[v].append((e - v) | u)
            dfk = [INFKEY] * n
            dbk = [INFKEY] * n
            bidir_pair = _get_tier("bidir")
            sinks_use = sinks if len(sinks) * nsrc <= 200000 else []
            if indeg1 * 10 >= n * 4:
                kind = "e"
            elif out1 * 10 >= n * 3:
                kind = "chain"
            else:
                kind = "ns"
            wf = None
            for s, targets, payload in src_items:
                if not adj[s]:
                    _noedge(answers, payload, s, dict_mode)
                    continue
                if len(targets) <= 8:
                    res = {}
                    for t in targets:
                        res[t] = bidir_pair(adj, radj, s, t, dfk, dbk)
                    if dict_mode:
                        for t, idxs in payload.items():
                            val = res[t]
                            if val != -1:
                                for i in idxs:
                                    answers[i] = val
                    else:
                        for t, i in payload:
                            val = res[t]
                            if val != -1:
                                answers[i] = val
                else:
                    if wf is None:
                        wf = get_walk(kind)
                    dk = wf(adj, single, indeg, s, targets, sinks_use, n)
                    _extract(answers, payload, targets, dk, dict_mode)
            return answers
    walk_all(adj, indeg, single, sinks, src_items, answers, dict_mode, n, get_walk, indeg1, out1)
    return answers
"""

_TIER_SRCS = {
    "dial": (_DIAL_SRC, "dial_walk"),
    "bidir": (_BIDIR_SRC, "bidir_pair"),
    "reuse": (_REUSE_SRC, "reuse_all"),
    "contract": (_CONTRACT_SRC, "contraction_solve"),
}


def _get_tier(name):
    fn = _CACHE.get(name)
    if fn is None:
        src, fname = _TIER_SRCS[name]
        ns = {"INFKEY": INFKEY, "INF": INF, "_extract": _extract, "_noedge": _noedge}
        exec(src, ns)
        fn = ns[fname]
        _CACHE[name] = fn
    return fn


def _get_ext():
    fn = _CACHE.get("ext")
    if fn is None:
        ns = {"INFKEY": INFKEY, "INF": INF, "_extract": _extract, "_noedge": _noedge, "_get_tier": _get_tier}
        exec(_EXT_DISPATCH_SRC, ns)
        fn = ns["ext_solve"]
        _CACHE["ext"] = fn
    return fn


def solve(data):
    nums = _parse(data)
    if len(nums) < 3:
        return []
    n = nums[0]
    m = nums[1]
    q = nums[2]
    if q <= 0:
        return []
    if n <= 0:
        return [-1] * q
    base = 3 + 3 * m
    dict_mode = q > 20000
    answers, by = _group(nums, base, q, dict_mode)
    if len(data) < 8192 and n <= 256:
        r = _tiny(nums, n, m, q, base, by, answers, dict_mode)
        if r is not None:
            return r
    if m == 0:
        for s, payload in by.items():
            _noedge(answers, payload, s, dict_mode)
        return answers
    adj = [[] for _ in range(n)]
    indeg = [0] * n
    ws = nums[5:base:3]
    maxw = max(ws) if ws else 0
    appends = [a.append for a in adj]
    for u, v, w in zip(nums[3:base:3], nums[4:base:3], ws):
        appends[u]((w << 15) | v)
        indeg[v] += 1
    src_items = []
    if dict_mode:
        for s, d in by.items():
            src_items.append((s, set(d), d))
    else:
        for s, lst in by.items():
            src_items.append((s, {t for t, _i in lst}, lst))
    single = [-1] * n
    sinks = []
    indeg1 = 0
    out1 = 0
    cnt_chain = 0
    for u in range(n):
        a = adj[u]
        od = len(a)
        if od == 0:
            sinks.append(u)
        elif od == 1:
            out1 += 1
            e = a[0]
            if indeg[e & 32767] == 1:
                single[u] = e
            if indeg[u] > 1:
                cnt_chain += 1
        if indeg[u] == 1:
            indeg1 += 1
    use_ext = False
    if maxw <= 4096 and m >= 15000:
        use_ext = True
    elif len(src_items) > 32:
        use_ext = True
    elif n >= 4000:
        for _s, targets, _p in src_items:
            if len(targets) <= 8:
                use_ext = True
                break
        if not use_ext and cnt_chain > 3000 and m >= 20000:
            use_ext = True
    elif cnt_chain > 3000 and m >= 20000:
        use_ext = True
    if use_ext:
        return _get_ext()(adj, indeg, single, sinks, src_items, answers, dict_mode, n, m, maxw, cnt_chain, _get_walk, indeg1, out1)
    sinks_use = sinks if len(sinks) * len(src_items) <= 200000 else []
    if indeg1 * 10 >= n * 4:
        kind = "e"
    elif out1 * 10 >= n * 3:
        kind = "chain"
    else:
        kind = "ns"
    wf = _get_walk(kind)
    for s, targets, payload in src_items:
        if not adj[s]:
            _noedge(answers, payload, s, dict_mode)
            continue
        dk = wf(adj, single, indeg, s, targets, sinks_use, n)
        _extract(answers, payload, targets, dk, dict_mode)
    return answers


def main():
    env = _os.environ
    indir = env.get("MAKEFUN_INPUT_DIR") or env.get(b"MAKEFUN_INPUT_DIR") or "/input"
    outdir = env.get("MAKEFUN_OUTPUT_DIR") or env.get(b"MAKEFUN_OUTPUT_DIR") or "/output"
    if isinstance(indir, bytes):
        indir = indir.decode()
    if isinstance(outdir, bytes):
        outdir = outdir.decode()
    names = _os.listdir(indir)
    name = names[0]
    if isinstance(name, bytes):
        name = name.decode()
    inpath = indir + name if indir.endswith("/") else indir + "/" + name
    with open(inpath, "rb") as f:
        data = f.read()
    ans = solve(data) if data else []
    if len(ans) > 64:
        distinct = set(ans)
        if len(distinct) * 4 < len(ans):
            cmap = {v: str(v) for v in distinct}
            out = "\n".join(map(cmap.get, ans)) + "\n"
        else:
            out = "\n".join(map(str, ans)) + "\n"
    else:
        out = "\n".join(map(str, ans)) + "\n"
    if name.endswith(".in"):
        outname = name[:-3] + ".out"
    else:
        outname = name + ".out"
    outpath = outdir + outname if outdir.endswith("/") else outdir + "/" + outname
    try:
        with open(outpath, "w") as f:
            f.write(out)
    except FileNotFoundError:
        _os.makedirs(outdir, exist_ok=True)
        with open(outpath, "w") as f:
            f.write(out)
    _os._exit(0)


if __name__ == "__main__":
    main()
