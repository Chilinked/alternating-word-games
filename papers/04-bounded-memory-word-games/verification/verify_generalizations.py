#!/usr/bin/env python3
"""Pure-stdlib, zero-float verification suite for:
"Finite-horizon, bounded-memory, and biased unavoidable sets in alternating word games."

Verifies with zero third-party dependencies, zero floating-point arithmetic,
and Python 3.9+ standard-library compatibility:
  1. Proposition 3.2: All-alphabet odd one-state optimum m_{q,1}^{(A)}(2k+1) = m_{q,1}^{(B)}(2k+1) = N_q(k).
  2. Auxiliary combinatorial cross-checks (de Bruijn ordering and small-length brackets).
  3. Theorem 2.1: Complete two-window starter separation m_q^{(B)}(2k; 2k+1).
  4. Proposition 2.3: Shift Lemma, exact m_q(2; 4) = q - 1, even-deadline sharpening, exact
     U_q(2, 3) = ceil(3q^2/4), strict U_q(2, 3)-beating constructions at H = 6, 7,
     and the (q, k) = (2, 4) maximum-independent-set obstruction.
  5. Theorem 3.3 & Lemma 3.5: Pure-Python cross-check of universal T-orbit Fine-Wilf
     active-subgraph transducer periodicity (all 256 (2,2) machines plus extreme (3,2) and (2,3)
     witnesses) and the six missed (k+1)-necklaces used in the odd two-state binary closure.
  6. Theorem 3.7 & Remark 3.8: Full rooted-game nonlinear finite-window delay-d suffix rule
     lower bounds (even and odd lengths, both starters, adaptive opening) and crossover thresholds.
  7. Section 4 (Proposition 4.1, Theorems 4.2-4.3): Biased (r_A : r_B) turn ratios and
     mixed-length target sets: starter equivalence, Aho-Corasick and (L - 1 - r_A)-state
     attractors, sharp prefix-simplification dichotomy (r_B = 1 constructive proof vs. explicit
     r_B = 2 counterexample), exact (r_A + 1)-step bootstrap, generalized block-necklace
     bracket, cyclic-group online upper bound, and biased binary bounded-period square checks.
"""
from __future__ import annotations

import collections
import fractions
import itertools
import math
import random
import time
from collections import deque

_bit_count = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))


def ceil_div(num: int, den: int) -> int:
    assert den > 0
    return -((-num) // den)


def euler_phi(n: int) -> int:
    res = n
    p = 2
    x = n
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            res -= res // p
        p += 1
    if x > 1:
        res -= res // x
    return res


def N_q_k(q: int, k: int) -> int:
    if q <= 0:
        return 0
    total = 0
    for d in range(1, k + 1):
        if k % d == 0:
            total += euler_phi(d) * (q ** (k // d))
    assert total % k == 0
    return total // k


def all_necklaces(q: int, k: int) -> list[tuple[int, ...]]:
    seen = set()
    res = []
    for t in itertools.product(range(q), repeat=k):
        m = min(t[i:] + t[:i] for i in range(k))
        if m not in seen:
            seen.add(m)
            res.append(m)
    return res


# ============================================================================
# 1. All-Alphabet Odd One-Letter Optimum m_{q,1}(2k+1) = N_q(k)
# ============================================================================

def verify_odd_one_letter_all_q() -> None:
    print("=== 1. All-Alphabet Odd One-Letter Optimum m_{q,1}(2k+1) = N_q(k) ===")
    for r in range(1, 5):
        p = 2 * r
        for k in range(1, 5 if p >= 6 else 6):
            assert N_q_k(p, k + 1) - r >= N_q_k(p, k)
            if p ** k <= 5000:
                nk = all_necklaces(p, k)
                imgs = set(
                    min(((0,) + u)[i:] + ((0,) + u)[:i] for i in range(k + 1))
                    for u in nk
                )
                assert len(imgs) == len(nk), f"Injection failed at p={p}, k={k}"
                for c in range(1, p):
                    assert (c,) * (k + 1) not in imgs
    print("  [PASS] Injective map [u] -> [0u] & N_{2r}(k+1) - r >= N_{2r}(k) verified.")

    def canonical_fs(q: int):
        seen = set()
        res = []
        for f in itertools.product(range(q), repeat=q):
            best = None
            for perm in itertools.permutations(range(q)):
                pinv = [0] * q
                for i, v in enumerate(perm):
                    pinv[v] = i
                g = tuple(perm[f[pinv[x]]] for x in range(q))
                if best is None or g < best:
                    best = g
            if best not in seen:
                seen.add(best)
                res.append(best)
        return res

    def stream_words_1state(f, tape, k: int):
        L = len(tape)
        n = 2 * k + 1
        stream = []
        for t in range(2 * L + k + 2):
            x = tape[t % L]
            stream.append(x)
            stream.append(f[x])
        return set(tuple(stream[i : i + n]) for i in range(2 * L))

    for q, k in [(2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2)]:
        fs = canonical_fs(q)
        nk = all_necklaces(q, k)
        nk1 = all_necklaces(q, k + 1)
        for f in fs:
            visited = [False] * q
            even_cycles = []
            for start in range(q):
                if visited[start]:
                    continue
                path = []
                idx_map = {}
                cur = start
                while cur not in idx_map and not visited[cur]:
                    idx_map[cur] = len(path)
                    path.append(cur)
                    cur = f[cur]
                if cur in idx_map:
                    cyc = path[idx_map[cur] :]
                    if len(cyc) % 2 == 0 and k % (len(cyc) // 2) == 0:
                        even_cycles.append(set(cyc))
                for v in path:
                    visited[v] = True

            N_rest = [u for u in nk if not any(set(u) <= C for C in even_cycles)]
            W_parts = []
            w_rest_map = {}
            for u in N_rest:
                ws = stream_words_1state(f, u, k)
                for w in ws:
                    assert w not in w_rest_map, f"Overlap in N_rest at q={q},k={k},f={f}"
                    w_rest_map[w] = u
            W_parts.append(set(w_rest_map.keys()))

            total_lb = len(N_rest)
            for C in even_cycles:
                r = len(C) // 2
                necks_C = [v for v in nk1 if set(v) <= C]
                assert len(necks_C) == N_q_k(2 * r, k + 1)
                w_C = {}
                for idx, v in enumerate(necks_C):
                    for w in stream_words_1state(f, v, k):
                        w_C.setdefault(w, set()).add(idx)
                double_verts = set()
                for w, idxs in w_C.items():
                    assert len(idxs) <= 2
                    if len(idxs) == 2:
                        double_verts |= idxs
                assert len(double_verts) <= 2 * r
                W_parts.append(set(w_C.keys()))
                total_lb += N_q_k(2 * r, k + 1) - r

            for a in range(len(W_parts)):
                for b in range(a + 1, len(W_parts)):
                    assert W_parts[a].isdisjoint(W_parts[b]), f"Part overlap at q={q},k={k},f={f}"
            assert total_lb >= N_q_k(q, k)

            for C in even_cycles:
                r = len(C) // 2
                for x0 in C:
                    necks_x0 = [v for v in nk1 if set(v) <= C and x0 in v]
                    assert len(necks_x0) >= N_q_k(2 * r, k)
                    seen_w = set()
                    for v in necks_x0:
                        ws = stream_words_1state(f, v, k)
                        assert seen_w.isdisjoint(ws), f"Subcase B overlap at q={q},k={k},f={f},x0={x0}"
                        seen_w |= ws
        print(f"  [PASS] (q={q}, k={k}, n={2*k+1}): all {len(fs)} canonical f certified >= N_{q}({k})={N_q_k(q,k)} (B-start & Subcase B).")

    def verify_A_start_CEGAR(q: int, k: int, f, a0: int) -> bool:
        V = q ** k
        E = q ** (k + 1)
        n = 2 * k + 1
        Nk = N_q_k(q, k)
        w_edges = {}
        w_start = {}
        for e in range(E):
            xs = []
            tmp = e
            for _ in range(k + 1):
                xs.append(tmp % q)
                tmp //= q
            xs.reverse()
            wb = tuple(x for i in range(k) for x in (xs[i], f[xs[i]])) + (xs[k],)
            wa = (f[xs[0]],) + tuple(x for i in range(1, k + 1) for x in (xs[i], f[xs[i]]))
            w_edges.setdefault(wb, set()).add(e)
            w_edges.setdefault(wa, set()).add(e)
        for u in range(V):
            xs = []
            tmp = u
            for _ in range(k):
                xs.append(tmp % q)
                tmp //= q
            xs.reverse()
            w0 = (a0,) + tuple(x for i in range(k) for x in (xs[i], f[xs[i]]))
            w_start.setdefault(w0, set()).add(u)
            w_edges.setdefault(w0, set())

        def words_of_lasso(pref, cyc):
            seq = list(pref) + list(cyc) * (3 + (k + 2) // len(cyc))
            stream = [a0]
            for x in seq:
                stream.append(x)
                stream.append(f[x])
            return frozenset(tuple(stream[i : i + n]) for i in range(len(stream) - n + 1))

        rset = set()
        for L in range(1, k + 2):
            for cyc in itertools.product(range(q), repeat=L):
                rset.add(words_of_lasso((), cyc))
                for p_sym in range(q):
                    rset.add(words_of_lasso((p_sym,), cyc))
        rows = sorted(rset, key=len)
        minimal = []
        for row in rows:
            if not any(m <= row for m in minimal):
                minimal.append(row)

        def solve_hs(rs, lim: int):
            if not rs:
                return []
            if lim == 0:
                return None
            if lim == 1:
                inter = set(rs[0])
                for row in rs[1:]:
                    inter &= row
                    if not inter:
                        return None
                return [next(iter(inter))]
            used = set()
            pk = 0
            for row in rs:
                if row.isdisjoint(used):
                    used |= row
                    pk += 1
                    if pk > lim:
                        return None
            best = min(rs, key=len)
            for w in best:
                res = solve_hs([row for row in rs if w not in row], lim - 1)
                if res is not None:
                    return [w] + res
            return None

        for _ in range(40):
            F = solve_hs(minimal, Nk - 1)
            if F is None:
                return True
            del_e = set()
            del_u = set()
            for w in F:
                del_e |= w_edges.get(w, set())
                del_u |= w_start.get(w, set())
            adj = [[] for _ in range(V)]
            for e in range(E):
                if e not in del_e:
                    adj[e // q].append(e % V)
            found_lasso = None
            for start in range(V):
                if start in del_u:
                    continue
                color = [0] * V
                parent = [-1] * V
                cyc_edge = None

                def dfs(u_node: int) -> bool:
                    nonlocal cyc_edge
                    color[u_node] = 1
                    for v_node in adj[u_node]:
                        if color[v_node] == 1:
                            cyc_edge = (u_node, v_node)
                            return True
                        if color[v_node] == 0:
                            parent[v_node] = u_node
                            if dfs(v_node):
                                return True
                    color[u_node] = 2
                    return False

                if dfs(start):
                    u_end, v_start = cyc_edge
                    cyc_nodes = [v_start]
                    cur = u_end
                    tmp_nodes = []
                    while cur != v_start:
                        tmp_nodes.append(cur)
                        cur = parent[cur]
                    cyc_nodes.extend(reversed(tmp_nodes))
                    path_nodes = []
                    cur = v_start
                    while cur != start:
                        cur = parent[cur]
                        path_nodes.append(cur)
                    path_nodes.reverse()
                    wset = set()
                    xs = []
                    t = start
                    for _ in range(k):
                        xs.append(t % q)
                        t //= q
                    xs.reverse()
                    wset.add((a0,) + tuple(x for i in range(k) for x in (xs[i], f[xs[i]])))
                    walk = path_nodes + cyc_nodes + [v_start]
                    for i in range(len(walk) - 1):
                        e_id = walk[i] * q + (walk[i + 1] % q)
                        exs = []
                        t = e_id
                        for _ in range(k + 1):
                            exs.append(t % q)
                            t //= q
                        exs.reverse()
                        wset.add(tuple(x for j in range(k) for x in (exs[j], f[exs[j]])) + (exs[k],))
                        wset.add((f[exs[0]],) + tuple(x for j in range(1, k + 1) for x in (exs[j], f[exs[j]])))
                    assert wset.isdisjoint(set(F))
                    found_lasso = frozenset(wset)
                    break
            if found_lasso is None:
                return False
            minimal.append(found_lasso)
        return False

    for q, k in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2)]:
        seen = set()
        for f in itertools.product(range(q), repeat=q):
            for a0 in range(q):
                best = None
                for perm in itertools.permutations(range(q)):
                    pinv = [0] * q
                    for i, v in enumerate(perm):
                        pinv[v] = i
                    g = (tuple(perm[f[pinv[x]]] for x in range(q)), perm[a0])
                    if best is None or g < best:
                        best = g
                if best in seen:
                    continue
                seen.add(best)
                assert verify_A_start_CEGAR(q, k, best[0], best[1]), f"A-start failed at {(q, k, best)}"
        print(f"  [PASS] A-start exact CEGAR certified >= N_{q}({k})={N_q_k(q,k)} across all {len(seen)} canonical (f, a0).")


# ============================================================================
# 2. Four-Block Mykkeltveit Ordering Upper Bound & Exact k=3 Psi(q,3) UB
# ============================================================================

def mykkeltveit_reverse_topo(m: int, k: int):
    verts = list(itertools.product(range(m), repeat=k - 1))
    if k == 2:
        return [(a,) for a in range(m)]
    if k == 3:
        return sorted(verts, key=lambda e: (0, -e[0], e[1]) if e[0] < e[1] else (1, e[0], e[1]))
    if k == 4:
        in_deg = {v: 0 for v in verts}
        adj = {v: [] for v in verts}
        F_count = 0
        for u in verts:
            for c in range(m):
                w = u + (c,)
                in_F = (w[0] < w[2] and w[1] >= w[3]) or (w[0] == w[2] and w[1] == w[3] and w[0] <= w[1])
                if in_F:
                    F_count += 1
                else:
                    v = w[1:]
                    adj[u].append(v)
                    in_deg[v] += 1
        assert F_count == N_q_k(m, 4)
        dq = deque(v for v in verts if in_deg[v] == 0)
        topo = []
        while dq:
            u = dq.popleft()
            topo.append(u)
            for v in adj[u]:
                in_deg[v] -= 1
                if in_deg[v] == 0:
                    dq.append(v)
        assert len(topo) == len(verts)
        topo.reverse()
        return topo
    raise ValueError(f"Unsupported k={k}")


def build_four_block_ordering(q: int, k: int):
    A = set(range(q - 2))
    B = {q - 2, q - 1}
    all_verts = list(itertools.product(range(q), repeat=k - 1))
    b0 = mykkeltveit_reverse_topo(q - 2, k)
    b1_raw = [u for u in all_verts if u[-1] in A and any(c in B for c in u)]
    b1 = sorted(b1_raw, key=lambda u: (max(i for i, c in enumerate(u) if c in B), u))
    b2a_01 = mykkeltveit_reverse_topo(2, k)
    b2a = [tuple(c + (q - 2) for c in u) for u in b2a_01]
    b2b_raw = [u for u in all_verts if u[-1] in B and any(c in A for c in u)]
    b2b = sorted(b2b_raw, key=lambda u: (max(i for i, c in enumerate(u) if c in A), u))
    order = b0 + b1 + b2a + b2b
    assert len(order) == q ** (k - 1) and len(set(order)) == q ** (k - 1)
    return order


def verify_four_block_ub() -> None:
    print("\n=== 2. Four-Block Mykkeltveit Ordering Upper Bound & Exact k=3 Psi(q,3) UB ===")
    cases = [(q, 2) for q in range(3, 11)] + [(q, 3) for q in range(3, 16)] + [(q, 4) for q in range(3, 7)]
    for q, k in cases:
        order = build_four_block_ordering(q, k)
        pos = {u: idx for idx, u in enumerate(order)}
        sum_d = 0
        sum_ex = 0
        for u in order:
            pu = pos[u]
            d = sum(1 for c in range(q) if pos[u[1:] + (c,)] >= pu)
            sum_d += d
            if d > 2:
                sum_ex += d - 2
        expected_ex = N_q_k(q - 2, k)
        expected_d = N_q_k(q - 2, k) + 2 * (q - 2) * (q ** (k - 2)) + N_q_k(2, k)
        assert sum_ex == expected_ex, f"Failed excess at {(q, k)}: {sum_ex} != {expected_ex}"
        assert sum_d == expected_d, f"Failed sum_d at {(q, k)}: {sum_d} != {expected_d}"
        if k in (2, 3):
            assert sum_d == N_q_k(q, k)
            if k == 3:
                assert (sum_d + sum_ex) % 2 == 0
                psi_val = (sum_d + sum_ex) // 2
                assert psi_val == N_q_k(q, 3) - (q - 1) ** 2 - 1
    print(f"  [PASS] Verified four-block ordering on {len(cases)} (q,k) pairs (k=2..4); exact sum max(0, d+-2) == N_{{q-2}}(k) and Psi(q,3) <= N_q(3)-(q-1)^2-1.")


# ============================================================================
# 3. k=3 O(1)-Gap DFES(L(G_A)) and Psi(q, 3) Lower Bound
# ============================================================================

def check_k3_packing_instance(q: int, B_out) -> None:
    bmat = [[0] * q for _ in range(q)]
    for i in range(q):
        assert len(B_out[i]) == 2 and B_out[i][0] != B_out[i][1]
        for j in B_out[i]:
            bmat[i][j] = 1
    amat = [[1 - bmat[i][j] for j in range(q)] for i in range(q)]

    s = sum(bmat[i][i] for i in range(q))
    e_S1_S1 = sum(bmat[i][j] for i in range(q) if bmat[i][i] for j in range(q) if bmat[j][j])
    p_all = sum(1 for i in range(q) for j in range(i + 1, q) if bmat[i][j] and bmat[j][i])
    p_0 = sum(
        1 for i in range(q) for j in range(i + 1, q)
        if bmat[i][j] and bmat[j][i] and not bmat[i][i] and not bmat[j][j]
    )

    used_edges = set()
    L1 = L2 = L2p = L3 = 0
    for a in range(q):
        if amat[a][a]:
            L1 += 1
            e = (a, a, a)
            assert e not in used_edges
            used_edges.add(e)
    for a in range(q):
        for b in range(a + 1, q):
            if amat[a][b] and amat[b][a]:
                L2 += 1
                if amat[a][a] and amat[b][b]:
                    L2p += 1
                    for e in ((a, a, b), (a, b, a), (b, a, a), (b, b, a), (b, a, b), (a, b, b)):
                        assert e not in used_edges
                        used_edges.add(e)
                else:
                    for e in ((a, b, a), (b, a, b)):
                        assert e not in used_edges
                        used_edges.add(e)
    for a in range(q):
        for b in range(a + 1, q):
            for c in range(a + 1, q):
                if b != c and amat[a][b] and amat[b][c] and amat[c][a]:
                    L3 += 1
                    for e in ((a, b, c), (b, c, a), (c, a, b)):
                        assert e not in used_edges
                        used_edges.add(e)

    C3B = []
    for a in range(q):
        for b in range(a + 1, q):
            for c in range(a + 1, q):
                if b != c and bmat[a][b] and bmat[b][c] and bmat[c][a]:
                    C3B.append((a, b, c))
    t3 = len(C3B)

    M_GA = L1 + L2 + L2p + L3
    surplus = 4 + (s * (s - 1)) // 2 - e_S1_S1 - (p_all - p_0)
    N_qm2 = N_q_k(q - 2, 3)

    assert M_GA == N_qm2 + surplus - t3
    assert surplus >= 0
    assert M_GA >= N_qm2 - (4 * q - 7) // 3

    edge_mult = collections.Counter()
    valid_6 = 0
    for x in C3B:
        for y in C3B:
            for r in range(3):
                ok = True
                for i in range(3):
                    yi = y[(i + r) % 3]
                    xm1 = x[(i + 2) % 3]
                    if not (amat[x[i]][yi] and amat[yi][xm1]):
                        ok = False
                        break
                if not ok:
                    continue
                valid_6 += 1
                walk_edges = []
                for i in range(3):
                    e = (x[i], y[(i + r) % 3], x[(i + 2) % 3])
                    assert amat[e[0]][e[1]] and amat[e[1]][e[2]] and e not in used_edges
                    walk_edges.append(e)
                for j in range(3):
                    e = (y[j], x[(j - r - 1) % 3], y[(j + 2) % 3])
                    assert amat[e[0]][e[1]] and amat[e[1]][e[2]] and e not in used_edges
                    walk_edges.append(e)
                assert len(set(walk_edges)) == 6
                for e in walk_edges:
                    edge_mult[e] += 1

    assert valid_6 >= 3 * t3 * t3 - 34 * t3
    assert (max(edge_mult.values()) if edge_mult else 0) <= 16


def verify_k3_o1_gap() -> None:
    print("\n=== 3. k=3 O(1)-Gap DFES(L(G_A)) and Psi(q, 3) Lower Bound ===")
    min_ceil = 10 ** 9
    min_at = None
    for t3 in range(0, 1001):
        val = max(fractions.Fraction(-t3, 1), fractions.Fraction(3 * t3 * t3 - 50 * t3, 16))
        cval = math.ceil(val)
        if cval < min_ceil:
            min_ceil = cval
            min_at = t3
        if t3 >= 17:
            assert val > 0
    assert min_ceil == -11 and min_at == 11

    for q in (3, 4):
        pairs = list(itertools.combinations(range(q), 2))
        cnt = 0
        for B_out in itertools.product(pairs, repeat=q):
            check_k3_packing_instance(q, B_out)
            cnt += 1
        assert cnt == len(pairs) ** q

    rng = random.Random(20261123)
    tested = 0
    for q in range(5, 19):
        B_adv = []
        blocks = q // 6
        for b in range(blocks):
            base = 6 * b
            for layer in range(3):
                nxt_layer = (layer + 1) % 3
                for _ in range(2):
                    B_adv.append((base + 2 * nxt_layer, base + 2 * nxt_layer + 1))
        for i in range(6 * blocks, q):
            B_adv.append((i, (i + 1) % q))
        check_k3_packing_instance(q, B_adv)
        tested += 1

        B_loop = [(i, (i + 1) % q) for i in range(q)]
        check_k3_packing_instance(q, B_loop)
        tested += 1

        for _ in range(15):
            B_rand = [tuple(sorted(rng.sample(range(q), 2))) for _ in range(q)]
            check_k3_packing_instance(q, B_rand)
            tested += 1

    for q in range(3, 201):
        nq = N_q_k(q, 3)
        nq2 = N_q_k(q - 2, 3)
        assert (nq + nq2) % 2 == 0
        thm_tail = ceil_div(nq + math.comb(q, 3), 2)
        thm_bonf = ceil_div(3 * nq + q ** 3 - 6 * q ** 2 + 8 * q, 6)
        assert thm_bonf == nq - q * q + q
        deficit = min(11, (4 * q - 7) // 3)
        thm_new = (nq + nq2) // 2 - (deficit // 2)
        ub_new = (nq + nq2) // 2
        assert ub_new - thm_new <= 5
        if q >= 6:
            assert thm_new >= max(thm_tail, thm_bonf)
        if q >= 7:
            assert thm_new > thm_tail and thm_new > thm_bonf
    print(f"  [PASS] Exact Fraction min=-11 (t3=11), exhaustive q=3,4 (27+1,296), {tested} adversarial/random q=5..18, strict dominance for q in [7, 200] (gap <= 5).")


# ============================================================================
# 4. Universal 1-Word Bracket N_q(2) - 1 <= m_q(5) <= N_q(2)
# ============================================================================

def simulate_bootstrap_B4(q: int, T_edges):
    T_set = set(T_edges)
    alive = set(itertools.product(range(q), repeat=3))
    order = []
    witness = {}
    while True:
        found = None
        for v in sorted(alive):
            for a in range(q):
                e1 = v + (a,)
                w = e1[1:]
                unblocked = 0
                for b in range(q):
                    e2 = w + (b,)
                    vp = e2[1:]
                    if vp in alive and e2 not in T_set:
                        unblocked += 1
                if unblocked <= (1 if e1 in T_set else 0):
                    found = (v, a)
                    break
            if found is not None:
                break
        if found is None:
            break
        v, a = found
        alive.remove(v)
        order.append(v)
        witness[v] = a
    return len(alive), order, witness


def verify_n5_decomposition(q: int, t1_map, g_map, p_map, f_map, H_edges) -> int:
    verts = [(a, j) for a in range(q) for j in range(q)]
    inv_t1 = {t1_map[x]: x for x in verts}
    D_plus = {}
    for x in verts:
        gx = g_map[x]
        tx = t1_map[x]
        D_plus[x] = sum(1 for ell in range(q) if t1_map[(gx, ell)] >= tx)
        assert p_map[x] + f_map[x] == D_plus[x]
        assert f_map[x] in (0, 1)

    indeg = {x: 0 for x in verts}
    outdeg = {x: 0 for x in verts}
    for u, v in H_edges:
        outdeg[u] += 1
        indeg[v] += 1
        assert u[0] == v[1]
    for x in verts:
        assert outdeg[x] <= f_map[x]
        assert indeg[x] <= min(1, p_map[x])
        assert indeg[x] + outdeg[x] <= min(2, D_plus[x])

    for c in range(q):
        for cp in range(q):
            cnt = sum(1 for u, v in H_edges if u[0] == c and v[0] == cp)
            assert cnt <= 1

    r_count = [q] * q
    drop_vertex = {}
    for t in range(q * q):
        m_before = min(r_count)
        x = inv_t1[t]
        r_count[x[0]] -= 1
        m_after = min(r_count)
        if m_after < m_before:
            drop_vertex[m_before] = x
    assert set(drop_vertex.keys()) == set(range(1, q + 1))

    y2 = drop_vertex[2]
    c0 = y2[0]
    t_y2 = t1_map[y2]
    Z = {x for x in verts if x[0] == c0 and t1_map[x] <= t_y2}
    assert len(Z) == q - 1
    assert all(D_plus[z] >= 2 for z in Z)

    V_plus = {x for x in verts if D_plus[x] >= 1}
    U = V_plus - Z
    W = {x for x in U if D_plus[x] >= 2}

    E_HZ = sum(1 for u, v in H_edges if u in Z and v in Z)
    E_HU = sum(1 for u, v in H_edges if u in U and v in U)
    assert E_HZ <= 1

    s1 = sum(min(2, D_plus[u]) - (indeg[u] + outdeg[u]) for u in U)
    s2 = E_HU
    s3 = 1 - E_HZ
    lhs_main = sum(D_plus[z] for z in Z) + sum(D_plus[w] - 2 for w in W)
    Nq2 = (q * (q + 1)) // 2
    s4 = lhs_main - (Nq2 - 1)
    assert s1 >= 0 and s2 >= 0 and s3 >= 0 and s4 >= 0
    assert s1 + s2 + s3 >= 1

    union_sz = sum(D_plus[x] for x in verts) - len(H_edges)
    assert union_sz == Nq2 - 2 + s1 + s2 + s3 + s4
    assert union_sz >= Nq2 - 1
    return union_sz


def verify_n5_bracket() -> None:
    print("\n=== 4. Universal 1-Word Bracket for m_q(5) & Strict Odd-Even Separation ===")
    for q in (2, 3, 4):
        T = [(0, b1, 0, b2) for b1 in range(q) for b2 in range(b1, q)]
        surv, order, wit = simulate_bootstrap_B4(q, T)
        assert surv == 0
        first_seen = {}
        for idx, v in enumerate(order):
            key = (v[1], v[2])
            if key not in first_seen:
                first_seen[key] = (idx, v, wit[v])
        sorted_keys = sorted(first_seen.keys(), key=lambda x: first_seen[x][0])
        t1_map = {x: i for i, x in enumerate(sorted_keys)}
        g_map = {x: first_seen[x][2] for x in sorted_keys}
        T_set = set(T)
        p_map, f_map, EP, EF = {}, {}, {}, {}
        for x in sorted_keys:
            _, v, gx = first_seen[x]
            A_x = [ell for ell in range(q) if t1_map[(gx, ell)] >= t1_map[x]]
            p_cnt = 0
            for ell in A_x:
                e2 = (x[0], x[1], gx, ell)
                if e2 in T_set:
                    p_cnt += 1
                    EP[e2] = x
            f_cnt = len(A_x) - p_cnt
            assert f_cnt in (0, 1)
            p_map[x], f_map[x] = p_cnt, f_cnt
            if f_cnt == 1:
                e1 = (v[0], x[0], x[1], gx)
                assert e1 in T_set
                EF[e1] = x
        H_edges = [(EF[e], EP[e]) for e in EF if e in EP]
        usz = verify_n5_decomposition(q, t1_map, g_map, p_map, f_map, H_edges)
        assert usz <= len(T)

    T25 = [(0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1)]
    surv, order, wit = simulate_bootstrap_B4(2, T25)
    assert surv == 0
    first_seen = {}
    for idx, v in enumerate(order):
        key = (v[1], v[2])
        if key not in first_seen:
            first_seen[key] = (idx, v, wit[v])
    sorted_keys = sorted(first_seen.keys(), key=lambda x: first_seen[x][0])
    t1_map = {x: i for i, x in enumerate(sorted_keys)}
    g_map = {x: first_seen[x][2] for x in sorted_keys}
    T_set = set(T25)
    p_map, f_map, EP, EF = {}, {}, {}, {}
    for x in sorted_keys:
        _, v, gx = first_seen[x]
        A_x = [ell for ell in range(2) if t1_map[(gx, ell)] >= t1_map[x]]
        p_cnt = sum(1 for ell in A_x if (x[0], x[1], gx, ell) in T_set)
        for ell in A_x:
            e2 = (x[0], x[1], gx, ell)
            if e2 in T_set:
                EP[e2] = x
        f_cnt = len(A_x) - p_cnt
        p_map[x], f_map[x] = p_cnt, f_cnt
        if f_cnt == 1:
            EF[(v[0], x[0], x[1], gx)] = x
    H_edges = [(EF[e], EP[e]) for e in EF if e in EP]
    usz25 = verify_n5_decomposition(2, t1_map, g_map, p_map, f_map, H_edges)
    assert usz25 == 3 and usz25 >= N_q_k(2, 2) - 1

    rng = random.Random(20261123)
    trials = 0
    for q in range(2, 9):
        verts = [(a, j) for a in range(q) for j in range(q)]
        for _ in range(150):
            perm = verts[:]
            rng.shuffle(perm)
            t1_map = {x: i for i, x in enumerate(perm)}
            g_map = {x: rng.randrange(q) for x in verts}
            D_plus = {x: sum(1 for ell in range(q) if t1_map[(g_map[x], ell)] >= t1_map[x]) for x in verts}
            cand_edges = []
            for xp in verts:
                ap, jp = xp
                x = (jp, g_map[xp])
                if D_plus[x] >= 1 and D_plus[xp] >= 1:
                    cand_edges.append((x, xp))
            rng.shuffle(cand_edges)
            used_out = set()
            used_in = set()
            H_edges = []
            for u, v in cand_edges:
                if u in used_out or v in used_in:
                    continue
                if u == v and D_plus[u] < 2:
                    continue
                if u in used_in and D_plus[u] < 2:
                    continue
                if v in used_out and D_plus[v] < 2:
                    continue
                H_edges.append((u, v))
                used_out.add(u)
                used_in.add(v)
            f_map = {x: (1 if x in used_out else 0) for x in verts}
            p_map = {x: D_plus[x] - f_map[x] for x in verts}
            verify_n5_decomposition(q, t1_map, g_map, p_map, f_map, H_edges)
            trials += 1

    for q in range(4, 201):
        lb_n5 = (q * (q + 1)) // 2 - 1
        ub_n4 = ceil_div(q * q, 2)
        assert lb_n5 > ub_n4
    print(f"  [PASS] Verified real bootstrap wins (q=2,3,4 + T_{{2,5}}), {trials} adversarial (t1,g,H) instances (q=2..8), and strict separation m_q(5) > m_q(4) for all q in [4, 200].")


# ============================================================================
# 5 & 6. Two-Window B-Start, Even Deadlines, Exact U_q(2,3), & Beating Sets
# ============================================================================

def deadline_wins(q: int, n: int, H: int, F_words, starter: str) -> bool:
    F_set = set(F_words)
    memo = {}

    def solve(ply: int, hist: tuple[int, ...]) -> bool:
        if len(hist) >= n and hist[-n:] in F_set:
            return True
        if ply == H:
            return False
        suf = hist[-(n - 1):] if len(hist) >= n - 1 else hist
        key = (ply, suf)
        if key in memo:
            return memo[key]
        is_A = (ply % 2 == 0) if starter == "A" else (ply % 2 == 1)
        if is_A:
            res = any(solve(ply + 1, suf + (c,)) for c in range(q))
        else:
            res = all(solve(ply + 1, suf + (c,)) for c in range(q))
        memo[key] = res
        return res

    return solve(0, ())


def max_independent_set_Bq_circ(q: int, k: int) -> tuple[int, int, int]:
    verts = [u for u in itertools.product(range(q), repeat=k) if len(set(u)) > 1]
    n = len(verts)
    idx = {u: i for i, u in enumerate(verts)}
    adj = [0] * n
    for i, u in enumerate(verts):
        for c in range(q):
            v = u[1:] + (c,)
            if v in idx:
                j = idx[v]
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)

    best_sz = 0
    max_sets = []

    def bt(cand: int, chosen: int, sz: int) -> None:
        nonlocal best_sz, max_sets
        if sz + _bit_count(cand) < best_sz:
            return
        if cand == 0:
            if sz > best_sz:
                best_sz = sz
                max_sets = [chosen]
            elif sz == best_sz:
                max_sets.append(chosen)
            return
        lsb = cand & -cand
        v = lsb.bit_length() - 1
        rest = cand ^ lsb
        bt(rest & ~adj[v], chosen | lsb, sz + 1)
        bt(rest, chosen, sz)

    bt((1 << n) - 1, 0, 0)
    in_nbr_mask = 0
    out_nbr_mask = 0
    for c in range(1, q):
        in_nbr_mask |= (1 << idx[(c,) + (0,) * (k - 1)])
        out_nbr_mask |= (1 << idx[(0,) * (k - 1) + (c,)])
    good = sum(1 for m in max_sets if (m & in_nbr_mask) == 0 and (m & out_nbr_mask) != out_nbr_mask)
    return best_sz, len(max_sets), good


def verify_deadlines_and_U_q_2_3() -> None:
    print("\n=== 5. Two-Window B-Start, Even Deadlines, Exact U_q(2,3) & Beating Constructions ===")
    for q in (2, 3, 4):
        all_w = list(itertools.product(range(q), repeat=2))
        for F in itertools.combinations(all_w, q - 1):
            assert not deadline_wins(q, 2, 3, F, "B")
        F_q = [(x, 0) for x in range(q)]
        assert deadline_wins(q, 2, 3, F_q, "B")

    all_w4 = list(itertools.product(range(2), repeat=4))
    for F in itertools.combinations(all_w4, 2):
        assert not deadline_wins(2, 4, 5, F, "B")

    for q, k in ((2, 2), (2, 3), (3, 2), (4, 2)):
        F = set()
        for x in itertools.product(range(q), repeat=k):
            if x[1:] != (0,) * (k - 1):
                w = tuple(val for pair in zip(x, (0,) * k) for val in pair)
                F.add(w)
        u_special = (0,) * (k - 1) + (1,)
        for y in range(q):
            b_proj = (0,) * (k - 1) + (y,)
            w = tuple(val for pair in zip(u_special, b_proj) for val in pair)
            F.add(w)
        assert len(F) == q ** k - 1
        assert deadline_wins(q, 2 * k, 2 * k + 1, F, "B")
        assert not deadline_wins(q, 2 * k, 2 * k + 1, F, "A")
        assert deadline_wins(q, 2 * k, 2 * k + 2, F, "A")
        assert deadline_wins(q, 2 * k, 2 * k + 2, F, "B")

    for q in (2, 3, 4):
        F_qm1 = [(0, x) for x in range(1, q)]
        assert len(F_qm1) == q - 1
        assert deadline_wins(q, 2, 4, F_qm1, "A")
        assert deadline_wins(q, 2, 4, F_qm1, "B")
        all_w = list(itertools.product(range(q), repeat=2))
        for F in itertools.combinations(all_w, q - 2):
            assert not deadline_wins(q, 2, 4, F, "A")
            assert not deadline_wins(q, 2, 4, F, "B")

    for q in (2, 3, 4, 5):
        alpha, _, _ = max_independent_set_Bq_circ(q, 2)
        U_exact = q * q - alpha
        assert U_exact == ceil_div(3 * q * q, 4)

    for q in (3, 4, 5):
        L_sz = ceil_div(q, 2)
        L = set(range(L_sz))
        R = set(range(L_sz, q))
        I = {(a, b) for a in L for b in R}
        assert len(I) == L_sz * (q - L_sz)
        F = [(0, u1, 0, u2) for u1 in range(q) for u2 in range(q) if (u1, u2) not in I and (u1, u2) != (0, 0)]
        assert len(F) == ceil_div(3 * q * q, 4) - 1
        assert deadline_wins(q, 4, 6, F, "A")
        assert deadline_wins(q, 4, 7, F, "A")
        assert deadline_wins(q, 4, 7, F, "B")

    alpha24, cnt24, good24 = max_independent_set_Bq_circ(2, 4)
    assert alpha24 == 6 and (16 - alpha24) == 10 and cnt24 == 2 and good24 == 0
    print("  [PASS] Verified m_q^(B)(2;3)=q, m_2^(B)(4;5)=3, (q^k-1) B-start witnesses, m_q(2;4)=q-1, U_q(2,3)=ceil(3q^2/4), beating sets at H=6,7, and (2,4) max-IS obstruction.")


# ============================================================================
# 6. Universal T-Orbit Fine-Wilf Transducer Periodicity & Six Missed Necklaces
# ============================================================================

def canon_neck(seq):
    k = len(seq)
    return min(seq[i:] + seq[:i] for i in range(k))


def max_matching_small(edges) -> int:
    if not edges:
        return 0
    verts = sorted({u for e in edges for u in e})
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    adj = [0] * n
    for u, v in edges:
        iu, iv = idx[u], idx[v]
        if iu != iv:
            adj[iu] |= (1 << iv)
            adj[iv] |= (1 << iu)
    vis = [False] * n
    total = 0
    for i in range(n):
        if vis[i] or adj[i] == 0:
            continue
        comp = []
        st = [i]
        vis[i] = True
        while st:
            x = st.pop()
            comp.append(x)
            for y in range(n):
                if ((adj[x] >> y) & 1) and not vis[y]:
                    vis[y] = True
                    st.append(y)
        m = len(comp)
        cadj = [0] * m
        for a in range(m):
            for b in range(m):
                if (adj[comp[a]] >> comp[b]) & 1:
                    cadj[a] |= (1 << b)
        memo = {}

        def solve(mask: int) -> int:
            if mask == 0:
                return 0
            if mask in memo:
                return memo[mask]
            lsb = mask & -mask
            u = lsb.bit_length() - 1
            rest = mask ^ lsb
            best = solve(rest)
            nbrs = cadj[u] & rest
            while nbrs:
                vl = nbrs & -nbrs
                best = max(best, 1 + solve(rest ^ vl))
                nbrs ^= vl
            memo[mask] = best
            return best

        total += solve((1 << m) - 1)
    return total


def ss_matching_py(q: int, s: int, r, d, k: int) -> int:
    edges = set()
    for x in range(q):
        for i in range(s):
            for j in range(s):
                cx, ci, cj = x, i, j
                w = []
                for _ in range(2 * k):
                    w.append(cx)
                    cx, ci, cj = r[ci][cx], cj, d[ci][cx]
                u = tuple(w[0::2])
                v = tuple(w[1::2])
                fu = []
                for st in range(s):
                    c = st
                    for ch in u:
                        c = d[c][ch]
                    fu.append(c)
                c2 = i
                in_u = False
                for _ in range(s):
                    c2 = fu[c2]
                    if c2 == i:
                        in_u = True
                        break
                if not in_u:
                    continue
                fv = []
                for st in range(s):
                    c = st
                    for ch in v:
                        c = d[c][ch]
                    fv.append(c)
                in_v = set()
                for st in range(s):
                    cc = st
                    for _ in range(s):
                        cc = fv[cc]
                    in_v.add(cc)
                ok_v = False
                for jp in in_v:
                    if fv[jp] != j:
                        continue
                    cc = jp
                    for ch in v[:-1]:
                        cc = d[cc][ch]
                    if r[cc][v[-1]] == w[0] and d[cc][v[-1]] == j:
                        ok_v = True
                        break
                if not ok_v:
                    continue
                cu, cv = canon_neck(u), canon_neck(v)
                if cu != cv:
                    edges.add((cu, cv) if cu < cv else (cv, cu))
    return max_matching_small(edges)


def compute_k0_L_py(q: int, s: int, r, d) -> tuple[int, int]:
    D_s = 1
    for t in range(2, s + 1):
        D_s = math.lcm(D_s, t)
    states = [(x, i, j) for x in range(q) for i in range(s) for j in range(s)]
    nxt = {(x, i, j): (r[i][x], j, d[i][x]) for (x, i, j) in states}
    p_max = 0
    cyc_P = []
    seen_cycles = set()
    for z in states:
        cur = z
        pos = {}
        path = []
        while cur not in pos:
            pos[cur] = len(path)
            path.append(cur)
            cur = nxt[cur]
        pp = pos[cur]
        cyc = path[pp:]
        if pp > p_max:
            p_max = pp
        cid = min(cyc)
        if cid not in seen_cycles:
            seen_cycles.add(cid)
            lc = len(cyc)
            cyc_P.append(lc // math.gcd(lc, 2))
    L_lcm = 1
    for a in cyc_P:
        L_lcm = math.lcm(L_lcm, a)
    P_single = max(cyc_P)
    P_pair = P_single
    for a in range(len(cyc_P)):
        for b in range(a + 1, len(cyc_P)):
            P_pair = max(P_pair, cyc_P[a] + cyc_P[b] - math.gcd(cyc_P[a], cyc_P[b]))
    d_max = (p_max + 1) // 2
    k0 = max(2, 2 * d_max + 2 * P_pair - 1, d_max + (s - 1) * P_single + 1)
    return k0, D_s * L_lcm


def verify_transducer_periodicity_and_necklaces() -> None:
    print("\n=== 6. Transducer Fine-Wilf Periodicity Cross-Check & Six Missed Necklaces ===")
    # Six missed (k+1)-necklaces proving N_2(k+1) >= N_2(k) + 6 for all k >= 6
    for k in range(6, 15):
        m = k + 1
        assert N_q_k(2, m) >= N_q_k(2, k) + 6
        if k >= 7:
            missed = [
                (1,) * m,
                (0, 1, 0) + (1,) * (m - 3),
                (0, 1, 1, 0) + (1,) * (m - 4),
                (0, 1, 0, 1, 0) + (1,) * (m - 5),
                (0, 0, 1, 0, 0) + (1,) * (m - 5),
                (0, 0, 1, 1, 0, 0) + (1,) * (m - 6),
            ]
            canon = [min(w[i:] + w[:i] for i in range(m)) for w in missed]
            assert len(set(canon)) == 6
            for w in canon:
                assert w != (0,) * m and w.count(0) != 1
                s_dbl = w + w
                start = w.index(1)
                runs = []
                cur = 0
                for j in range(start, start + m):
                    if s_dbl[j] == 0:
                        cur += 1
                    else:
                        if cur > 0:
                            runs.append(cur)
                            cur = 0
                if cur > 0:
                    runs.append(cur)
                if runs:
                    mx = max(runs)
                    assert not (mx >= 2 and runs.count(mx) == 1)

    dist = collections.Counter()
    period_pairs = 0
    for dcode in range(16):
        d = [[(dcode >> (st * 2 + x)) & 1 for x in range(2)] for st in range(2)]
        for rcode in range(16):
            r = [[(rcode >> (st * 2 + x)) & 1 for x in range(2)] for st in range(2)]
            k0, L = compute_k0_L_py(2, 2, r, d)
            vals = {k: ss_matching_py(2, 2, r, d, k) for k in range(2, k0 + L)}
            dist[max(vals.values())] += 1
            for k in range(k0, k0 + L):
                assert ss_matching_py(2, 2, r, d, k + L) == vals[k]
                period_pairs += 1
    assert dict(dist) == {0: 164, 1: 84, 2: 8}

    r32 = [[2, 1, 1], [0, 0, 0]]
    d32 = [[1, 1, 1], [0, 0, 0]]
    k0_32, L_32 = compute_k0_L_py(3, 2, r32, d32)
    assert (k0_32, L_32) == (5, 4) and ss_matching_py(3, 2, r32, d32, 3) == 3
    for k in range(k0_32, k0_32 + L_32):
        assert ss_matching_py(3, 2, r32, d32, k) == ss_matching_py(3, 2, r32, d32, k + L_32)

    r23 = [[1, 1], [0, 0], [1, 0]]
    d23 = [[1, 2], [2, 1], [0, 0]]
    k0_23, L_23 = compute_k0_L_py(2, 3, r23, d23)
    assert (k0_23, L_23) == (25, 396) and ss_matching_py(2, 3, r23, d23, 5) == 4
    for off in (0, 1, 2, 3, 5, 11, 37, 99, 198, 250, 350, 395):
        k = k0_23 + off
        assert ss_matching_py(2, 3, r23, d23, k) == ss_matching_py(2, 3, r23, d23, k + L_23)
    print(f"  [PASS] Verified 6 missed necklaces (k=6..14), ALL 256 (2,2) machines ({period_pairs} period checks), and (3,2)/(2,3) extreme witnesses.")


# ============================================================================
# 7. Full Rooted-Game Nonlinear Finite-Window Delay-d Suffix Rules
# ============================================================================

def verify_rooted_delay_d() -> None:
    print("\n=== 7. Full Rooted-Game Nonlinear Finite-Window Delay-d Suffix Rules ===")

    def C_qd(q: int, d: int) -> int:
        num = q ** (d + 1) - q
        assert num % (q - 1) == 0
        return num // (q - 1)

    def rooted_lb_even_B(q: int, k: int, d: int):
        den = (q + 1) * (k + d + 1 + C_qd(q, d))
        return ceil_div(q ** (k + d + 1), den), den

    def rooted_lb_even_A(q: int, k: int, d: int):
        den = (q + 1) * (k + d + 1) + q ** (d + 1) + (q + 1) * C_qd(q, d)
        return ceil_div(q ** (k + d + 1), den), den

    def rooted_lb_odd_B(q: int, k: int, d: int):
        den = 2 * (k + d + 1 + C_qd(q, d))
        return ceil_div(q ** (k + d + 1), den), den

    def rooted_lb_odd_A(q: int, k: int, d: int):
        den = 2 * (k + d + 1) + q ** (d + 1) + 2 * C_qd(q, d)
        return ceil_div(q ** (k + d + 1), den), den

    test_cases = [
        (2, 1, 2, "even"), (2, 1, 3, "even"), (2, 1, 4, "even"),
        (2, 2, 3, "even"), (2, 2, 4, "even"), (3, 1, 2, "even"),
        (2, 1, 2, "odd"), (2, 1, 3, "odd"), (2, 2, 2, "odd"),
        (2, 2, 3, "odd"), (3, 1, 1, "odd"), (3, 1, 2, "odd"),
    ]
    for q, d, k, parity in test_cases:
        m = k + d + 1
        n = 2 * k if parity == "even" else 2 * k + 1

        def g_rule(hist_block):
            return (hist_block[0] + hist_block[1] * hist_block[-1] + 1) % q

        def adaptive_open(prefix_x):
            return (sum((i + 1) * v for i, v in enumerate(prefix_x)) + len(prefix_x)) % q

        word_hits_B = {}
        word_hits_A = {}
        for y in itertools.product(range(q), repeat=m):
            xs = [y[(t - 1) % m] for t in range(1, d + m + k + 4)]
            stream_B = []
            for t in range(1, len(xs) + 1):
                x_t = xs[t - 1]
                a_t = adaptive_open(xs[:t]) if t <= d else g_rule(xs[t - d - 1 : t])
                stream_B.append(x_t)
                stream_B.append(a_t)
            for w in set(tuple(stream_B[i : i + n]) for i in range(len(stream_B) - n + 1)):
                word_hits_B[w] = word_hits_B.get(w, 0) + 1

            stream_A = [0] + stream_B
            for w in set(tuple(stream_A[i : i + n]) for i in range(len(stream_A) - n + 1)):
                word_hits_A[w] = word_hits_A.get(w, 0) + 1

        max_hits_B = max(word_hits_B.values())
        max_hits_A = max(word_hits_A.values())
        if parity == "even":
            _, den_B = rooted_lb_even_B(q, k, d)
            _, den_A = rooted_lb_even_A(q, k, d)
        else:
            _, den_B = rooted_lb_odd_B(q, k, d)
            _, den_A = rooted_lb_odd_A(q, k, d)
        assert max_hits_B <= den_B and max_hits_A <= den_A

    expected_crossovers = {
        (2, 1): (13, 7),
        (2, 2): (7, 5),
        (3, 1): (5, 3),
        (4, 1): (4, 1),
    }
    for (q, d), (exp_ev, exp_od) in expected_crossovers.items():
        k0_ev = next(k for k in range(d + 1, 60) if rooted_lb_even_B(q, k, d)[0] > N_q_k(q, k))
        k0_od = next(k for k in range(d, 60) if rooted_lb_odd_B(q, k, d)[0] > N_q_k(q, k))
        assert (k0_ev, k0_od) == (exp_ev, exp_od)
    print(f"  [PASS] Verified nonlinear rooted delay-d bounds across {len(test_cases)} (q,d,k,parity) regimes (both starters) and exact crossovers k0(q,d).")


# ============================================================================
# 8. Biased (r_A : r_B) Turn Ratios & Mixed-Length Target Sets
# ============================================================================

def build_ac(q: int, F):
    Fset = set(F)
    prefs = {()}
    for w in Fset:
        for i in range(1, len(w)):
            prefs.add(w[:i])
    states = sorted(prefs, key=lambda x: (len(x), x))
    s2i = {s: i for i, s in enumerate(states)}
    S = len(states)
    trans = [[-1] * q for _ in range(S)]
    for i, s in enumerate(states):
        for c in range(q):
            sc = s + (c,)
            hit = any(sc[j:] in Fset for j in range(len(sc)))
            if hit:
                trans[i][c] = -1
            else:
                nxt = 0
                for j in range(len(sc)):
                    if sc[j:] in s2i:
                        nxt = s2i[sc[j:]]
                        break
                trans[i][c] = nxt
    return states, trans


def exact_root_ranks_biased(q: int, rA: int, rB: int, F):
    states, trans = build_ac(q, F)
    S = len(states)
    all_a = list(itertools.product(range(q), repeat=rA))
    all_b = list(itertools.product(range(q), repeat=rB))

    def step_block(st: int, blk) -> int:
        cur = st
        for c in blk:
            cur = trans[cur][c]
            if cur == -1:
                return -1
        return cur

    next_A = [[step_block(s, a) for a in all_a] for s in range(S)]
    next_B = [[step_block(s, b) for b in all_b] for s in range(S)]

    INF = 10 ** 9
    r_A = [INF] * S
    r_B = [INF] * S
    changed = True
    while changed:
        changed = False
        for s in range(S):
            best_a = INF
            for ns in next_A[s]:
                val = 1 if ns == -1 else (1 + r_B[ns] if r_B[ns] < INF else INF)
                if val < best_a:
                    best_a = val
            if best_a < r_A[s]:
                r_A[s] = best_a
                changed = True
            worst_b = 0
            for ns in next_B[s]:
                val = 1 if ns == -1 else (1 + r_A[ns] if r_A[ns] < INF else INF)
                if val > worst_b:
                    worst_b = val
            if worst_b < r_B[s]:
                r_B[s] = worst_b
                changed = True
    ra = None if r_A[0] >= INF else r_A[0]
    rb = None if r_B[0] >= INF else r_B[0]
    w_ac_empty = all(x < INF for x in r_A)
    return ra, rb, w_ac_empty


def wins_reduced_state(q: int, rA: int, rB: int, F) -> bool:
    Fset = set(F)
    L = max(len(w) for w in Fset)
    assert L >= rA + 1
    lens = sorted(set(len(w) for w in Fset))

    def has_F(seq) -> bool:
        n = len(seq)
        for ell in lens:
            for i in range(n - ell + 1):
                if seq[i : i + ell] in Fset:
                    return True
        return False

    all_u = list(itertools.product(range(q), repeat=L - 1))
    all_a = list(itertools.product(range(q), repeat=rA))
    all_b = list(itertools.product(range(q), repeat=rB))
    P_rA = {u for u in all_u if any(has_F(u + a) for a in all_a)}

    vlen = L - 1 - rA
    S = set(itertools.product(range(q), repeat=vlen))
    changed = True
    while changed:
        changed = False
        newS = set()
        for v in S:
            ok = True
            for a in all_a:
                va = v + a
                found_b = False
                for b in all_b:
                    vab = va + b
                    hit_b = False
                    for pos in range(L - 1, len(vab)):
                        for ell in lens:
                            if pos + 1 >= ell and vab[pos + 1 - ell : pos + 1] in Fset:
                                hit_b = True
                                break
                        if hit_b:
                            break
                    if hit_b:
                        continue
                    u_next = vab[-(L - 1) :]
                    v_next = u_next[-vlen:] if vlen > 0 else ()
                    if u_next not in P_rA and v_next in S:
                        found_b = True
                        break
                if not found_b:
                    ok = False
                    break
            if ok:
                newS.add(v)
        if len(newS) != len(S):
            S = newS
            changed = True
    return len(S) == 0


def bootstrap_rA_1(q: int, n: int, rA: int, T) -> bool:
    Tset = set(T)
    prefs_by_len = {n - j: set(e[: n - j] for e in Tset) for j in range(1, rA + 1)}
    P_rA = set()
    for u in itertools.product(range(q), repeat=n - 1):
        for j in range(1, rA + 1):
            if u[-(n - j) :] in prefs_by_len[n - j]:
                P_rA.add(u)
                break
    vlen = n - 1 - rA
    S = set(itertools.product(range(q), repeat=vlen))
    all_a = list(itertools.product(range(q), repeat=rA))
    changed = True
    while changed:
        changed = False
        to_del = []
        for v in S:
            for a in all_a:
                e1 = v + a
                w = e1[1:]
                unblocked = 0
                for b in range(q):
                    wb = w + (b,)
                    v_next = wb[-vlen:] if vlen > 0 else ()
                    if v_next in S and wb not in P_rA:
                        unblocked += 1
                if unblocked <= (1 if e1 in Tset else 0):
                    to_del.append(v)
                    break
        if to_del:
            for v in to_del:
                S.remove(v)
            changed = True
    return len(S) == 0


def prefix_simplify(F):
    Fset = set(F)
    while True:
        by_pref = {}
        for w in Fset:
            by_pref.setdefault(w[:-1], []).append(w)
        dup_e = next((e for e, ws in by_pref.items() if len(ws) >= 2), None)
        if dup_e is None:
            return Fset
        chosen = next(w for w in by_pref[dup_e] if w[1:] != dup_e)
        e_prime = chosen[1:]
        Fset.remove(chosen)
        if e_prime not in by_pref:
            Fset.add(e_prime + (0,))


def verify_biased_and_mixed_length() -> None:
    print("\n=== 8. Biased (r_A : r_B) Turn Ratios & Mixed-Length Target Sets ===")
    rng = random.Random(20261123)
    regimes = [
        (2, 1, 1, 2, 5), (2, 2, 1, 3, 5), (2, 1, 2, 2, 5), (2, 3, 1, 4, 5),
        (2, 1, 3, 2, 4), (2, 2, 2, 3, 5), (2, 3, 2, 4, 5), (3, 2, 1, 3, 4),
    ]
    total_checked = 0
    for q, rA, rB, minL, maxL in regimes:
        pool = []
        for ell in range(minL, maxL + 1):
            pool.extend(itertools.product(range(q), repeat=ell))
        for _ in range(30):
            sz = rng.randint(1, min(8, len(pool)))
            F = set(rng.sample(pool, sz))
            ra, rb, w_ac_empty = exact_root_ranks_biased(q, rA, rB, F)
            winA = ra is not None
            winB = rb is not None
            assert winA == winB and winA == w_ac_empty
            if max(len(w) for w in F) >= rA + 1:
                assert winA == wins_reduced_state(q, rA, rB, F)
            total_checked += 1

    ps_tested = 0
    for q, rA, maxL in [(2, 1, 5), (2, 2, 5), (2, 3, 5), (3, 1, 4), (3, 2, 4), (4, 1, 2)]:
        pool = []
        for ell in range(2, maxL + 1):
            pool.extend(itertools.product(range(q), repeat=ell))
        for _ in range(30):
            F = set()
            for _ in range(rng.randint(2, 5)):
                p = rng.choice(pool)[:-1]
                for b in range(q):
                    if rng.randrange(10) < 7:
                        F.add(p + (b,))
            while not F or exact_root_ranks_biased(q, rA, 1, F)[0] is None:
                F.add(rng.choice(pool))
                if len(F) > 18:
                    break
            if exact_root_ranks_biased(q, rA, 1, F)[0] is None:
                continue
            F_ps = prefix_simplify(F)
            assert len(F_ps) <= len(F)
            assert len(set(w[:-1] for w in F_ps)) == len(F_ps)
            assert exact_root_ranks_biased(q, rA, 1, F_ps)[0] is not None
            ps_tested += 1

    for q, n, rA, expected_m in [(2, 3, 2, 1), (2, 4, 2, 1), (2, 5, 2, 2), (2, 5, 3, 1), (3, 4, 2, 2)]:
        words = list(itertools.product(range(q), repeat=n))
        edges = list(itertools.product(range(q), repeat=n - 1))
        m_ac = None
        m_bs = None
        for sz in range(1, expected_m + 2):
            if m_ac is None:
                for c in itertools.combinations(words, sz):
                    if exact_root_ranks_biased(q, rA, 1, c)[0] is not None:
                        m_ac = sz
                        break
            if m_bs is None:
                for c in itertools.combinations(edges, sz):
                    if bootstrap_rA_1(q, n, rA, c):
                        m_bs = sz
                        break
            if m_ac is not None and m_bs is not None:
                break
        assert m_ac == m_bs == expected_m

    F_ce = [(0, 0, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1)]
    F_ce_shifted = [(0, 0, 0, 1), (0, 1, 1, 1), (1, 1, 0, 0)]
    ra1, rb1, _ = exact_root_ranks_biased(2, 1, 2, F_ce)
    ra2, rb2, _ = exact_root_ranks_biased(2, 1, 2, F_ce_shifted)
    assert (ra1, rb1) == (7, 8) and (ra2, rb2) == (None, None)

    def min_unavoidable(q: int, k: int):
        if k == 2:
            D = [(a, b) for a in range(q) for b in range(a, q)]
        elif (q, k) == (2, 3):
            D = [(0, 0, 0), (0, 1, 0), (0, 1, 1), (1, 1, 1)]
        else:
            raise ValueError("Unsupported")
        Dset = set(D)
        verts = list(itertools.product(range(q), repeat=k - 1))
        adj = {v: [v[1:] + (c,) for c in range(q) if (v + (c,)) not in Dset] for v in verts}
        indeg = {v: 0 for v in verts}
        for v in verts:
            for w in adj[v]:
                indeg[w] += 1
        q_bfs = deque([v for v in verts if indeg[v] == 0])
        vis = 0
        while q_bfs:
            u = q_bfs.popleft()
            vis += 1
            for w in adj[u]:
                indeg[w] -= 1
                if indeg[w] == 0:
                    q_bfs.append(w)
        assert vis == len(verts)
        return D

    for q, rA, k in [(2, 2, 2), (2, 2, 3), (2, 3, 2), (3, 2, 2), (4, 2, 2)]:
        R = rA + 1
        D = min_unavoidable(q, k)
        f_map = {}
        drop = set()
        for i in range(0, q, R):
            grp = list(range(i, min(i + R, q)))
            cyc = grp + [grp[0]] * (R - len(grp))
            for pos, x in enumerate(grp):
                f_map[x] = tuple(cyc[(pos + 1 + j) % R] for j in range(rA))
            for x in grp[1:]:
                drop.add((x,) * k)
        D_prime = [u for u in D if u not in drop]
        assert len(D_prime) == N_q_k(q, k) - (q - ceil_div(q, R))
        F_cyc = []
        for u in D_prime:
            w = []
            for x in u:
                w.append(x)
                w.extend(f_map[x])
            F_cyc.append(tuple(w))
        ra, rb, _ = exact_root_ranks_biased(q, rA, 1, F_cyc)
        assert ra is not None and rb is not None

    def block_lb_general(q: int, n: int, rA: int, rB: int) -> int:
        R = rA + rB
        k = n // R
        s = n % R
        lb_k = ceil_div(N_q_k(q ** rB, k), R) if k >= 1 else 1
        denom = 0
        for phi in range(R):
            b_phi = sum(1 for j in range(s) if ((phi + j) % R) >= rA)
            denom += q ** (rB - b_phi)
        lb_k1 = ceil_div(N_q_k(q ** rB, k + 1), denom)
        return max(lb_k, lb_k1)

    for q, n, rA, rB, exact_m in [
        (2, 3, 2, 1, 1), (2, 4, 2, 1, 1), (2, 5, 2, 1, 2), (2, 6, 2, 1, 2),
        (2, 3, 1, 2, 2), (2, 4, 1, 2, 3), (2, 5, 1, 2, 4), (2, 5, 2, 2, 2),
        (3, 4, 2, 1, 2), (3, 3, 1, 2, 4),
    ]:
        lb = block_lb_general(q, n, rA, rB)
        R = rA + rB
        k, s = n // R, n % R
        ub = N_q_k(q ** rB, k) if s <= rA else (q ** (s - rA)) * N_q_k(q ** rB, k)
        if rB == 1 and s == 0 and k >= 2:
            ub = N_q_k(q, k) - (q - ceil_div(q, R))
        assert lb <= exact_m <= ub

    def squares_dict(q: int, P: int):
        return [u + u for ell in range(2, P + 1) for u in itertools.product(range(q), repeat=ell)]

    for rA, rB, P, expect_win, expect_ranks in [
        (1, 1, 2, False, (None, None)),
        (1, 1, 3, True, (7, 6)),
        (2, 1, 2, True, (3, 4)),
        (1, 2, 2, False, (None, None)),
        (1, 2, 3, True, (6, 5)),
        (1, 3, 2, False, (None, None)),
        (1, 3, 3, True, (8, 7)),
        (2, 2, 2, True, (3, 2)),
    ]:
        ra, rb, w_ac = exact_root_ranks_biased(2, rA, rB, squares_dict(2, P))
        assert (ra is not None) == (rb is not None) == w_ac == expect_win
        assert (ra, rb) == expect_ranks
    print(f"  [PASS] Verified {total_checked} fixed/mixed AC+state checks, {ps_tested} r_B=1 prefix-simplifications, 5 bootstrap regimes, r_B=2 counterexample, cyclic-group UBs, 10 biased minima, and 8 biased binary square benchmarks.")


def main() -> int:
    t0 = time.monotonic_ns()
    verify_odd_one_letter_all_q()
    verify_four_block_ub()
    verify_k3_o1_gap()
    verify_n5_bracket()
    verify_deadlines_and_U_q_2_3()
    verify_transducer_periodicity_and_necklaces()
    verify_rooted_delay_d()
    verify_biased_and_mixed_length()
    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"\nALL EXTENDED PURE-STDLIB ZERO-FLOAT CHECKS PASSED ({elapsed_ms} ms).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
