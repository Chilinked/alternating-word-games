#!/usr/bin/env python3
"""
Exact zero-float pure-standard-library verifier for
"Unavoidable sets and discontinuous entropy thresholds in finite-state shifts":
  - Theorem 1.3 (Universal sofic cardinality equivalence Z_X(k) ~ U_X(k))
  - Corollary 4.1 (Exact all-k formula U_{X_even}(k) = C_{X_GM}(k+1) = C_{X_even}(k+1) - 1_{k even})
  - Proposition 5.6 (Two-ended extension Bellman hierarchy: G^(s) infinite separation
    UB_t(G^(s)) = 2^{s-t} + s + t/2 and 4-state M_dp strict depth-2 improvement)

No floats, no ast.Div, no external packages.
"""

from __future__ import annotations

import ast
from collections import deque
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys


def self_ast_audit() -> None:
    """Enforce zero-float, zero-ast.Div, and pure-stdlib hygiene on this file."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden_modules = {
        "math", "cmath", "decimal", "numpy", "scipy",
        "mpmath", "sympy", "statistics", "random",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"Forbidden import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"Forbidden from-import: {node.module}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden ast.Div at line {node.lineno}")
        elif isinstance(node, ast.Div):
            raise AssertionError("Forbidden ast.Div node")
        elif isinstance(node, ast.Constant):
            if type(node.value).__name__ == "float":
                raise AssertionError(f"Forbidden float literal at line {node.lineno}")
        elif isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"Forbidden float identifier at line {node.lineno}")


def euler_phi(n: int) -> int:
    res = n
    p = 2
    temp = n
    while p * p <= temp:
        if temp % p == 0:
            while temp % p == 0:
                temp //= p
            res -= res // p
        p += 1
    if temp > 1:
        res -= res // temp
    return res


def mat_mul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Oi = out[i]
        for k in range(n):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(n):
                    Oi[j] += aik * Bk[j]
    return out


def mat_pow_int(M: list[list[int]], exp: int) -> list[list[int]]:
    n = len(M)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [row[:] for row in M]
    e = exp
    while e > 0:
        if e & 1:
            res = mat_mul_int(res, base)
        e >>= 1
        if e > 0:
            base = mat_mul_int(base, base)
    return res


def mat_trace(M: list[list[int]]) -> int:
    return sum(M[i][i] for i in range(len(M)))


def is_acyclic(nodes: list, edges: list[tuple]) -> bool:
    """Kahn's exact topological sort check (returns True iff directed graph is acyclic)."""
    adj: dict = {u: [] for u in nodes}
    indeg: dict = {u: 0 for u in nodes}
    for u, v in edges:
        if u == v:
            return False
        adj[u].append(v)
        indeg[v] += 1
    q = deque(u for u in nodes if indeg[u] == 0)
    visited = 0
    while q:
        u = q.popleft()
        visited += 1
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    return visited == len(nodes)


def verify_even_shift() -> None:
    """
    Verify Corollary 4.1 and lifted right-resolving Fischer-cover mechanics on X_even
    for k = 1..8:
      1. Exact periodic-orbit counts C_even(n) and C_GM(n), checking
         C_GM(k+1) == C_even(k+1) - (1 if k % 2 == 0 else 0).
      2. Exact multi-hit count in P_{k+1}(X_even): every word != 0^k hits <= 1
         orbit, and 0^k hits 1 orbit (k odd) or 2 orbits (k even).
      3. Exact minimum unavoidable sets D_k of size C_GM(k+1) projected from
         minimum unavoidable sets of X_GM(k+1) (via Champarnaud-Hansel-Perrin
         principal-part Lyndon construction on GM, leaving lifted G_even^{[k]} - D_k
         acyclic by Kahn's algorithm!).
      4. Nonempty zero-entropy subshift witness for k = 2..8: deleting 0^k from D_k
         leaves the single simple cycle (0^infty) lifted to period-2 cycle in G_even^{[k]}.
    """
    M_gm = [[1, 1], [1, 0]]

    def C_gm(n: int) -> int:
        # Exact Burnside periodic-orbit count on X_GM
        tot = 0
        for d in range(1, n + 1):
            if n % d == 0:
                tot += euler_phi(n // d) * mat_trace(mat_pow_int(M_gm, d))
        assert tot % n == 0
        return tot // n

    def even_orbits(n: int) -> set[str]:
        orbs: set[str] = set()
        for bits in product("01", repeat=n):
            w = "".join(bits)
            if "1" not in w:
                valid = True
            else:
                i = w.index("1")
                rot = w[i:] + w[:i]
                parts = rot.split("1")
                valid = all(len(p) % 2 == 0 for p in parts[1:])
            if valid:
                canon = min(w[j:] + w[:j] for j in range(n))
                orbs.add(canon)
        return orbs

    # Fischer cover G_even: states 0 (A), 1 (B); edges 0 -1-> 0, 0 -0-> 1, 1 -0-> 0
    fischer_edges = {0: [("1", 0), ("0", 1)], 1: [("0", 0)]}

    def gm_vertex_words(n: int) -> list[str]:
        # Vertex shift of M_gm over {0, 1} forbidding 11 (state 0=A, state 1=B)
        res = []
        for bits in product("01", repeat=n):
            w = "".join(bits)
            if "11" not in w:
                res.append(w)
        return res

    def gm_chp_min_unavoidable(n: int) -> list[str]:
        """
        Champarnaud-Hansel-Perrin minimum unavoidable set of X_GM at length n >= 2
        (size C_GM(n)), using 0-blocks (1^a 0, a in {0, 1}) ordered by decreasing
        length (10 < 0).
        """
        # Group cyclic equivalence classes of length-n GM words
        words = gm_vertex_words(n)
        # Filter circularly valid GM words (no 11 wrapping around)
        circ_classes: dict[str, list[str]] = {}
        for w in words:
            if w[-1] == "1" and w[0] == "1":
                continue
            canon = min(w[i:] + w[:i] for i in range(n))
            circ_classes.setdefault(canon, []).append(w)

        # Order blocks: "10" < "0" (longer weight first)
        block_rank = {"10": 0, "0": 1}

        def to_blocks(w: str) -> tuple[str, ...]:
            # w ends in '0'
            assert w[-1] == "0"
            res = []
            i = 0
            while i < len(w):
                if w[i] == "1":
                    assert i + 1 < len(w) and w[i + 1] == "0"
                    res.append("10")
                    i += 2
                else:
                    res.append("0")
                    i += 1
            return tuple(res)

        def blk_key(seq: tuple[str, ...]) -> tuple[int, ...]:
            return tuple(block_rank[b] for b in seq)

        selected: set[str] = set()
        for canon, members in circ_classes.items():
            if set(canon) == {"0"}:
                selected.add("0" * n)
                continue
            # All rotations ending in '0'
            rots_0 = [w for w in set(members) if w[-1] == "0"]
            blk_seqs = [to_blocks(w) for w in rots_0]
            m_seq = min(blk_seqs, key=blk_key)
            # Shortest Lyndon prefix ell0 (by number of blocks) such that ell0^j is prefix of m_seq
            # where j = n // weight(ell0)
            chosen_word = None
            for L in range(1, len(m_seq) + 1):
                ell0 = m_seq[:L]
                # check Lyndon in block_rank order
                is_lyn = True
                for sh in range(1, L):
                    if blk_key(ell0[sh:]) <= blk_key(ell0[:L - sh]):
                        is_lyn = False
                        break
                if not is_lyn:
                    continue
                wt = sum(len(b) for b in ell0)
                j = n // wt
                if len(m_seq) >= j * L and m_seq[:j * L] == ell0 * j:
                    u = m_seq[j * L:]
                    chosen_word = "".join(u + ell0 * j)
                    break
            assert chosen_word is not None and len(chosen_word) == n
            selected.add(chosen_word)
        assert len(selected) == C_gm(n), f"CHP size {len(selected)} != C_GM({n})={C_gm(n)}"
        return sorted(selected)

    def gm_vertex_to_even_label(vword: str) -> str:
        # vword of length k+1 over {0=A, 1=B} -> k edge labels in G_even:
        # 0->0 is '1', 0->1 is '0', 1->0 is '0'
        out = []
        for i in range(len(vword) - 1):
            a, b = vword[i], vword[i + 1]
            if a == "0" and b == "0":
                out.append("1")
            elif (a == "0" and b == "1") or (a == "1" and b == "0"):
                out.append("0")
            else:
                raise AssertionError(f"Invalid GM transition {a}->{b}")
        return "".join(out)

    for k in range(1, 9):
        c_gm_k1 = C_gm(k + 1)
        orbs_k1 = even_orbits(k + 1)
        c_even_k1 = len(orbs_k1)
        expected_c_gm = c_even_k1 - (1 if k % 2 == 0 else 0)
        assert c_gm_k1 == expected_c_gm, (
            f"k={k}: C_GM({k+1})={c_gm_k1} != C_even({k+1}) - 1_even = {expected_c_gm}"
        )

        # Enumerate L_k(X_even) from Fischer cover
        even_Lk: set[str] = set()
        for start in (0, 1):
            stack = [(start, "")]
            while stack:
                u, w = stack.pop()
                if len(w) == k:
                    even_Lk.add(w)
                    continue
                for lbl, nxt in fischer_edges[u]:
                    stack.append((nxt, w + lbl))

        # Verify exact incidence bound in P_{k+1}(X_even)
        for w in even_Lk:
            hits = 0
            for o in orbs_k1:
                rep = o * ((k // len(o)) + 3)
                if w in rep:
                    hits += 1
            if w == "0" * k:
                assert hits == (2 if k % 2 == 0 else 1), f"k={k}, 0^k hits={hits}"
            else:
                assert hits <= 1, f"k={k}, w={w} hits={hits} > 1"

        # Project minimum unavoidable set D_GM(k+1) -> D_even(k)
        D_gm = gm_chp_min_unavoidable(k + 1)
        D_even = {gm_vertex_to_even_label(w) for w in D_gm}
        assert len(D_even) <= c_gm_k1
        # Lower bound implies equality!
        assert len(D_even) == c_gm_k1, f"k={k}: projected |D_even|={len(D_even)} != {c_gm_k1}"

        # Build lifted right-resolving digraph G_even^{[k]} and check acyclicity after removing D_even!
        # Vertices: pairs (u0, x) where u0 in {0, 1} and x in Sigma^{k-1} is a valid walk label from u0
        # (At k=1, vertices are (0, ""), (1, ""), edges are the 3 transitions of G_even.)
        nodes = []
        node_end = {}
        for u0 in (0, 1):
            stack = [(u0, "", u0)]
            while stack:
                u_init, lbls, u_cur = stack.pop()
                if len(lbls) == k - 1:
                    nodes.append((u_init, lbls))
                    node_end[(u_init, lbls)] = u_cur
                    continue
                for ch, nxt in fischer_edges[u_cur]:
                    stack.append((u_init, lbls + ch, nxt))

        surviving_edges = []
        for u_init, lbls in nodes:
            u_end = node_end[(u_init, lbls)]
            # Find u1 (vertex after first char of lbls, or after new ch when k=1)
            for ch, u_next in fischer_edges[u_end]:
                word_k = lbls + ch
                if word_k in D_even:
                    continue
                if k == 1:
                    target = (u_next, "")
                else:
                    # step 1 from u_init via lbls[0]
                    u1 = None
                    for c0, n0 in fischer_edges[u_init]:
                        if c0 == lbls[0]:
                            u1 = n0
                            break
                    assert u1 is not None
                    target = (u1, lbls[1:] + ch)
                surviving_edges.append(((u_init, lbls), target))

        assert is_acyclic(nodes, surviving_edges), f"G_even^[{k}] - D_even is NOT acyclic!"

        # Check nonempty zero-entropy witness for k >= 2: deleting 0^k from D_even
        # (noting 0^k is always in D_even because 0^infty is a period-1 orbit in X_even!)
        # leaves every nontrivial SCC of G_even^{[k]} - (D_even \ {0^k}) a single simple cycle
        # (in fact the unique period-2 lift of 0^infty!).
        assert ("0" * k) in D_even, f"k={k}: 0^k not in D_even"
        if k >= 2:
            D_zero = D_even - {"0" * k}
            zero_edges = []
            for u_init, lbls in nodes:
                u_end = node_end[(u_init, lbls)]
                for ch, u_next in fischer_edges[u_end]:
                    word_k = lbls + ch
                    if word_k in D_zero:
                        continue
                    u1 = None
                    for c0, n0 in fischer_edges[u_init]:
                        if c0 == lbls[0]:
                            u1 = n0
                            break
                    assert u1 is not None
                    zero_edges.append(((u_init, lbls), (u1, lbls[1:] + ch)))
            assert not is_acyclic(nodes, zero_edges), f"k={k}: removing 0^k stayed acyclic!"
            # Remove the two vertices (0, '0'*(k-1)) and (1, '0'*(k-1)) of the period-2 lift of 0^infty
            # and verify the remaining graph is acyclic, proving it is the ONLY cycle (zero entropy!).
            cycle_nodes = {(0, "0" * (k - 1)), (1, "0" * (k - 1))}
            rem_nodes = [v for v in nodes if v not in cycle_nodes]
            rem_edges = [(u, v) for u, v in zero_edges if u not in cycle_nodes and v not in cycle_nodes]
            assert is_acyclic(rem_nodes, rem_edges), f"k={k}: extra cycles exist after removing 0^k!"
    print("[PASS] Corollary 4.1 & Theorem 1.3 Fischer-cover check: X_even exact for k=1..8")


def build_Gs(s: int) -> tuple[list[list[int]], list[Fraction], list[Fraction]]:
    """Build exact 0-1 adjacency matrix and unnormalized Perron vectors of G^(s)."""
    K = 1 << s
    n = (s + 1) + K * s
    M = [[0] * n for _ in range(n)]
    for m in range(s + 1):
        M[m][m] = 1
        if m < s:
            M[m][m + 1] = 1
    idx = s + 1
    for _ in range(K):
        M[s][idx] = 1
        for u in range(s - 1):
            M[idx + u][idx + u + 1] = 1
        M[idx + s - 1][0] = 1
        idx += s

    l = [Fraction(2)] * (s + 1)
    r = [Fraction(2)] * (s + 1)
    for _ in range(K):
        for u in range(1, s + 1):
            l.append(Fraction(2, 1 << u))
            r.append(Fraction(1 << u, 1 << s))
    return M, l, r


def verify_strongly_connected_and_loop(M: list[list[int]]) -> None:
    """Certify primitivity cleanly: strongly connected + self-loop => primitive."""
    n = len(M)
    has_loop = any(M[i][i] > 0 for i in range(n))
    assert has_loop, "No self-loop found"
    # BFS from 0 in M and in M^T
    for rev in (False, True):
        seen = {0}
        q = deque([0])
        while q:
            u = q.popleft()
            for v in range(n):
                edge = M[v][u] if rev else M[u][v]
                if edge and v not in seen:
                    seen.add(v)
                    q.append(v)
        assert len(seen) == n, f"Not strongly connected (rev={rev}, reached={len(seen)}/{n})"


def verify_bellman_Gs_and_Mdp() -> None:
    """
    Verify Proposition 5.6 in exact integer and Fraction arithmetic:
      - G^(s) for s = 1, 2, 3, 4: primitivity, Perron eigenvalue 2, exact Parry bound 1 + 3s/2,
        reversal symmetry, exact UB_t(G^(s)) = 2^{s-t} + s + t/2 for 0 <= t <= s, and
        stabilization UB_t = 1 + 3s/2 for t = s, s+1.
      - 4-state M_dp: primitivity (M_dp^5 > 0), Perron eigenvalue 2, exact l, r,
        UB_0 = UB_1 = 5/2 > UB_2 = 9/4.
    """
    for s in (1, 2, 3, 4):
        M, l, r = build_Gs(s)
        n = len(M)
        assert n == (s + 1) + (1 << s) * s
        verify_strongly_connected_and_loop(M)

        # Verify M r = 2 r and l^T M = 2 l^T exactly
        for i in range(n):
            mr_i = sum(M[i][j] * r[j] for j in range(n))
            assert mr_i == 2 * r[i], f"G^({s}): Mr[{i}] != 2r[{i}]"
            lm_i = sum(l[j] * M[j][i] for j in range(n))
            assert lm_i == 2 * l[i], f"G^({s}): (l^T M)[{i}] != 2l[{i}]"

        # Verify Parry lower bound = (l.r) / (max l * max r) = 1 + 3s/2
        dot = sum(l[i] * r[i] for i in range(n))
        parry = Fraction(dot, max(l) * max(r))
        expected_parry = Fraction(2 + 3 * s, 2)
        assert parry == expected_parry, f"G^({s}): Parry={parry} != {expected_parry}"

        # Run exact integer DP f_t(i, j) for t = 0..s+1
        in_nbrs = [[ip for ip in range(n) if M[ip][i]] for i in range(n)]
        out_nbrs = [[jp for jp in range(n) if M[j][jp]] for j in range(n)]
        f = [[1] * n for _ in range(n)]
        for t in range(s + 2):
            denom_pow = 1 << t
            ub_L = min(
                Fraction(sum(l[j] * f[z][j] for j in range(n)), denom_pow * l[z])
                for z in range(n)
            )
            ub_R = min(
                Fraction(sum(r[i] * f[i][z] for i in range(n)), denom_pow * r[z])
                for z in range(n)
            )
            assert ub_L == ub_R, f"G^({s}), t={t}: reversal symmetry mismatch {ub_L} vs {ub_R}"
            if t <= s:
                expected = Fraction(1 << (s - t), 1) + Fraction(s, 1) + Fraction(t, 2)
            else:
                expected = expected_parry
            assert ub_L == expected, f"G^({s}), t={t}: UB_t={ub_L} != {expected}"

            if t < s + 1:
                new_f = [[0] * n for _ in range(n)]
                for i in range(n):
                    in_i = in_nbrs[i]
                    row_i = f[i]
                    out_row = new_f[i]
                    for j in range(n):
                        left_val = sum(f[ip][j] for ip in in_i)
                        right_val = sum(row_i[jp] for jp in out_nbrs[j])
                        out_row[j] = left_val if left_val < right_val else right_val
                f = new_f
    print("[PASS] Proposition 5.6 G^(s) hierarchy verified exactly for s=1, 2, 3, 4")

    # Verify 4-state M_dp
    M_dp = [
        [0, 1, 1, 0],
        [0, 0, 0, 1],
        [0, 0, 0, 1],
        [1, 1, 0, 1],
    ]
    P5 = mat_pow_int(M_dp, 5)
    assert all(P5[i][j] > 0 for i in range(4) for j in range(4)), "M_dp^5 not strictly positive"
    l_dp = [Fraction(2), Fraction(3), Fraction(1), Fraction(4)]
    r_dp = [Fraction(1), Fraction(1), Fraction(1), Fraction(2)]
    for i in range(4):
        assert sum(M_dp[i][j] * r_dp[j] for j in range(4)) == 2 * r_dp[i]
        assert sum(l_dp[j] * M_dp[j][i] for j in range(4)) == 2 * l_dp[i]

    f = [[1] * 4 for _ in range(4)]
    ubs = []
    for t in range(4):
        denom_pow = 1 << t
        ub_L = min(Fraction(sum(l_dp[j] * f[z][j] for j in range(4)), denom_pow * l_dp[z]) for z in range(4))
        ub_R = min(Fraction(sum(r_dp[i] * f[i][z] for i in range(4)), denom_pow * r_dp[z]) for z in range(4))
        ubs.append((ub_L, ub_R, min(ub_L, ub_R)))
        new_f = [[0] * 4 for _ in range(4)]
        for i in range(4):
            for j in range(4):
                lv = sum(M_dp[ip][i] * f[ip][j] for ip in range(4))
                rv = sum(M_dp[j][jp] * f[i][jp] for jp in range(4))
                new_f[i][j] = lv if lv < rv else rv
        f = new_f
    assert ubs[0][2] == Fraction(5, 2)
    assert ubs[1][2] == Fraction(5, 2)
    assert ubs[2][0] == Fraction(7, 3) and ubs[2][1] == Fraction(9, 4) and ubs[2][2] == Fraction(9, 4)
    assert ubs[2][2] < ubs[1][2]
    print("[PASS] Proposition 5.6 4-state M_dp verified: UB_0 = UB_1 = 5/2 > UB_2 = 9/4")


def main() -> int:
    self_ast_audit()
    print("[PASS] AST audit: zero floats, zero ast.Div, pure stdlib")
    verify_even_shift()
    verify_bellman_Gs_and_Mdp()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
