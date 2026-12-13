"""Pure-stdlib zero-float verifier for:
  "Rational power laws in biased-turn alternating pattern races" (Lin Kevin Qi).

Run with Python 3 (assertions enabled):
    python3 verify_biased.py

Checks performed:
  - Check 0: Self-AST audit (zero float literals/references, zero ast.Div, zero math import).
  - Check 1: Section 2 (Theorem 2.1 four-regime m=1 exponents vs periodic LP half-integrality,
             exact (2:1, 1, 2) inequalities & prefix replays; Proposition 2.2 base-Delta radix
             hashing fiber counts and finite-horizon prefix bounds).
  - Check 2: Section 3 (Theorem 3.2 all-314-triple general-gap phase diagram branching,
             padded plateau, complementary base-Q0 northwest-corner packing, and literal zero-overflow
             maps; Theorem 3.3 sub-threshold packed-hash fibers, diagonal m=r_A branching, and
             finite-state threshold-digraph/fiber closure).
  - Check 3: Section 4, Theorem 4.2(1) (Echo-Harvest exact rational branching, negative-exponent
             audit, even/odd-split total drift <= 229/480, stride-packed hashing prefix replays,
             and live Echo-Harvest replays on (3:2, 4, 5) and (4:3, 6, 7)).
  - Check 4: Section 4, Theorem 4.2(2) (Escape-Anchor exact rational branching, stay-heavy
             margin, u_R + u_V >= k + 1, even/odd-split total drift < 3/4 across r_A in 2..25 and
             q in 2..100, and live replays on (2:1, 3, 4) and (3:1, 4, 5)).
  - Check 5: High-range exact rational stress trials (d=50, kappa=7; r_A=50, q=10^12).
"""

import ast
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import random


def fdiv(a, b):
    """Exact rational division without ast.Div."""
    if isinstance(a, Fraction) or isinstance(b, Fraction):
        fa = a if isinstance(a, Fraction) else Fraction(a, 1)
        fb = b if isinstance(b, Fraction) else Fraction(b, 1)
        return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)
    return Fraction(a, b)


def iroot_floor(n, r):
    """Exact integer floor(n**(1/r)) for integers n >= 0, r >= 1."""
    if n <= 1:
        return n
    lo, hi = 1, n
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid**r <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def iroot_ceil(n, r):
    """Exact integer ceil(n**(1/r)) for integers n >= 0, r >= 1."""
    if n <= 1:
        return n
    lo, hi = 1, n
    while lo < hi:
        mid = (lo + hi) // 2
        if mid**r >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def greedy_max_count(word, length):
    """Earliest-ending greedy disjoint copy count max_{w in Sigma^length} nu_w(word)."""
    last_end = {}
    counts = Counter()
    best = 0
    for end in range(length, len(word) + 1):
        pat = word[end - length:end]
        if last_end.get(pat, 0) <= end - length:
            last_end[pat] = end
            counts[pat] += 1
            if counts[pat] > best:
                best = counts[pat]
    return best, counts


# ==============================================================================
# Check 0: Self-AST zero-float and zero-ast.Div audit
# ==============================================================================

def check_0_ast_audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=__file__)
    nodes = 0
    forbidden_type = "fl" + "oat"
    for node in ast.walk(tree):
        nodes += 1
        assert not isinstance(node, ast.Div), f"Forbidden ast.Div at line {getattr(node, 'lineno', '?')}"
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ != forbidden_type, (
                f"Forbidden float literal at line {getattr(node, 'lineno', '?')}"
            )
        if isinstance(node, ast.Name):
            assert node.id != forbidden_type, (
                f"Forbidden float reference at line {getattr(node, 'lineno', '?')}"
            )
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            for alias in node.names:
                assert alias.name != "math", "Forbidden math module import"
    print(f"[Check 0] Self-AST audit PASSED: {nodes} AST nodes, 0 floats, 0 ast.Div")
    return nodes


# ==============================================================================
# Check 1: Section 2 — Theorem 2.1 (m = 1 & LP half-integrality) & Prop. 2.2
# ==============================================================================

def check_1_section_2():
    checks = 0

    # 1A. Exact verification of M + ceil(q/M) + 1 <= 2*sqrt(q) + 2 for all q in 2..1000
    #     Equivalent over Z to (M + ceil(q/M) - 1)^2 <= 4*q.
    for q in range(2, 1001):
        M = iroot_ceil(q, 2)
        c_div = (q + M - 1) // M
        lhs = M + c_div - 1
        assert lhs * lhs <= 4 * q, (q, M, c_div)
        checks += 1

    # 1B. Finite-horizon prefix replay of Theorem 2.1(1) (2:1, 1, 2) hash Y_t = X_{t,1} mod M.
    for q in (4, 5, 9, 10, 16, 17):
        M = iroot_ceil(q, 2)
        bound_slope = M + (q + M - 1) // M + 1
        for seed in (0, 3, 11):
            word = []
            for t in range(40):
                x0 = (t * 7 + seed) % q
                x1 = (t * 13 + seed * 3 + 1) % q
                y0 = x1 % M
                word.extend((x0, x1, y0))
            wt = tuple(word)
            f1, _ = greedy_max_count(wt, 1)
            f2, _ = greedy_max_count(wt, 2)
            assert f1 <= bound_slope * f2 + 1, (q, f1, f2, bound_slope)
            checks += 1

    # 1C. Theorem 2.1(1)-(2): verify E*(r_A, r_B, 1, 1+g) == E_prod(A^{r_A} B^{r_B}, g)
    #     and universal half-integrality across all r_A, r_B, g in 1..6.
    def eval_e_star(rA, rB, g):
        if g < rB:
            return Fraction(0)
        T = rA + rB
        a_min = (g // T) * rA + max(0, (g % T) - rB)
        return max(Fraction(a_min), min(Fraction(g - rB + 1), Fraction(rA - 1, 2)))

    def eval_e_prod_block(rA, rB, g):
        T = rA + rB
        L = g + 1
        best = Fraction(-1)
        # Optimum attained with at most one A-slot i0 at x in {0, 1/2, 1} and all other A-slots at 1.
        for i0 in range(rA):
            for x in (Fraction(0), Fraction(1, 2), Fraction(1)):
                val = None
                for psi in range(T):
                    total = Fraction(0)
                    for j in range(L):
                        pos = (psi + j) % T
                        if pos < rA:
                            total += x if pos == i0 else Fraction(1)
                    if psi < rA:
                        total -= x
                    if val is None or total < val:
                        val = total
                if val > best:
                    best = val
        return best

    for rA in range(1, 7):
        for rB in range(1, 7):
            for g in range(1, 7):
                es = eval_e_star(rA, rB, g)
                ep = eval_e_prod_block(rA, rB, g)
                assert es == ep, (rA, rB, g, es, ep)
                assert (2 * ep).denominator == 1, (rA, rB, g, ep)
                if g + 1 > rA + rB:
                    assert ep.denominator == 1, (rA, rB, g, ep)
                checks += 1

    # Non-block periodic schedules tau (Theorem 2.1(2) universal half-integrality and L > T integer collapse).
    def eval_e_prod_periodic(tau, g):
        T = len(tau)
        L = g + 1
        a_pos = [i for i, ch in enumerate(tau) if ch == "A"]
        best = Fraction(-1)
        for i0 in a_pos:
            for x in (Fraction(0), Fraction(1, 2), Fraction(1)):
                val = None
                for psi in range(T):
                    total = Fraction(0)
                    for j in range(L):
                        pos = (psi + j) % T
                        if tau[pos] == "A":
                            total += x if pos == i0 else Fraction(1)
                    if tau[psi] == "A":
                        total -= x
                    if val is None or total < val:
                        val = total
                if val > best:
                    best = val
        return best

    def a_min_periodic(w, tau):
        T = len(tau)
        return min(sum(1 for j in range(w) if tau[(psi + j) % T] == "A") for psi in range(T))

    for tau in ("ABAB", "AABAB", "ABAAB", "ABBAB"):
        T = len(tau)
        a_pos = [i for i, ch in enumerate(tau) if ch == "A"]
        grid = (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1))
        for g in range(1, T + 3):
            ep = eval_e_prod_periodic(tau, g)
            assert (2 * ep).denominator == 1, (tau, g, ep)
            if g + 1 > T:
                assert ep == Fraction(a_min_periodic(g, tau), 1), (tau, g, ep)
            # Confirm full-grid product measures never exceed the single-variable LP optimum.
            for alpha_vec in product(grid, repeat=len(a_pos)):
                slot_val = {p: alpha_vec[idx] for idx, p in enumerate(a_pos)}
                min_a = min(alpha_vec)
                grid_min = min(
                    sum(slot_val.get((psi + j) % T, Fraction(0)) for j in range(g + 1))
                    - (min_a if tau[psi] == "A" else Fraction(0))
                    for psi in range(T)
                )
                assert grid_min <= ep, (tau, g, alpha_vec, grid_min, ep)
            checks += 1
    assert eval_e_prod_periodic("ABAB", 1) == Fraction(0)
    assert eval_e_prod_periodic("AABAB", 1) == Fraction(1, 2)
    checks += 2

    # 1D. Proposition 2.2: exact consecutive base-Delta digit fiber counts & prefix inequalities.
    for c in range(1, 5):
        for d in range(2, 6):
            m = c * (d - 1)
            cd = c * d
            for q in (8, 10, 16, 27, 32, 64, 81):
                Delta = iroot_ceil(q, cd)
                assert Delta**cd >= q
                digits_all = []
                for x in range(q):
                    tmp = x
                    ds = []
                    for _ in range(cd - 1):
                        ds.append(tmp % Delta)
                        tmp //= Delta
                    digits_all.append(tuple(ds))
                for j in range(c):
                    fibers = Counter(ds[j:j + m] for ds in digits_all)
                    bound = (Delta**j) * ((q + Delta**(j + m) - 1) // Delta**(j + m))
                    assert max(fibers.values()) <= bound, (c, d, q, j)
                    checks += 1

    for c, d, q, rounds in ((1, 3, 8, 12), (2, 2, 16, 10), (1, 4, 16, 10), (3, 2, 16, 10)):
        m = c * (d - 1)
        L = c * d
        rA = m + 1
        rB = L - 1
        Delta = iroot_ceil(q, L)
        coeff = m * Delta**c + m + sum(
            (Delta**j) * ((q + Delta**(j + m) - 1) // Delta**(j + m)) for j in range(c)
        )
        streams = [
            tuple(0 for _ in range(rounds * rA)),
            tuple((i * 3 + 1) % q for i in range(rounds * rA)),
            tuple(((i * 7 + 5) ^ (i // 3)) % q for i in range(rounds * rA)),
            tuple((i // rA) % q for i in range(rounds * rA)),
        ]
        for a_stream in streams:
            word = []
            for t in range(rounds):
                block = a_stream[t * rA:(t + 1) * rA]
                word.extend(block)
                x = block[m]
                for _ in range(rB):
                    word.append(x % Delta)
                    x //= Delta
            wt = tuple(word)
            fm, _ = greedy_max_count(wt, m)
            fl, _ = greedy_max_count(wt, L)
            assert fm <= coeff * fl + m, (c, d, q, fm, fl, coeff)
            checks += 1

    print(f"[Check 1] Section 2 (Theorem 2.1 & Proposition 2.2) PASSED: {checks} exact checks")
    return checks


# ==============================================================================
# Check 2: Section 3 — Theorem 3.2 (General-Gap Phase Diagram) & Theorem 3.3
# ==============================================================================

def verify_general_gap_triple(d, g, rB):
    """Exact verification of Theorem 3.2 lower (branching + plateau) and upper (packing)."""
    m = d * g
    rA = (d + 1) * g
    L = rA
    T = rA + rB
    assert m >= 2 and 1 <= rB <= m
    local_checks = 0

    # Part 1a: Sloped-branch exponents (I1)-(I4), right-windows, and cross-windows.
    theta_sl = Fraction(g) - Fraction(rB, d + 1)
    delta = Fraction(rB, d + 1)
    assert theta_sl > 0 and 0 < delta < g
    e = [None] * (m + 1)
    for j in range(d):
        for r in range(g):
            e[j * g + r] = (j + 1) * theta_sl + max(Fraction(0), Fraction(r) - delta)
    e[m] = Fraction(rA - rB)

    for t in range(m):
        diff = e[t + 1] - e[t]
        assert 0 <= diff <= 1
    for t in range(m - g + 1):
        assert e[t + g] == e[t] + theta_sl
    for k in range(m):
        assert e[k] < min(Fraction(k + g), Fraction(rA - rB))
    for r in range(g):
        k = (d - 1) * g + r
        if r <= delta:
            assert e[k] == e[m] - theta_sl
        else:
            assert e[k] == Fraction(d * g + r - rB)
    for k in range(m):
        for k_start in range(1, rA):
            u_slots = max(0, rA - max(m - k, k_start)) + max(0, k_start - rB)
            assert Fraction(u_slots) > e[k]
        for kappa in range(rA):
            uR = max(0, kappa + 1 - (m - k))
            if uR >= g:
                continue
            s_in = max(0, kappa + 1 - g)
            k_prime = m - s_in
            u_left = max(0, L - (kappa + 1) - rB)
            assert (e[k] <= e[k_prime] + uR - theta_sl) or (e[k] <= u_left + uR)
    local_checks += 5

    # Part 1b: Plateau branch (g >= 2) padded play coverage >= floor(g/2).
    if g >= 2:
        gL = g // 2
        gR = g - gL
        assert gL + m + gR == rA
        for off in range(T):
            rand_cnt = 0
            for pos in range(off, off + L):
                p = pos % T
                if p < gL or (gL + m <= p < rA):
                    rand_cnt += 1
            assert rand_cnt >= gL
        local_checks += 1

    # Part 2: Period-g complementary base-Q0 northwest-corner packing.
    theta = max(Fraction(g // 2), theta_sl)
    s = Fraction(g) - theta
    u = [min(Fraction(1), max(Fraction(0), theta - r)) for r in range(g)]
    v = [min(Fraction(1), max(Fraction(0), s - (g - 1 - r))) for r in range(g)]
    for r in range(g):
        assert u[r] + v[r] == 1
    assert sum(u) == theta and sum(v) == s

    y_w = [u[(j - rB) % g] for j in range(rB)]
    x_w = [Fraction(0) if i < rB else v[(i - rB) % g] for i in range(rA)]
    assert sum(y_w) - sum(x_w) == Fraction(rB) - (d + 1) * s
    assert sum(y_w) >= sum(x_w)

    C = [[Fraction(0) for _ in range(rA)] for _ in range(rB)]
    row_rem = list(y_w)
    col_rem = list(x_w)
    j_ptr = 0
    for i in range(rA):
        while col_rem[i] > 0:
            while row_rem[j_ptr] == 0:
                j_ptr += 1
            amt = min(row_rem[j_ptr], col_rem[i])
            C[j_ptr][i] = amt
            row_rem[j_ptr] -= amt
            col_rem[i] -= amt
    for j in range(rB):
        assert sum(C[j]) <= y_w[j] <= 1
        for i in range(rA):
            assert ((d + 1) * C[j][i]).denominator == 1
    for i in range(rA):
        assert sum(C[j][i] for j in range(rB)) == x_w[i]

    for ell in range(T):
        if ell <= min(g // 2, rB) or ell >= g + rB:
            gL_ext, gR_ext = g, 0
        elif ell <= rB:
            gL_ext, gR_ext = 0, g
        else:
            kappa = ell - rB
            gL_ext, gR_ext = kappa, g - kappa

        obs_by_round = defaultdict(lambda: [set(), set()])
        ext_by_round = defaultdict(lambda: [set(), set()])
        for pos in range(ell, ell + m):
            rd, rem = pos // T, pos % T
            obs_by_round[rd][0 if rem < rA else 1].add(rem if rem < rA else rem - rA)
        for pos in range(ell - gL_ext, ell + m + gR_ext):
            rd, rem = pos // T, pos % T
            ext_by_round[rd][0 if rem < rA else 1].add(rem if rem < rA else rem - rA)

        total_unknown = Fraction(0)
        for rd in set(obs_by_round.keys()) | set(ext_by_round.keys()):
            OX, OY = obs_by_round[rd]
            EX, EY = ext_by_round[rd]
            for i in EX - OX:
                total_unknown += 1 - sum(C[j][i] for j in OY)
            for j in EY - OY:
                for i in range(rA):
                    if i not in OX and i not in EX:
                        total_unknown += C[j][i]
        assert total_unknown <= theta, f"Offset fail at {(d, g, rB, ell)}: {total_unknown} > {theta}"
    local_checks += T
    return local_checks


def check_2_section_3():
    checks = 0

    # 2A. Theorem 3.2: all 314 triples (d, g, rB) for 1 <= d <= 5, 1 <= g <= 6, dg >= 2.
    triples = 0
    for d in range(1, 6):
        for g in range(1, 7):
            if d * g < 2:
                continue
            for rB in range(1, d * g + 1):
                triples += 1
                checks += verify_general_gap_triple(d, g, rB)
    assert triples == 314

    # 2B. Theorem 3.2: base-Q0 zero-overflow condition & literal packing/decoding maps.
    for d in range(1, 7):
        D = d + 1
        q_min = (2 * D) ** D
        for q in (q_min, q_min + 1, q_min + 17, q_min * 3 + 5, 10 ** (D + 2)):
            Q0 = iroot_floor(q, D)
            assert Q0 >= 2 * D and Q0 ** D <= q < 2 * (Q0 ** D)
            checks += 3

    def build_literal_packing_map(d, g, rB, q):
        D = d + 1
        Q0 = iroot_floor(q, D)
        assert Q0 >= 2 * D and Q0 ** D <= q < 2 * (Q0 ** D)
        rA = (d + 1) * g
        theta = max(Fraction(g // 2), Fraction(g) - Fraction(rB, D))
        s = Fraction(g) - theta
        u = [min(Fraction(1), max(Fraction(0), theta - r)) for r in range(g)]
        v = [min(Fraction(1), max(Fraction(0), s - (g - 1 - r))) for r in range(g)]
        y_w = [u[(j - rB) % g] for j in range(rB)]
        x_w = [Fraction(0) if i < rB else v[(i - rB) % g] for i in range(rA)]
        K_mat = [[0] * rA for _ in range(rB)]
        row_rem = [int(D * val) for val in y_w]
        col_rem = [int(D * val) for val in x_w]
        j_ptr = 0
        for i in range(rA):
            while col_rem[i] > 0:
                while row_rem[j_ptr] == 0:
                    j_ptr += 1
                amt = min(row_rem[j_ptr], col_rem[i])
                K_mat[j_ptr][i] = amt
                row_rem[j_ptr] -= amt
                col_rem[i] -= amt
        slots = [[] for _ in range(rB)]
        for i in range(rA):
            d_cursor = 0
            for j in range(rB):
                for _ in range(K_mat[j][i]):
                    slots[j].append((i, d_cursor))
                    d_cursor += 1
            assert d_cursor == int(D * x_w[i]) <= D
        for j in range(rB):
            assert len(slots[j]) <= D

        def h_map(x_vec):
            digits = []
            for xv in x_vec:
                rem = xv % (Q0 ** D)
                digs = []
                for _ in range(D):
                    digs.append(rem % Q0)
                    rem //= Q0
                digits.append(digs)
            y_vec = []
            for j in range(rB):
                val = 0
                mult = 1
                for (i_idx, d_idx) in slots[j]:
                    val += digits[i_idx][d_idx] * mult
                    mult *= Q0
                assert 0 <= val < Q0 ** D <= q
                y_vec.append(val)
            return tuple(y_vec)

        return h_map, slots, Q0

    for (d, g, rB, q_list) in (
        (1, 3, 1, (16, 17, 25, 31)),
        (1, 3, 2, (16, 17, 25, 31)),
        (1, 3, 3, (16, 17, 25, 31)),
        (2, 2, 3, (216, 217)),
        (2, 2, 4, (216, 217)),
    ):
        rA = (d + 1) * g
        D = d + 1
        for q in q_list:
            h_map, slots, Q0 = build_literal_packing_map(d, g, rB, q)
            test_syms = [0, 1, Q0 - 1, Q0, Q0 ** D - 1, min(Q0 ** D, q - 1), q - 1]
            for shift in range(len(test_syms)):
                x_vec = tuple(test_syms[(shift + i) % len(test_syms)] for i in range(rA))
                y_vec = h_map(x_vec)
                assert len(y_vec) == rB and all(0 <= yv < q for yv in y_vec)
            for shift in range(3):
                x_vec = tuple((shift * 7 + i * 5 + 3) % q for i in range(rA))
                y_vec = h_map(x_vec)
                for j in range(rB):
                    rem = y_vec[j]
                    for (i_idx, d_idx) in slots[j]:
                        rec_dig = rem % Q0
                        rem //= Q0
                        true_dig = ((x_vec[i_idx] % (Q0 ** D)) // (Q0 ** d_idx)) % Q0
                        assert rec_dig == true_dig
            checks += 10

    # 2C. Theorem 3.3(1): exhaustive packed-hash fiber check at r_A = 2, m in {2, 3}, q = 17.
    for m_sub in (2, 3):
        rA_s, q_s, Q0_s, T_s = 2, 17, 4, 3
        r_s = m_sub % T_s
        I_s = [0, 1] if r_s == 2 else [i for i in range(2) if i != (1 - r_s)]
        h_tbl = {}
        for x0 in range(q_s):
            for x1 in range(q_s):
                val = 0
                mult = 1
                for idx_i in I_s:
                    xv = x0 if idx_i == 0 else x1
                    val += (xv % Q0_s) * mult
                    mult *= Q0_s
                assert 0 <= val < Q0_s ** 2 <= q_s
                h_tbl[(x0, x1)] = val
        if 0 in I_s:
            fib0 = Counter((x1, y) for (_, x1), y in h_tbl.items())
            assert max(fib0.values()) <= 2 * Q0_s
        if 1 in I_s:
            fib1 = Counter((x0, y) for (x0, _), y in h_tbl.items())
            assert max(fib1.values()) <= 2 * Q0_s
        if len(I_s) == 1:
            assert len(set(h_tbl.values())) <= Q0_s
        checks += 3

    # 2D. Theorem 3.3(2): diagonal m = r_A branching exponents & total drift < 1/4 for r_A in 2..15.
    for rA in range(2, 16):
        T = rA + 1
        theta_sub = Fraction(rA - 1, rA)
        c = Fraction(1, 20 * rA * T)
        c0 = Fraction(1, 20 * T)
        c1 = Fraction(1, 2000 * rA * rA * T * T)
        assert Fraction(1, 2) * c * c0 >= 5 * c1
        e_diag = [(k + 1) * theta_sub + 1 for k in range(rA - 1)]
        for k in range(rA - 1):
            assert e_diag[k] < rA
            assert theta_sub + e_diag[k] - rA <= 0
            for s in range(1, rA):
                u_ks = min(rA, s + k + 1)
                assert u_ks > e_diag[k]
        tot_diag = (
            2 * T * c0 + rA * c1 + (rA - 1) * c * c1
            + 2 * rA * rA * c1 + 4 * rA * c1 + rA * rA * c * c0
        )
        assert tot_diag < Fraction(1, 4), (rA, tot_diag)
        checks += 2

    # 2E. Theorem 3.3(3): finite-state bad-coordinate audit & literal 3-state (2:1, 3, 4) automaton.
    for rA in range(2, 8):
        T = rA + 1
        for m in range(rA, rA + 13):
            r_rem = m % T
            if r_rem < rA:
                i_star = rA - 1 - r_rem
                for j_star in range(rA):
                    m_prime = m - (rA - j_star)
                    assert m_prime >= 0
                    assert ((m_prime % T) == rA) == (j_star == i_star)
            else:
                for j_star in range(rA):
                    m_prime = m - (rA - j_star)
                    assert (m_prime % T) == j_star <= rA - 1
            checks += 1

    # Literal non-ergodic 3-state responder on (2:1, 3, 4) at q = 4
    q_a, rA_a, SB_a = 4, 2, 3
    all_x = list(product(range(q_a), repeat=rA_a))

    def h_auto(st, x):
        a, b = x
        if st == 0:
            return 0
        if st == 1:
            return (a + b) % q_a
        return 0 if a < 3 else b

    def d_auto(st, x):
        a, b = x
        if st == 0:
            return 1 if a < 3 else 0
        if st == 1:
            return 2 if a < 2 else 1
        if (a, b) == (3, 3):
            return 0
        return 1 if b < 2 else 2

    thr_adj = {s: [] for s in range(SB_a)}
    for s in range(SB_a):
        cnts = [0] * SB_a
        for x in all_x:
            cnts[d_auto(s, x)] += 1
        for sp in range(SB_a):
            if (2 * SB_a * cnts[sp]) ** rA_a >= q_a ** (rA_a * rA_a - 1):
                thr_adj[s].append(sp)
        assert len(thr_adj[s]) >= 1
    assert set(thr_adj[1]) == {1, 2} and set(thr_adj[2]) == {1, 2}
    C_thr = {1, 2}
    for s in C_thr:
        stay = [x for x in all_x if d_auto(s, x) in C_thr]
        assert len(stay) * 2 > q_a ** rA_a
    stay2 = [x for x in all_x if d_auto(2, x) in C_thr]
    E_stay2 = [x for x in stay2 if h_auto(2, x) == 0]
    assert len(E_stay2) == 13
    by_x1_s1 = defaultdict(list)
    for x in E_stay2:
        by_x1_s1[(x[1], d_auto(2, x))].append(x[0])
    assert max(len(v) for v in by_x1_s1.values()) >= 2
    stay1 = [x for x in all_x if d_auto(1, x) in C_thr]
    p_max_1 = Fraction(max(sum(1 for x in stay1 if h_auto(1, x) == y) for y in range(q_a)), q_a ** rA_a)
    assert p_max_1 == Fraction(1, 4)
    checks += 6

    print(
        f"[Check 2] Section 3 (Theorem 3.2 [{triples} triples] & Theorem 3.3) PASSED: {checks} exact checks"
    )
    return checks


# ==============================================================================
# Check 3: Section 4, Theorem 4.2(1) — Echo-Harvest & Stride-Packed Hashing
# ==============================================================================

def check_3_echo_harvest():
    checks = 0

    # 3A. Exact Fraction audit across kappa=0..4, d=2..9, valid r_B in 1..d.
    for kappa in range(5):
        for d in range(2, 10):
            rB_max = d - 1 if kappa == 0 else d
            for rB in range(1, rB_max + 1):
                rA = (kappa + 1) * d
                L = rA + rB
                theta = Fraction(kappa + 1, 1) - Fraction(rB, d)
                assert theta == Fraction((kappa + 1) * d - rB, d) > 0

                c0 = Fraction(1, 40 * d * L)
                c1 = c0
                cA = Fraction(1, 160 * d * L)
                eps = c0

                assert fdiv(Fraction(100, 81) * cA, c1) == Fraction(25, 81) < Fraction(1, 3)
                assert Fraction(9, 10) * c0 - Fraction(5, 3) * cA > Fraction(9, 20) * c0
                assert Fraction(9, 20) * c0 * (3 ** (d - 1)) > Fraction(10, 9) * cA

                for k in range(1, d):
                    ek = min(rB, (d - k) * (kappa + 1))
                    assert Fraction(rB, 1) + k * theta < rA
                    for p in range(k - 1):
                        for s in range(kappa + 1):
                            exp_b = (p + 1) * theta + s - ((p + 1) * (kappa + 1) + s)
                            assert exp_b == -Fraction((p + 1) * rB, d) < 0
                            checks += 1
                    for j in range(1, rB + 1):
                        u_miss = max(0, (j - 1) - ek)
                        assert Fraction(u_miss, 1) + k * theta - k * (kappa + 1) < 0
                        checks += 1
                    for t in range(L):
                        if t <= (d - k) * (kappa + 1):
                            u_miss_t = rB - max(t, ek)
                            assert Fraction(u_miss_t, 1) + k * theta - k * (kappa + 1) < 0
                        else:
                            assert max(0, rA - t) + min(rA, t) == rA
                            assert Fraction(rB, 1) + k * theta - rA < 0
                        checks += 1

                tot_coeff = (
                    (8 * L + 2) * c0
                    + (Fraction(d * rA, 2) + 2 * rA) * c1
                    + (Fraction(10, 3) * rA + Fraction(10, 3) * rB + Fraction(40, 3) * L) * cA
                    + (6 * L + 1 + rA + Fraction(d * rA, 2) + d * rB + 6 * d * L) * eps
                )
                assert tot_coeff <= Fraction(229, 480) < Fraction(1, 2), (kappa, d, rB, tot_coeff)
                assert 6 * L + 1 + rA + Fraction(d * rA, 2) + d * rB + 6 * d * L < 11 * d * L
                checks += 1

    # 3B. Stride-packed base-Delta hashing prefix inequalities (Theorem 4.2(1) upper bound),
    #     including integer-exponent cases (r_B = d, e.g., kappa = 1, d = 2, r_B = 2 and kappa = 2, d = 2, r_B = 2).
    for a, d, q in ((1, 2, 9), (2, 3, 27), (3, 4, 16), (3, 2, 9), (5, 3, 27), (5, 2, 9), (2, 2, 9), (2, 2, 10), (4, 2, 9)):
        kappa = a // d
        r0 = a % d
        rA = (kappa + 1) * d
        rB = d - r0
        T = rA + rB
        m = T - (kappa + 1)
        assert a == (kappa + 1) * d - rB and 1 <= rB <= d
        Delta = iroot_floor(q, d)
        assert Delta >= 2 and Delta**d <= q
        coeff = (rB + kappa) * q**kappa + (rA - kappa) * q**kappa * ((q + Delta**rB - 1) // Delta**rB)
        stride_slots = [s * (kappa + 1) - 1 for s in range(1, d + 1)]
        for seed in (1, 7):
            word = []
            for t in range(15):
                xs = [(t * 13 + j * 5 + seed) % q for j in range(rA)]
                word.extend(xs)
                rem = [xs[j] % (Delta**rB) for j in stride_slots]
                for ell in range(rB):
                    y_val = 0
                    pw = 1
                    for s in range(d):
                        dig = (rem[s] // (Delta**ell)) % Delta
                        y_val += dig * pw
                        pw *= Delta
                    assert 0 <= y_val < q
                    word.append(y_val)
            wt = tuple(word)
            fm, _ = greedy_max_count(wt, m)
            fl, _ = greedy_max_count(wt, T)
            assert fm <= coeff * fl + (T - 1), (a, d, q, fm, fl, coeff)
            checks += 1

    # 3C. Live Echo-Harvest replays on (3:2, 4, 5) and (4:3, 6, 7).
    def replay_echo_harvest(kappa, d, rB, q, cap, N0, bob_kind, seed=42):
        rA = (kappa + 1) * d
        L = rA + rB
        m = L - (kappa + 1)
        Delta = iroot_floor(q, d)
        stride_slots = [s * (kappa + 1) - 1 for s in range(1, d + 1)]
        rng = random.Random(seed)
        H = [Counter() for _ in range(d)]
        word = []

        def bob_reply(xs):
            if bob_kind == "const_0":
                return (0,) * rB
            if bob_kind == "packed_hash":
                rems = [xs[j] % (Delta**rB) for j in stride_slots]
                ys = []
                for ell in range(rB):
                    yv = 0
                    pw = 1
                    for s in range(d):
                        dig = (rems[s] // (Delta**ell)) % Delta
                        yv += dig * pw
                        pw *= Delta
                    ys.append(yv)
                return tuple(ys)
            return tuple(xs[:rB])

        for _ in range(N0):
            xs = tuple(rng.randrange(q) for _ in range(rA))
            ys = bob_reply(xs)
            word.extend(xs)
            word.extend(ys)
            chosen_k = None
            for k in range(1, d):
                sk = xs[(d - k) * (kappa + 1):] + ys
                if H[k][sk] < cap:
                    H[k][sk] += 1
                    chosen_k = k
                    break
            if chosen_k is not None:
                echo_slots = (d - chosen_k) * (kappa + 1)
                ek = min(rB, echo_slots)
                echo = ys[:ek] + (0,) * (echo_slots - ek)
                rand_tail = tuple(rng.randrange(q) for _ in range(chosen_k * (kappa + 1)))
                hx = echo + rand_tail
                hy = bob_reply(hx)
                word.extend(hx)
                word.extend(hy)

        wt = tuple(word)
        fm, _ = greedy_max_count(wt, m)
        fl, _ = greedy_max_count(wt, L)
        return fm, fl, fdiv(fm, max(1, fl))

    _, _, rat1 = replay_echo_harvest(0, 3, 2, 8, 2, 1024, "packed_hash")
    _, _, rat2 = replay_echo_harvest(0, 3, 2, 8, 2, 1024, "const_0")
    _, _, rat_cp = replay_echo_harvest(0, 3, 2, 8, 2, 1024, "copy")
    _, _, rat3 = replay_echo_harvest(0, 4, 3, 16, 1, 2048, "const_0")
    assert rat1 >= Fraction(3, 2) and rat2 >= Fraction(4, 1) and rat_cp >= Fraction(3, 2) and rat3 >= Fraction(4, 1)
    checks += 4
    print(
        f"[Check 3] Section 4, Theorem 4.2(1) (Echo-Harvest) PASSED: {checks} exact checks; "
        f"live (3:2,4,5) packed={rat1}, const={rat2}, copy={rat_cp}; (4:3,6,7) const={rat3}"
    )
    return checks


# ==============================================================================
# Check 4: Section 4, Theorem 4.2(2) — Escape-Anchor Probing
# ==============================================================================

def check_4_escape_anchor():
    checks = 0

    # 4A. Exhaustive exact Fraction audit across r_A in 2..25 and q in 2..100.
    for rA in range(2, 26):
        c0 = Fraction(1, 8 * rA * rA)
        c1 = c0
        c2 = c0
        cA = Fraction(1, 960 * rA * rA)
        eps = Fraction(1, 200 * rA * rA)

        assert fdiv(Fraction(100, 81) * cA, c1) == Fraction(100, 9720) < Fraction(1, 90)
        assert Fraction(10, 9) * Fraction(90, 89) * cA < Fraction(5, 4) * cA < Fraction(9, 20) * c0
        assert Fraction(9, 20) * c0 * (90 ** (rA - 1)) > Fraction(10, 9) * cA

        h_esc_pref = Fraction(10, 9) * fdiv(Fraction(25, 18) * cA, c2)
        assert h_esc_pref < Fraction(1, 70)
        assert h_esc_pref * Fraction(90, 89) < Fraction(1, 60)
        p_sh_bound = fdiv(Fraction(25, 9) * cA, c2) * (Fraction(1, 90) ** (rA - 1))
        assert p_sh_bound < Fraction(1, 3000)

        assert Fraction(5, 4) + Fraction(1, 60) == Fraction(19, 15) < Fraction(4, 3)
        assert 2 ** 3 * 25 > 14 ** 2
        assert (Fraction(17, 21) - Fraction(2, 3000)) * 7 * cA * Fraction(14, 5) > eps

        for k in range(1, rA):
            for t in range(rA):
                assert min(k, rA - t) + min(rA - 1, t + 1) >= k + 1
                checks += 1

        # Exact and conservative (40/9 r_A^2) even/odd-split total drift < 3/4.
        cA_exact = (
            Fraction(40, 9)
            + Fraction(20, 9) * (rA * rA + rA - 2)
            + 2 * rA * Fraction(80, 9) * Fraction(90, 89)
            + 2 * rA * 2 * Fraction(90, 89)
            + 32
            + 256 * rA
        )
        cA_cons = Fraction(40, 9) * rA * rA + 282 * rA + Fraction(328, 9)
        assert cA_exact <= cA_cons
        eps_coeff = 25 * rA * rA - 5 * rA - 4
        assert eps_coeff == 6 * (rA - 1) + 2 + (rA * rA + rA - 2) + 2 + 24 * rA * (rA - 1) + 12 * rA
        tot_cons = 8 * (rA - 1) * c0 + rA * (rA - 1) * c1 + 2 * c2 + cA_cons * cA + eps_coeff * eps
        assert tot_cons < Fraction(3, 4), (rA, tot_cons)
        checks += 3

        for q in range(2, 101):
            s = iroot_floor(q ** (rA - 1), rA)
            assert 1 <= s <= q - 1 and (2 * s) ** rA > q ** (rA - 1)
            checks += 1

    # 4B. Live Escape-Anchor replays on (2:1, 3, 4) defeating 4cand, full_minimax, packed_hash, steps_ABC_adv.
    def replay_escape_2134(q, cap, camp_thresh, max_p, max_e, bob_kind, seed=42):
        cnt3, cnt4 = Counter(), Counter()
        last3, last4 = {}, {}
        seen_after = defaultdict(set)
        rep = {}
        word = []
        yp, x2p = 0, 0
        rng = random.Random(seed)
        s = iroot_floor(q, 2)
        E = list(range(1, 1 + s))
        bob_seen_probe = Counter()
        bob_prev_was_harv = False

        def step(x1, x2, tag):
            nonlocal yp, x2p, bob_prev_was_harv
            t = len(word) // 3
            for sym in (x1, x2):
                pos = len(word)
                word.append(sym)
                if pos + 1 >= 3:
                    w3 = (word[pos - 2], word[pos - 1], word[pos])
                    if last3.get(w3, 0) <= pos - 2:
                        last3[w3] = pos + 1
                        cnt3[w3] += 1
                if pos + 1 >= 4:
                    w4 = (word[pos - 3], word[pos - 2], word[pos - 1], word[pos])
                    if last4.get(w4, 0) <= pos - 3:
                        last4[w4] = pos + 1
                        cnt4[w4] += 1
            if t > 0:
                seen_after[(x2p, yp)].add(x1)
            k2 = (yp, x1, x2)
            if bob_kind == "packed_hash":
                y = (x1 % s) + s * (x2 % s)
            elif bob_kind == "steps_ABC_adv":
                if tag in ("MH", "EH"):
                    y = 0
                    bob_prev_was_harv = True
                elif tag == "E":
                    y = 0
                    bob_prev_was_harv = False
                else:
                    if bob_prev_was_harv and bob_seen_probe[(x1, x1)] >= cap:
                        y = x1
                    else:
                        y = x1 if bob_seen_probe[(x1, x1)] < cap else (x1 + 1 + (t % (q - 1))) % q
                        bob_seen_probe[(x1, y)] += 1
                    bob_prev_was_harv = False
            else:
                cands = list(dict.fromkeys([x1, x2, yp, rep.get(k2, x1)])) if bob_kind == "4cand" else list(range(q))

                def sc_fn(yy):
                    s2 = cnt3[k2] - 2 * cnt4[(yp, x1, x2, yy)]
                    s0 = cnt3[(x1, x2, yy)] - 2 * cnt4[(yp, x1, x2, yy)]
                    zs = seen_after.get((x2, yy), ())
                    s1 = max((cnt3[(x2, yy, z)] - 2 * cnt4[(x1, x2, yy, z)] for z in zs), default=0)
                    return (max(s2, s0, s1), s2 + s0 + s1)

                y = min(cands, key=sc_fn)
                rep.setdefault(k2, y)

            pos = len(word)
            word.append(y)
            if pos + 1 >= 3:
                w3 = (word[pos - 2], word[pos - 1], word[pos])
                if last3.get(w3, 0) <= pos - 2:
                    last3[w3] = pos + 1
                    cnt3[w3] += 1
            if pos + 1 >= 4:
                w4 = (word[pos - 3], word[pos - 2], word[pos - 1], word[pos])
                if last4.get(w4, 0) <= pos - 3:
                    last4[w4] = pos + 1
                    cnt4[w4] += 1
            yp, x2p = y, x2
            return y

        H0 = Counter()
        H_esc = Counter()
        C_enter = Counter()
        np_c = ne_c = 0
        in_probe = True
        while np_c < max_p and ne_c < max_e:
            if in_probe:
                v = rng.randrange(q)
                y = step(v, 0, "P")
                np_c += 1
                if H0[(v, y)] < cap:
                    H0[(v, y)] += 1
                    y_mh = step(0, rng.randrange(q), "MH")
                    if C_enter[y_mh] < camp_thresh:
                        C_enter[y_mh] += 1
                        in_probe = True
                    else:
                        in_probe = False
                else:
                    in_probe = True
            else:
                v = rng.randrange(q)
                xi = rng.choice(E)
                y_e = step(v, xi, "E")
                ne_c += 1
                if C_enter[y_e] < camp_thresh:
                    C_enter[y_e] += 1
                    in_probe = True
                elif H_esc[(v, xi, y_e)] < cap:
                    H_esc[(v, xi, y_e)] += 1
                    y_eh = step(xi, rng.randrange(q), "EH")
                    if C_enter[y_eh] < camp_thresh:
                        C_enter[y_eh] += 1
                        in_probe = True
                    else:
                        in_probe = False
                else:
                    in_probe = False

        wt = tuple(word)
        f3, _ = greedy_max_count(wt, 3)
        f4, _ = greedy_max_count(wt, 4)
        return f3, f4, fdiv(f3, max(1, f4))

    # 4C. Live 2-level Escape-Anchor replay on (3:1, 4, 5) against packed hash.
    def replay_escape_3145(q, cap, camp_thresh, max_p, max_e, seed=99):
        Delta = iroot_floor(q, 3)
        s = iroot_floor(q * q, 3)
        E = list(range(1, 1 + s))
        rng = random.Random(seed)
        H1_m, H2_m = Counter(), Counter()
        H1_e, H2_e = Counter(), Counter()
        C_enter = Counter()
        word = []
        np_c = ne_c = 0
        in_probe = True

        def bob_hash(x1, x2, x3):
            return (x1 % Delta) + (x2 % Delta) * Delta + (x3 % Delta) * Delta * Delta

        while np_c < max_p and ne_c < max_e:
            if in_probe:
                v1, v2 = rng.randrange(q), rng.randrange(q)
                y = bob_hash(v1, v2, 0)
                word.extend((v1, v2, 0, y))
                np_c += 1
                if H1_m[(v2, y)] < cap:
                    H1_m[(v2, y)] += 1
                    r1 = rng.randrange(q)
                    ym = bob_hash(0, 0, r1)
                    word.extend((0, 0, r1, ym))
                    if C_enter[ym] < camp_thresh:
                        C_enter[ym] += 1
                        in_probe = True
                    else:
                        in_probe = False
                elif H2_m[(v1, v2, y)] < cap:
                    H2_m[(v1, v2, y)] += 1
                    r1, r2 = rng.randrange(q), rng.randrange(q)
                    ym = bob_hash(0, r1, r2)
                    word.extend((0, r1, r2, ym))
                    if C_enter[ym] < camp_thresh:
                        C_enter[ym] += 1
                        in_probe = True
                    else:
                        in_probe = False
                else:
                    in_probe = True
            else:
                v1, v2, xi = rng.randrange(q), rng.randrange(q), rng.choice(E)
                ye = bob_hash(v1, v2, xi)
                word.extend((v1, v2, xi, ye))
                ne_c += 1
                if C_enter[ye] < camp_thresh:
                    C_enter[ye] += 1
                    in_probe = True
                elif H1_e[(v2, xi, ye)] < cap:
                    H1_e[(v2, xi, ye)] += 1
                    r1 = rng.randrange(q)
                    yeh = bob_hash(xi, xi, r1)
                    word.extend((xi, xi, r1, yeh))
                    if C_enter[yeh] < camp_thresh:
                        C_enter[yeh] += 1
                        in_probe = True
                    else:
                        in_probe = False
                elif H2_e[(v1, v2, xi, ye)] < cap:
                    H2_e[(v1, v2, xi, ye)] += 1
                    r1, r2 = rng.randrange(q), rng.randrange(q)
                    yeh = bob_hash(xi, r1, r2)
                    word.extend((xi, r1, r2, yeh))
                    if C_enter[yeh] < camp_thresh:
                        C_enter[yeh] += 1
                        in_probe = True
                    else:
                        in_probe = False
                else:
                    in_probe = False

        wt = tuple(word)
        f4, _ = greedy_max_count(wt, 4)
        f5, _ = greedy_max_count(wt, 5)
        return f4, f5, fdiv(f4, max(1, f5))

    _, _, r_abc = replay_escape_2134(49, 4, 98, 4802, 686, "steps_ABC_adv")
    _, _, r_ph = replay_escape_2134(36, 4, 72, 2592, 432, "packed_hash")
    _, _, r_4c = replay_escape_2134(49, 4, 98, 4802, 686, "4cand")
    _, _, r_fm = replay_escape_2134(25, 4, 50, 1250, 250, "full_minimax")
    _, _, r_3145 = replay_escape_3145(8, 2, 128, 1024, 256)
    assert r_abc >= Fraction(10, 1), r_abc
    assert r_ph >= Fraction(4, 1), r_ph
    assert r_4c > Fraction(3, 1), r_4c
    assert r_fm >= Fraction(5, 2), r_fm
    assert r_3145 >= Fraction(5, 2), r_3145
    checks += 5
    print(
        f"[Check 4] Section 4, Theorem 4.2(2) (Escape-Anchor) PASSED: {checks} exact checks; "
        f"live (2:1,3,4) steps_ABC={r_abc}, packed={r_ph}, 4cand={r_4c}, full_minimax={r_fm}; (3:1,4,5) packed={r_3145}"
    )
    return checks


# ==============================================================================
# Check 5: High-Range Exact Rational Stress Trials
# ==============================================================================

def check_5_high_range():
    checks = 0
    for kappa, d, rB in ((7, 50, 23), (7, 50, 50)):
        rA = (kappa + 1) * d
        L = rA + rB
        theta = Fraction((kappa + 1) * d - rB, d)
        assert theta > 0
        c0 = c1 = eps = Fraction(1, 40 * d * L)
        cA = Fraction(1, 160 * d * L)
        tot_h1 = (
            (8 * L + 2) * c0
            + (Fraction(d * rA, 2) + 2 * rA) * c1
            + (Fraction(10, 3) * rA + Fraction(10, 3) * rB + Fraction(40, 3) * L) * cA
            + (6 * L + 1 + rA + Fraction(d * rA, 2) + d * rB + 6 * d * L) * eps
        )
        assert tot_h1 <= Fraction(229, 480) < Fraction(1, 2)
        checks += 1

    rA = 50
    q = 10 ** 12
    s = iroot_floor(q ** (rA - 1), rA)
    assert 1 <= s <= q - 1 and (2 * s) ** rA > q ** (rA - 1)
    c0 = c1 = c2 = Fraction(1, 8 * rA * rA)
    cA = Fraction(1, 960 * rA * rA)
    eps = Fraction(1, 200 * rA * rA)
    tot_h2 = (
        8 * (rA - 1) * c0
        + rA * (rA - 1) * c1
        + 2 * c2
        + (Fraction(40, 9) * rA * rA + 282 * rA + Fraction(328, 9)) * cA
        + (25 * rA * rA - 5 * rA - 4) * eps
    )
    assert tot_h2 < Fraction(3, 4)
    checks += 2
    print(
        f"[Check 5] High-Range Exact Rational Trials PASSED: {checks} checks "
        f"(d=50 tot={tot_h1}, rA=50 s={s} tot={tot_h2})"
    )
    return checks


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled (do not pass -O).")
    n0 = check_0_ast_audit()
    n1 = check_1_section_2()
    n2 = check_2_section_3()
    n3 = check_3_echo_harvest()
    n4 = check_4_escape_anchor()
    n5 = check_5_high_range()
    print(f"\nALL CHECKS PASSED: AST={n0} nodes, total exact checks={n1 + n2 + n3 + n4 + n5}")


if __name__ == "__main__":
    main()
