#!/usr/bin/env python3
"""Pure-stdlib, ZERO-FLOAT, exact integer/rational verifier for the (2, 4, 5)
upper-bound certificates:
    gamma_bar(2, 4, 5) <= beta_den / beta_num < 2
    W_b^t(2, 4, 5) <= (beta_den / beta_num) * b + C_const  (all b >= 1, both starters t in {A, B}).

Supports both certificate formats:
  - "linear_in_q_K3_v1": K = 3 simplex cover with linear-in-q potentials (24 canonical potentials,
    13,760 word-transitions, zero vertex enumeration).
  - "farkas_polytope_cover_v1": general homogeneous polytope covers ("P8", "P12", or "binary_tree")
    with exact nonnegative integer Farkas multipliers (27,520 word-transitions on P8).

By default, verifies all four deposited certificates in ./certs/:
  1. cert_245_K3_linq_505.json  -- gamma_bar <= 200/101 (~1.980198), C_const = 474,446
  2. cert_245_K3_linq_510.json  -- gamma_bar <= 100/51  (~1.960784), C_const = 2,002,380
  3. cert_245_K3_linq_5125.json -- gamma_bar <= 80/41   (~1.951220), C_const = 9,182,956
  4. cert_245_P8_515_tight.json -- gamma_bar <= 200/103 (~1.941748), C_const = 144,109,713

Run with:
    python3 -B verify_245_upper.py [cert1.json cert2.json ...]

Zero third-party imports; zero floating-point arithmetic in any acceptance check
(100% exact int and fractions.Fraction).
"""
from __future__ import annotations

import collections
from fractions import Fraction
import json
from pathlib import Path
import sys
import time

DEFAULT_CERTS = (
    "cert_245_K3_linq_505.json",
    "cert_245_K3_linq_510.json",
    "cert_245_K3_linq_5125.json",
    "cert_245_P8_515_tight.json",
)


def assert_int(v: object) -> None:
    assert isinstance(v, int) and not isinstance(v, bool), f"Expected exact int, got {type(v)}"


def ceil_frac(fr: Fraction) -> int:
    return (fr.numerator + fr.denominator - 1) // fr.denominator


def factorial_int(n: int) -> int:
    out = 1
    for k in range(2, n + 1):
        out *= k
    return out


def prune_state(suf, am, aL, m: int, L: int):
    lm = []
    for wt, ag in am:
        for k in range(ag + 1, m):
            if len(suf) >= k and wt[:k] == suf[-k:]:
                lm.append((wt, ag))
                break
    lm.sort()
    lL = []
    for pt, ag in aL:
        for k in range(ag + 1, L):
            if len(suf) >= k and pt[:k] == suf[-k:]:
                lL.append((pt, ag))
                break
    lL.sort()
    return (suf, tuple(lm), tuple(lL))


def step_unpruned(st, bit: int, m: int, L: int):
    need = L - 1
    suf, am, aL = st
    ns = suf + (bit,)
    nam = {wt: ag + 1 for wt, ag in am if ag + 1 < m}
    im = None
    if len(ns) >= m and ns[-m:] not in nam:
        wt = ns[-m:]
        nam[wt] = 0
        v = 0
        for b in wt:
            v = (v << 1) | b
        im = v
    naL = {pt: ag + 1 for pt, ag in aL if ag + 1 < L}
    iL = None
    if len(ns) >= L and ns[-L:] not in naL:
        pt = ns[-L:]
        naL[pt] = 0
        v = 0
        for b in pt:
            v = (v << 1) | b
        iL = v
    return (ns[-need:], tuple(sorted(nam.items())), tuple(sorted(naL.items()))), im, iL


def build_and_verify_transducer(m: int, L: int):
    s0 = ((), (), ())
    states = {s0: 0}
    idx_to_st = [s0]
    queue = collections.deque([s0])
    ply_trans = []
    while queue:
        st = queue.popleft()
        row = []
        for b in (0, 1):
            raw_nst, im, iL = step_unpruned(st, b, m, L)
            nst = prune_state(raw_nst[0], raw_nst[1], raw_nst[2], m, L)
            if nst not in states:
                states[nst] = len(states)
                idx_to_st.append(nst)
                queue.append(nst)
            row.append((states[nst], im, iL))
        ply_trans.append(row)

    # Check 1: Exact bisimulation from unpruned S_raw(2, 4, 5)
    raw_seen = {s0}
    raw_q = collections.deque([s0])
    raw_edges = 0
    while raw_q:
        u = raw_q.popleft()
        pu = prune_state(u[0], u[1], u[2], m, L)
        assert pu in states
        pid = states[pu]
        for b in (0, 1):
            u2, im_raw, iL_raw = step_unpruned(u, b, m, L)
            pid2_exp, im_p, iL_p = ply_trans[pid][b]
            assert im_raw == im_p and iL_raw == iL_p
            pu2 = prune_state(u2[0], u2[1], u2[2], m, L)
            assert pu2 in states and states[pu2] == pid2_exp
            raw_edges += 1
            if u2 not in raw_seen:
                raw_seen.add(u2)
                raw_q.append(u2)

    # Check 2: Exact bit-complement involution automorphism
    nS = len(states)
    w_mask = (1 << m) - 1
    p_mask = (1 << L) - 1
    comp_s = [0] * nS
    for sid, (suf, am, aL) in enumerate(idx_to_st):
        csuf = tuple(1 - b for b in suf)
        cam = tuple(sorted((tuple(1 - b for b in wt), ag) for wt, ag in am))
        caL = tuple(sorted((tuple(1 - b for b in pt), ag) for pt, ag in aL))
        cst = (csuf, cam, caL)
        assert cst in states
        comp_s[sid] = states[cst]
    for s in range(nS):
        cs = comp_s[s]
        assert comp_s[cs] == s
        for b in (0, 1):
            ns, im, iL = ply_trans[s][b]
            cns, cim, ciL = ply_trans[cs][1 - b]
            assert cns == comp_s[ns]
            assert cim == (None if im is None else (im ^ w_mask))
            assert ciL == (None if iL is None else (iL ^ p_mask))

    # Precompute 2-ply round transitions
    round_trans = []
    for s in range(nS):
        rs = []
        for x in (0, 1):
            s1, im1, iL1 = ply_trans[s][x]
            rx = []
            for y in (0, 1):
                s2, im2, iL2 = ply_trans[s1][y]
                ims = [u for u in (im1, im2) if u is not None]
                iLs = [u for u in (iL1, iL2) if u is not None]
                rx.append((s2, ims, iLs))
            rs.append(rx)
        round_trans.append(rs)

    print(
        f"[PASS] Check 1 (Unpruned Bisimulation): |S_raw|={len(raw_seen)} "
        f"({raw_edges} edges) bisimilar to |S|={nS}."
    )
    print(f"[PASS] Check 2 (Complement Automorphism): exact involution on all {2 * nS} ply edges.")
    return nS, ply_trans, round_trans, comp_s


def verify_hoeffding_secant(
    m: int,
    L: int,
    beta_num: int,
    beta_den: int,
    delta_exact: Fraction,
    H_exact: Fraction,
    nS: int,
    ply_trans,
) -> tuple[Fraction, int, Fraction, Fraction, int]:
    """Check 5: Tightened Hoeffding-Secant O(1) finite-quota bound for both starters."""
    beta0_exact = Fraction(beta_num, beta_den)
    gamma_upper = Fraction(beta_den, beta_num)

    # Starter-B opening bit 0 enters S(2, 4, 5) with zero match emissions
    s_b_init, im_b0, iL_b0 = ply_trans[0][0]
    assert 0 <= s_b_init < nS and im_b0 is None and iL_b0 is None

    # Block length B = ceil(2H / delta)
    B_block = max(1, ceil_frac((2 * H_exact) / delta_exact))
    mu0_exact = B_block * delta_exact - H_exact
    assert mu0_exact >= Fraction(1, 2) * B_block * delta_exact and mu0_exact > 0

    # Exact deterministic per-block count range Delta_e D(w) in [-L_minus, L_plus]
    L_minus = (2 * B_block + L - 1) // L
    L_plus = beta0_exact * ((2 * B_block + m - 1) // m)
    W_range = L_minus + L_plus
    assert mu0_exact < L_minus

    # Affine secant + Hoeffding's Lemma at eta = 8 * mu0 / W_range^2 => E[Z_{e+1}/Z_e | F_e] <= 1
    eta_exact = (8 * mu0_exact) / (W_range * W_range)
    assert -eta_exact * mu0_exact + (eta_exact * eta_exact * W_range * W_range) / 8 == 0

    # Exact pure-integer proof that e^{278/100} > 16 = Z_0 via e > sum_{k=0}^9 1/k!
    e_lo = sum(Fraction(1, factorial_int(k)) for k in range(10))
    assert (e_lo.numerator ** 278) > (16 ** 100) * (e_lo.denominator ** 278)
    c_ln = Fraction(278, 100)

    # Partial-block bound: <= 2B - 1 plies before n^*(b) add at most ceil((2B - 1)/m)
    partial_inc = (2 * B_block - 1 + m - 1) // m
    slack_case1 = gamma_upper * (c_ln / eta_exact)
    slack_case2 = gamma_upper * (c_ln / eta_exact - 1) + partial_inc
    C_req = max(slack_case1, slack_case2) + 1
    C_const_int = ceil_frac(C_req)
    assert C_const_int - 1 >= slack_case1 and C_const_int - 1 >= slack_case2
    return gamma_upper, B_block, W_range, eta_exact, C_const_int


def verify_cover_P8(cells) -> None:
    """Verify exact mathematical coverage of Delta_16 by P8 (4 rep cells + 4 complements)."""
    W1 = {0, 1, 2, 4, 8, 3}
    W2 = {15 - w for w in W1}
    W3a = {5, 10}
    W3b = {6, 9}
    W3 = W3a | W3b
    assert len(W1) == 6 and len(W2) == 6 and len(W3a) == 2 and len(W3b) == 2
    assert (W1 | W2 | W3) == set(range(16))
    assert W1.isdisjoint(W2) and W1.isdisjoint(W3) and W2.isdisjoint(W3)
    assert W3a == {15 - w for w in W3a} and W3b == {15 - w for w in W3b}

    def ind(S):
        return [1 if w in S else 0 for w in range(16)]

    def sub(u, v):
        return [u[i] - v[i] for i in range(16)]

    z1, z2, z3, z3a, z3b = ind(W1), ind(W2), ind(W3), ind(W3a), ind(W3b)
    expected = {
        "C_123": [sub(z1, z2), sub(z2, z3)],
        "C_132": [sub(z1, z3), sub(z3, z2)],
        "C_3a12": [sub(z3, z1), sub(z1, z2), sub(z3a, z3b)],
        "C_3b12": [sub(z3, z1), sub(z1, z2), sub(z3b, z3a)],
    }
    assert len(cells) == 4
    seen = set()
    for cell in cells:
        nm = cell["name"]
        assert nm in expected and nm not in seen
        seen.add(nm)
        assert cell["A_int"] == expected[nm], f"P8 cell {nm} matrix mismatch"
    assert seen == set(expected.keys())
    print("[PASS] Check 3a (Exact Simplex Cover P8): 4 rep cells (+ 4 complements = 8 cells) exhaustively cover Delta_16.")


def verify_cover_P12(cells) -> None:
    """Verify exact mathematical coverage of Delta_16 by P12 (6 rep cells + 6 complements)."""
    W1 = {0, 1, 2, 4, 8, 3}
    W2 = {15 - w for w in W1}
    W3a = {5, 10}
    W3b = {6, 9}
    W3 = W3a | W3b
    assert len(W1) == 6 and len(W2) == 6 and len(W3a) == 2 and len(W3b) == 2
    assert (W1 | W2 | W3) == set(range(16))
    assert W1.isdisjoint(W2) and W1.isdisjoint(W3) and W2.isdisjoint(W3)
    assert W3a == {15 - w for w in W3a} and W3b == {15 - w for w in W3b}

    def ind(S):
        return [1 if w in S else 0 for w in range(16)]

    def lin(a, u, b, v, c=0, w=None):
        if w is None:
            return [a * u[i] + b * v[i] for i in range(16)]
        return [a * u[i] + b * v[i] + c * w[i] for i in range(16)]

    z1, z2, z3, z3a, z3b = ind(W1), ind(W2), ind(W3), ind(W3a), ind(W3b)
    expected = {
        "C_1dom": [lin(1, z1, -1, z2, -1, z3)],
        "C_123mix": [lin(1, z1, -1, z2), lin(1, z2, -1, z3), lin(1, z2, 1, z3, -1, z1)],
        "C_13a2mix": [lin(1, z1, -1, z3), lin(1, z3, -1, z2), lin(1, z2, 1, z3, -1, z1), lin(1, z3a, -1, z3b)],
        "C_13b2mix": [lin(1, z1, -1, z3), lin(1, z3, -1, z2), lin(1, z2, 1, z3, -1, z1), lin(1, z3b, -1, z3a)],
        "C_3a12": [lin(1, z3, -1, z1), lin(1, z1, -1, z2), lin(1, z3a, -1, z3b)],
        "C_3b12": [lin(1, z3, -1, z1), lin(1, z1, -1, z2), lin(1, z3b, -1, z3a)],
    }
    assert len(cells) == 6
    seen = set()
    for cell in cells:
        nm = cell["name"]
        assert nm in expected and nm not in seen
        seen.add(nm)
        assert cell["A_int"] == expected[nm], f"P12 cell {nm} matrix mismatch"
    assert seen == set(expected.keys())
    print("[PASS] Check 3a (Exact Simplex Cover P12): 6 rep cells (+ 6 complements = 12 cells) exhaustively cover Delta_16.")


def verify_cover_binary_tree(cert) -> None:
    """Verify exact mathematical coverage of Delta_16 by an antisymmetric root plus exact binary splits."""
    h_root = cert["h_root"]
    assert isinstance(h_root, list) and len(h_root) == 16
    for w in range(16):
        assert_int(h_root[w])
    for w in range(16):
        assert h_root[15 - w] == -h_root[w], f"h_root not complement-antisymmetric at w={w}"

    splits = cert["splits"]
    assert isinstance(splits, list)
    active = {0: [tuple(h_root)]}
    used_ids = {0}
    for sp in splits:
        nid, h_vec, lid, rid = sp["nid"], sp["h"], sp["lid"], sp["rid"]
        assert_int(nid)
        assert_int(lid)
        assert_int(rid)
        assert nid in active
        assert lid != rid and lid not in used_ids and rid not in used_ids
        assert isinstance(h_vec, list) and len(h_vec) == 16
        for v in h_vec:
            assert_int(v)
        parent_rows = active.pop(nid)
        used_ids.add(lid)
        used_ids.add(rid)
        active[lid] = parent_rows + [tuple(h_vec)]
        active[rid] = parent_rows + [tuple(-v for v in h_vec)]

    cells = cert["cells"]
    assert len(cells) == len(active)
    matched = set()
    for cell in cells:
        lid = cell["leaf_id"]
        assert_int(lid)
        assert lid in active and lid not in matched
        matched.add(lid)
        A_tuples = [tuple(row) for row in cell["A_int"]]
        active_set = set(active[lid])
        assert len(A_tuples) >= 1
        for r in A_tuples:
            assert r in active_set
    assert matched == set(active.keys())
    print(
        f"[PASS] Check 3a (Exact Binary-Tree Cover): antisymmetric h_root + {len(splits)} splits "
        f"-> {len(cells)} half-leaves ({2 * len(cells)} total cells) exhaustively cover Delta_16."
    )


def verify_linear_k3(cert, json_path: Path, nS: int, ply_trans, round_trans, comp_s) -> None:
    t0 = time.time()
    for key in ("m", "L", "beta_num", "beta_den", "D_M", "D_p", "D_V"):
        assert_int(cert[key])
    m, L = cert["m"], cert["L"]
    assert m == 4 and L == 5
    beta_num, beta_den = cert["beta_num"], cert["beta_den"]
    D_M, D_p, D_V = cert["D_M"], cert["D_p"], cert["D_V"]
    assert beta_num > 0 and beta_den > 0 and 2 * beta_num > beta_den
    assert D_M > 0 and D_p > 0 and D_V > 0

    W1, W2, W3 = cert["W1"], cert["W2"], cert["W3"]
    M_int = cert["M_int"]
    pB1_int, pB3_int = cert["pB1_int"], cert["pB3_int"]
    V1_int, V3_int = cert["V1_int"], cert["V3_int"]

    # Check 3: Partition & symmetries
    assert len(W1) + len(W2) + len(W3) == 16
    assert set(W1) | set(W2) | set(W3) == set(range(16))
    assert set(W2) == {15 - w for w in W1}
    assert set(W3) == {15 - w for w in W3}

    assert len(M_int) == 16
    for w in range(16):
        assert len(M_int[w]) == 32
        rsum = 0
        for p in range(32):
            val = M_int[w][p]
            assert_int(val)
            assert val >= 0
            assert M_int[15 - w][31 - p] == val
            rsum += val
        assert rsum == D_M

    assert len(pB1_int) == nS and len(pB3_int) == nS
    for s in range(nS):
        for x in (0, 1):
            v1, v3 = pB1_int[s][x], pB3_int[s][x]
            assert_int(v1)
            assert_int(v3)
            assert 0 <= v1 <= D_p and 0 <= v3 <= D_p
        cs = comp_s[s]
        assert pB3_int[cs][0] == D_p - pB3_int[s][1]
        assert pB3_int[cs][1] == D_p - pB3_int[s][0]

    assert len(V1_int) == 16 and len(V3_int) == 16
    for w in range(16):
        assert len(V1_int[w]) == nS and len(V3_int[w]) == nS
        for s in range(nS):
            assert_int(V1_int[w][s])
            assert_int(V3_int[w][s])
            assert V3_int[15 - w][comp_s[s]] == V3_int[w][s], "V3_int not complement-symmetric"
    print(f"[PASS] Check 3 (K=3 Partition & Symmetries): {len(W1)}+{len(W2)}+{len(W3)}=16, M_int/pB/V3 exact sym.")

    # Check 4: Exact linear-in-q prefix-average Bellman verification (zero vertex enumeration)
    scale_V = beta_den * D_M
    denom_g = beta_den * D_M * D_p * D_V
    denom_total = 6 * denom_g

    def check_cell(label: str, Wk, Wa, Wb, V_mat, pB_int):
        max_osc = max(max(V_mat[w]) - min(V_mat[w]) for w in range(16))
        min_6lhs = None
        n_word_checks = 0
        for s in range(nS):
            for x in (0, 1):
                P1 = pB_int[s][x]
                P0 = D_p - P1
                s20, ims0, iLs0 = round_trans[s][x][0]
                s21, ims1, iLs1 = round_trans[s][x][1]
                G_vec = [0] * 16
                for w in range(16):
                    r0_B = sum(M_int[w][p] for p in iLs0)
                    r0_A = sum(1 for u in ims0 if u == w)
                    r0_num = beta_den * r0_B - beta_num * D_M * r0_A

                    r1_B = sum(M_int[w][p] for p in iLs1)
                    r1_A = sum(1 for u in ims1 if u == w)
                    r1_num = beta_den * r1_B - beta_num * D_M * r1_A

                    Vw = V_mat[w]
                    G_vec[w] = (
                        D_V * (P0 * r0_num + P1 * r1_num)
                        + scale_V * (P0 * Vw[s20] + P1 * Vw[s21] - D_p * Vw[s])
                    )
                    n_word_checks += 1
                mk = min(G_vec[w] for w in Wk)
                ma = min(G_vec[w] for w in Wa)
                mb = min(G_vec[w] for w in Wb)
                val6 = min(6 * mk, 3 * (mk + ma), 3 * (mk + mb), 2 * (mk + ma + mb))
                if min_6lhs is None or val6 < min_6lhs:
                    min_6lhs = val6
        assert min_6lhs is not None and min_6lhs > 0, f"Cell {label} failed: min_6lhs={min_6lhs}"
        d_f = Fraction(min_6lhs, denom_total)
        H_f = Fraction(max_osc, D_V)
        print(
            f"[PASS] Check 4 ({label}): ALL {n_word_checks:,} word-transitions > 0 in pure int; "
            f"delta = {d_f}, H = {H_f}."
        )
        return min_6lhs, max_osc, n_word_checks

    min1, osc1, c1 = check_cell("Cell C1 (and C2=~C1)", W1, W2, W3, V1_int, pB1_int)
    min3, osc3, c3 = check_cell("Cell C3 (self-sym)", W3, W1, W2, V3_int, pB3_int)

    delta_exact = Fraction(min(min1, min3), denom_total)
    H_exact = Fraction(max(osc1, osc3), D_V)
    gamma_upper, B_block, W_range, eta_exact, C_const_int = verify_hoeffding_secant(
        m, L, beta_num, beta_den, delta_exact, H_exact, nS, ply_trans
    )

    print(
        f"[PASS] Check 5 ({json_path.name}, K=3 lin-q, {time.time() - t0:.2f}s): "
        f"{c1 + c3:,} checks, gamma_bar(2,4,5) <= {gamma_upper} (~{float(gamma_upper):.6f}), "
        f"delta={delta_exact}, H={H_exact}, B={B_block:,}, "
        f"W_b^t <= ({gamma_upper})*b + {C_const_int:,}."
    )


def verify_farkas_cover(cert, json_path: Path, nS: int, ply_trans, round_trans) -> None:
    t0 = time.time()
    for key in ("m", "L", "beta_num", "beta_den", "D_M", "D_p", "D_V", "D_mu"):
        assert_int(cert[key])
    m, L = cert["m"], cert["L"]
    assert m == 4 and L == 5
    beta_num, beta_den = cert["beta_num"], cert["beta_den"]
    D_M, D_p, D_V, D_mu = cert["D_M"], cert["D_p"], cert["D_V"], cert["D_mu"]
    assert beta_num > 0 and beta_den > 0 and 2 * beta_num > beta_den
    assert D_M > 0 and D_p > 0 and D_V > 0 and D_mu > 0

    cover_type = cert["cover_type"]
    cells = cert["cells"]
    if cover_type == "P8":
        verify_cover_P8(cells)
    elif cover_type == "P12":
        verify_cover_P12(cells)
    elif cover_type == "binary_tree":
        verify_cover_binary_tree(cert)
    else:
        raise AssertionError(f"Unsupported cover_type: {cover_type}")

    M_int = cert["M_int"]
    assert len(M_int) == 16
    for w in range(16):
        assert len(M_int[w]) == 32
        rsum = 0
        for p in range(32):
            val = M_int[w][p]
            assert_int(val)
            assert val >= 0
            assert M_int[15 - w][31 - p] == val
            rsum += val
        assert rsum == D_M
    print("[PASS] Check 3b (Matrix M_int): 16x32 nonnegative, row-sum == D_M, exact complement-symmetric.")

    scale_V = beta_den * D_M
    denom_g = beta_den * D_M * D_p * D_V
    denom_total = D_mu * denom_g

    global_min_slack = None
    global_max_osc = 0
    total_word_checks = 0

    for ci, cell in enumerate(cells):
        A_int = cell["A_int"]
        pB_int = cell["pB_int"]
        V_int = cell["V_int"]
        mu_int = cell["mu_int"]
        r_k = len(A_int)
        assert r_k >= 1
        for row in A_int:
            assert len(row) == 16
            for v in row:
                assert_int(v)
        assert len(pB_int) == nS
        for s in range(nS):
            assert len(pB_int[s]) == 2
            for x in (0, 1):
                assert_int(pB_int[s][x])
                assert 0 <= pB_int[s][x] <= D_p
        assert len(V_int) == 16
        for w in range(16):
            assert len(V_int[w]) == nS
            for s in range(nS):
                assert_int(V_int[w][s])
        assert len(mu_int) == nS
        for s in range(nS):
            assert len(mu_int[s]) == 2
            for x in (0, 1):
                assert len(mu_int[s][x]) == r_k
                for i in range(r_k):
                    assert_int(mu_int[s][x][i])
                    assert mu_int[s][x][i] >= 0

        cell_osc = max(max(V_int[w]) - min(V_int[w]) for w in range(16))
        if cell_osc > global_max_osc:
            global_max_osc = cell_osc

        cell_min = None
        for s in range(nS):
            for x in (0, 1):
                P1 = pB_int[s][x]
                P0 = D_p - P1
                s20, ims0, iLs0 = round_trans[s][x][0]
                s21, ims1, iLs1 = round_trans[s][x][1]
                mu_sx = mu_int[s][x]
                for w in range(16):
                    r0_B = sum(M_int[w][p] for p in iLs0)
                    r0_A = sum(1 for u in ims0 if u == w)
                    r0_num = beta_den * r0_B - beta_num * D_M * r0_A

                    r1_B = sum(M_int[w][p] for p in iLs1)
                    r1_A = sum(1 for u in ims1 if u == w)
                    r1_num = beta_den * r1_B - beta_num * D_M * r1_A

                    Vw = V_int[w]
                    G_w = (
                        D_V * (P0 * r0_num + P1 * r1_num)
                        + scale_V * (P0 * Vw[s20] + P1 * Vw[s21] - D_p * Vw[s])
                    )
                    farkas_sum = 0
                    for i in range(r_k):
                        aiw = A_int[i][w]
                        if aiw != 0:
                            farkas_sum += mu_sx[i] * aiw
                    slack_w = D_mu * G_w - denom_g * farkas_sum
                    if cell_min is None or slack_w < cell_min:
                        cell_min = slack_w
                    total_word_checks += 1
        assert cell_min is not None and cell_min > 0, (
            f"Cell {cell.get('name', ci)} failed pure-int Farkas check: min_slack={cell_min}"
        )
        if global_min_slack is None or cell_min < global_min_slack:
            global_min_slack = cell_min

    assert global_min_slack is not None
    delta_exact = Fraction(global_min_slack, denom_total)
    H_exact = Fraction(global_max_osc, D_V)
    print(
        f"[PASS] Check 4 (Pure-Int Farkas Bellman): ALL {total_word_checks:,} word-transitions "
        f"across {len(cells)} rep cells ({2 * len(cells)} total) > 0; delta = {delta_exact}, H = {H_exact}."
    )

    gamma_upper, B_block, W_range, eta_exact, C_const_int = verify_hoeffding_secant(
        m, L, beta_num, beta_den, delta_exact, H_exact, nS, ply_trans
    )

    print(
        f"[PASS] Check 5 ({json_path.name}, {cover_type} Farkas, {time.time() - t0:.2f}s): "
        f"{total_word_checks:,} checks, gamma_bar(2,4,5) <= {gamma_upper} (~{float(gamma_upper):.6f}), "
        f"delta={delta_exact}, H={H_exact}, B={B_block:,}, "
        f"W_b^t <= ({gamma_upper})*b + {C_const_int:,}."
    )


def verify_certificate(json_path: Path, transducer) -> None:
    nS, ply_trans, round_trans, comp_s = transducer
    with json_path.open("r", encoding="utf-8") as f:
        cert = json.load(f)
    fmt = cert.get("format")
    print(f"\n--- Verifying {json_path.name} ({fmt}) ---")
    if fmt == "linear_in_q_K3_v1":
        verify_linear_k3(cert, json_path, nS, ply_trans, round_trans, comp_s)
    elif fmt == "farkas_polytope_cover_v1":
        verify_farkas_cover(cert, json_path, nS, ply_trans, round_trans)
    else:
        raise AssertionError(f"Unsupported certificate format: {fmt}")


def main(argv: list[str]) -> int:
    t0 = time.time()
    certs_dir = Path(__file__).resolve().parent / "certs"
    if len(argv) > 1:
        paths = [Path(arg) for arg in argv[1:]]
    else:
        paths = [certs_dir / name for name in DEFAULT_CERTS]

    transducer = build_and_verify_transducer(4, 5)
    for path in paths:
        verify_certificate(path, transducer)

    print(
        f"\nALL {len(paths)} (2, 4, 5) UPPER-BOUND CERTIFICATES VERIFIED IN PURE INT/FRACTION "
        f"({time.time() - t0:.2f}s)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
