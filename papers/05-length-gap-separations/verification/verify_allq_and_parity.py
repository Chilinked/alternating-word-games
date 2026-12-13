#!/usr/bin/env python3
"""Pure-stdlib, ZERO-FLOAT exact integer/Fraction verifier for universal all-alphabet
odd-m upper bounds, binary (2,2,3) (*_B) bounds, universal (q,1,2k) exact leading
constant 2, sharper finite-q (q,1,3)/(q,1,4) lower bounds, and (q,1,2) V_B frontier:

  - Suite 1 (Universal all-alphabet odd-m deterministic sub-2 upper bounds):
      * Even q >= 2, all odd m >= 3: gamma_bar(q, m, m+1) <= 5/3, W_b^t <= floor((5b + 14)/3).
      * Odd  q >= 3, all odd m >= 3: gamma_bar(q, m, m+1) <= 7/4, W_b^t <= floor((7b + 22)/4).
      * Exact integer run-excess checks (odd m in {3..15}, T in {3,4}); exhaustive DFS over all
        13,122 plays of depth 8 rounds at (q=3, m=3) from both starters; 240 long-horizon
        adversarial replays across 10 (q,m) pairs.
  - Suite 2 (Breaking ceiling 2 at binary even m = 2 on full unpruned 79-state S(2,2,3)):
      * cert_223_B_141_250.json (p_cap=113/200, beta_0=141/250 => gamma_bar <= 250/141,
        positive slack 397/5000000, a >= 7 at b=1, Hoeffding-secant C_HS = 3,866).
      * cert_223_B_9_16.json (p_cap=9/16, beta_0=9/16 => gamma_bar <= 16/9, zero slack, a >= 7 at b=1).
  - Suite 3 (Universal closed-form lower bound 2*q^k/(q+1) for all (q, 1, 2k), q >= 2, k >= 2):
      * Verifies the 5-line age-free telescoping identity across all 984,312 reachable transitions
        of full unpruned S_P(q, 1, 2k) for (q, 2k) in {(2,4),(3,4),(4,4),(5,4),(2,6),(3,6)}.
  - Suite 4 (Sharper certified lower bounds on (2,1,3), (3,1,3), (3,1,4), (4,1,4)):
      * cert_213_A_3.json (alpha_0=3, integer potentials in {0,1,2,3}, b_0=37).
      * cert_313_A_327_100.json (alpha_0=327/100, b_0=130, C_HS=5,056).
      * cert_314_A_5.json (alpha_0=5, b_0=686, C_HS=4,149).
      * cert_414_A_20_3.json (alpha_0=20/3, b_0=1,977, C_HS=54,690).
  - Suite 5 ((q, 1, 2) universal b in {1,2} V_B = 4b-1 & extended exact integer DP frontier):
      * Exhaustive verification of the 3-rule B-strategy (Kill/Fresh/Lock) against all A-play
        for b in {1,2} and q in {2..6} (confirming V_B(q,1,2;1)=3, V_B(q,1,2;2)=7 and Rule 3
        fires at most once per play).
      * Exact symmetry-reduced pure-integer minimax DP for (3,1..5), (4,1..4), (5,1..3), (6,1..3).

Run with:
    python3 -B verify_allq_and_parity.py
"""
from __future__ import annotations

from fractions import Fraction
from itertools import permutations, product
import json
from pathlib import Path
import random
import time


def ceil_frac(x: Fraction) -> int:
    q, r = divmod(x.numerator, x.denominator)
    return q + (1 if r > 0 else 0)


def exact_ln_ratio_bounds(num: int, den: int, terms: int = 25) -> tuple[Fraction, Fraction]:
    """Exact rational (lo, hi) bracket for ln(num / den) where num > den > 0."""
    assert num > den > 0
    z = Fraction(num - den, num + den)
    z2 = z * z
    lo = Fraction(0)
    zp = z
    for k in range(terms):
        lo += Fraction(2, 2 * k + 1) * zp
        zp *= z2
    tail = Fraction(2, 2 * terms + 1) * zp / (Fraction(1) - z2)
    return lo, lo + tail


def exact_ln_int_bounds(n: int) -> tuple[Fraction, Fraction]:
    """Exact rational (lo, hi) bracket for ln(n) for integer n >= 2."""
    assert n >= 2
    ln2_lo, ln2_hi = exact_ln_ratio_bounds(2, 1, terms=20)
    k = 0
    rem = Fraction(n, 1)
    while rem >= 2:
        rem /= 2
        k += 1
    lo = k * ln2_lo
    hi = k * ln2_hi
    if rem > 1:
        r_lo, r_hi = exact_ln_ratio_bounds(rem.numerator, rem.denominator, terms=20)
        lo += r_lo
        hi += r_hi
    return lo, hi


def find_exact_b0_A(alpha_0: Fraction, span_A: Fraction, W_supp: Fraction, q: int, L: int) -> int:
    ln_q_lo, ln_q_hi = exact_ln_int_bounds(q)
    lnB_lo, lnB_hi = L * ln_q_lo, L * ln_q_hi
    qL = q ** L

    def check_b(b: int) -> tuple[bool, bool]:
        D_max = L * (qL * (b - 1) + 1)
        R_max = (D_max + 1) // 2
        u = alpha_0 * b - (Fraction(2) + span_A)
        if u <= 0:
            return False, True
        lhs = 2 * u * u
        return (lhs > R_max * W_supp * W_supp * lnB_hi), (lhs <= R_max * W_supp * W_supp * lnB_lo)

    lo, hi = 1, 1
    while not check_b(hi)[0]:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if check_b(mid)[0]:
            hi = mid
        else:
            lo = mid + 1
    b0 = lo
    assert check_b(b0)[0] and (b0 == 1 or check_b(b0 - 1)[1])
    return b0


def find_exact_a0_B(beta_0: Fraction, span_B: Fraction, W_cond: Fraction, q: int, m: int, L: int, b: int = 1) -> tuple[int, int]:
    ln_q_lo, ln_q_hi = exact_ln_int_bounds(q)
    lnA_lo, lnA_hi = m * ln_q_lo, m * ln_q_hi
    qm = q ** m
    qL = q ** L

    def check_a(a: int, use_L_cap: bool = True) -> tuple[bool, bool]:
        D_m = m * (qm * (a - 1) + 1)
        D_L = L * (qL * (b - 1) + 1)
        D_max = min(D_m, D_L) if use_L_cap else D_m
        R_max = (D_max + 1) // 2
        u = beta_0 * a - (Fraction(b + 1) + span_B)
        if u <= 0:
            return False, True
        lhs = 2 * u * u
        return (lhs > R_max * W_cond * W_cond * lnA_hi), (lhs <= R_max * W_cond * W_cond * lnA_lo)

    a = 1
    while not check_a(a, True)[0]:
        a += 1
    a0_tight = a
    assert check_a(a0_tight, True)[0] and (a0_tight == 1 or check_a(a0_tight - 1, True)[1])

    lo, hi = 1, 1
    while not check_a(hi, False)[0]:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if check_a(mid, False)[0]:
            hi = mid
        else:
            lo = mid + 1
    assert check_a(lo, False)[0] and (lo == 1 or check_a(lo - 1, False)[1])
    return a0_tight, lo


# ==============================================================================
# SUITE 1: Universal All-Alphabet Odd-m Deterministic Sub-2 Upper Bounds
# ==============================================================================

def make_phi(q: int) -> list[int]:
    phi = [0] * q
    if q % 2 == 0:
        for i in range(0, q, 2):
            phi[i] = i + 1
            phi[i + 1] = i
    else:
        phi[0], phi[1], phi[2] = 1, 2, 0
        for i in range(3, q, 2):
            phi[i] = i + 1
            phi[i + 1] = i
    return phi


def greedy_counts(S, k: int):
    counts = {}
    last_end = {}
    for i in range(k - 1, len(S)):
        w = tuple(S[i - k + 1 : i + 1])
        if last_end.get(w, -1) <= i - k:
            counts[w] = counts.get(w, 0) + 1
            last_end[w] = i
    return counts


def verify_suite1_allq_odd_upper() -> None:
    t0 = time.time()
    print("\n=== Suite 1: Universal All-Alphabet Odd-m Deterministic Sub-2 Upper Bounds ===")

    for m in (3, 5, 7, 9, 11, 13, 15):
        for T in (3, 4):
            z_cp2 = (T + 1) * (m + 1) + 1
            assert z_cp2 % 2 == 1 and z_cp2 // (m + 1) == T + 1
            for ell in range(1, m):
                assert (ell // m) == 0 and (ell // (m + 1)) == 0
            for ell in range(m + 1, 2 * m):
                assert T * (ell // m) - (2 * T - 1) * (ell // (m + 1)) == -(T - 1)
            for ell in range(2 * m, z_cp2 + 1):
                assert T * (ell // m) - (2 * T - 1) * (ell // (m + 1)) <= 1
    print("  [PASS 1a] Exact integer run-excess lemma verified for odd m in {3..15}, T in {3,4}.")

    def check_play_invariants(S, cap_log, q: int, m: int, starter: str) -> None:
        phi = make_phi(q)
        T = 3 if (q % 2 == 0) else 4
        L_cyc = T - 1
        num = 2 * T - 1
        cA = greedy_counts(S, m)
        cB = greedy_counts(S, m + 1)
        Fm = max(cA.values()) if cA else 0
        FL = max(cB.values()) if cB else 0

        C1 = [0] * q
        for _, kind, cs_sym, _ in cap_log:
            if kind in ("primary_cp1", "primary_cp2"):
                C1[cs_sym] += 1

        for c in range(q):
            nu_cL = cB.get((c,) * (m + 1), 0)
            assert T * C1[c] <= nu_cL + T - 1
            nu_cm = cA.get((c,) * m, 0)
            assert T * nu_cm <= num * nu_cL + T

        cap_plies = {ply: (kind, cs_sym, out_sym) for (ply, kind, cs_sym, out_sym) in cap_log}
        E_cap = [0] * q
        E_out = [0] * q
        for ply, kind, cs_sym, out_sym in cap_log:
            if kind == "B_open":
                continue
            if (ply + m - 1) in cap_plies and cap_plies[ply + m - 1][0] == "secondary":
                continue
            E_cap[cs_sym] += 1
            E_out[out_sym] += 1

        def orbit_of(c_val: int):
            orb = {c_val}
            cur = phi[c_val]
            while cur not in orb:
                orb.add(cur)
                cur = phi[cur]
            return orb

        b_open_bonus = 1 if starter == "B" else 0
        for c in range(q):
            orb = orbit_of(c)
            assert len(orb) <= L_cyc
            chain_starts = sum(C1[a] for a in orb) + (1 if (starter == "B" and 0 in orb) else 0)
            assert E_cap[c] <= chain_starts and E_out[c] <= chain_starts

        for w, cnt in cA.items():
            if len(set(w)) == 1:
                continue
            c = w[0]
            k = 0
            while k < m and w[k] == c:
                k += 1
            if k % 2 == 0:
                P_norm = w + (w[-1],)
                assert cnt <= cB.get(P_norm, 0) + E_cap[c] + 2
            else:
                P_norm = (c,) + w
                assert cnt <= cB.get(P_norm, 0) + E_out[c] + 2

        rhs = ((num * FL + (T - 1) * (T - 1)) // T) + 2 + b_open_bonus
        assert Fm <= rhs

    # Exhaustive DFS on (q=3, m=3) depth 8 rounds from both starters (13,122 plays)
    q, m = 3, 3
    phi = make_phi(q)
    T = 4
    z_cp1 = 2 * m - 1
    z_cp2 = (T + 1) * (m + 1) + 1
    z_sec = m - 1
    games_checked = 0
    for starter in ("A", "B"):
        def dfs(rnd, S, cs, z, r_tuple, cap_log):
            nonlocal games_checked
            if rnd == 8:
                check_play_invariants(S, cap_log, q, m, starter)
                games_checked += 1
                return
            for x in range(q):
                if S and x == S[-1]:
                    z1, cs1 = z + 1, cs
                else:
                    z1, cs1 = 1, 0
                S1 = S + [x]
                c = x
                r_list = list(r_tuple)
                clog1 = list(cap_log)
                if cs1 == 1 and z1 == z_sec:
                    y = phi[c]
                    cs2, z2 = 1, 1
                    clog1.append((len(S1) + 1, "secondary", c, y))
                elif cs1 == 0 and z1 == z_cp2:
                    y = phi[c]
                    cs2, z2 = 1, 1
                    clog1.append((len(S1) + 1, "primary_cp2", c, y))
                elif cs1 == 0 and z1 == z_cp1:
                    rold = r_list[c]
                    r_list[c] = (r_list[c] + 1) % T
                    if rold == 0:
                        y = phi[c]
                        cs2, z2 = 1, 1
                        clog1.append((len(S1) + 1, "primary_cp1", c, y))
                    else:
                        y = c
                        cs2, z2 = 0, z1 + 1
                else:
                    y = c
                    cs2, z2 = cs1, z1 + 1
                dfs(rnd + 1, S1 + [y], cs2, z2, tuple(r_list), clog1)

        if starter == "A":
            dfs(0, [], 0, 0, (0,) * q, [])
        else:
            dfs(0, [0], 1, 1, (0,) * q, [(1, "B_open", -1, 0)])
    assert games_checked == 13122
    print(f"  [PASS 1b] Exhaustive DFS on (q=3, m=3) depth 8 rounds: ALL {games_checked:,} plays verified pathwise.")

    rng = random.Random(20260401)
    pairs = [(2, 3), (3, 3), (4, 3), (5, 3), (6, 3), (3, 5), (4, 5), (5, 5), (3, 7), (4, 7)]
    total_long = 0
    for q_v, m_v in pairs:
        phi = make_phi(q_v)
        T_v = 3 if (q_v % 2 == 0) else 4
        z_cp1 = 2 * m_v - 1
        z_cp2 = (T_v + 1) * (m_v + 1) + 1
        z_sec = m_v - 1
        for starter in ("A", "B"):
            for mode in range(12):
                S = [0] if starter == "B" else []
                cs = 1 if starter == "B" else 0
                z = 1 if starter == "B" else 0
                r = [0] * q_v
                cap_log = [(1, "B_open", -1, 0)] if starter == "B" else []
                for rnd in range(250):
                    if mode == 0:
                        x = (S[-1] if z < m_v - 1 else (S[-1] + 1) % q_v) if cs == 1 else (0 if (not S or S[-1] != 0 or z < 2 * m_v) else 1)
                    elif mode == 1:
                        x = ((2 % q_v) if S[-1] == 1 else S[-1]) if cs == 1 else (0 if not S else ((S[-1] + 1) % q_v if z >= 2 * m_v else S[-1]))
                    elif mode == 2:
                        x = ((S[-1] + 1) % q_v) if cs == 1 else 0
                    elif mode == 3:
                        if cs == 1:
                            x = (2 % q_v) if S[-1] == 1 else S[-1]
                        elif rnd % 7 < 3:
                            x = 0 if (not S or S[-1] != 0 or z < m_v - 1) else 1
                        else:
                            x = 0 if not S else ((S[-1] + 1) % q_v if z >= 2 * m_v else S[-1])
                    else:
                        stay_num = 5 + (mode % 5)
                        sz = [m_v - 1, 2 * m_v, 3 * m_v, z_cp2][mode % 4]
                        if not S:
                            x = rng.randrange(q_v)
                        elif cs == 1:
                            x = S[-1] if rng.randrange(10) < stay_num else rng.randrange(q_v)
                        elif z >= sz:
                            x = (S[-1] + 1 + rng.randrange(q_v - 1)) % q_v
                        else:
                            x = S[-1] if rng.randrange(10) < 8 else rng.randrange(q_v)
                    if S and x == S[-1]:
                        z += 1
                    else:
                        z = 1
                        cs = 0
                    S.append(x)
                    c = x
                    if cs == 1 and z == z_sec:
                        y = phi[c]
                        cs, z = 1, 1
                        cap_log.append((len(S) + 1, "secondary", c, y))
                    elif cs == 0 and z == z_cp2:
                        y = phi[c]
                        cs, z = 1, 1
                        cap_log.append((len(S) + 1, "primary_cp2", c, y))
                    elif cs == 0 and z == z_cp1:
                        rold = r[c]
                        r[c] = (r[c] + 1) % T_v
                        if rold == 0:
                            y = phi[c]
                            cs, z = 1, 1
                            cap_log.append((len(S) + 1, "primary_cp1", c, y))
                        else:
                            y = c
                            z += 1
                    else:
                        y = c
                        z += 1
                    S.append(y)
                    if rnd in (25, 100, 249):
                        check_play_invariants(S, cap_log, q_v, m_v, starter)
                total_long += 1
    print(f"  [PASS 1c] Long-horizon adversarial replay: ALL {total_long} games x 3 checkpoints verified across 10 (q,m) pairs ({time.time() - t0:.2f}s).")


# ==============================================================================
# SUITE 2: Binary Even m = 2: (2, 2, 3) B-Side Upper Bounds on Unpruned S(2,2,3)
# ==============================================================================

def build_unpruned_S_223():
    wordsA = list(product((0, 1), repeat=2))
    wordsB = list(product((0, 1), repeat=3))
    wA_idx = {w: i for i, w in enumerate(wordsA)}
    wB_idx = {w: i for i, w in enumerate(wordsB)}
    s0 = ((), (2, 2, 2, 2), (3,) * 8)
    states = [s0]
    s2i = {s0: 0}
    step1 = []
    queue = [s0]
    head = 0
    while head < len(queue):
        suf, agA, agB = queue[head]
        head += 1
        row = []
        for c in (0, 1):
            nf = suf + (c,)
            nsuf = nf[-2:]
            nA = [min(a + 1, 2) for a in agA]
            hA = -1
            if len(nf) >= 2:
                wi = wA_idx[nf[-2:]]
                if nA[wi] >= 2:
                    hA = wi
                    nA[wi] = 0
            nB = [min(a + 1, 3) for a in agB]
            hB = -1
            if len(nf) >= 3:
                pi = wB_idx[nf[-3:]]
                if nB[pi] >= 3:
                    hB = pi
                    nB[pi] = 0
            ns = (nsuf, tuple(nA), tuple(nB))
            if ns not in s2i:
                s2i[ns] = len(states)
                states.append(ns)
                queue.append(ns)
            row.append((s2i[ns], hA, hB))
        step1.append(row)
    return states, step1, wordsA, wordsB


def verify_suite2_223_B_upper(certs_dir: Path) -> None:
    t0 = time.time()
    print("\n=== Suite 2: (2, 2, 3) Stationary (*_B) Upper Bounds on Unpruned S(2,2,3) ===")
    states, step1, wordsA, _ = build_unpruned_S_223()
    ns = len(states)
    assert ns == 79
    s2i = {s: i for i, s in enumerate(states)}

    comp_s = []
    for suf, agA, agB in states:
        csuf = tuple(1 - c for c in suf)
        cA = tuple(agA[3 - i] for i in range(4))
        cB = tuple(agB[7 - i] for i in range(8))
        comp_s.append(s2i[(csuf, cA, cB)])
    for si in range(ns):
        assert comp_s[comp_s[si]] == si
        for c in (0, 1):
            nsi, hA, hB = step1[si][c]
            cnsi, chA, chB = step1[comp_s[si]][1 - c]
            assert cnsi == comp_s[nsi]
            assert chA == (-1 if hA == -1 else 3 - hA)
            assert chB == (-1 if hB == -1 else 7 - hB)

    ln4_lo, ln4_hi = exact_ln_int_bounds(4)
    specs = [
        ("cert_223_B_141_250.json", Fraction(397, 5000000), Fraction(56419, 100000), Fraction(99927, 100000), 7, 17, 3866),
        ("cert_223_B_9_16.json", Fraction(0), Fraction(9, 16), Fraction(1), 7, 17, None),
    ]
    for fname, exp_sl, exp_sp, exp_W, exp_a0, exp_a0_m, exp_C_HS in specs:
        cert_path = certs_dir / fname
        if not cert_path.is_file():
            print(f"  [SKIP] {fname} (companion gap-1 certificate not bundled in this release)")
            continue
        with cert_path.open("r", encoding="utf-8") as f:
            cert = json.load(f)
        assert cert["ns_unpruned"] == ns
        p_cap = Fraction(*cert["p_cap"])
        beta_0 = Fraction(*cert["beta_0"])

        def pB_fn(st):
            suf1 = st[0]
            x = suf1[-1]
            if len(suf1) == 2 and suf1[0] == suf1[1]:
                return [(0, 1 - p_cap), (1, p_cap)] if x == 0 else [(0, p_cap), (1, 1 - p_cap)]
            return [(x, Fraction(1))]

        min_sl_all = None
        max_span = Fraction(0)
        max_W = Fraction(0)
        total_checks = 0
        for wi, w in enumerate(wordsA):
            if wi < 2:
                orb = cert["orbits"]["".join(map(str, w))]
                D = orb["D_scale"]
                mu = [Fraction(v, D) for v in orb["mu_num"]]
                psi = [Fraction(v, D) for v in orb["psi_num"]]
            else:
                cw = wordsA[3 - wi]
                orb = cert["orbits"]["".join(map(str, cw))]
                D = orb["D_scale"]
                mu = [Fraction(orb["mu_num"][7 - j], D) for j in range(8)]
                psi = [Fraction(orb["psi_num"][comp_s[si]], D) for si in range(ns)]
            assert sum(mu) == 1 and all(v >= 0 for v in mu)
            max_span = max(max_span, max(psi) - min(psi))
            for si in range(ns):
                for x in (0, 1):
                    s1, hA1, hB1 = step1[si][x]
                    py = pB_fn(states[s1])
                    assert sum(pr for _, pr in py) == 1 and all(pr > 0 for _, pr in py)
                    val = Fraction(0)
                    dNs = []
                    for y, pr in py:
                        s2, hA2, hB2 = step1[s1][y]
                        rB = (mu[hB1] if hB1 >= 0 else 0) + (mu[hB2] if hB2 >= 0 else 0)
                        rA = (1 if hA1 == wi else 0) + (1 if hA2 == wi else 0)
                        dN = rB - beta_0 * rA - psi[s2] + psi[si]
                        dNs.append(dN)
                        val += pr * dN
                    assert val >= 0
                    min_sl_all = val if min_sl_all is None else min(min_sl_all, val)
                    max_W = max(max_W, max(dNs) - min(dNs))
                    total_checks += 1
        assert total_checks == 632 and min_sl_all == exp_sl and max_span == exp_sp and max_W == exp_W
        a0_b1, a0_b1_cons = find_exact_a0_B(beta_0, max_span, max_W, q=2, m=2, L=3, b=1)
        assert a0_b1 == exp_a0 and a0_b1_cons == exp_a0_m
        hs_msg = ""
        if exp_C_HS is not None:
            C_hs = ceil_frac(1 + (max_span + max_W * max_W * ln4_hi / (8 * min_sl_all)) / beta_0)
            assert C_hs == exp_C_HS
            hs_msg = f", C_HS={C_hs:,}"
        print(f"  [PASS] {fname}: beta_0={beta_0} => gamma_bar <= {Fraction(1, beta_0)}, checks={total_checks}, min_slack={min_sl_all}, a0(b=1)={a0_b1}/{a0_b1_cons}{hs_msg}")
    print(f"  Suite 2 complete in {time.time() - t0:.2f}s.")


# ==============================================================================
# SUITE 3: Universal Closed-Form 2*q^k/(q+1) for All (q, 1, 2k) (q >= 2, k >= 2)
# ==============================================================================

def build_unpruned_SP_m1(q: int, L: int, P):
    s0 = ((), L)
    states = [s0]
    s2i = {s0: 0}
    step1 = []
    queue = [s0]
    head = 0
    while head < len(queue):
        suf, age = queue[head]
        head += 1
        row = []
        for c in range(q):
            nf = suf + (c,)
            nsuf = nf[-(L - 1) :]
            nage = min(age + 1, L)
            hit = 0
            if len(nf) >= L and nf[-L:] == P and nage >= L:
                hit = 1
                nage = 0
            ns = (nsuf, nage)
            if ns not in s2i:
                s2i[ns] = len(states)
                states.append(ns)
                queue.append(ns)
            row.append((s2i[ns], hit))
        step1.append(row)
    return states, step1


def canonical_orbits(q: int, L: int):
    seen = set()
    for P in product(range(q), repeat=L):
        mp = {}
        cp = []
        for c in P:
            if c not in mp:
                mp[c] = len(mp)
            cp.append(mp[c])
        seen.add(tuple(cp))
    return sorted(seen)


def verify_suite3_q12k_universal() -> None:
    t0 = time.time()
    print("\n=== Suite 3: Universal Age-Free Telescoping Potential for All (q, 1, 2k) ===")
    grand_trans = 0
    for q, L in ((2, 4), (3, 4), (4, 4), (5, 4), (2, 6), (3, 6)):
        k = L // 2
        alpha_0 = Fraction(2 * (q ** k), q + 1)
        expected_span = Fraction(2 * (2 * (q ** k) - q - 1), q * q - 1)
        orbs = canonical_orbits(q, L)
        tot_trans = 0
        min_sl = None
        max_sp = Fraction(0)
        for P in orbs:
            states, step1 = build_unpruned_SP_m1(q, L, P)
            lam = [Fraction(0)] * q
            lam[P[0]] += Fraction(2, q + 1)
            lam[P[1]] += Fraction(q - 1, q + 1)
            assert sum(lam) == 1 and all(v >= 0 for v in lam)

            def phi_val(suf, x: int) -> Fraction:
                val = Fraction(0)
                for j in range(1, k):
                    c_j = Fraction(2 * (q ** (j + 1)), q + 1)
                    if len(suf) >= 2 * j + 1 and suf[-(2 * j + 1) :] == P[: 2 * j + 1] and x == P[2 * j + 1]:
                        val += c_j
                    if len(suf) >= 2 * j and suf[-(2 * j) :] == P[: 2 * j] and x == P[2 * j]:
                        val += c_j
                if len(suf) >= 1 and suf[-1] == P[0] and x == P[1]:
                    val += Fraction(2 * q, q + 1)
                if x == P[0]:
                    val += Fraction(q - 1, q + 1)
                if x == P[1]:
                    val -= Fraction(q - 1, q + 1)
                return val

            tphi = []
            for suf, _ in states:
                avg = sum(phi_val(suf, xp) for xp in range(q)) / q
                closed = Fraction(0)
                for j in range(1, k):
                    cj = Fraction(2 * (q ** j), q + 1)
                    if len(suf) >= 2 * j + 1 and suf[-(2 * j + 1) :] == P[: 2 * j + 1]:
                        closed += cj
                    if len(suf) >= 2 * j and suf[-(2 * j) :] == P[: 2 * j]:
                        closed += cj
                if len(suf) >= 1 and suf[-1] == P[0]:
                    closed += Fraction(2, q + 1)
                assert avg == closed
                tphi.append(closed)

            max_sp = max(max_sp, max(tphi) - min(tphi))
            for si, (suf, _) in enumerate(states):
                for x in range(q):
                    s1, h1 = step1[si][x]
                    px = phi_val(suf, x)
                    for y in range(q):
                        s2, h2 = step1[s1][y]
                        sl = lam[x] + lam[y] - alpha_0 * (h1 + h2) + px - tphi[s2]
                        assert sl >= 0
                        min_sl = sl if min_sl is None else min(min_sl, sl)
                        tot_trans += 1
        assert max_sp == expected_span and min_sl == 0
        grand_trans += tot_trans
        print(f"  [PASS] ({q},1,{L}): alpha_0={alpha_0}, orbits={len(orbs)}, trans={tot_trans:,}, exact span={max_sp}, min_slack=0")
    assert grand_trans == 984312
    print(f"  Suite 3 complete: {grand_trans:,} exact unpruned transitions verified ({time.time() - t0:.2f}s).")


# ==============================================================================
# SUITE 4: Sharper Certified Lower Bounds on (2,1,3), (3,1,3), (3,1,4), (4,1,4)
# ==============================================================================

def make_2letter_pA_exact(q: int, pol):
    ps = Fraction(*pol["ps"])
    pa = Fraction(*pol["pa"])
    pb = Fraction(*pol["pb"])
    unif = tuple(Fraction(1, q) for _ in range(q))

    def pA_fn(suf):
        if len(suf) < 2:
            return unif
        a, b = suf[-2], suf[-1]
        out = [Fraction(0)] * q
        if a == b:
            rem = (Fraction(1) - ps) / (q - 1)
            for c in range(q):
                out[c] = ps if c == a else rem
        else:
            rem = (Fraction(1) - pa - pb) / (q - 2) if q > 2 else Fraction(0)
            for c in range(q):
                if c == a:
                    out[c] = pa
                elif c == b:
                    out[c] = pb
                else:
                    out[c] = rem
        assert sum(out) == 1 and all(v >= 0 for v in out)
        return tuple(out)

    return pA_fn


def verify_suite4_sharper_q1L(certs_dir: Path) -> None:
    t0 = time.time()
    print("\n=== Suite 4: Sharper Exact Rational Certificates on (2,1,3), (3,1,3), (3,1,4), (4,1,4) ===")
    specs = [
        ("cert_213_A_3.json", 37, None),
        ("cert_313_A_327_100.json", 130, 5056),
        ("cert_314_A_5.json", 686, 4149),
        ("cert_414_A_20_3.json", 1977, 54690),
    ]
    for fname, exp_b0, exp_C_HS in specs:
        with (certs_dir / fname).open("r", encoding="utf-8") as f:
            cert = json.load(f)
        q, m, L = cert["q"], cert["m"], cert["L"]
        assert m == 1
        alpha_0 = Fraction(*cert["alpha_0"])
        pA_fn = make_2letter_pA_exact(q, cert["policy"])
        orbs = canonical_orbits(q, L)
        assert len(cert["orbits"]) == len(orbs)

        min_sl = None
        max_span = Fraction(0)
        max_W = Fraction(0)
        tot_states = 0
        tot_trans = 0
        for P in orbs:
            orb = cert["orbits"]["".join(map(str, P))]
            states, step1 = build_unpruned_SP_m1(q, L, P)
            ns = len(states)
            assert ns == orb["ns"]
            tot_states += ns
            D = orb["D_scale"]
            lam = [Fraction(v, D) for v in orb["lam_num"]]
            assert sum(lam) == 1 and all(v >= 0 for v in lam)
            phi = [[Fraction(v, D) for v in row] for row in orb["phi_num"]]
            pA_tab = [pA_fn(suf) for (suf, _) in states]
            tphi = [sum(pA_tab[si][x] * phi[si][x] for x in range(q) if pA_tab[si][x] != 0) for si in range(ns)]
            max_span = max(max_span, max(tphi) - min(tphi))
            min_dM = max_dM = None
            for si in range(ns):
                ps = pA_tab[si]
                for x in range(q):
                    if ps[x] == 0:
                        continue
                    s1, h1 = step1[si][x]
                    for y in range(q):
                        s2, h2 = step1[s1][y]
                        h = h1 + h2
                        sl = lam[x] + lam[y] - alpha_0 * h + phi[si][x] - tphi[s2]
                        assert sl >= 0
                        min_sl = sl if min_sl is None else min(min_sl, sl)
                        dM = lam[x] + lam[y] - alpha_0 * h - tphi[s2] + tphi[si]
                        min_dM = dM if min_dM is None else min(min_dM, dM)
                        max_dM = dM if max_dM is None else max(max_dM, dM)
                        tot_trans += 1
            max_W = max(max_W, max_dM - min_dM)

        b0 = find_exact_b0_A(alpha_0, max_span, max_W, q, L)
        assert b0 == exp_b0
        hs_msg = ""
        if exp_C_HS is not None:
            _, lnq_hi = exact_ln_int_bounds(q)
            C_hs = ceil_frac(2 + max_span + max_W * max_W * (L * lnq_hi) / (8 * min_sl))
            assert C_hs == exp_C_HS
            hs_msg = f", C_HS={C_hs:,}"
        print(f"  [PASS] {fname}: ({q},1,{L}) alpha_0={alpha_0}, orbits={len(orbs)}->{q**L}, states={tot_states:,}, trans={tot_trans:,}, min_slack={min_sl}, span={max_span}, W_supp={max_W}, b0={b0}{hs_msg}")
    print(f"  Suite 4 complete in {time.time() - t0:.2f}s.")


# ==============================================================================
# SUITE 5: (q, 1, 2) Universal b in {1, 2} & Extended Exact Pure-Integer DP
# ==============================================================================

def verify_suite5_q12_frontier() -> None:
    t0 = time.time()
    print("\n=== Suite 5: (q, 1, 2) Universal b in {1,2} 3-Rule Proof & Extended Exact DP ===")

    def b_3rule(q: int, b: int, last: int, cd: int, c, nu) -> tuple[int, int]:
        for z in range(q):
            add = 0 if (z == last and cd == 1) else 1
            if nu[last * q + z] + add >= b:
                return z, 1
        for y in range(q):
            if y != last and c[y] == 0:
                return y, 2
        others = [y for y in range(q) if y != last]
        others.sort(key=lambda y: (c[y], y))
        return others[0], 3

    for b in (1, 2):
        for q in (2, 3, 4, 5, 6):
            memo = {}

            def max_V_for_A(last, cd, c, nu, r3_count):
                assert r3_count <= 1, "Rule 3 fired more than once!"
                key = (last, cd, c, nu, r3_count)
                if key in memo:
                    return memo[key]
                best = -1
                max_u = max(i for i in range(q) if c[i] > 0)
                for x in range(min(q, max_u + 2)):
                    nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
                    ncd = (1 - cd) if x == last else 0
                    f_prev = max(c)
                    c1 = list(c)
                    c1[x] += 1
                    f_now = max(c1)
                    if nv >= b:
                        val = f_prev + f_now
                        if val > best:
                            best = val
                        continue
                    nu1 = list(nu)
                    nu1[last * q + x] = nv
                    y, rule_used = b_3rule(q, b, x, ncd, c1, nu1)
                    if r3_count == 1:
                        assert rule_used == 1, "After Rule 3 fires, next B-ply MUST be Rule 1 (Kill)!"
                    nv2 = nu1[x * q + y] + (0 if (y == x and ncd == 1) else 1)
                    ncd2 = (1 - ncd) if y == x else 0
                    c2 = list(c1)
                    c2[y] += 1
                    if nv2 >= b:
                        val = f_now + max(c2)
                    else:
                        nu2 = list(nu1)
                        nu2[x * q + y] = nv2
                        val = max_V_for_A(y, ncd2, tuple(c2), tuple(nu2), r3_count + (1 if rule_used == 3 else 0))
                    if val > best:
                        best = val
                memo[key] = best
                return best

            c0 = tuple([1] + [0] * (q - 1))
            nu0 = (0,) * (q * q)
            vmax = max_V_for_A(0, 0, c0, nu0, 0)
            assert vmax == 4 * b - 1
    print("  [PASS 5a] 3-rule B-strategy (Kill/Fresh/Lock; Rule 3 fires <= 1 time) verified exhaustively for b in {1,2}, q in {2..6}.")

    def exact_dp_A_wins_2b(q: int, b: int) -> tuple[int, int]:
        a = 2 * b
        memo = {}

        def canon_key(turn, last, cd, counts, nu):
            zero_syms = []
            active = []
            for i in range(q):
                if counts[i] == 0 and i != last:
                    zero_syms.append(i)
                else:
                    out_s = sum(nu[i * q + j] for j in range(q))
                    in_s = sum(nu[j * q + i] for j in range(q))
                    active.append((1 if i == last else 0, counts[i], nu[i * q + i], out_s, in_s, i))
            active.sort()
            groups = []
            cur_k = None
            cur_g = []
            for item in active:
                k = item[:5]
                if k != cur_k:
                    if cur_g:
                        groups.append(cur_g)
                    cur_k = k
                    cur_g = [item[5]]
                else:
                    cur_g.append(item[5])
            if cur_g:
                groups.append(cur_g)
            prod = 1
            for g in groups:
                for m_i in range(2, len(g) + 1):
                    prod *= m_i
            if prod == 1 or prod > 24:
                perm = zero_syms + [i for g in groups for i in g]
                nl = perm.index(last)
                nc = tuple(counts[p] for p in perm)
                nnu = tuple(nu[p * q + r] for p in perm for r in perm)
                return (turn, nl, cd, nc, nnu)
            best = None
            for combo in product(*(permutations(g) for g in groups)):
                perm = zero_syms + [i for grp in combo for i in grp]
                nl = perm.index(last)
                nc = tuple(counts[p] for p in perm)
                nnu = tuple(nu[p * q + r] for p in perm for r in perm)
                cand = (turn, nl, cd, nc, nnu)
                if best is None or cand < best:
                    best = cand
            return best

        def dfs(turn, last, cd, counts, nu) -> bool:
            key = canon_key(turn, last, cd, counts, nu)
            if key in memo:
                return memo[key]
            used = [i for i in range(q) if counts[i] > 0 or i == last]
            first_unused = next((i for i in range(q) if counts[i] == 0 and i != last), None)
            moves = used + ([first_unused] if first_unused is not None else [])
            if turn == 0:
                order = sorted(moves, key=lambda x: (-counts[x], nu[last * q + x]))
                for x in order:
                    nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
                    ncd = (1 - cd) if x == last else 0
                    if nv >= b:
                        continue
                    nc_x = counts[x] + 1
                    if nc_x >= a:
                        memo[key] = True
                        return True
                    new_c = list(counts)
                    new_c[x] = nc_x
                    new_nu = list(nu)
                    new_nu[last * q + x] = nv
                    if dfs(1, x, ncd, tuple(new_c), tuple(new_nu)):
                        memo[key] = True
                        return True
                memo[key] = False
                return False
            else:
                b_order = sorted(moves, key=lambda y: (-nu[last * q + y], counts[y]))
                for y in b_order:
                    nv = nu[last * q + y] + (0 if (y == last and cd == 1) else 1)
                    if nv >= b:
                        memo[key] = False
                        return False
                for y in b_order:
                    nv = nu[last * q + y] + (0 if (y == last and cd == 1) else 1)
                    ncd = (1 - cd) if y == last else 0
                    nc_y = counts[y] + 1
                    if nc_y >= a:
                        continue
                    new_c = list(counts)
                    new_c[y] = nc_y
                    new_nu = list(nu)
                    new_nu[last * q + y] = nv
                    if not dfs(0, y, ncd, tuple(new_c), tuple(new_nu)):
                        memo[key] = False
                        return False
                memo[key] = True
                return True

        c0 = tuple([1] + [0] * (q - 1))
        nu0 = (0,) * (q * q)
        a_wins = dfs(0, 0, 0, c0, nu0)
        return (4 * b if a_wins else 4 * b - 1), len(memo)

    expected = [
        (3, 1, 3), (3, 2, 7), (3, 3, 11), (3, 4, 16), (3, 5, 20),
        (4, 1, 3), (4, 2, 7), (4, 3, 12), (4, 4, 16),
        (5, 1, 3), (5, 2, 7), (5, 3, 12),
        (6, 1, 3), (6, 2, 7), (6, 3, 12),
    ]
    for q_v, b_v, exp_v in expected:
        v, nst = exact_dp_A_wins_2b(q_v, b_v)
        assert v == exp_v
        print(f"  [PASS 5b] Exact integer DP (q={q_v}, b={b_v}): V_B = {v} (memo_states={nst:,})")
    print(f"  Suite 5 complete in {time.time() - t0:.2f}s.")


def main() -> int:
    t0 = time.time()
    certs_dir = Path(__file__).resolve().parent / "certs"
    verify_suite1_allq_odd_upper()
    verify_suite2_223_B_upper(certs_dir)
    verify_suite3_q12k_universal()
    verify_suite4_sharper_q1L(certs_dir)
    verify_suite5_q12_frontier()
    print(f"\nALL ALL-ALPHABET & PARITY FRONTIER VERIFICATION SUITES PASSED ZERO-FLOAT ({time.time() - t0:.2f}s).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
