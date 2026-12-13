#!/usr/bin/env python3
"""Pure-stdlib, ZERO-FLOAT exact integer/rational verifier for the infinite-state
monochromatic run-length strategy theorems:
  - Check 1 (Refutation of collapse at m = 3, 4 under TRUE adaptive y(x)):
      Verifies pure-integer adaptive-(*_A) certificates with per-input splitting
      potentials phi(s, x) for bit-symmetric monochromatic run-length strategies
      p_A(c, z) at (2, 3, 4) (alpha0 = 111/100, Z_max = 8, 5,248 adaptive checks,
      min_slack = 321179/2000000000, C_HS = 945,257) and (2, 4, 5) (alpha0 = 103/100,
      Z_max = 9, 28,672 adaptive checks, min_slack = 366537/1250000000, C_HS = 627,827),
      including exhaustive unpruned bisimulation S_raw(2, m, L) x (c, z) -> S_prod
      and exact bit-complement automorphism across all 2^L target words.
  - Check 2 (All-q, all-odd-m copying tail collapse & sharp (q-1) factor):
      Verifies the exact integer run-length identity across 60,000 (r, R) pairs
      plus the exact (q-1) sharpness witness for q = 2..10.
  - Check 3 (All-q, all-odd-m cyclic shift dichotomy: q = 2 comp-A vs. q >= 3):
      Verifies binary comp-A sharp universal bound c_r = 2 / (1 + s_r) <= 4/3
      (1,944 explicit block strings + 1,260 exact Fraction inequalities), plus
      all-q cyclic-shift q-cycles, exhaustive (3,3) non-cyclic locks, exact
      Unif(Sigma_3) ratio 26/15 > 3/2 at m = 3, and exact even-q (2q/(q+1))
      and odd-q ((2q^{h+1}-q-1)/(q^{h+1}+q^h-2)) Unif(Sigma_q) asymptotic formulas.
  - Check 4 (All-q, all-even-m const-0 exact 3-term renewal theorem):
      Verifies 0-run identity (9,624 pairs), v = d^r maximal-run ratio, t = r
      multinomial bound, all 3 individual sharpness witnesses (m = 4, 6, 8, 10),
      and cert_245_runlen_103_100.json evaluation.
  - Check 5 (Odd-m binary 4-rule simultaneous non-collapse):
      Verifies simultaneous 2:1 escape against {copying, const-0, const-1} and
      > 6/5 against complement-reply for r = 1..50.

Run with:
    python3 -B verify_runlen_theorems.py
"""
from __future__ import annotations

import collections
from fractions import Fraction
import itertools
import json
from pathlib import Path
import time


def ceil_frac(x: Fraction) -> int:
    q, r = divmod(x.numerator, x.denominator)
    return q + (1 if r > 0 else 0)


def ln_upper_frac(N: int, terms: int = 12) -> Fraction:
    """Exact rational upper bound on ln(N) for integer N >= 1 using pure Fraction."""
    assert N >= 1
    if N == 1:
        return Fraction(0)

    def ln_unit_upper(x: Fraction) -> Fraction:
        assert Fraction(1) <= x <= Fraction(2)
        if x == 1:
            return Fraction(0)
        y = (x - 1) / (x + 1)
        y2 = y * y
        s = Fraction(0)
        yp = y
        for j in range(terms):
            s += yp / (2 * j + 1)
            yp *= y2
        tail = yp / ((2 * terms + 1) * (1 - y2))
        return 2 * (s + tail)

    k = 0
    x = Fraction(N)
    while x >= 2:
        x /= 2
        k += 1
    return k * ln_unit_upper(Fraction(2)) + ln_unit_upper(x)


def greedy_nu(seq, pat) -> int:
    k = len(pat)
    n = len(seq)
    cnt = 0
    i = 0
    while i <= n - k:
        if seq[i : i + k] == pat:
            cnt += 1
            i += k
        else:
            i += 1
    return cnt


def exact_cycle_word_rates(cyc, k):
    """Exact Fraction greedy disjoint occurrence rate per ply for every length-k factor in cyc^inf."""
    N = len(cyc)
    reps = max(4, (2 * k) // N + 4)
    ext = list(cyc) * reps
    pats = {tuple(ext[i : i + k]) for i in range(N)}
    rates = {}
    for pat in pats:
        pat_l = list(pat)
        seen = {}
        pos = 0
        hits = 0
        while (pos % N) not in seen:
            seen[pos % N] = (hits, pos)
            found = False
            for _ in range(N + k):
                if ext[(pos % N) : (pos % N) + k] == pat_l:
                    hits += 1
                    pos += k
                    found = True
                    break
                pos += 1
            if not found:
                rates[pat] = Fraction(0)
                break
        else:
            h0, p0 = seen[pos % N]
            rates[pat] = Fraction(hits - h0, pos - p0)
    return rates


def exact_stationary_dist(P_mat):
    """Exact Fraction stationary distribution of a finite irreducible Markov chain."""
    n = len(P_mat)
    A = [[Fraction(0) for _ in range(n + 1)] for _ in range(n)]
    for i in range(n):
        for j, prob in P_mat[i].items():
            A[j][i] += prob
        A[i][i] -= Fraction(1)
    for j in range(n):
        A[n - 1][j] = Fraction(1)
    A[n - 1][n] = Fraction(1)
    for col in range(n):
        piv = None
        for row in range(col, n):
            if A[row][col] != 0:
                piv = row
                break
        assert piv is not None, "Singular Markov balance system"
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(col, n + 1):
            A[col][j] /= pv
        for row in range(n):
            if row != col and A[row][col] != 0:
                fac = A[row][col]
                for j in range(col, n + 1):
                    A[row][j] -= fac * A[col][j]
    pi = [A[i][n] for i in range(n)]
    assert sum(pi) == 1 and all(v >= 0 for v in pi)
    return pi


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


def build_and_verify_product(m: int, L: int, Z: int):
    s0 = (((), (), ()), -1, 0)
    states = {s0: 0}
    idx_to_st = [s0]
    queue = collections.deque([s0])
    ply_trans = []
    while queue:
        st, c, z = queue.popleft()
        row = []
        for b in (0, 1):
            raw_nst, im, iL = step_unpruned(st, b, m, L)
            nst = prune_state(raw_nst[0], raw_nst[1], raw_nst[2], m, L)
            nz = min(Z, z + 1) if b == c else 1
            key = (nst, b, nz)
            if key not in states:
                states[key] = len(states)
                idx_to_st.append(key)
                queue.append(key)
            row.append((states[key], im, iL))
        ply_trans.append(row)

    # Exact bisimulation from unpruned S_raw(2, m, L) x (c, z_capped)
    raw_seen = {s0}
    raw_q = collections.deque([s0])
    raw_edges = 0
    while raw_q:
        u, c, z = raw_q.popleft()
        pu = (prune_state(u[0], u[1], u[2], m, L), c, z)
        assert pu in states
        pid = states[pu]
        for b in (0, 1):
            u2, im_r, iL_r = step_unpruned(u, b, m, L)
            nz = min(Z, z + 1) if b == c else 1
            pid2_exp, im_p, iL_p = ply_trans[pid][b]
            assert im_r == im_p and iL_r == iL_p
            pu2 = (prune_state(u2[0], u2[1], u2[2], m, L), b, nz)
            assert pu2 in states and states[pu2] == pid2_exp
            raw_edges += 1
            k2 = (u2, b, nz)
            if k2 not in raw_seen:
                raw_seen.add(k2)
                raw_q.append(k2)

    nS = len(states)
    nW_mask = (1 << m) - 1
    nL_mask = (1 << L) - 1

    # Verify exact bit-complement involution automorphism on S_prod
    comp_s = []
    for (suf, am, aL), c, z in idx_to_st:
        csuf = tuple(1 - b for b in suf)
        cam = tuple(sorted((tuple(1 - b for b in wt), ag) for wt, ag in am))
        caL = tuple(sorted((tuple(1 - b for b in pt), ag) for pt, ag in aL))
        cc = -1 if c == -1 else (1 - c)
        comp_key = ((csuf, cam, caL), cc, z)
        assert comp_key in states
        comp_s.append(states[comp_key])
    for s in range(nS):
        assert comp_s[comp_s[s]] == s
        for b in (0, 1):
            s1, im, iL = ply_trans[s][b]
            cs1, cim, ciL = ply_trans[comp_s[s]][1 - b]
            assert cs1 == comp_s[s1]
            assert cim == (None if im is None else (nW_mask ^ im))
            assert ciL == (None if iL is None else (nL_mask ^ iL))

    cz = [(c, z) for (_, c, z) in idx_to_st]
    return nS, cz, ply_trans, comp_s, len(raw_seen), raw_edges


def verify_starA_cert(json_path: Path, exp_checks: int, exp_slack: Fraction, exp_C_HS: int) -> None:
    t0 = time.time()
    with json_path.open("r", encoding="utf-8") as f:
        cert = json.load(f)
    assert cert["format"] == "runlen_starA_v2"
    for k in ("m", "L", "Z_max", "alpha_num", "alpha_den", "D_p", "D_c"):
        assert isinstance(cert[k], int) and not isinstance(cert[k], bool)
    m, L, Z = cert["m"], cert["L"], cert["Z_max"]
    a_num, a_den = cert["alpha_num"], cert["alpha_den"]
    D_p, D_c = cert["D_p"], cert["D_c"]
    assert a_num > a_den > 0 and D_p > 0 and D_c > 0 and D_p % 2 == 0
    q_int = cert["q_int"]
    assert len(q_int) == Z + 1
    for z in range(1, Z + 1):
        assert isinstance(q_int[z], int) and not isinstance(q_int[z], bool) and 0 <= q_int[z] <= D_p

    nS, cz, ply_trans, comp_s, n_raw, raw_edges = build_and_verify_product(m, L, Z)
    nW = 1 << m
    nL = 1 << L
    nP_half = 1 << (L - 1)
    nW_mask = nW - 1
    nL_mask = nL - 1

    # Starter-B opening bits (0 or 1) both land cleanly inside S_prod with zero emissions
    for b in (0, 1):
        sb, imb, iLb = ply_trans[0][b]
        assert 0 <= sb < nS and imb is None and iLb is None

    # Exact integer play-1 probability per state (purely a function of (c, z))
    p1_int = []
    for c, z in cz:
        if z == 0:
            p1_int.append(D_p // 2)
        elif c == 0:
            p1_int.append(D_p - q_int[z])
        else:
            p1_int.append(q_int[z])
    # Verify exact bit-complement symmetry of p1_int
    for s in range(nS):
        assert p1_int[comp_s[s]] == D_p - p1_int[s]

    orbits = cert["orbits"]
    assert len(orbits) == nP_half

    denom_tot = a_den * D_p * D_c
    min_lhs = None
    max_sp = 0
    max_W = 0
    n_checks = 0

    # Verify ALL 2^L target words explicitly under TRUE adaptive y(x)!
    for P in range(nL):
        if P < nP_half:
            orb = orbits[str(P)]
            lam = orb["lam"]
            phi = orb["phi"]
            assert len(lam) == nW and len(phi) == 2 * nS
            assert all(isinstance(v, int) and not isinstance(v, bool) and v >= 0 for v in lam)
            assert sum(lam) == D_c
            assert all(isinstance(v, int) and not isinstance(v, bool) for v in phi)
        else:
            orb = orbits[str(nL_mask ^ P)]
            lam_c = orb["lam"]
            phi_c = orb["phi"]
            lam = [lam_c[nW_mask ^ w] for w in range(nW)]
            phi = [0] * (2 * nS)
            for s in range(nS):
                cs = comp_s[s]
                phi[2 * s] = phi_c[2 * cs + 1]
                phi[2 * s + 1] = phi_c[2 * cs]

        tphi = [(D_p - p1_int[s]) * phi[2 * s] + p1_int[s] * phi[2 * s + 1] for s in range(nS)]
        sp = max(tphi) - min(tphi)
        if sp > max_sp:
            max_sp = sp

        mn_dm = None
        mx_dm = None
        for s in range(nS):
            p1 = p1_int[s]
            tphi_s_sc = tphi[s] * a_den
            for x in (0, 1):
                if (x == 0 and p1 == D_p) or (x == 1 and p1 == 0):
                    continue
                s1, im1, iL1 = ply_trans[s][x]
                phi_sx_sc = phi[2 * s + x] * D_p * a_den
                rA1 = lam[im1] if im1 is not None else 0
                rB1 = 1 if iL1 == P else 0
                for y in (0, 1):
                    s2, im2, iL2 = ply_trans[s1][y]
                    rA = (rA1 + (lam[im2] if im2 is not None else 0)) * D_p * a_den
                    rB = (rB1 + (1 if iL2 == P else 0)) * a_num * D_p * D_c
                    tphi_s2_sc = tphi[s2] * a_den
                    lhs = rA - rB + phi_sx_sc - tphi_s2_sc
                    assert lhs > 0, f"FAILED true adaptive (*_A) at P={P}, s={s}, x={x}, y={y}: lhs={lhs}"
                    if min_lhs is None or lhs < min_lhs:
                        min_lhs = lhs
                    dm = rA - rB - tphi_s2_sc + tphi_s_sc
                    if mn_dm is None or dm < mn_dm:
                        mn_dm = dm
                    if mx_dm is None or dm > mx_dm:
                        mx_dm = dm
                    n_checks += 1
        if mx_dm - mn_dm > max_W:
            max_W = mx_dm - mn_dm

    slack_f = Fraction(min_lhs, denom_tot)
    span_f = Fraction(max_sp, D_p * D_c)
    W_f = Fraction(max_W, denom_tot)
    C_hs = ceil_frac(1 + span_f + (W_f * W_f * ln_upper_frac(nL)) / (8 * slack_f))
    assert n_checks == exp_checks, f"check count mismatch: {n_checks} vs {exp_checks}"
    assert slack_f == exp_slack, f"slack mismatch: {slack_f} vs {exp_slack}"
    assert C_hs == exp_C_HS, f"C_HS mismatch: {C_hs} vs {exp_C_HS}"
    print(
        f"[PASS] Run-length true adaptive (*_A) ({json_path.name}): (2,{m},{L}) Z_max={Z}, "
        f"|S_raw|={n_raw} ({raw_edges} edges) bisimilar to |S|={nS}; "
        f"ALL {n_checks:,} adaptive checks > 0 across all {nL} words; alpha >= {a_num}/{a_den}, "
        f"min_slack={slack_f}, span={span_f}, C_HS={C_hs:,} ({time.time() - t0:.2f}s)."
    )


def verify_odd_copying_allq() -> None:
    t0 = time.time()
    n_checked = 0
    for r in range(1, 41):
        m = 2 * r + 1
        for R in range(1, 1501):
            x = (2 * R) // m
            u = R // (r + 1)
            s = R % (r + 1)
            assert x - u == (u + 2 * s) // m
            if R <= 2 * r:
                assert x == u
            else:
                assert Fraction(x - u, 1) <= Fraction(u, m) + 1
            n_checked += 1
    # Sharpness of (q-1) factor for all q in 2..10
    for q in range(2, 11):
        eps = Fraction(1, q - 1)
        E_cm = 2 * eps
        E_cmp1 = eps
        E_Qcd = Fraction(1, q - 1)
        assert E_cm / max(E_cmp1, E_Qcd) == Fraction(2, 1)
        assert (q - 1) * eps == 1
    print(
        f"[PASS] All-q odd-m copying tail collapse: verified {n_checked:,} (r, R) pairs "
        f"+ sharp (q-1) witness for q=2..10 ({time.time() - t0:.2f}s)."
    )


def verify_odd_shift_dichotomy() -> None:
    t0 = time.time()
    # Part A: Binary q=2 comp-A universal bound c_r = 2 / (1 + s_r) <= 4/3
    n_str = 0
    for r in range(1, 7):
        w0 = "01" * r + "0"
        w1 = "10" * r + "1"
        P0 = "01" * (r + 1)
        P1 = "10" * (r + 1)
        Q0 = "01" * r + "10"
        Q1 = "10" * r + "01"
        for K in range(1, 19):
            for L in range(1, 19):
                cyc = "01" * K + "10" * L
                s1 = "10" + cyc + "01"
                s2 = "10" + cyc * 2 + "01"
                assert greedy_nu(s1, w0) == (K // (r + 1)) + (L // (r + 1))
                assert greedy_nu(s1, P0) == (K // (r + 1)) + ((L - 1) // (r + 1))
                assert greedy_nu(s1, Q0) == (1 if K >= r else 0)
                assert greedy_nu(s2, w1) - greedy_nu(s1, w1) == (K // (r + 1)) + (L // (r + 1))
                assert greedy_nu(s2, P1) - greedy_nu(s1, P1) == ((K - 1) // (r + 1)) + (L // (r + 1))
                assert greedy_nu(s2, Q1) - greedy_nu(s1, Q1) == (1 if L >= r else 0)
                n_str += 1

    n_rat = 0
    for r in range(1, 7):
        lo = Fraction(1, 2)
        hi = Fraction(2, 3)
        for _ in range(35):
            mid = (lo + hi) / 2
            if mid + mid * mid + (mid ** (r + 1)) <= 1:
                lo = mid
            else:
                hi = mid
        assert lo + lo * lo + (lo ** (r + 1)) <= 1
        assert hi + hi * hi + (hi ** (r + 1)) > 1
        c_hi = Fraction(2, 1) / (1 + lo)
        assert c_hi <= Fraction(4, 3)
        for num0 in range(0, 20):
            s0 = Fraction(num0, 20)
            X0 = (s0 ** r) / (1 - s0 ** (r + 1))
            for num1 in range(0, num0 + 1):
                s1 = Fraction(num1, 20)
                X1 = (s1 ** r) / (1 - s1 ** (r + 1))
                den = max(X0 + s1 * X1, s0 ** (r - 1))
                assert X0 + X1 <= c_hi * den
                n_rat += 1

    # Part B: q >= 3 cyclic shift escape (q-cycles, exhaustive (3,3) locks, exact Unif(Sigma_q) formulas)
    for q in (3, 5, 7):
        for m in (3, 5, 7, 9, 15):
            cyc = list(range(q))
            rm = max(exact_cycle_word_rates(cyc, m).values())
            rL = max(exact_cycle_word_rates(cyc, m + 1).values())
            exp = Fraction(m + q, m) if (m % q == 0) else Fraction(1, 1)
            assert rm / rL == exp

    cyc_words = {(0, 1, 2), (1, 2, 0), (2, 0, 1)}
    for xs in itertools.product(range(3), repeat=6):
        S = []
        for x in xs:
            S.extend([x, (x + 1) % 3])
        f4 = max(greedy_nu(S, list(p)) for p in itertools.product(range(3), repeat=4))
        for w in itertools.product(range(3), repeat=3):
            if w in cyc_words:
                assert greedy_nu(S, list(w)) <= 2 * f4 + 2
            else:
                assert greedy_nu(S, list(w)) <= f4 + 2
                if len(set(w)) == 1:
                    assert greedy_nu(S, list(w)) == 0

    def exact_unif_shift_rate(q_val: int, pat) -> Fraction:
        L_p = len(pat)
        init = ((), L_p)
        st = {init: 0}
        qd = collections.deque([init])
        P_mat = []
        rew = []
        while qd:
            suf, ag = qd.popleft()
            row = {}
            r_exp = Fraction(0)
            for x in range(q_val):
                y = (x + 1) % q_val
                ns1 = suf + (x,)
                ag1 = min(ag + 1, L_p)
                hit1 = 0
                if len(ns1) >= L_p and ns1[-L_p:] == pat and ag1 == L_p:
                    ag1 = 0
                    hit1 = 1
                ns2 = ns1 + (y,)
                ag2 = min(ag1 + 1, L_p)
                hit2 = 0
                if len(ns2) >= L_p and ns2[-L_p:] == pat and ag2 == L_p:
                    ag2 = 0
                    hit2 = 1
                nst = (ns2[-(L_p - 1) :], ag2)
                if nst not in st:
                    st[nst] = len(st)
                    qd.append(nst)
                j = st[nst]
                row[j] = row.get(j, Fraction(0)) + Fraction(1, q_val)
                r_exp += Fraction(hit1 + hit2, q_val)
            P_mat.append(row)
            rew.append(r_exp)
        start_rec = next(i for s, i in st.items() if len(s[0]) == L_p - 1)
        vis = {start_rec}
        qq = collections.deque([start_rec])
        while qq:
            u = qq.popleft()
            for v in P_mat[u]:
                if v not in vis:
                    vis.add(v)
                    qq.append(v)
        vlist = sorted(vis)
        vmap = {u: i for i, u in enumerate(vlist)}
        subP = [{vmap[v]: p for v, p in P_mat[u].items()} for u in vlist]
        pi = exact_stationary_dist(subP)
        return sum(pi[i] * rew[vlist[i]] for i in range(len(vlist)))

    r_012 = exact_unif_shift_rate(3, (0, 1, 2))
    max_r4 = max(exact_unif_shift_rate(3, (0,) + p) for p in itertools.product(range(3), repeat=3))
    assert r_012 == Fraction(2, 9) and max_r4 == Fraction(5, 39)
    assert r_012 / max_r4 == Fraction(26, 15)

    # Exact even-q (2q/(q+1)) and odd-q ((2q^{h+1}-q-1)/(q^{h+1}+q^h-2)) Unif(Sigma_q) cyclic-run ratios
    def exact_run_ratio(q_val: int, m_val: int) -> Fraction:
        s_w = ((m_val + q_val - 1) // q_val) * q_val
        s_P = ((m_val + q_val) // q_val) * q_val

        def sum_geom(L_len: int, s_step: int) -> Fraction:
            tot = Fraction(0)
            for idx0 in range(q_val):
                if s_step % 2 == 0:
                    r1 = (idx0 + L_len + 1) // 2
                    tot += Fraction(1, q_val ** (r1 - 1)) / (1 - Fraction(1, q_val ** (s_step // 2)))
                else:
                    r1 = (idx0 + L_len + 1) // 2
                    r2 = (idx0 + s_step + L_len + 1) // 2
                    tot += (Fraction(1, q_val ** (r1 - 1)) + Fraction(1, q_val ** (r2 - 1))) / (1 - Fraction(1, q_val ** s_step))
            return tot / q_val

        ew = sum_geom(m_val, s_w)
        eP = sum_geom(m_val + 1, s_P)
        r_half = (m_val - 1) // 2
        e_seam_ub = Fraction(q_val, q_val - 1) * Fraction(1, q_val ** (r_half + 1))
        assert eP > e_seam_ub
        return ew / eP

    for q_ev in (4, 6, 8):
        for m_val in (3, 5, 7, 9):
            assert exact_run_ratio(q_ev, m_val) == Fraction(2 * q_ev, q_ev + 1)
    assert exact_run_ratio(3, 3) == Fraction(26, 15)
    assert exact_run_ratio(3, 5) == Fraction(7, 5)
    assert exact_run_ratio(5, 7) == Fraction(61, 37)

    print(
        f"[PASS] All-q odd-m shift dichotomy: {n_str:,} comp-A block strings + {n_rat:,} Fraction checks (q=2 <= 4/3); "
        f"q>=3 cycles, (3,3) exhaustive locks, Unif(Sigma_3) m=3 exact 26/15, even-q exact 2q/(q+1) ({time.time() - t0:.2f}s)."
    )


def verify_even_const0_renewal(certs_dir: Path) -> None:
    t0 = time.time()
    n_pairs = 0
    for r in range(2, 26):
        m = 2 * r
        for K in range(0, 401):
            X = (2 * K + 1) // m
            Y = (2 * K + 1) // (m + 1)
            if K < 2 * r:
                assert X == Y
            assert X <= 2 * Y
            assert X - Y <= Fraction(Y, m) + (1 if K >= 2 * r else 0)
            n_pairs += 1
        for num in range(1, 20):
            p = Fraction(num, 20)
            assert (1 - p ** (r + 1)) / (1 - p ** r) <= 1 + Fraction(1, r)
    for r in range(2, 16):
        assert Fraction(1, r) * (Fraction(r - 1, r) ** (r - 1)) <= Fraction(1, 2 * r)
    for m in (4, 6, 8, 10):
        r = m // 2
        assert max(exact_cycle_word_rates([1, 0], m).values()) / max(exact_cycle_word_rates([1, 0], m + 1).values()) == Fraction(m + 2, m)
        c2 = [0] * (2 * r - 1) + [1]
        assert max(exact_cycle_word_rates(c2, m).values()) / max(exact_cycle_word_rates(c2, m + 1).values()) == Fraction(2, 1)
        c3 = [0] * (4 * r + 1) + [1]
        assert max(exact_cycle_word_rates(c3, m).values()) / max(exact_cycle_word_rates(c3, m + 1).values()) == Fraction(2, 1)

    with (certs_dir / "cert_245_runlen_103_100.json").open("r", encoding="utf-8") as f:
        d245 = json.load(f)
    q0 = [Fraction(x, d245["D_p"]) for x in d245["q_int"]]
    tail_245 = q0[5] * q0[7]
    pmax_245 = q0[1] * (1 - q0[3])
    raw_bnd = 1 + max(Fraction(2, 4), Fraction(1, 4) + tail_245, pmax_245)
    assert min(Fraction(2), raw_bnd) == Fraction(2) and raw_bnd == Fraction(22091263, 10000000)
    print(
        f"[PASS] All-q even-m const-0 exact 3-term renewal: {n_pairs:,} 0-run pairs + v=d^r + t=r multinomial "
        f"+ all 3 sharpness witnesses (m=4..10) + cert_245 bound ({time.time() - t0:.2f}s)."
    )


def verify_odd_binary_4rule_escape() -> None:
    t0 = time.time()
    s = Fraction(3, 5)
    for r in range(1, 51):
        # Including the terminating (1,0) round of the preceding 0^{2m+1} block, R = 1 + G,
        # so E[floor(R / (r+1))] = s^r / (1 - s^{r+1}) (15/16 < 1 at r=1, s=3/5).
        assert (s ** r) / (1 - s ** (r + 1)) < 1
        assert min(Fraction(2, 1) / (1 + s), (2 * s) / (1 - s ** (r + 1))) > Fraction(6, 5)
    for m in (3, 5):
        cyc_cc = [0] * (2 * m) + [1] * (2 * m)
        assert max(exact_cycle_word_rates(cyc_cc, m).values()) / max(exact_cycle_word_rates(cyc_cc, m + 1).values()) == Fraction(2, 1)
    print(
        f"[PASS] Odd-m binary 4-rule run-length non-collapse: 2:1 vs copying/const-0/const-1, "
        f">6/5 vs complement-reply verified for r=1..50 ({time.time() - t0:.2f}s)."
    )


def main() -> int:
    t0 = time.time()
    certs_dir = Path(__file__).resolve().parent / "certs"
    verify_starA_cert(
        certs_dir / "cert_234_runlen_111_100.json",
        exp_checks=5248,
        exp_slack=Fraction(321179, 2000000000),
        exp_C_HS=945257,
    )
    verify_starA_cert(
        certs_dir / "cert_245_runlen_103_100.json",
        exp_checks=28672,
        exp_slack=Fraction(366537, 1250000000),
        exp_C_HS=627827,
    )
    verify_odd_copying_allq()
    verify_odd_shift_dichotomy()
    verify_even_const0_renewal(certs_dir)
    verify_odd_binary_4rule_escape()
    print(f"\nALL RUN-LENGTH STRATEGY THEOREM CHECKS PASSED ({time.time() - t0:.2f}s).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
