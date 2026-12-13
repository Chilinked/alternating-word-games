#!/usr/bin/env python3
"""Pure-stdlib exact fractions.Fraction verifier for the (2, 3, 4) lower bound:
    gamma(2, 3, 4) >= 31/25 = 1.24  (Theorem 3.1)

Reads certs/cert_234_8bit_31_25.json, constructs the FULL UNPRUNED 8-bit single-pattern
automata S_P^{(8)}(2, 3, 4) for all 8 canonical patterns P (P[1]=0; covering all 16
by complement symmetry), pulls back phi(s, x) := phi_pruned(pi(s), x), and verifies
(*_A) on EVERY reachable transition in exact fractions.Fraction arithmetic (zero floats).
"""
import collections
import json
import os
import time
from fractions import Fraction


def build_unpruned_sp(m, L, P_bits, suf_len):
    init = ((), (), L)
    states = {init: 0}
    queue = collections.deque([init])
    trans = []
    def w2i(wt):
        v = 0
        for b in wt: v = (v << 1) | b
        return v
    while queue:
        suf, am, ap = queue.popleft()
        row = []
        for x in (0, 1):
            ns = suf + (x,)
            nam = {wt: ag + 1 for wt, ag in am if ag + 1 < m}
            im = None
            if len(ns) >= m and ns[-m:] not in nam:
                nam[ns[-m:]] = 0
                im = w2i(ns[-m:])
            nap = min(ap + 1, L)
            il = 0
            if len(ns) >= L and ns[-L:] == P_bits and nap == L:
                nap = 0
                il = 1
            nst = (ns[-suf_len:], tuple(sorted(nam.items())), nap)
            if nst not in states:
                states[nst] = len(states)
                queue.append(nst)
            row.append((states[nst], im, il))
        trans.append(row)
    rev = [None] * len(states)
    for st, i in states.items():
        rev[i] = st
    return states, rev, trans


def prune_state(st, m, L, P_bits):
    suf, am, ap = st
    live = []
    for wt, ag in am:
        for k in range(ag + 1, m):
            if len(suf) >= k and wt[:k] == suf[-k:]:
                live.append((wt, ag))
                break
    live.sort()
    nap = ap
    if nap < L:
        pal = False
        for k in range(nap + 1, L):
            if len(suf) >= k and P_bits[:k] == suf[-k:]:
                pal = True
                break
        if not pal:
            nap = L
    return (suf, tuple(live), nap)


def build_pruned_rev(m, L, P_bits, suf_len):
    init = ((), (), L)
    states = {init: 0}
    queue = collections.deque([init])
    while queue:
        suf, am, ap = queue.popleft()
        for x in (0, 1):
            ns = suf + (x,)
            nam = {wt: ag + 1 for wt, ag in am if ag + 1 < m}
            if len(ns) >= m and ns[-m:] not in nam:
                nam[ns[-m:]] = 0
            nap = min(ap + 1, L)
            if len(ns) >= L and ns[-L:] == P_bits and nap == L:
                nap = 0
            nst = prune_state((ns[-suf_len:], tuple(sorted(nam.items())), nap), m, L, P_bits)
            if nst not in states:
                states[nst] = len(states)
                queue.append(nst)
    rev = [None] * len(states)
    for st, i in states.items():
        rev[i] = st
    return rev


def main():
    t0 = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "certs", "cert_234_8bit_31_25.json")
    with open(cert_path, "r") as f:
        data = json.load(f)

    q = data["game"]["q"]
    m = data["game"]["m"]
    L = data["game"]["L"]
    suf_len = data["suf_len"]
    assert (q, m, L, suf_len) == (2, 3, 4, 8)
    assert data["complement_symmetric"] is True

    alpha0 = Fraction(data["alpha0"][0], data["alpha0"][1])
    D_p = data["policy_denom"]
    D_c = data["cert_denom"]
    pol_nums = data["policy_numerators"]
    assert len(pol_nums) == (1 << (suf_len - 1))
    assert all(0 <= k <= D_p for k in pol_nums)
    policy_fracs = [Fraction(k, D_p) for k in pol_nums]

    def get_p1(suf):
        if len(suf) < suf_len:
            return Fraction(1, 2)
        v = 0
        for b in suf[-suf_len:]:
            v = (v << 1) | b
        half = 1 << (suf_len - 1)
        mask = (1 << suf_len) - 1
        return policy_fracs[v] if v < half else (1 - policy_fracs[mask - v])

    pats = [tuple((p >> (L - 1 - i)) & 1 for i in range(L)) for p in range(1 << (L - 1))]
    assert len(pats) == 8

    tot_states = 0
    tot_checks = 0
    min_slack = None
    max_span = Fraction(0)
    max_W = Fraction(0)

    for P in pats:
        P_str = "".join(map(str, P))
        orb = data["orbits"][P_str]
        lam_nums = orb["lambda_numerators"]
        assert len(lam_nums) == (1 << m) and all(k >= 0 for k in lam_nums) and sum(lam_nums) == D_c
        lam = [Fraction(k, D_c) for k in lam_nums]

        rev_p = build_pruned_rev(m, L, P, suf_len)
        phi_nums = orb["phi_pruned_numerators"]
        assert len(phi_nums) == len(rev_p)
        phi_map = {st: (Fraction(a, D_c), Fraction(b, D_c)) for st, (a, b) in zip(rev_p, phi_nums)}

        # Verify on FULL UNPRUNED S_P^{(8)}(2, 3, 4)
        states, rev, trans = build_unpruned_sp(m, L, P, suf_len)
        nS = len(states)
        p_vecs = []
        phi_full = []
        tphi = []
        for s in range(nS):
            p1 = get_p1(rev[s][0])
            p0 = 1 - p1
            p_vecs.append((p0, p1))
            ps = prune_state(rev[s], m, L, P)
            f0, f1 = phi_map[ps]
            phi_full.append((f0 if p0 > 0 else Fraction(0), f1 if p1 > 0 else Fraction(0)))
            tphi.append(p0 * phi_full[-1][0] + p1 * phi_full[-1][1])

        p_min_sl = None
        p_min_dM = None
        p_max_dM = None
        p_chk = 0
        for s in range(nS):
            for x in (0, 1):
                if p_vecs[s][x] == 0:
                    continue
                s1, im1, il1 = trans[s][x]
                for y in (0, 1):
                    s2, im2, il2 = trans[s1][y]
                    rA = (lam[im1] if im1 is not None else Fraction(0)) + (lam[im2] if im2 is not None else Fraction(0))
                    rB = il1 + il2
                    sl = rA - alpha0 * rB + phi_full[s][x] - tphi[s2]
                    assert sl >= 0, f"FAILED at P={P_str}, s={s}, x={x}, y={y}: slack={sl}"
                    if p_min_sl is None or sl < p_min_sl:
                        p_min_sl = sl
                    dM = rA - alpha0 * rB - tphi[s2] + tphi[s]
                    if p_min_dM is None or dM < p_min_dM:
                        p_min_dM = dM
                    if p_max_dM is None or dM > p_max_dM:
                        p_max_dM = dM
                    p_chk += 1

        sp = max(tphi) - min(tphi)
        W = p_max_dM - p_min_dM
        tot_states += nS
        tot_checks += p_chk
        if min_slack is None or p_min_sl < min_slack:
            min_slack = p_min_sl
        if sp > max_span:
            max_span = sp
        if W > max_W:
            max_W = W

    # Sufficient stopped-lift threshold b_0 at a=1 via Theorem 2.5(1) (thm:stopped-lift)
    # Inequality: 2 + span_A + W_supp * sqrt((32*b - 30) * ln(16) / 2) < alpha0 * b
    # Equivalently (LHS - RHS < 0): W_supp^2 * (32*b - 30) * ln(16) / 2 < (alpha0*b - 2 - span_A)^2
    # Pure-Fraction bracket on ln(16) = 4*ln(2) via ln(2) = 2 * sum_{k>=0} 1/((2k+1)*3^(2k+1)):
    # Truncating at N=15 gives partial sum S_N < ln(2) < S_N + (2/((2N+1)*3^(2N+1))) * (9/8).
    N = 15
    ln2_lo = sum(Fraction(2, (2 * k + 1) * (3 ** (2 * k + 1))) for k in range(N))
    ln2_hi = ln2_lo + Fraction(2, (2 * N + 1) * (3 ** (2 * N + 1))) * Fraction(9, 8)
    ln16_lo = 4 * ln2_lo
    ln16_hi = 4 * ln2_hi
    assert Fraction(2772588, 1000000) < ln16_lo < ln16_hi < Fraction(2772589, 1000000)
    def passes_exact(b, ln16_ub):
        u = alpha0 * b - 2 - max_span
        if u <= 0:
            return False
        return max_W * max_W * (32 * b - 30) * ln16_ub < 2 * u * u

    assert not passes_exact(282, ln16_lo), "Expected b=282 to fail!"
    assert passes_exact(283, ln16_hi), "Expected b=283 to pass!"

    print(f"[PASS] EXACT UNPRUNED VERIFICATION OF gamma(2, 3, 4) >= {alpha0} = {float(alpha0):.6f}!")
    print(f"  8 canonical patterns (16 by complement symmetry): {tot_states:,} unpruned states ({2*tot_states:,} all 16), {tot_checks:,} checks ({2*tot_checks:,} all 16).")
    print(f"  Exact min_slack = {min_slack} (> 0)")
    print(f"  Exact span_A    = {max_span} (~= {float(max_span):.6f})")
    print(f"  Exact W_supp^A  = {max_W} (~= {float(max_W):.6f})")
    print(f"  Sufficient stopped-lift threshold b_0 at a=1: 283 (proved via exact Fraction bracket on ln 16).")
    print(f"Elapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
