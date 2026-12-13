#!/usr/bin/env python3
"""Pure-stdlib exact integer / fractions.Fraction verifier for the (2, 6, 7) lower bound:
    gamma(2, 6, 7) >= 251/250 = 1.004 > 1  (Theorem 3.1)

Reads certs/cert_267_8bit_251_250.json, constructs all 64 FULL UNPRUNED 8-bit single-pattern
automata S_P^{(8)}(2, 6, 7) (covering all 128 binary patterns by bit-complement symmetry),
pulls back phi(s, x) := phi_pruned(pi(s), x), and verifies (*_A) on EVERY reachable transition
(1,546,632 canonical / 3,093,264 total transitions) in exact scaled arbitrary-precision integer
and fractions.Fraction arithmetic (zero floating-point arithmetic and zero math import).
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
        for b in wt:
            v = (v << 1) | b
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
    cert_path = os.path.join(here, "certs", "cert_267_8bit_251_250.json")
    with open(cert_path, "r") as f:
        data = json.load(f)

    q = data["game"]["q"]
    m = data["game"]["m"]
    L = data["game"]["L"]
    suf_len = data["suf_len"]
    assert (q, m, L, suf_len) == (2, 6, 7, 8)
    assert data["complement_symmetric"] is True

    alpha0 = Fraction(data["alpha0"][0], data["alpha0"][1])
    assert alpha0 == Fraction(251, 250)
    a_num, a_den = alpha0.numerator, alpha0.denominator
    D_p = data["policy_denom"]
    D_c = data["cert_denom"]
    assert D_p % 2 == 0
    half_Dp = D_p // 2
    pol_nums = data["policy_numerators"]
    assert len(pol_nums) == (1 << (suf_len - 1))
    assert all(0 < k < D_p for k in pol_nums), "Expected strictly interior policy!"

    half = 1 << (suf_len - 1)
    mask = (1 << suf_len) - 1
    D_tot = a_den * D_p * D_c
    ad_Dp = a_den * D_p
    an_Dp_Dc = a_num * D_p * D_c

    pats = [tuple((p >> (L - 1 - i)) & 1 for i in range(L)) for p in range(1 << (L - 1))]
    assert len(pats) == 64

    tot_states = 0
    tot_checks = 0
    min_sl_int_global = None
    max_span = Fraction(0)
    max_W = Fraction(0)

    for P in pats:
        P_str = "".join(map(str, P))
        orb = data["orbits"][P_str]
        lam_ints = orb["lambda_numerators"]
        assert len(lam_ints) == (1 << m) and all(k >= 0 for k in lam_ints) and sum(lam_ints) == D_c

        rev_p = build_pruned_rev(m, L, P, suf_len)
        phi_nums = orb["phi_pruned_numerators"]
        assert len(phi_nums) == len(rev_p)
        phi_map = {st: (a, b) for st, (a, b) in zip(rev_p, phi_nums)}

        # Verify on FULL UNPRUNED S_P^{(8)}(2, 6, 7) in exact scaled arbitrary-precision integers!
        states, rev, trans = build_unpruned_sp(m, L, P, suf_len)
        nS = len(states)
        phi0 = [0] * nS
        phi1 = [0] * nS
        tphi_int = [0] * nS  # exact value = tphi_int[s] / (D_p * D_c)
        for s in range(nS):
            suf = rev[s][0]
            if len(suf) < suf_len:
                p1_i = half_Dp
            else:
                v = 0
                for b in suf[-suf_len:]:
                    v = (v << 1) | b
                p1_i = pol_nums[v] if v < half else (D_p - pol_nums[mask - v])
            p0_i = D_p - p1_i
            f0, f1 = phi_map[prune_state(rev[s], m, L, P)]
            phi0[s] = f0
            phi1[s] = f1
            tphi_int[s] = p0_i * f0 + p1_i * f1

        p_min_sl = None
        p_min_dM = None
        p_max_dM = None
        p_chk = 0
        for s in range(nS):
            tp_s = a_den * tphi_int[s]
            for x in (0, 1):
                s1, im1, il1 = trans[s][x]
                l1 = lam_ints[im1] if im1 is not None else 0
                ph_sx = phi0[s] if x == 0 else phi1[s]
                for y in (0, 1):
                    s2, im2, il2 = trans[s1][y]
                    l12 = l1 + (lam_ints[im2] if im2 is not None else 0)
                    rB = il1 + il2
                    tp_s2 = a_den * tphi_int[s2]
                    base = ad_Dp * l12 - an_Dp_Dc * rB - tp_s2
                    sl = base + ad_Dp * ph_sx
                    assert sl >= 0, f"FAILED at P={P_str}, s={s}, x={x}, y={y}: slack={Fraction(sl, D_tot)}"
                    if p_min_sl is None or sl < p_min_sl:
                        p_min_sl = sl
                    dM = base + tp_s
                    if p_min_dM is None or dM < p_min_dM:
                        p_min_dM = dM
                    if p_max_dM is None or dM > p_max_dM:
                        p_max_dM = dM
                    p_chk += 1

        sp = Fraction(max(tphi_int) - min(tphi_int), D_p * D_c)
        W = Fraction(p_max_dM - p_min_dM, D_tot)
        tot_states += nS
        tot_checks += p_chk
        if min_sl_int_global is None or p_min_sl < min_sl_int_global:
            min_sl_int_global = p_min_sl
        if sp > max_span:
            max_span = sp
        if W > max_W:
            max_W = W

    min_slack = Fraction(min_sl_int_global, D_tot)

    # Sufficient stopped-lift threshold b_0 at a=1 via Theorem 2.5(1) (thm:stopped-lift):
    # D_max <= 7 * (128 * (b - 1) + 1) = 896*b - 889 -> R_max = ceil(D_max/2) = 448*b - 444.
    # Pure-Fraction bracket on ln(128) = 7*ln(2) via ln(2) = 2 * sum_{k>=0} 1/((2k+1)*3^(2k+1)):
    N = 15
    ln2_lo = sum(Fraction(2, (2 * k + 1) * (3 ** (2 * k + 1))) for k in range(N))
    ln2_hi = ln2_lo + Fraction(2, (2 * N + 1) * (3 ** (2 * N + 1))) * Fraction(9, 8)
    ln128_lo = 7 * ln2_lo
    ln128_hi = 7 * ln2_hi
    assert Fraction(4852030, 1000000) < ln128_lo < ln128_hi < Fraction(4852031, 1000000)

    def passes_exact(b, ln128_ub):
        u = alpha0 * b - 2 - max_span
        if u <= 0:
            return False
        return max_W * max_W * (448 * b - 444) * ln128_ub < 2 * u * u

    assert not passes_exact(34412, ln128_lo), "Expected b=34412 to fail!"
    assert passes_exact(34413, ln128_hi), "Expected b=34413 to pass!"

    print(f"[PASS] EXACT UNPRUNED VERIFICATION OF gamma(2, 6, 7) >= {alpha0} = {float(alpha0):.6f} > 1!")
    print(f"  64 canonical patterns (128 by complement symmetry), strictly interior 8-bit D_p={D_p}:")
    print(f"  {tot_states:,} unpruned states ({2*tot_states:,} all 128), {tot_checks:,} checks ({2*tot_checks:,} all 128).")
    print(f"  Exact min_slack = {min_slack} (> 0)")
    print(f"  Exact span_A    = {max_span} (~= {float(max_span):.6f})")
    print(f"  Exact W_supp^A  = {max_W} (~= {float(max_W):.6f})")
    print(f"  Sufficient stopped-lift threshold b_0 at a=1: 34413 (proved via exact Fraction bracket on ln 128).")
    print(f"Elapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
