#!/usr/bin/env python3
"""Zero-float exact rational verification of the binary even-m=2 stationary
upper bounds gamma_bar(2,2,3) <= 250/141 (O(1) credit) and <= 16/9 (Section 3.2).
Pure Python 3 stdlib."""
import collections
import json
from itertools import product
import time
from fractions import Fraction
from pathlib import Path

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
    """Sufficient certificate threshold a0(b=1) via Theorem 2.5(2) (exact game threshold W_1^t(2,2,3)=2)."""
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
        with (certs_dir / fname).open("r", encoding="utf-8") as f:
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
        print(f"  [PASS] {fname}: beta_0={beta_0} => gamma_bar <= {Fraction(1, beta_0)}, checks={total_checks}, min_slack={min_sl_all}, sufficient certificate threshold a0(b=1)={a0_b1}/{a0_b1_cons} (exact game threshold W_1^t(2,2,3)=2){hs_msg}")
    print(f"  Suite 2 complete in {time.time() - t0:.2f}s.")


def main() -> int:
    t0 = time.time()
    certs_dir = Path(__file__).resolve().parent / "certs"
    verify_suite2_223_B_upper(certs_dir)
    print(f"ALL (2,2,3) UPPER-BOUND CHECKS PASSED ({time.time() - t0:.2f}s).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
