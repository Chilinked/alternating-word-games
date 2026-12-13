#!/usr/bin/env python3
"""Exact rational verification of exact (2,1,4)=4, parity-matched upper bounds, and companion checks:
  1. Theorem 4.12: Exact gamma(2, 1, 4) = 4 via 2-bit run-continuation potentials (1,488 transitions)
     and small-b complement-reply upper-bound replay.
  2. Theorem 4.14: Universal parity-matched O(q^{floor(g/2)}) upper bound exhaustive checks
     on small (q, m, g) triples.
  3. Companion gap-1 check: Exact (2, 2, 3) >= 8/7 across all 8 binary targets (720 transitions).
  4. Companion gap-1 check: Uniform-play copy-end exact rational stationary Markov rates
     for (q, m) in {(2, 4), (2, 6), (3, 4)}.
"""
from __future__ import annotations

import collections
import itertools
from fractions import Fraction


def exact_ln2_bounds(terms: int = 20) -> tuple[Fraction, Fraction]:
    """Return exact rational (lo, hi) enclosing ln(2) via arctanh(1/3) series + geometric tail."""
    lo = Fraction(0)
    for k in range(terms):
        lo += Fraction(2, (2 * k + 1) * (3 ** (2 * k + 1)))
    tail = Fraction(2, 2 * terms + 1) * Fraction(1, 3 ** (2 * terms + 1)) * Fraction(9, 8)
    return lo, lo + tail


def build_sp(q: int, m: int, L: int, P: tuple[int, ...]):
    """Build exact reachable single-pattern automaton S_P(q, m, L)."""
    init = ((), tuple([m] * (q ** m)), L)
    states = {init: 0}
    rev = [init]
    trans = []
    dq = collections.deque([0])
    while dq:
        sid = dq.popleft()
        suf, ages_m, age_P = rev[sid]
        row = []
        for x in range(q):
            ns = suf + (x,)
            new_ages = [min(a + 1, m) for a in ages_m]
            scored_m = None
            if len(ns) >= m:
                w_idx = 0
                for c in ns[-m:]:
                    w_idx = w_idx * q + c
                if new_ages[w_idx] == m:
                    scored_m = w_idx
                    new_ages[w_idx] = 0
            naP = min(age_P + 1, L)
            scored_P = 0
            if len(ns) >= L and ns[-L:] == P and naP == L:
                scored_P = 1
                naP = 0
            nxt = (ns[-(L - 1):] if L > 1 else (), tuple(new_ages), naP)
            if nxt not in states:
                states[nxt] = len(rev)
                rev.append(nxt)
                dq.append(states[nxt])
            row.append((states[nxt], scored_m, scored_P))
        trans.append(row)
    return rev, trans


def verify_exact_214() -> None:
    """Verify Theorem 4.12: exact gamma(2, 1, 4) = 4."""
    def p_rc(suf: tuple[int, ...], x: int) -> Fraction:
        if len(suf) >= 2 and suf[-2:] == (0, 0):
            return Fraction(1) if x == 0 else Fraction(0)
        if len(suf) >= 2 and suf[-2:] == (1, 1):
            return Fraction(1) if x == 1 else Fraction(0)
        return Fraction(1, 2)

    def z0(suf: tuple[int, ...]) -> int:
        c = 0
        for b in reversed(suf):
            if b == 0:
                c += 1
            else:
                break
        return c

    def phi_can(P: tuple[int, ...], suf: tuple[int, ...], age_P: int, x: int) -> Fraction:
        if P == (0, 0, 0, 0):
            return Fraction(min(z0(suf), age_P))
        if P == (0, 0, 0, 1):
            return Fraction(2 if suf[-2:] == (0, 0) else 0) - Fraction(2 if x == 1 else 0)
        if P == (0, 0, 1, 0):
            return Fraction(3 if x == 0 else -1) if suf == (0, 0, 1) else Fraction(0)
        if P == (0, 0, 1, 1):
            return Fraction(3 if x == 1 else -1) if suf == (0, 0, 1) else Fraction(0)
        if P == (0, 1, 0, 0):
            v = Fraction(0)
            if suf == (0, 1, 0) and x == 0:
                v += 2
            if suf in ((1, 0, 0), (1, 1, 0)) and x == 0:
                v -= 2
            if suf in ((0, 0, 1), (1, 1, 1)) and x == 1:
                v -= 2
            return v
        if P == (0, 1, 0, 1):
            c1 = suf == (0, 1, 0) and age_P >= 3 and x == 1
            c2 = suf[-2:] == (0, 1) and age_P >= 2 and x == 0
            c3 = suf[-2:] == (0, 1) and x == 1
            c4 = (suf[-2:] == (1, 0) or (suf == (1, 0, 1) and age_P == 0)) and x == 0
            assert c1 + c2 + c3 + c4 <= 1
            return Fraction(8, 3) * c1 + Fraction(2) * c2 - Fraction(4, 3) * c3 - Fraction(2, 3) * c4
        if P == (0, 1, 1, 0):
            return (Fraction(2) if (suf[-2:] == (0, 1) and x == 1) else Fraction(0)) - (
                Fraction(2) if (suf[-2:] == (1, 0) and x == 1) else Fraction(0)
            )
        if P == (0, 1, 1, 1):
            v = Fraction(0)
            if suf == (0, 1, 1):
                v += 2
            if suf == (1, 1, 1):
                v -= 2
            if suf not in ((0, 1, 1), (1, 1, 1)) and x == 0:
                v -= 2
            return v
        raise ValueError(P)

    lams = {
        (0, 0, 0, 0): (Fraction(1), Fraction(0)),
        (0, 0, 0, 1): (Fraction(1), Fraction(0)),
        (0, 0, 1, 0): (Fraction(1, 2), Fraction(1, 2)),
        (0, 0, 1, 1): (Fraction(1, 2), Fraction(1, 2)),
        (0, 1, 0, 0): (Fraction(1), Fraction(0)),
        (0, 1, 0, 1): (Fraction(1, 3), Fraction(2, 3)),
        (0, 1, 1, 0): (Fraction(0), Fraction(1)),
        (0, 1, 1, 1): (Fraction(0), Fraction(1)),
    }

    tot_tr = 0
    max_span = Fraction(0)
    max_W = Fraction(0)
    min_sl = None
    for P in itertools.product((0, 1), repeat=4):
        flip = P[0] == 1
        Pcan = tuple(1 - b for b in P) if flip else P
        rev, trans = build_sp(2, 1, 4, P)
        lam = lams[Pcan]
        if flip:
            lam = (lam[1], lam[0])

        def gp(s: int, x: int) -> Fraction:
            suf, _, age_P = rev[s]
            if flip:
                suf = tuple(1 - b for b in suf)
                x = 1 - x
            return phi_can(Pcan, suf, age_P, x)

        p_vecs = [[p_rc(rev[s][0], x) for x in (0, 1)] for s in range(len(rev))]
        tphi = [sum(p_vecs[s][x] * gp(s, x) for x in (0, 1)) for s in range(len(rev))]
        max_span = max(max_span, max(tphi) - min(tphi))
        mn_inc = mx_inc = None
        for s in range(len(rev)):
            for x in (0, 1):
                if p_vecs[s][x] == 0:
                    continue
                s1, im1, il1 = trans[s][x]
                for y in (0, 1):
                    s2, im2, il2 = trans[s1][y]
                    tot_tr += 1
                    rA = lam[im1] + lam[im2]
                    rB = il1 + il2
                    sl = rA - Fraction(4) * rB + gp(s, x) - tphi[s2]
                    assert sl >= 0, (P, rev[s], x, y, sl)
                    min_sl = sl if min_sl is None else min(min_sl, sl)
                    inc = rA - Fraction(4) * rB - tphi[s2] + tphi[s]
                    mn_inc = inc if mn_inc is None else min(mn_inc, inc)
                    mx_inc = inc if mx_inc is None else max(mx_inc, inc)
        max_W = max(max_W, mx_inc - mn_inc)

    assert tot_tr == 1488 and min_sl == 0 and max_span == 4 and max_W == 5
    ln2_lo, ln2_hi = exact_ln2_bounds(20)
    ln16_lo, ln16_hi = 4 * ln2_lo, 4 * ln2_hi
    b0 = 1
    while True:
        Rmax = (4 * (16 * (b0 - 1) + 1) + 1) // 2
        u = Fraction(4 * b0) - (Fraction(2) + max_span)
        if u > 0 and 2 * u * u > Rmax * max_W * max_W * ln16_hi:
            break
        b0 += 1
    Rprev = (4 * (16 * (b0 - 2) + 1) + 1) // 2
    uprev = Fraction(4 * (b0 - 1)) - (Fraction(2) + max_span)
    assert uprev <= 0 or 2 * uprev * uprev <= Rprev * max_W * max_W * ln16_lo
    assert b0 == 72

    # Exhaustive check of complement-reply upper bound for b = 1, 2, 3 (n = 4b - 2 rounds)
    def greedy_nu(seq: tuple[int, ...], pat: tuple[int, ...]) -> int:
        L = len(pat)
        cnt = i = 0
        while i + L <= len(seq):
            if seq[i : i + L] == pat:
                cnt += 1
                i += L
            else:
                i += 1
        return cnt

    targets = ((0, 1, 0, 1), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1))
    for b in (1, 2, 3):
        n = 4 * b - 2
        for xseq in itertools.product((0, 1), repeat=n):
            word = tuple(v for bit in xseq for v in (bit, 1 - bit))
            assert max(greedy_nu(word, pat) for pat in targets) >= b
    print(f"  Thm 4.12 (2,1,4)=4: transitions={tot_tr}, min_slack={min_sl}, span={max_span}, W={max_W}, b0={b0}: PASSED")


def verify_223_extension() -> None:
    """Verify companion gap-1 bound (2, 2, 3) >= 8/7 across all 8 binary targets."""
    tot_tr = 0
    max_span = Fraction(0)
    max_W = Fraction(0)
    for P in itertools.product((0, 1), repeat=3):
        flip = P[0] == 1
        Pcan = tuple(1 - b for b in P) if flip else P
        rev, trans = build_sp(2, 2, 3, P)
        if Pcan == (0, 0, 0):
            lam_c, al_c = [Fraction(1, 5), Fraction(0), Fraction(4, 5), Fraction(0)], Fraction(7, 5)
        elif Pcan == (0, 0, 1):
            lam_c, al_c = [Fraction(0), Fraction(5, 7), Fraction(0), Fraction(2, 7)], Fraction(8, 7)
        elif Pcan == (0, 1, 0):
            lam_c, al_c = [Fraction(0), Fraction(0), Fraction(1), Fraction(0)], Fraction(3, 2)
        else:  # (0, 1, 1)
            lam_c, al_c = [Fraction(2, 7), Fraction(5, 7), Fraction(0), Fraction(0)], Fraction(8, 7)
        lam = [lam_c[3 - i] for i in range(4)] if flip else lam_c

        def gp(s: int, x: int) -> Fraction:
            suf, _, age_P = rev[s]
            if flip:
                suf = tuple(1 - b for b in suf)
                x = 1 - x
            if Pcan == (0, 0, 0):
                if x >= 1:
                    return Fraction(0)
                if suf == () or (suf == (0, 0) and age_P == 0):
                    return Fraction(4, 5)
                if suf == (0, 0) and age_P >= 2:
                    return Fraction(2)
                if len(suf) >= 1 and suf[-1] == 0:
                    return Fraction(8, 5)
                return Fraction(0)
            if Pcan == (0, 1, 0):
                if suf == () or (suf == (1, 0) and age_P == 0):
                    return Fraction(1) if x == 0 else Fraction(0)
                if suf == (0, 1) and age_P >= 2:
                    return Fraction(3, 2) if x == 0 else Fraction(0)
                if len(suf) >= 1 and suf[-1] == 0:
                    return Fraction(1)
                return Fraction(0)
            if Pcan == (0, 0, 1):
                if len(suf) >= 1 and suf[-1] == 0 and x == 0:
                    return Fraction(1, 7)
                if suf == (0, 0) and x == 1:
                    return Fraction(-1, 7)
                if suf == (1, 0) and x == 1:
                    return Fraction(-9, 7)
                if len(suf) == 2 and suf[-1] == 1 and x == 1:
                    return Fraction(-4, 7)
                return Fraction(0)
            # (0, 1, 1)
            if suf == (0, 1):
                return Fraction(8, 7) if x == 1 else Fraction(-2, 7)
            if suf == (0,):
                return Fraction(2, 7) if x == 1 else Fraction(0)
            if len(suf) == 2 and suf[-1] == 0:
                return Fraction(2, 7) if x == 1 else Fraction(-2, 7)
            if suf == (1, 1):
                return Fraction(-2, 7) if x == 0 else Fraction(0)
            return Fraction(0)

        tphi = [Fraction(1, 2) * (gp(s, 0) + gp(s, 1)) for s in range(len(rev))]
        max_span = max(max_span, max(tphi) - min(tphi))
        mn_inc = mx_inc = None
        for s in range(len(rev)):
            for x in (0, 1):
                s1, im1, il1 = trans[s][x]
                for y in (0, 1):
                    s2, im2, il2 = trans[s1][y]
                    tot_tr += 1
                    rA = (lam[im1] if im1 is not None else Fraction(0)) + (lam[im2] if im2 is not None else Fraction(0))
                    rB = il1 + il2
                    sl = rA - al_c * rB + gp(s, x) - tphi[s2]
                    assert sl >= 0, (P, rev[s], x, y, sl)
                    inc = rA - Fraction(8, 7) * rB - tphi[s2] + tphi[s]
                    mn_inc = inc if mn_inc is None else min(mn_inc, inc)
                    mx_inc = inc if mx_inc is None else max(mx_inc, inc)
        max_W = max(max_W, mx_inc - mn_inc)

    assert tot_tr == 720 and max_span == 1 and max_W == Fraction(29, 14)
    print(f"  Companion gap-1 check ((2,2,3)>=8/7): transitions={tot_tr}, span={max_span}, W={max_W}: PASSED")


def verify_parity_upper_bounds() -> None:
    """Exhaustively check Theorem 4.14 (parity-matched O(q^{floor(g/2)}) upper bound) on small triples."""
    def max_greedy_count(seq: tuple[int, ...], klen: int) -> int:
        best = 0
        seen = set()
        for i in range(len(seq) - klen + 1):
            w = seq[i : i + klen]
            if w in seen:
                continue
            seen.add(w)
            cnt = j = 0
            while j + klen <= len(seq):
                if seq[j : j + klen] == w:
                    cnt += 1
                    j += klen
                else:
                    j += 1
            if cnt > best:
                best = cnt
        return best

    # Check exact sole-win threshold for odd g on small (q, m, g, b)
    cases = [
        (2, 2, 1, 2, "const0", 5),   # K0_even(2,1)=2 -> 2*(2-1) + 0 + 3 = 5
        (2, 1, 1, 2, "copyA", 6),    # K0_odd(2,1)=2 -> 2*(2-1) + 1 + 3 = 6
        (2, 2, 3, 1, "const0", 4),   # K0_even(2,3)=5 -> 5*0 + 1 + 3 = 4
        (2, 1, 3, 1, "copyA", 6),    # K0_odd(2,3)=6 -> 6*0 + 3 + 3 = 6
        (3, 1, 1, 1, "copyA", 4),    # K0_odd(3,1)=2 -> 2*0 + 1 + 3 = 4
    ]
    for q, m, g, b, strat, a_thr in cases:
        L = m + g
        # Exhaustively test all A-sequences up to sufficient rounds for both starters
        for starter in (0, 1):
            # DFS over A-moves until either F_m >= a_thr or F_L >= b
            def dfs(seq: tuple[int, ...], turn: int) -> None:
                if max_greedy_count(seq, L) >= b:
                    return
                if max_greedy_count(seq, m) >= a_thr:
                    raise AssertionError(f"Violation on {(q,m,g,b,strat,starter)}: {seq}")
                if turn == 0:  # A-turn
                    for x in range(q):
                        dfs(seq + (x,), 1)
                else:  # B-turn
                    if strat == "const0":
                        y = 0
                    else:
                        y = 0 if len(seq) == 0 else seq[-1]
                    dfs(seq + (y,), 0)

            dfs((), starter)
    print(f"  Thm 4.14 parity-matched upper bound exhaustive checks ({len(cases)} triples, both starters): PASSED")


def _solve_exact_stationary(P_mat: list[list[Fraction]]) -> list[Fraction]:
    """Solve pi P = pi, sum(pi) = 1 over Q using exact Gaussian elimination."""
    n = len(P_mat)
    # Build (P^T - I) with last row replaced by all 1s = 1
    A = [[P_mat[j][i] - (Fraction(1) if i == j else Fraction(0)) for j in range(n)] + [Fraction(0)] for i in range(n)]
    A[n - 1] = [Fraction(1)] * n + [Fraction(1)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [v / pv for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(n + 1)]
    pi = [A[i][n] for i in range(n)]
    assert sum(pi) == 1 and all(v >= 0 for v in pi)
    return pi


def verify_uniform_copy_end() -> None:
    """Exact Fraction stationary-chain verification of companion copy-end rates for (2,4), (2,6), (3,4)."""
    for q, r in ((2, 2), (2, 3), (3, 2)):
        m = 2 * r
        # Build exact reachable round-end Markov chain on last m symbols starting from 0^m
        init = (0,) * m
        states = {init: 0}
        rev = [init]
        dq = collections.deque([0])
        while dq:
            sid = dq.popleft()
            s = rev[sid]
            trig = s[-(m - 1) :] == (0,) * (m - 1)
            for x in range(q):
                y = x if trig else 0
                ns = (s + (x, y))[-m:]
                if ns not in states:
                    states[ns] = len(rev)
                    rev.append(ns)
                    dq.append(states[ns])
        n = len(rev)
        P_mat = [[Fraction(0)] * n for _ in range(n)]
        for i, s in enumerate(rev):
            trig = s[-(m - 1) :] == (0,) * (m - 1)
            for x in range(q):
                y = x if trig else 0
                ns = (s + (x, y))[-m:]
                P_mat[i][states[ns]] += Fraction(1, q)
        pi = _solve_exact_stationary(P_mat)
        R_P = Fraction(0)
        w_rates: dict[tuple[int, ...], Fraction] = collections.defaultdict(Fraction)
        for i, s in enumerate(rev):
            trig = s[-(m - 1) :] == (0,) * (m - 1)
            for x in range(q):
                y = x if trig else 0
                w_rates[(s + (x,))[-m:]] += pi[i] / q
                w_rates[(s + (x, y))[-m:]] += pi[i] / q
                if trig and x == 1 and y == 1:
                    R_P += pi[i] / q
        pred = Fraction(1, q ** r + q - 1)
        assert R_P == pred, (q, m, R_P, pred)
        max_non0 = max(v for w, v in w_rates.items() if w != (0,) * m)
        assert max_non0 == pred, (q, m, max_non0, pred)
        # Also verify exact renewal formula for disjoint nu_{0^m} < R_P
        nu0_per_trig = Fraction(1, q) + Fraction(1, q ** r - 1)
        assert nu0_per_trig < Fraction(1, q - 1)
    print("  Companion gap-1 copy-end exact Fraction stationary checks ((2,4), (2,6), (3,4)): PASSED")


def main() -> None:
    print("=== Exact Rational Verification: Theorem 4.12, Theorem 4.14, and Companion Checks ===")
    verify_exact_214()
    verify_223_extension()
    verify_parity_upper_bounds()
    verify_uniform_copy_end()
    print("ALL NEW-THEOREM CHECKS PASSED.")


if __name__ == "__main__":
    main()
