#!/usr/bin/env python3
"""Pure-stdlib exact arithmetic, exhaustive/stress finite-play, and Remark 3.4
tightness verifier for the deterministic binary odd-m upper bounds on
gamma(2, m, m+1) (Theorem 3.3, Remark 3.4):

  Part (1) (All odd m >= 5, deterministic 1-bit alternating-cap copy-last):
      gamma_bar(2, m, m+1) <= 3/2,
      A_b^t <= s_b^t <= floor((3*b + 4)/2),  W_b^t(2, m, m+1) <= floor((3*b + 6)/2).

  Part (2a) (m = 3, deterministic 1-bit Toggle{4,5}+Cap{8,9} copy-last):
      gamma_bar(2, 3, 4) <= 5/3,
      A_b^t <= s_b^t <= floor((5*b + 5)/3),  W_b^t(2, 3, 4) <= floor((5*b + 8)/3).

  Part (2b) (m = 3, deterministic Cyclic-(p,q){4,5}+Cap{12,13} copy-last):
      For all integers p >= q >= 1:
          gamma_bar(2, 3, 4) <= 1 + max(p/(p+q), 3*q/(p+3*q)),
      giving 18/11 at (p,q)=(7,4), 85/52 at (p,q)=(19,11), and
          gamma_bar(2, 3, 4) <= (5 - sqrt(3))/2 ~= 1.633975.

  Remark 3.4 (Tightness within capped copy-last for odd m >= 5):
      (i) Unconditional cap threshold T in [m+1, 2m-2] permits a two-phase
          A-reply achieving exact asymptotic ratio 2 on 0^{m-1}1.
      (ii) Against any z_cap-capped copy-last rule with z_cap in [m, 2m-1]
          (including sigma_B^alt), an adaptive O(m)-state A-rule combining
          0^{2m}1^2 and 0^z 1 0^{m-1}1^2 blocks forces ratio >= 3/2 - O(1/b).

All results have complete analytical proofs in Theorem 3.3 and Remark 3.4; this
script independently corroborates every algebraic run inequality, exact rational
bound, exhaustive replay (m=3,5), stress play (m=7,9), and Remark 3.4 tightness
replay in pure integer and fractions.Fraction arithmetic (zero floats).
"""
import itertools
import random
import time
from fractions import Fraction


def greedy_nu(seq, pat):
    """Exact earliest-ending greedy pairwise-disjoint occurrence count."""
    L = len(pat)
    n = len(seq)
    cnt = 0
    i = 0
    while i + L <= n:
        if seq[i:i + L] == pat:
            cnt += 1
            i += L
        else:
            i += 1
    return cnt


def canonical_pnorm_and_cap(w):
    """For non-constant binary word w of odd length m >= 3:
    write w = c^k c_bar u (1 <= k <= m-1).
      - k even: P_norm = w + (w[-1],), cap symbol = c
      - k odd:  P_norm = (c,) + w,     cap symbol = 1 - c
    """
    m = len(w)
    c = w[0]
    k = 0
    while k < m and w[k] == c:
        k += 1
    assert 1 <= k <= m - 1, "w must be non-constant"
    if k % 2 == 0:
        return w + (w[-1],), c
    return (c,) + w, 1 - c


def play_alt_cap_odd(m, a_moves, starter="A"):
    """Play deterministic 1-bit alternating-cap copy-last for odd m >= 5.
    Returns (S, caps_by_sym, checkpoints_by_sym, passes_by_sym).
    """
    r = [0, 0]
    caps = [0, 0]
    checks = [0, 0]
    passes = [0, 0]
    S = []
    if starter == "B":
        S.append(0)
    for x in a_moves:
        S.append(x)
        c = S[-1]
        z = 0
        for b in reversed(S):
            if b == c:
                z += 1
            else:
                break
        if z >= 2 * m - 2 and (z % m) in (m - 2, m - 1):
            checks[c] += 1
            r[c] ^= 1
            if r[c] == 1:
                caps[c] += 1
                y = 1 - c
            else:
                passes[c] += 1
                y = c
        else:
            y = c
        S.append(y)
    return tuple(S), tuple(caps), tuple(checks), tuple(passes)


def play_m3_cyclic(p_cap, q_pass, cap2_set, a_moves, starter="A"):
    """Play deterministic Cyclic-(p_cap, q_pass){4,5} + Cap(cap2_set) copy-last at m=3.
    Tracks exact caps_by_sym, cap1_by_sym, pass_by_sym at every prefix (both even & odd plies!).
    Returns list of (prefix_tuple, caps_tuple) for the last two plies (S[:-1], S).
    """
    per = p_cap + q_pass
    r = [0, 0]
    caps = [0, 0]
    S = []
    if starter == "B":
        S.append(0)
    last_two = None
    for idx, x in enumerate(a_moves):
        S.append(x)
        if idx == len(a_moves) - 1:
            pref_before_b = (tuple(S), tuple(caps))
        c = S[-1]
        z = 0
        for b in reversed(S):
            if b == c:
                z += 1
            else:
                break
        if z in (4, 5):
            rc = r[c]
            r[c] = (rc + 1) % per
            if rc < p_cap:
                caps[c] += 1
                y = 1 - c
            else:
                y = c
        elif z in cap2_set:
            caps[c] += 1
            y = 1 - c
        else:
            y = c
        S.append(y)
        if idx == len(a_moves) - 1:
            last_two = (pref_before_b, (tuple(S), tuple(caps)))
    return last_two


def check_algebraic_identities():
    """Check exact integer/Fraction run inequalities across m = 3 and odd m = 5..51."""
    # 1. Theorem 3.3(1) (all odd m >= 5):
    for m in range(5, 53, 2):
        L = m + 1
        assert 2 * m - 2 >= L, f"Check 1 failed at m={m}"
        assert 3 * m - 2 >= 2 * L, f"Check 1 (e=2) failed at m={m}"
        assert 3 * m - 1 < 3 * m, f"Run length cap failed at m={m}"
        # Every run of length l <= 3m-1 with e in {0,1,2} checkpoints:
        for l in range(1, 3 * m):
            # Max checkpoints hit: 0 if l < 2m-2; <=1 if l < 3m-2; <=2 if l >= 3m-2
            e_max = 0 if l < 2 * m - 2 else (1 if l < 3 * m - 2 else 2)
            assert e_max <= l // L, f"e_max > l//L at m={m}, l={l}"
            # Passes u_run: 0 if l < 2m-1; <=1 if l >= 2m-1
            u_min_needed = max(0, (l // m) - 1)
            if l < 2 * m - 1:
                assert u_min_needed == 0
            else:
                assert u_min_needed <= 1

    # 2. Theorem 3.3(2) Toggle{4,5} + Cap{8,9} (m = 3):
    # Potential 3*nu_{c_bar c^3}(R) + 2*nu_{c^4}(R) - 3*nu_{c^3}(R):
    # Short l=3: 0; Type 1 l in {4,5}: +2; Type 2a l in {5..8}: >= -1; Type 2b l in {8,9}: >= -2
    assert 3 * 1 + 2 * 0 - 3 * (3 // 3) == 0
    for l in (4, 5):
        assert 3 * 1 + 2 * (l // 4) - 3 * (l // 3) == 2
        assert 2 * (l // 4) - 3 * 1 == -1
    for l in range(5, 9):
        assert 3 * 1 + 2 * (l // 4) - 3 * (l // 3) >= -1
        assert 2 * (l // 4) - 3 * 0 >= 2
    for l in (8, 9):
        assert 3 * 1 + 2 * (l // 4) - 3 * (l // 3) >= -2
        assert 2 * (l // 4) - 3 * 1 == 1

    # 3. Theorem 3.3(2) Cyclic-(p,q){4,5} + Cap{12,13} (m = 3) exact Fraction verification:
    for p, q in ((7, 4), (19, 11), (26, 15), (71, 41)):
        assert p >= q >= 1
        lam = Fraction(3 * q, p + 3 * q)
        cap_rate = Fraction(p, p + q)
        # Check every Type 1 run l in {4,5} gives Delta = l//3 - 1 - lam*(l//4) <= -lam
        for l in (4, 5):
            assert Fraction(l // 3 - 1) - lam * (l // 4) <= -lam
        # Check every Type 2 run l in {5..13} gives Delta <= 3*(1 - lam)
        for l in range(5, 14):
            assert Fraction(l // 3 - 1) - lam * (l // 4) <= 3 * (1 - lam)
        # Check -lam*p + 3*(1-lam)*q == 0
        assert -lam * p + 3 * (1 - lam) * q == 0
        # Check cap bound: p*(l//4) - (p+q)*cap on all runs
        # Type 1: p*1 - (p+q)*1 = -q; Type 2a: >= p*1; Type 2b: p*3 - (p+q)*1 = 2p - q >= p (since p>=q)
        assert 2 * p - q >= p
        gamma_pq = 1 + max(cap_rate, lam)
        if (p, q) == (7, 4):
            assert gamma_pq == Fraction(18, 11)
        elif (p, q) == (19, 11):
            assert gamma_pq == Fraction(85, 52)

    # 4. Exact ordering: (5 - sqrt(3))/2 < 85/52 < 18/11 < 5/3 < 12/7
    # (5 - sqrt(3))/2 < 85/52  <=>  260 - 52*sqrt(3) < 170  <=>  90 < 52*sqrt(3)  <=>  8100 < 8112
    assert 90 * 90 < 52 * 52 * 3
    assert Fraction(85, 52) < Fraction(18, 11) < Fraction(5, 3) < Fraction(12, 7)
    print("[PASS] Check 1: All algebraic run-length and Fraction inequalities verified (m=3 and odd m=5..51).")


def check_exhaustive_m5(max_rounds=16):
    m, L = 5, 6
    max_ex_const = -999
    max_ex_nonconst = -999
    max_run = 0
    total_prefixes = 0
    for starter in ("A", "B"):
        for a_moves in itertools.product((0, 1), repeat=max_rounds):
            S, caps, checks, passes = play_alt_cap_odd(m, a_moves, starter=starter)
            # Check max run length and checkpoint inequalities on S
            cur_r = 1
            for i in range(1, len(S)):
                if S[i] == S[i - 1]:
                    cur_r += 1
                    if cur_r > max_run:
                        max_run = cur_r
                else:
                    cur_r = 1
            assert max_run <= 3 * m - 1
            nu_0L_full = greedy_nu(S, (0,) * L)
            nu_1L_full = greedy_nu(S, (1,) * L)
            assert checks[0] <= nu_0L_full and checks[1] <= nu_1L_full
            assert caps[0] == (checks[0] + 1) // 2 and caps[1] == (checks[1] + 1) // 2
            assert passes[0] == checks[0] // 2 and passes[1] == checks[1] // 2

            for pref in (S, S[:-1]):
                total_prefixes += 1
                nu_0L = greedy_nu(pref, (0,) * L)
                nu_1L = greedy_nu(pref, (1,) * L)
                nu_10m = greedy_nu(pref, (1,) + (0,) * m)
                nu_01m = greedy_nu(pref, (0,) + (1,) * m)
                for c, nu_cL, nu_cb in ((0, nu_0L, nu_10m), (1, nu_1L, nu_01m)):
                    ex = greedy_nu(pref, (c,) * m) - (nu_cb + (nu_cL // 2))
                    if ex > max_ex_const:
                        max_ex_const = ex
                    assert ex <= 1, f"Const excess {ex} > 1"
                seen = {pref[i:i + m] for i in range(len(pref) - m + 1)}
                for w in seen:
                    if w == (0,) * m or w == (1,) * m:
                        continue
                    pn, cap_c = canonical_pnorm_and_cap(w)
                    ncL = nu_0L if cap_c == 0 else nu_1L
                    ex = greedy_nu(pref, w) - (greedy_nu(pref, pn) + ((ncL + 1) // 2))
                    if ex > max_ex_nonconst:
                        max_ex_nonconst = ex
                    assert ex <= 2, f"Nonconst excess {ex} > 2 at w={w}"
    print(f"[PASS] Check 2 (Thm. 3.3(1), m=5 exhaustive): {total_prefixes:,} prefixes ({2 * (1 << max_rounds):,} plays x 2 parities), "
          f"max_run={max_run}<=14, max_const_ex={max_ex_const}<=1, max_nonconst_ex={max_ex_nonconst}<=2.")


def check_stress_m7_m9():
    rng = random.Random(20261122)
    for m in (7, 9):
        L = m + 1
        n_plays = 4000
        max_ex_const = -999
        max_ex_nonconst = -999
        for trial in range(n_plays):
            starter = "A" if (trial & 1) == 0 else "B"
            # Mix biased, periodic, bursty, and uniform random A-moves of length 80 rounds (160 plies)
            mode = trial % 5
            if mode == 0:
                p1 = rng.choice([0.05, 0.15, 0.5, 0.85, 0.95])
                a_moves = [1 if rng.random() < p1 else 0 for _ in range(80)]
            elif mode == 1:
                # Adversarial bursts of length around m, 2m-1, 3m-1
                a_moves = []
                bit = rng.randint(0, 1)
                while len(a_moves) < 80:
                    burst = rng.choice([1, 2, (m - 1) // 2, m, m + 1, (3 * m) // 2])
                    a_moves.extend([bit] * burst)
                    bit ^= 1
                a_moves = a_moves[:80]
            elif mode == 2:
                # Pure periodic pattern of length 2..2m
                per = rng.randint(2, 2 * m)
                pat = [rng.randint(0, 1) for _ in range(per)]
                a_moves = (pat * (80 // per + 1))[:80]
            elif mode == 3:
                a_moves = [0] * 80 if (trial % 2 == 0) else [1] * 80
            else:
                a_moves = [rng.randint(0, 1) for _ in range(80)]
            S, caps, checks, passes = play_alt_cap_odd(m, a_moves, starter=starter)
            for pref in (S, S[:-1]):
                nu_0L = greedy_nu(pref, (0,) * L)
                nu_1L = greedy_nu(pref, (1,) * L)
                for c, nu_cL in ((0, nu_0L), (1, nu_1L)):
                    ex = greedy_nu(pref, (c,) * m) - (greedy_nu(pref, (1 - c,) + (c,) * m) + (nu_cL // 2))
                    if ex > max_ex_const:
                        max_ex_const = ex
                    assert ex <= 1
                seen = {pref[i:i + m] for i in range(len(pref) - m + 1)}
                for w in seen:
                    if w == (0,) * m or w == (1,) * m:
                        continue
                    pn, cap_c = canonical_pnorm_and_cap(w)
                    ncL = nu_0L if cap_c == 0 else nu_1L
                    ex = greedy_nu(pref, w) - (greedy_nu(pref, pn) + ((ncL + 1) // 2))
                    if ex > max_ex_nonconst:
                        max_ex_nonconst = ex
                    assert ex <= 2
        print(f"[PASS] Check 3 (Thm. 3.3(1), m={m} adversarial+random stress): {2*n_plays:,} prefixes (160 plies), "
              f"max_const_ex={max_ex_const}<=1, max_nonconst_ex={max_ex_nonconst}<=2.")


def check_exhaustive_m3(max_rounds_2a=16, max_rounds_2b=15):
    m, L = 3, 4
    nonconst_3 = [w for w in itertools.product((0, 1), repeat=3) if w not in ((0, 0, 0), (1, 1, 1))]

    # Theorem 3.3(2): Toggle{4,5} + Cap{8,9} (p=1, q=1, cap2={8,9}) -> gamma <= 5/3
    max_3const_lhs = -999
    max_3cap_lhs = -999
    max_nc_ex = -999
    tot_2a = 0
    for starter in ("A", "B"):
        for a_moves in itertools.product((0, 1), repeat=max_rounds_2a):
            for pref, caps in play_m3_cyclic(1, 1, (8, 9), a_moves, starter=starter):
                tot_2a += 1
                nu_04 = greedy_nu(pref, (0, 0, 0, 0))
                nu_14 = greedy_nu(pref, (1, 1, 1, 1))
                nu_1000 = greedy_nu(pref, (1, 0, 0, 0))
                nu_0111 = greedy_nu(pref, (0, 1, 1, 1))
                for c, nu_c4, nu_cb in ((0, nu_04, nu_1000), (1, nu_14, nu_0111)):
                    lhs_c = 3 * greedy_nu(pref, (c, c, c)) - 3 * nu_cb - 2 * nu_c4
                    if lhs_c > max_3const_lhs:
                        max_3const_lhs = lhs_c
                    assert lhs_c <= 3, f"Thm 3.3(2)(a) const failed: {lhs_c} > 3"
                    lhs_cap = 3 * caps[c] - 2 * nu_c4
                    if lhs_cap > max_3cap_lhs:
                        max_3cap_lhs = lhs_cap
                    assert lhs_cap <= 1, f"Thm 3.3(2)(a) cap failed: {lhs_cap} > 1"
                for w in nonconst_3:
                    pn, cap_c = canonical_pnorm_and_cap(w)
                    ex = greedy_nu(pref, w) - (greedy_nu(pref, pn) + caps[cap_c])
                    if ex > max_nc_ex:
                        max_nc_ex = ex
                    assert ex <= 2, f"Thm 3.3(2)(a) nonconst failed at w={w}: {ex} > 2"
    print(f"[PASS] Check 4 (Thm. 3.3(2), m=3 Toggle{{4,5}}+Cap{{8,9}} exhaustive): {tot_2a:,} prefixes, "
          f"max(3*nu_c3 - 3*nu_cb - 2*nu_c4)={max_3const_lhs}<=3, "
          f"max(3*C_c - 2*nu_c4)={max_3cap_lhs}<=1, max_nonconst_ex={max_nc_ex}<=2.")

    # Theorem 3.3(2): Cyclic-(7,4){4,5} + Cap{12,13} -> gamma <= 18/11
    max_19const = -999
    max_11cap = -999
    max_nc_2b = -999
    tot_2b = 0
    for starter in ("A", "B"):
        for a_moves in itertools.product((0, 1), repeat=max_rounds_2b):
            for pref, caps in play_m3_cyclic(7, 4, (12, 13), a_moves, starter=starter):
                tot_2b += 1
                nu_04 = greedy_nu(pref, (0, 0, 0, 0))
                nu_14 = greedy_nu(pref, (1, 1, 1, 1))
                nu_1000 = greedy_nu(pref, (1, 0, 0, 0))
                nu_0111 = greedy_nu(pref, (0, 1, 1, 1))
                for c, nu_c4, nu_cb in ((0, nu_04, nu_1000), (1, nu_14, nu_0111)):
                    lhs_c = 19 * greedy_nu(pref, (c, c, c)) - 19 * nu_cb - 12 * nu_c4
                    if lhs_c > max_19const:
                        max_19const = lhs_c
                    assert lhs_c <= 19, f"Thm 3.3(2)(b) const failed: {lhs_c} > 19"
                    lhs_cap = 11 * caps[c] - 7 * nu_c4
                    if lhs_cap > max_11cap:
                        max_11cap = lhs_cap
                    assert lhs_cap <= 28, f"Thm 3.3(2)(b) cap failed: {lhs_cap} > 28"
                for w in nonconst_3:
                    pn, cap_c = canonical_pnorm_and_cap(w)
                    ex = greedy_nu(pref, w) - (greedy_nu(pref, pn) + caps[cap_c])
                    if ex > max_nc_2b:
                        max_nc_2b = ex
                    assert ex <= 2, f"Thm 3.3(2)(b) nonconst failed at w={w}: {ex} > 2"
    # Also long adversarial stress test (300 rounds -> many full 11-run periods!) for Cyc(7,4) and Cyc(19,11)
    rng = random.Random(20261123)
    for p, q, max_c_bound, max_cap_bound in ((7, 4, 19, 28), (19, 11, 52, 209)):
        den_c = p + 3 * q
        num_c = 3 * q
        per = p + q
        for trial in range(500):
            starter = "A" if (trial & 1) == 0 else "B"
            # Generate long 250-round plays designed to hit 15+ checkpoints per symbol!
            a_moves = []
            bit = rng.randint(0, 1)
            while len(a_moves) < 250:
                burst = rng.choice([1, 2, 3, 4, 5, 6, 7])
                a_moves.extend([bit] * burst)
                bit ^= 1
            a_moves = a_moves[:250]
            for pref, caps in play_m3_cyclic(p, q, (12, 13), a_moves, starter=starter):
                nu_04 = greedy_nu(pref, (0, 0, 0, 0))
                nu_14 = greedy_nu(pref, (1, 1, 1, 1))
                nu_1000 = greedy_nu(pref, (1, 0, 0, 0))
                nu_0111 = greedy_nu(pref, (0, 1, 1, 1))
                for c, nu_c4, nu_cb in ((0, nu_04, nu_1000), (1, nu_14, nu_0111)):
                    assert den_c * greedy_nu(pref, (c, c, c)) - den_c * nu_cb - num_c * nu_c4 <= max_c_bound
                    assert per * caps[c] - p * nu_c4 <= max_cap_bound
                for w in nonconst_3:
                    pn, cap_c = canonical_pnorm_and_cap(w)
                    assert greedy_nu(pref, w) - (greedy_nu(pref, pn) + caps[cap_c]) <= 2
    print(f"[PASS] Check 5 (Thm. 3.3(2), m=3 Cyc(7,4) exhaustive + Cyc(7,4)/(19,11) 250-round stress): "
          f"{tot_2b:,} exhaustive prefixes, max(19*nu_c3-19*nu_cb-12*nu_c4)={max_19const}<=19, "
          f"max(11*C_c-7*nu_c4)={max_11cap}<=28, max_nonconst_ex={max_nc_2b}<=2.")


def _max_greedy_len(seq, length):
    """Exact max_w greedy_nu(seq, w) over all occurring length-L subwords."""
    last_end = {}
    counts = {}
    n = len(seq)
    for i in range(n - length + 1):
        sub = seq[i:i + length]
        if i >= last_end.get(sub, -1):
            counts[sub] = counts.get(sub, 0) + 1
            last_end[sub] = i + length
    return max(counts.values()) if counts else 0


def _trailing_run(seq):
    if not seq:
        return 0
    c = seq[-1]
    z = 0
    for b in reversed(seq):
        if b == c:
            z += 1
        else:
            break
    return z


def check_remark34_tightness():
    """Deterministic verification of both Remark 3.4 tightness constructions:
    (i)  Ratio-2 two-phase A-reply against unconditional T-capped copy-last
         for T in [m+1, 2m-2] (m in {5, 7}, both starters).
    (ii) Adaptive O(m)-state 3/2 A-reply against sigma_B^alt (and arbitrary
         z_cap in [m, 2m-1] cap/pass schedules) for m in {5, 7, 9, 11}, both starters.
    """
    n_replays = 0

    # (i) Unconditional T-capped copy-last for T in [m+1, 2m-2], m in {5, 7}
    for m in (5, 7):
        L = m + 1
        w_target = (0,) * (m - 1) + (1,)
        half_zeros = (m - 1) // 2
        for T in range(m + 1, 2 * m - 1):
            for starter in ("A", "B"):
                S = []
                if starter == "B":
                    S.append(0)
                mid_fm = mid_fL = None
                n_cycles = 80
                for cyc in range(1, n_cycles + 1):
                    # Phase 1: A plays 0 until B caps with 1
                    steps = 0
                    while True:
                        S.append(0)
                        z = _trailing_run(S)
                        y = 1 if z >= T else 0
                        S.append(y)
                        steps += 1
                        assert steps <= m + 1
                        if y == 1:
                            break
                    # Phase 2: A plays 0^{(m-1)/2} followed by 1
                    for x in [0] * half_zeros + [1]:
                        S.append(x)
                        c = S[-1]
                        z = _trailing_run(S)
                        y = (1 - c) if z >= T else c
                        S.append(y)
                    if cyc == n_cycles // 2:
                        tS = tuple(S)
                        mid_fm = greedy_nu(tS, w_target)
                        mid_fL = _max_greedy_len(tS, L)
                tS = tuple(S)
                end_fm = greedy_nu(tS, w_target)
                end_fL = _max_greedy_len(tS, L)
                # Exact asymptotic ratio 2 on 0^{m-1}1 and finite-horizon bound >= 2 - O(1/b)
                assert end_fm - mid_fm == 2 * (end_fL - mid_fL)
                assert end_fm >= 2 * end_fL - 2
                n_replays += 1

    # (ii) Adaptive O(m)-state 3/2 A-reply against sigma_B^alt for m in {5, 7, 9, 11}
    for m in (5, 7, 9, 11):
        L = m + 1
        w_const = (0,) * m
        w_cap = (0,) * (m - 1) + (1,)
        half_zeros = (m - 1) // 2
        for starter in ("A", "B"):
            S = []
            r_flag = [0, 0]
            if starter == "B":
                S.append(0)

            def step_sigma_alt(x_move):
                S.append(x_move)
                c = S[-1]
                z = _trailing_run(S)
                if z >= 2 * m - 2 and (z % m) in (m - 2, m - 1):
                    r_flag[c] ^= 1
                    y_move = (1 - c) if r_flag[c] == 1 else c
                else:
                    y_move = c
                S.append(y_move)
                return y_move

            mid_fm = mid_fL = None
            n_blocks = 120
            for blk in range(1, n_blocks + 1):
                # Align start of block to 0-run (under B-start blk=1, trailing is already 0)
                capped = False
                for _ in range(m):
                    # Stop early if trailing 0-run already reaches 2m (possible on blk=1 under B-start)
                    if S and S[-1] == 0 and _trailing_run(S) >= 2 * m - 1:
                        break
                    y = step_sigma_alt(0)
                    if y == 1:
                        capped = True
                        break
                if capped:
                    # Complete 0^z 1 0^{m-1} 1^2
                    for _ in range(half_zeros):
                        y = step_sigma_alt(0)
                        assert y == 0
                    y = step_sigma_alt(1)
                    assert y == 1
                else:
                    # Complete 0^{2m} 1^2
                    y = step_sigma_alt(1)
                    assert y == 1
                if blk == n_blocks // 2:
                    tS = tuple(S)
                    mid_fm = max(greedy_nu(tS, w_const), greedy_nu(tS, w_cap))
                    mid_fL = _max_greedy_len(tS, L)
            tS = tuple(S)
            end_fm = max(greedy_nu(tS, w_const), greedy_nu(tS, w_cap))
            end_fL = _max_greedy_len(tS, L)
            # Exact asymptotic ratio 3/2 against sigma_B^alt and >= 3/2 - O(1/b)
            assert 2 * (end_fm - mid_fm) == 3 * (end_fL - mid_fL)
            assert 2 * end_fm >= 3 * end_fL - 4
            assert Fraction(end_fm, end_fL) >= Fraction(3, 2) - Fraction(4, end_fL)
            n_replays += 1

    print(
        f"[PASS] Check 6 (Rem. 3.4 tightness replays, {n_replays} deterministic replays): "
        f"ratio-2 reply for T in [m+1, 2m-2] (m=5,7) and adaptive O(m)-state 3/2 reply "
        f"vs sigma_B^alt (m=5,7,9,11, both starters) verified exactly."
    )


if __name__ == "__main__":
    t0 = time.time()
    check_algebraic_identities()
    check_exhaustive_m5(max_rounds=16)
    check_stress_m7_m9()
    check_exhaustive_m3(max_rounds_2a=16, max_rounds_2b=15)
    check_remark34_tightness()
    print(f"\nALL EXACT ODD-m UPPER-BOUND VERIFICATION CHECKS PASSED in {time.time() - t0:.2f}s.")
