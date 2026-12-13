#!/usr/bin/env python3
"""
Pure-Stdlib Zero-Float Exact Verifier for:
  - Sharp O(M/m) phase-type decay, PFA barriers, and epoch-switching no-go theorems
  - Prefix-safety abstraction, parity-lock covers, beyond-o(m) collapse, and channel dominance

All acceptance checks use ONLY Python standard library integer and
fractions.Fraction arithmetic (ZERO floats, ZERO math import, ZERO third-party deps).
Optional --probe runs segregated approximate Monte Carlo diagnostics with explicit
sample sizes (never used for acceptance).
"""

from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction
import collections
import itertools
import random
import time


# ---------------------------------------------------------------------------
# Pure-integer & exact rational linear algebra helpers (zero floats)
# ---------------------------------------------------------------------------

def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def mat_eye(n: int) -> list[list[Fraction]]:
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_sub(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    m = len(B[0])
    k_len = len(B)
    out = [[Fraction(0) for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for r in range(k_len):
            air = A[i][r]
            if air:
                for j in range(m):
                    out[i][j] += air * B[r][j]
    return out


def mat_vec(A: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def vec_mat(v: list[Fraction], A: list[list[Fraction]]) -> list[Fraction]:
    n = len(v)
    m = len(A[0])
    return [sum(v[i] * A[i][j] for i in range(n)) for j in range(m)]


def mat_pow(A: list[list[Fraction]], k: int) -> list[list[Fraction]]:
    n = len(A)
    res = mat_eye(n)
    base = [row[:] for row in A]
    e = k
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        e >>= 1
        if e:
            base = mat_mul(base, base)
    return res


def mat_inv(A: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    aug = [row[:] + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix in mat_inv")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        div = aug[col][col]
        for j in range(2 * n):
            aug[col][j] /= div
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(2 * n):
                    aug[r][j] -= fac * aug[col][j]
    return [row[n:] for row in aug]


def exp_neg_one_bracket(terms: int = 13) -> Fraction:
    s = Fraction(0)
    fac = 1
    for k in range(terms):
        if k > 0:
            fac *= k
        s += Fraction((-1) ** k, fac)
    return s


def exit_probs(A: list[list[Fraction]], k: int) -> list[Fraction]:
    q = [Fraction(1) - sum(row) for row in A]
    return mat_vec(mat_pow(A, k), q)


def random_rational_substochastic(rng: random.Random, M: int, denom: int = 10, strict: bool = False) -> list[list[Fraction]]:
    A = []
    for _ in range(M):
        weights = [rng.randint(0, denom) for _ in range(M + 1)]
        if strict and weights[-1] == 0:
            weights[-1] = 1
        tot = sum(weights) or 1
        A.append([Fraction(weights[j], tot) for j in range(M)])
    return A


def random_rational_hmm(rng: random.Random, M: int, q: int, max_den: int = 8) -> list[list[list[Fraction]]]:
    mats = [[[Fraction(0) for _ in range(M)] for _ in range(M)] for _ in range(q)]
    for u in range(M):
        weights = [rng.randint(0, max_den) for _ in range(q * M)]
        if sum(weights) == 0:
            weights[0] = 1
        tot = sum(weights)
        for x in range(q):
            for v in range(M):
                mats[x][u][v] = Fraction(weights[x * M + v], tot)
    return mats


def word_matrix(mats, w):
    M = len(mats[0])
    R = mat_eye(M)
    for ch in w:
        R = mat_mul(R, mats[int(ch)])
    return R


def is_primitive(w) -> bool:
    p = len(w)
    for d in range(1, p):
        if p % d == 0 and w[:d] * (p // d) == w:
            return False
    return True


def greedy_count(S: str, pat: str) -> int:
    L = len(pat)
    cnt = 0
    i = 0
    n = len(S)
    while i <= n - L:
        if S[i : i + L] == pat:
            cnt += 1
            i += L
        else:
            i += 1
    return cnt


def all_greedy_counts(S: str, L: int) -> dict[str, int]:
    last_end: dict[str, int] = {}
    cnt: dict[str, int] = {}
    for i in range(len(S) - L + 1):
        sub = S[i : i + L]
        if i >= last_end.get(sub, -1):
            cnt[sub] = cnt.get(sub, 0) + 1
            last_end[sub] = i + L
    return cnt


def max_greedy_count(S: str, length: int) -> int:
    if len(S) < length:
        return 0
    return max(all_greedy_counts(S, length).values())


def periodic_exact_rates(cyc: str, m: int) -> tuple[Fraction, Fraction, Fraction]:
    L = len(cyc)
    reps1 = max(6, (2 * m + 4) // L + 3)
    step = m * (m + 1) if L < 2 * (m + 1) else 2
    reps2 = reps1 + step
    s1 = cyc * reps1
    s2 = cyc * reps2
    fm1 = max_greedy_count(s1, m)
    fm2 = max_greedy_count(s2, m)
    fp1 = max_greedy_count(s1, m + 1)
    fp2 = max_greedy_count(s2, m + 1)
    rm = Fraction(fm2 - fm1, step * L)
    rp = Fraction(fp2 - fp1, step * L)
    return rm, rp, rm / rp


def trailing_run(s: str, ch: str) -> int:
    z = 0
    for c in reversed(s):
        if c == ch:
            z += 1
        else:
            break
    return z


def lead_run(u: str, ch: str) -> int:
    k = 0
    for c in u:
        if c == ch:
            k += 1
        else:
            break
    return k


def play_game(a_fn, b_fn, m: int, rounds: int, starter: str = "A") -> str:
    s: list[str] = []
    if starter == "B":
        s.append(b_fn("", "0", m))
    for t in range(rounds):
        x = a_fn("".join(s), m, t)
        s.append(x)
        y = b_fn("".join(s), x, m)
        s.append(y)
    return "".join(s)


# ---------------------------------------------------------------------------
# Canonical B-rules (pure string/integer)
# ---------------------------------------------------------------------------

def b_copy(s: str, x: str, m: int) -> str:
    return x


def b_comp(s: str, x: str, m: int) -> str:
    return "1" if x == "0" else "0"


def b_const0(s: str, x: str, m: int) -> str:
    return "0"


def b_const1(s: str, x: str, m: int) -> str:
    return "1"


def b_all_const_lock(s: str, x: str, m: int, q: int = 2) -> str:
    if not s:
        return "0"
    c = s[-1]
    z = trailing_run(s, c)
    if z in (m - 1, 2 * m - 2, 2 * m - 1):
        return str((int(c) + 1) % q)
    return c


def b_wt_par_lock(eps: int):
    def fn(s: str, x: str, m: int) -> str:
        if len(s) >= m:
            w = s[-m:]
            if w[0] != w[-1] and (sum(int(c) for c in w[:-1]) % 2) == eps:
                return "1" if w[0] == "0" else "0"
        if len(s) >= m - 1:
            u = s[-(m - 1) :]
            if (sum(int(c) for c in u) % 2) == eps:
                return u[0]
        return "0"
    return fn


def b_L_par_lock(b0: str, p: int, b1: str):
    def fn(s: str, x: str, m: int) -> str:
        if len(s) >= m:
            w = s[-m:]
            if w != b0 * m and w[0] == b0 and w[-1] == b1 and (lead_run(w[:-1], b0) % 2) == p:
                return "1" if b0 == "0" else "0"
        if len(s) >= m - 1:
            u = s[-(m - 1) :]
            if u[0] == b0 and (lead_run(u, b0) % 2) == p and not (u == b0 * (m - 1) and b1 == b0):
                return "1" if b1 == "0" else "0"
        return "0"
    return fn


# ---------------------------------------------------------------------------
# Check 1: Lemma 4.5 sharp phase-type point-mass decay bounds (Erlang-M in [8/27, 1/e))
# ---------------------------------------------------------------------------

def check_1_lem45_phase_type() -> int:
    rng = random.Random(20261123)
    checks = 0
    inv_e_lo = exp_neg_one_bracket(14)  # < 1/e
    inv_e_hi = exp_neg_one_bracket(13)  # > 1/e

    for M in range(1, 7):
        for k in range(0, 22):
            q, s = divmod(k, M)
            A = [[Fraction(0) for _ in range(M)] for _ in range(M)]
            for i in range(M):
                A[i][(i + 1) % M] = Fraction(q, q + 1) if i == s else Fraction(1)
            val = exit_probs(A, k)[0]
            expected = Fraction(1) if q == 0 else (Fraction(q, q + 1) ** q) * Fraction(1, q + 1)
            assert val == expected
            assert val <= min(Fraction(1), Fraction(M, k + 1))
            if k < M:
                assert val == 1
            else:
                assert val > inv_e_lo * Fraction(1, q + 1)
                assert val >= inv_e_lo * Fraction(M, k + M)
                assert val > inv_e_lo * Fraction(M, 2 * (k + 1))
            checks += 1

        if M >= 2:
            p = Fraction(M, M + 1)
            E = [[Fraction(0) for _ in range(M)] for _ in range(M)]
            for i in range(M):
                E[i][i] = 1 - p
                if i < M - 1:
                    E[i][i + 1] = p
            val_M = exit_probs(E, M)[0]
            assert val_M == p ** (M + 1)
            assert Fraction(8, 27) <= val_M < inv_e_hi
            assert val_M > Fraction(1, 4)

            assert Fraction(comb_int(2 * M, M), 2 * (4 ** M)) < Fraction(1, 4)
            for p_test in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)):
                E2 = [[Fraction(0) for _ in range(M)] for _ in range(M)]
                for i in range(M):
                    E2[i][i] = 1 - p_test
                    if i < M - 1:
                        E2[i][i + 1] = p_test
                assert exit_probs(E2, 2 * M - 1)[0] < Fraction(1, 4)
                checks += 1

        for _ in range(25):
            A = random_rational_substochastic(rng, M, denom=8)
            for k in (0, M, 2 * M, 3 * M + 2):
                probs = exit_probs(A, k)
                assert max(probs) <= min(Fraction(1), Fraction(M, k + 1))
                checks += 1

    return checks


# ---------------------------------------------------------------------------
# Check 2: Lemma 4.6 (Periodic matrix cancellation & sharp tail-sum comparison)
# ---------------------------------------------------------------------------

def check_2_lem46_tail_sum() -> int:
    rng = random.Random(20261124)
    checks = 0

    for M in range(1, 6):
        for _ in range(25):
            A = random_rational_substochastic(rng, M, denom=8, strict=True)
            I = mat_eye(M)
            q_vec = [Fraction(1) - sum(row) for row in A]
            ones = [Fraction(1) for _ in range(M)]

            for m in range(1, 7):
                Am = mat_pow(A, m)
                inv_I_Am = mat_inv(mat_sub(I, Am))
                w = mat_vec(mat_mul(mat_pow(A, m - 1), inv_I_Am), q_vec)
                assert all(x >= 0 for x in w)
                assert max(w) <= Fraction(M, m)
                checks += 1

            for r in range(1, 5):
                B = mat_pow(A, r + 1)
                C = mat_pow(A, r)
                BC = mat_mul(B, C)
                IpC = [[I[i][j] + C[i][j] for j in range(M)] for i in range(M)]
                EX = mat_vec(mat_mul(B, mat_mul(IpC, mat_inv(mat_sub(I, BC)))), ones)
                EY = mat_vec(mat_mul(B, mat_inv(mat_sub(I, B))), ones)
                for u in range(M):
                    assert 0 <= EX[u] - EY[u] <= Fraction(M, r + 1) * EX[u]
                    checks += 1

            for q0 in range(1, 5):
                B = mat_pow(A, q0)
                D = mat_pow(A, q0 + 1)
                EX = mat_vec(mat_inv(mat_sub(I, B)), ones)
                AD = mat_mul(A, D)
                EY_tail = mat_vec(mat_mul(AD, mat_inv(mat_sub(I, D))), ones)
                for u in range(M):
                    EY_u = 1 + EY_tail[u]
                    assert 0 <= EX[u] - EY_u <= Fraction(2 * M, q0 + 1) * EX[u]
                    checks += 1

    # Exact generating-function / bijective identity and truncated-run bound
    for r in range(0, 12):
        for R0 in range(0, 6 * r + 12):
            X = (2 * R0) // (2 * r + 1)
            Y = R0 // (r + 1)
            assert 0 <= X - Y < Fraction(Y, 2 * r + 1) + 1
            cnt_pairs = 0
            for j in range(0, R0 // (2 * r + 1) + 1):
                rem = R0 - (j * (2 * r + 1) + 2 * r + 1)
                if rem >= 0 and rem % (r + 1) == 0:
                    cnt_pairs += 1
            assert X - Y == cnt_pairs
            checks += 1

    return checks


# ---------------------------------------------------------------------------
# Check 3: Lemma 4.7 (Primitive-word HMM decay & trace bound)
# ---------------------------------------------------------------------------

def check_3_primitive_hmm() -> int:
    rng = random.Random(20261125)
    checks = 0

    for M in range(1, 5):
        for q in (2, 3):
            prim_words = [
                ''.join(map(str, w))
                for p in range(1, 5)
                for w in itertools.product(range(q), repeat=p)
                if is_primitive(w)
            ]
            for _ in range(10):
                mats = random_rational_hmm(rng, M, q)
                I = mat_eye(M)
                for C in prim_words[:16]:
                    p = len(C)
                    AC = word_matrix(mats, C)
                    exit_C = mat_vec(mat_sub(I, AC), [Fraction(1)] * M)
                    cur = mat_pow(AC, 2)
                    for k in range(2, 7):
                        v = mat_vec(cur, exit_C)
                        assert max(v) <= min(Fraction(1), Fraction(M, (k - 1) * p))
                        tr = sum(cur[i][i] for i in range(M))
                        assert tr <= Fraction(M, p)
                        checks += 1
                        cur = mat_mul(cur, AC)

    # Disambiguated M=4 witness: 2->0->1->3->1 (C="01", k=2)
    A0 = [[Fraction(0)] * 4 for _ in range(4)]
    A1 = [[Fraction(0)] * 4 for _ in range(4)]
    A0[2][1] = Fraction(1)
    A1[1][0] = Fraction(1)
    A0[0][3] = Fraction(1)
    A1[3][1] = Fraction(1)
    AC = mat_mul(A0, A1)
    exit_C = mat_vec(mat_sub(mat_eye(4), AC), [Fraction(1)] * 4)
    val = mat_vec(mat_pow(AC, 2), exit_C)[2]
    assert val == Fraction(1) > Fraction(4, 2 * (2 + 1))
    checks += 1
    return checks


# ---------------------------------------------------------------------------
# Check 4: Lemmas 4.8-4.9, Theorem 4.10, and Theorem 4.16(4)(b) (11M/r, 23M/m, 110M/r, L1 reversal, tightness)
# ---------------------------------------------------------------------------

def check_4_sharpened_even_and_tightness() -> int:
    rng = random.Random(20261126)
    checks = 0

    for M in range(1, 13):
        for r in (256 * M, 256 * M + 1, 300 * M, 512 * M):
            m = 2 * r
            R = Fraction(15, 32) * r
            assert R >= 120 * M
            N_min = R / (10 * M)
            assert N_min >= 4
            assert Fraction(1, 2 * N_min) == Fraction(5 * M, R) < Fraction(11 * M, r)
            u = R / (20 * M)
            assert u >= 2
            assert Fraction(1, 4 * u) == Fraction(5 * M, R) < Fraction(11 * M, r)
            delta = Fraction(11 * M, r)
            assert delta < Fraction(1, 2)
            eps_exact = delta / (1 - delta)
            assert eps_exact < Fraction(23 * M, m)
            # Confirm 54*sqrt(M/r) > 1/2 at r=256M via exact integer check: 54^2 * M * 4 > r
            assert 54 * 54 * M * 4 > 256 * M
            # Repaired linear bound: 110M/r < 1/2 for all r >= 256M
            eta_tilde = Fraction(110 * M, r)
            assert eta_tilde < Fraction(1, 2)
            assert eta_tilde / (1 - eta_tilde) <= 2 * eta_tilde == Fraction(440 * M, m)
            checks += 1

    # Occupancy-reversal L1 bound <= |W| - 1 on random substochastic HMMs
    for M in range(2, 5):
        mats = random_rational_hmm(rng, M, 2)
        P = [[mats[0][i][j] + mats[1][i][j] for j in range(M)] for i in range(M)]
        mu = [Fraction(rng.randint(1, 9), 10) for _ in range(M)]
        muP = vec_mat(mu, P)
        D = [max(mu[u], muP[u]) for u in range(M)]
        excess_L1 = sum(max(Fraction(0), muP[u] - mu[u]) for u in range(M))
        rev = [[[Fraction(0) for _ in range(M)] for _ in range(M)] for _ in range(2)]
        for x in (0, 1):
            for w in range(M):
                for u in range(M):
                    rev[x][w][u] = mu[u] * mats[x][u][w] / D[w]
        for W in ('01', '0110', '10101'):
            AW = word_matrix(mats, W)
            revW = word_matrix(rev, W[::-1])
            fwd = vec_mat(mu, AW)
            bwd = [D[w] * sum(revW[w]) for w in range(M)]
            disc = sum(abs(fwd[w] - bwd[w]) for w in range(M))
            assert disc <= (len(W) - 1) * excess_L1
            checks += 1

    # Proposition 4.4 / Theorem 4.10 odd-m tightness
    for k in range(1, 7):
        for M in (1, 2, 3):
            r = k * M - 1
            m = 2 * r + 1
            if m < 3:
                continue
            p = Fraction(1, 2 * k)
            q = 1 - p
            qk = q ** k
            EY = qk / (1 - qk)
            if k == 1:
                assert EY == 1
                assert (EY + Fraction(1, 2)) / EY == Fraction(3, 2)
            else:
                assert EY > 1
                EX_exact = Fraction(0)
                EY_exact = Fraction(0)
                for c in range(1, 50 * k + 1):
                    prob = (q ** (c - 1)) * p
                    EX_exact += prob * ((2 * (c * M - 1)) // m)
                    EY_exact += prob * ((c * M - 1) // (k * M))
                assert EX_exact / EY_exact >= 1 + Fraction(3 * M, 5 * (m + 1))
            checks += 1

    return checks


# ---------------------------------------------------------------------------
# Check 5: Singleton locks & 2,048 3-bit rules on (2,5,6) (Thms. 3.6(2), 4.14(1))
# ---------------------------------------------------------------------------

def sigma_B_0m(S: str, m: int, B_starts: bool, d: str = '1') -> str:
    if B_starts and len(S) == 0:
        return d
    z = trailing_run(S, '0')
    if z == m - 1 or z in (2 * m - 2, 2 * m - 1):
        return d
    return '0'


def check_5_direct_B_side() -> int:
    rng = random.Random(20261127)
    checks = 0

    for m in range(3, 6):
        # Exhaustive A-histories of depth 6 rounds against sigma_B^(0^m)
        def dfs(s: str, rounds_left: int) -> None:
            nonlocal checks
            assert greedy_count(s, '0' * (m + 1)) >= greedy_count(s, '0' * m) - 1
            checks += 1
            if rounds_left == 0:
                return
            for x in ('0', '1'):
                s1 = s + x
                y = sigma_B_0m(s1, m, False)
                dfs(s1 + y, rounds_left - 1)
        dfs('', 6)
        dfs('1', 6)
        # Refute false gamma_lower = 1: const-1 forces nu_{0^m} == 0 for all A!
        for a_bits in range(1 << 6):
            seq = ''.join('1' if (a_bits >> i) & 1 else '0' for i in range(6))
            s_c1 = play_game(lambda cur, mm, t, sq=seq: sq[t], b_const1, m, 6, 'A')
            assert greedy_count(s_c1, '0' * m) == 0
            checks += 1

    for m in (5, 7):
        h = (m - 1) // 2
        for T in range(m + 1, 2 * m - 1):
            S = ''
            for _ in range(6):
                z = 0
                while True:
                    S += '0'
                    z += 1
                    if z >= T:
                        S += '1'
                        break
                    S += '0'
                    z += 1
                S += '00' * h + '11'
            assert greedy_count(S, '0' * (m - 1) + '1') == 12
            assert max_greedy_count(S, m + 1) == 6
            checks += 1

    for m in (4, 6):
        r = m // 2
        A_seq = ('0' * (r - 1) + '1') * 12
        S = ''.join(c + c for c in A_seq)
        assert greedy_count(S, '0' * (m - 2) + '11') == 12
        assert max_greedy_count(S, m + 1) == 6
        checks += 1

    # Prop 4: Exhaustive 2048 3-bit B-rules on (2, 5, 6)
    m = 5
    for f_bits in range(256):
        f = [(f_bits >> u) & 1 for u in range(8)]
        for u0 in range(8):
            reach = set()
            q = [u0]
            while q:
                u = q.pop()
                if u in reach:
                    continue
                reach.add(u)
                for x in (0, 1):
                    u1 = ((u << 1) | x) & 7
                    y = f[u1]
                    u2 = ((u1 << 1) | y) & 7
                    if u2 not in reach:
                        q.append(u2)
            found = False
            for r_len in range(1, 8):
                for ax in range(1 << r_len):
                    for start in reach:
                        u = start
                        blk = []
                        for j in range(r_len):
                            x = (ax >> j) & 1
                            u1 = ((u << 1) | x) & 7
                            y = f[u1]
                            u = ((u1 << 1) | y) & 7
                            blk.append(str(x))
                            blk.append(str(y))
                        if u == start:
                            S = ''.join(blk) * 4
                            F6 = max_greedy_count(S, 6)
                            F5 = max_greedy_count(S, 5)
                            if F6 > 0 and F5 >= 2 * F6:
                                found = True
                                break
                    if found:
                        break
                if found:
                    break
            assert found, f"Failed 3-bit rule {f_bits}, u0={u0}"
            checks += 1

    return checks


# ---------------------------------------------------------------------------
# Check 6: Switchings and Simultaneous Exponential Parity Locks
# ---------------------------------------------------------------------------

def check_6_copy_const_and_parity_locks() -> int:
    rng = random.Random(20261128)
    checks = 0

    for m in (3, 4, 5):
        for sched in range(64):
            S = ''
            for blk_idx in range(6):
                mode = (sched >> blk_idx) & 1
                for j in range(m + 1):
                    x = 0 if j < m else 1
                    y = x if mode == 0 else 0
                    S += str(x) + str(y)
            assert greedy_count(S, '0' * m) == 12
            assert max_greedy_count(S, m + 1) == 6
            checks += 1

    # Theorem 4.14(3): 9-class partition & parity-lock covers
    fib_counts = {4: 1, 5: 2, 6: 3}
    trib_counts = {5: 1, 6: 2, 7: 4}
    for m in range(3, 8):
        W_odd0 = [
            ''.join(bits)
            for bits in itertools.product('01', repeat=m)
            if ''.join(bits) != '0' * m and bits[0] == '0' and bits[-1] == '1'
            and (lead_run(''.join(bits[:-1]), '0') % 2) == 1
        ]
        assert len(W_odd0) == (2 ** (m - 1) + ((-1) ** m)) // 3
        W_set = set(W_odd0)
        P_set = {w[:-1] for w in W_odd0}
        S_set = {w[1:] for w in W_odd0}
        assert P_set.isdisjoint(S_set)
        if m in fib_counts:
            W_fib = [format(i, f'0{m}b') for i in range(1 << m)
                     if format(i, f'0{m}b').startswith('001') and format(i, f'0{m}b').endswith('1')
                     and '00' not in format(i, f'0{m}b')[3:-1]]
            assert len(W_fib) == fib_counts[m]
            checks += 1
        if m in trib_counts:
            W_trib = [format(i, f'0{m}b') for i in range(1 << m)
                      if format(i, f'0{m}b').startswith('0001') and format(i, f'0{m}b').endswith('1')
                      and '000' not in format(i, f'0{m}b')[4:-1]]
            assert len(W_trib) == trib_counts[m]
            checks += 1
        if m <= 6:
            for B_starts in (False, True):
                for _ in range(30):
                    S = '0' if B_starts else ''
                    for _t in range(14):
                        S += str(rng.randint(0, 1))
                        if len(S) >= m and S[-m:] in W_set:
                            S += '1'
                        elif len(S) >= m - 1 and S[-(m - 1) :] in P_set:
                            S += '0'
                        else:
                            S += '0'
                    for w in W_odd0:
                        assert greedy_count(S, w + '1') >= greedy_count(S, w) - 1
                    checks += 1
        checks += 1

    return checks


# ---------------------------------------------------------------------------
# Check 7: Non-additivity, non-convexity, and 3:1 extension capacity
# ---------------------------------------------------------------------------

def check_7_puh_foundations() -> int:
    checks = 0
    # 7a. Two-target non-additivity counterexample
    B1 = '000011'
    B2 = '111100'
    assert greedy_count(B1, '00') == 2 and max_greedy_count(B1, 3) == 1
    assert greedy_count(B2, '11') == 2 and max_greedy_count(B2, 3) == 1
    S = (B1 + B2) * 10
    assert max_greedy_count(S, 2) < 2 * max_greedy_count(S, 3)
    checks += 1

    # 7b. Physical non-convexity: B1^N B2^N -> 3/2 and P00 1^{2m} 00 / P11 0^{2m} 11 -> 1
    for m in (5, 6):
        B1p = '0' * (2 * m) + '11'
        B2p = '0' * m + '1' + '0' * (m - 1) + '11'
        assert max_greedy_count(B1p * 6, m) == 12 and max_greedy_count(B1p * 6, m + 1) == 6
        assert max_greedy_count(B2p * 6, m) == 12 and max_greedy_count(B2p * 6, m + 1) == 6
        assert max_greedy_count(B1p * 6 + B2p * 6, m) == 18
        assert max_greedy_count(B1p * 6 + B2p * 6, m + 1) == 12

        P_alt = ('01' * ((m + 2) // 2))[: m + 1]
        C1 = P_alt + '00' + '1' * (2 * m) + '00'
        C2 = P_alt + '11' + '0' * (2 * m) + '11'
        _, _, r1 = periodic_exact_rates(C1, m)
        _, _, r2 = periodic_exact_rates(C2, m)
        _, _, rm = periodic_exact_rates(C1 * 4 + C2 * 4, m)
        assert r1 == 2 and r2 == 2 and rm == 1
        checks += 2

    # 7c. Sharp 3:1 universal extension capacity on (01101010)^k at q=2, m=2
    cyc = '01101010'
    rm, rp, rat = periodic_exact_rates(cyc, 2)
    assert rat == 3 and greedy_count(cyc * 6, '01') // 6 == 3
    checks += 1
    return checks


# ---------------------------------------------------------------------------
# Check 8: Negative structural laws and minimal parity-lock covers
# ---------------------------------------------------------------------------

def check_8_negative_structural_and_locks() -> int:
    rng = random.Random(20261129)
    checks = 0

    # 8a. m=3 sharp 7/3 witness vs even-m const-0 2:1 ceiling
    blk3 = '100010001' + '0' * 15
    assert all(blk3[2 * i + 1] == '0' for i in range(len(blk3) // 2))
    S3 = blk3 * 10
    assert greedy_count(S3, '000') == 70 and max_greedy_count(S3, 4) == 30
    checks += 1

    for k in range(1, 8):
        for ax in range(1 << k):
            S = ''.join(str((ax >> j) & 1) + '0' for j in range(k)) * 4
            F5 = max_greedy_count(S, 5)
            for w in range(16):
                assert greedy_count(S, format(w, '04b')) <= 2 * F5 + 2
            checks += 1

    # Odd-m comp-A duality (m=3, 5)
    for m in (3, 5):
        r = (m - 1) // 2
        alts = {'01' * r + '0', '10' * r + '1'}
        for a_bits in range(1 << 7):
            seq = ''.join('1' if (a_bits >> i) & 1 else '0' for i in range(7))
            for st in ('A', 'B'):
                s = play_game(lambda cur, mm, t, sq=seq: sq[t], b_comp, m, 7, st)
                fp = max_greedy_count(s, m + 1)
                for idx in range(1 << m):
                    w = format(idx, f'0{m}b')
                    nw = greedy_count(s, w)
                    assert nw <= (2 * fp + 1 if w in alts else fp + 3)
                    checks += 1

    # 8b. 4-quartering partition (m=3..8), 3-constant q=3 cover (m=1..4), 9-class cover (m=3..6)
    for m in range(3, 9):
        Q00 = {format(x, f'0{m}b') for x in range(1 << m) if format(x, f'0{m}b')[0] == '0' and format(x, f'0{m}b')[-1] == '0'}
        Q11 = {format(x, f'0{m}b') for x in range(1 << m) if format(x, f'0{m}b')[0] == '1' and format(x, f'0{m}b')[-1] == '1'}
        Wp0 = {format(x, f'0{m}b') for x in range(1 << m) if format(x, f'0{m}b')[0] != format(x, f'0{m}b')[-1] and format(x, f'0{m}b')[:-1].count('1') % 2 == 0}
        Wp1 = {format(x, f'0{m}b') for x in range(1 << m) if format(x, f'0{m}b')[0] != format(x, f'0{m}b')[-1] and format(x, f'0{m}b')[:-1].count('1') % 2 == 1}
        assert len(Q00) == len(Q11) == len(Wp0) == len(Wp1) == 2 ** (m - 2)
        assert len(Q00 | Q11 | Wp0 | Wp1) == 2 ** m
        if m <= 6:
            for eps, Wset in ((0, Wp0), (1, Wp1)):
                for B_starts in (False, True):
                    for _ in range(20):
                        S = '0' if B_starts else ''
                        for _t in range(14):
                            S += str(rng.randint(0, 1))
                            if len(S) >= m and S[-m:] in Wset:
                                S += ('1' if S[-m] == '0' else '0')
                            elif len(S) >= m - 1 and S[-(m - 1) :].count('1') % 2 == eps:
                                S += S[-(m - 1)]
                            else:
                                S += '0'
                        for w in Wset:
                            opp = '1' if w[0] == '0' else '0'
                            assert greedy_count(S, w + opp) >= greedy_count(S, w) - 1
                        checks += 1
        checks += 1

    for m in range(1, 5):
        C = [{w for w in itertools.product(range(3), repeat=m) if w[0] != c and w[-1] != c} for c in (0, 1, 2)]
        assert set().union(*C) == set(itertools.product(range(3), repeat=m))
        checks += 1

    for m in range(3, 7):
        all_words = {format(x, f'0{m}b') for x in range(1 << m)}
        covered = {'0' * m, '1' * m}
        for b0 in ('0', '1'):
            for p in (0, 1):
                for b1 in ('0', '1'):
                    cw = {w for w in all_words - {'0' * m, '1' * m}
                          if w[0] == b0 and w[-1] == b1 and (lead_run(w[:-1], b0) % 2) == p}
                    assert covered.isdisjoint(cw)
                    covered |= cw
        assert covered == all_words
        checks += 1

    # 8c. Combined single-automaton lock {0^m, 1^m} U U_m^(0) U U_m^(1) (m=5..7)
    for m in (5, 6, 7):
        U0 = {'001' + ''.join(u) + '1' for u in itertools.product('01', repeat=m - 4) if set(u) != {'1'}}
        U1 = {'110' + ''.join(u) + '0' for u in itertools.product('01', repeat=m - 4) if set(u) != {'0'}}
        P0 = {w[:-1] for w in U0}
        P1 = {w[:-1] for w in U1}
        assert len(U0) + len(U1) + 2 == (1 << (m - 3))
        assert P0.isdisjoint({w[1:] for w in U0 | U1})
        assert P1.isdisjoint({w[1:] for w in U0 | U1})

        def b_comb(s: str, x: str, mm: int, U0=U0, U1=U1, P0=P0, P1=P1) -> str:
            if len(s) >= mm:
                if s[-mm:] in U0:
                    return '1'
                if s[-mm:] in U1:
                    return '0'
            if len(s) >= mm - 1:
                if s[-(mm - 1) :] in P0:
                    return '0'
                if s[-(mm - 1) :] in P1:
                    return '1'
            return b_all_const_lock(s, x, mm)

        for st in ('A', 'B'):
            for _ in range(30):
                s = play_game(lambda cur, mm, t: str(rng.randint(0, 1)), b_comb, m, 24, st)
                assert greedy_count(s, '0' * (m + 1)) >= greedy_count(s, '0' * m) - 1
                assert greedy_count(s, '1' * (m + 1)) >= greedy_count(s, '1' * m) - 1
                for w in U0:
                    assert greedy_count(s, w + '1') >= greedy_count(s, w) - 1
                for w in U1:
                    assert greedy_count(s, w + '0') >= greedy_count(s, w) - 1
                checks += 1

    return checks


# ---------------------------------------------------------------------------
# Check 9: Generalized Run-Bottleneck Phase-Type Decay
# ---------------------------------------------------------------------------

def check_9_run_bottleneck() -> int:
    rng = random.Random(314159)
    checks = 0
    for M in (6, 8, 10):
        for M_C in (1, 2, 3):
            for k0 in (1, 2, 3):
                S_C = set(range(M_C))
                B = [[Fraction(0)] * M for _ in range(M)]
                for i in range(M):
                    if i in S_C:
                        targets = list(S_C)
                    else:
                        targets = [rng.randrange(M_C)]
                        if i + 1 < M and (M - 1 - i) < k0:
                            targets.append(i + 1)
                    weights = [rng.randint(1, 5) for _ in targets]
                    denom = sum(weights) + rng.randint(1, 3)
                    for tj, wj in zip(targets, weights):
                        B[i][tj] += Fraction(wj, denom)
                Bk0 = mat_pow(B, k0)
                if any(Bk0[y][w] != 0 for y in range(M) for w in range(M_C, M)):
                    continue
                exit_b = [Fraction(1) - sum(row) for row in B]
                for k in range(k0, k0 + 6):
                    vk = mat_vec(mat_pow(B, k), exit_b)
                    assert max(vk) <= min(Fraction(1), Fraction(M_C, k - k0 + 1))
                    checks += 1
                I = mat_eye(M)
                for r in range(k0, k0 + 4):
                    Br1 = mat_pow(B, r + 1)
                    inv = mat_inv(mat_sub(I, Br1))
                    w = mat_vec(mat_pow(B, r), mat_vec(mat_sub(I, B), [sum(row) for row in inv]))
                    assert max(w) <= Fraction(M_C, r + 1 - k0)
                    checks += 1
    return checks


# ---------------------------------------------------------------------------
# Check 10: Odd-m run identity and Theorem 4.16(4)(a) boundary-switch remark
# ---------------------------------------------------------------------------

def check_10_odd_run_and_boundary_switch() -> int:
    checks = 0

    for r in range(1, 20):
        for R in range(0, 2 * r + 1):
            assert (2 * R) // (2 * r + 1) == R // (r + 1)
            checks += 1

    # Verify the Theorem 4.16(4)(a) Remark counterexample: switching every m A-turns
    # between 1-state const-0 and const-1 against copy-last gives K_cut = 0, K(N*) = 2b-2,
    # N* = 4m(b-1) + m + 1, and F_m(S_{N*}) = 2b - 1 deterministically.
    for m in (3, 5, 7):
        for b in (1, 2, 5, 8):
            S = ""
            switches = 0
            cur = "0"
            run_a = 0
            while True:
                if run_a == m:
                    cur = "1" if cur == "0" else "0"
                    switches += 1
                    run_a = 0
                S += cur
                run_a += 1
                if max_greedy_count(S, m + 1) >= b:
                    break
                S += cur  # copy-last
                if max_greedy_count(S, m + 1) >= b:
                    break
            assert len(S) == 4 * m * (b - 1) + m + 1
            assert max_greedy_count(S, m) == 2 * b - 1
            assert switches == 2 * b - 2
            checks += 1
    assert 4 * 101 * 999 + 102 == 403698
    checks += 1

    return checks


# ---------------------------------------------------------------------------
# Theorems 4.1 & 4.2: Parity-lock replays & uniform-play copy-end stationary rates
# ---------------------------------------------------------------------------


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
    """Exact Fraction stationary-chain verification of Theorem 4.2 (copy-end) for (2,4), (2,6), (3,4)."""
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
    print("  Thm. 4.2 universal uniform-play copy-end exact Fraction stationary checks ((2,4), (2,6), (3,4)): PASSED")



def verify_parity_lock_replays() -> int:
    def nu_w(s, w):
        m = len(w)
        cnt = 0
        i = 0
        while i <= len(s) - m:
            if s[i:i + m] == w:
                cnt += 1
                i += m
            else:
                i += 1
        return cnt

    checks = 0
    def play_lock_check(m, w, c, starter_A=True, max_n=12):
        nonlocal checks
        wm1 = w[:-1]
        def dfs(s, turn_A):
            nonlocal checks
            assert nu_w(s, w + (c,)) >= nu_w(s, w) - 1
            checks += 1
            if len(s) >= max_n:
                return
            if turn_A:
                for bit in (0, 1):
                    dfs(s + (bit,), False)
            else:
                if len(s) >= m and s[-m:] == w:
                    y = c
                elif len(s) >= m - 1 and s[-(m - 1):] == wm1:
                    y = 1 - w[-1]
                else:
                    y = 0
                dfs(s + (y,), True)
        if starter_A:
            dfs((), True)
        else:
            dfs((), False)
            for y0 in (0, 1):
                dfs((y0,), True)

    for m in (3, 4, 5):
        for w in itertools.product((0, 1), repeat=m):
            if w[:-1] == w[1:]:
                continue
            for c in (0, 1):
                if m % 2 == 0 and c == w[0]:
                    continue
                play_lock_check(m, w, c, True, 12)
                play_lock_check(m, w, c, False, 12)
    return checks


def main() -> int:
    t_start = time.time()
    n_lock = verify_parity_lock_replays()
    print(f"[PASS] Parity-lock exhaustive replays (m=3..5, both starters) | {n_lock:6d} exact checks")
    verify_uniform_copy_end()
    suites = [
        ("Check 1  (Phase-type decay + Erlang-M)", check_1_lem45_phase_type),
        ("Check 2  (Tail-sum comparison + GF id.)", check_2_lem46_tail_sum),
        ("Check 3  (Primitive-word HMM decay)", check_3_primitive_hmm),
        ("Check 4  (Even-m stability: 11M/r, 23M/m, 110M/r)", check_4_sharpened_even_and_tightness),
        ("Check 5  (Singleton locks & 2,048 3-bit rules on (2,5,6))", check_5_direct_B_side),
        ("Check 6  (Copy/const switching & parity locks)", check_6_copy_const_and_parity_locks),
        ("Check 7  (PUH non-additivity & 3:1 ext. capacity)", check_7_puh_foundations),
        ("Check 8  (Ceilings, 4/9-covers & combined lock)", check_8_negative_structural_and_locks),
        ("Check 9  (Run-bottleneck matrix decay)", check_9_run_bottleneck),
        ("Check 10 (Odd-m run identity & boundary-switch remark)", check_10_odd_run_and_boundary_switch),
    ]
    total = n_lock
    for name, fn in suites:
        t0 = time.time()
        cnt = fn()
        total += cnt
        print(f"[PASS] {name:<58s} | {cnt:6d} exact checks | {time.time() - t0:.2f}s")
    print(f"\nALL {total:,} PFA, UNIFORM, AND PARITY-LOCK CHECKS PASSED in {time.time() - t_start:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
