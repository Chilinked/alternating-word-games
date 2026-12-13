#!/usr/bin/env python3
"""Deterministic verifier for Theorem 4.7, Lemmas 4.8-4.9, Theorem 4.10, Theorem 4.14 border counting,
and companion consecutive-length checks."""
import ast
import collections
import itertools
import json
import math
import time
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, lil_matrix

t_start = time.time()
CERT_DIR = Path(__file__).resolve().parent / "certs"


# ==============================================================================
# Exact Polynomial & Rational Function Helpers Q[q] / Q(q)
# ==============================================================================
class Poly:
    def __init__(self, coeffs):
        c = list(coeffs)
        while len(c) > 1 and c[-1] == 0:
            c.pop()
        self.c = tuple(c) if c else (0,)

    def __add__(self, o):
        if not isinstance(o, (Poly, int)):
            return NotImplemented
        o = o if isinstance(o, Poly) else Poly([o])
        n = max(len(self.c), len(o.c))
        return Poly([(self.c[i] if i < len(self.c) else 0) + (o.c[i] if i < len(o.c) else 0) for i in range(n)])

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if not isinstance(o, (Poly, int)):
            return NotImplemented
        o = o if isinstance(o, Poly) else Poly([o])
        n = max(len(self.c), len(o.c))
        return Poly([(self.c[i] if i < len(self.c) else 0) - (o.c[i] if i < len(o.c) else 0) for i in range(n)])

    def __rsub__(self, o):
        return (-self).__add__(o)

    def __neg__(self):
        return Poly([-x for x in self.c])

    def __mul__(self, o):
        if not isinstance(o, (Poly, int)):
            return NotImplemented
        o = o if isinstance(o, Poly) else Poly([o])
        res = [0] * (len(self.c) + len(o.c) - 1)
        for i, a in enumerate(self.c):
            for j, b in enumerate(o.c):
                res[i + j] += a * b
        return Poly(res)

    def __rmul__(self, o):
        return self.__mul__(o)

    def eval_at(self, q_val):
        return sum(c * (q_val ** i) for i, c in enumerate(self.c))

    def nonneg_from(self, q0):
        t = Poly([q0, 1])
        res = Poly([0])
        pw = Poly([1])
        for c in self.c:
            res = res + Poly([c]) * pw
            pw = pw * t
        return all(x >= 0 for x in res.c)


Q = Poly([0, 1])


class Rat:
    def __init__(self, num, den=1):
        self.n = num if isinstance(num, Poly) else Poly([num])
        self.d = den if isinstance(den, Poly) else Poly([den])
        if self.d.eval_at(10) < 0:
            self.n = -self.n
            self.d = -self.d

    def __eq__(self, o):
        o = o if isinstance(o, Rat) else Rat(o)
        return (self.n * o.d - o.n * self.d).c == (0,)

    def __add__(self, o):
        o = o if isinstance(o, Rat) else Rat(o)
        return Rat(self.n * o.d + o.n * self.d, self.d * o.d)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        o = o if isinstance(o, Rat) else Rat(o)
        return Rat(self.n * o.d - o.n * self.d, self.d * o.d)

    def __rsub__(self, o):
        return (-self).__add__(o)

    def __neg__(self):
        return Rat(-self.n, self.d)

    def __mul__(self, o):
        o = o if isinstance(o, Rat) else Rat(o)
        return Rat(self.n * o.n, self.d * o.d)

    def __rmul__(self, o):
        return self.__mul__(o)

    def __truediv__(self, o):
        o = o if isinstance(o, Rat) else Rat(o)
        return Rat(self.n * o.d, self.d * o.n)

    def check_nonneg_from(self, q0):
        assert self.d.nonneg_from(q0) and self.d.eval_at(q0) > 0
        assert self.n.nonneg_from(q0)

    def check_pos_from(self, q0):
        assert self.d.nonneg_from(q0) and self.d.eval_at(q0) > 0
        assert self.n.nonneg_from(q0) and self.n.eval_at(q0) > 0


# ==============================================================================
# Shared Helpers
# ==============================================================================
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


def min_period(w):
    m = len(w)
    for p in range(1, m + 1):
        if all(w[i] == w[i + p] for i in range(m - p)):
            return p
    return m


def canonical_orbits(q, L):
    orbits = []
    def dfs(pos, nxt, cur):
        if pos == L:
            orbits.append(tuple(cur))
            return
        for c in range(min(q, nxt + 1)):
            cur.append(c)
            dfs(pos + 1, max(nxt, c + 1), cur)
            cur.pop()
    dfs(0, 0, [])
    return orbits


def build_sp_q(q, m, L, P_bits, suf_len=None):
    if suf_len is None:
        suf_len = L - 1
    nA = q ** m
    init = ((), (m,) * nA, L)
    states = {init: 0}
    queue = collections.deque([init])
    trans = []
    while queue:
        suf, am, ap = queue.popleft()
        row = []
        for bit in range(q):
            ns = suf + (bit,)
            nam = [min(a + 1, m) for a in am]
            im = None
            if len(ns) >= m:
                w = 0
                for b in ns[-m:]:
                    w = w * q + b
                if nam[w] == m:
                    nam[w] = 0
                    im = w
            nap = min(ap + 1, L)
            il = 0
            if len(ns) >= L and ns[-L:] == P_bits and nap == L:
                nap = 0
                il = 1
            nst = (ns[-suf_len:], tuple(nam), nap)
            if nst not in states:
                states[nst] = len(states)
                queue.append(nst)
            row.append((states[nst], im, il))
        trans.append(row)
    rev = [None] * len(states)
    for st, i in states.items():
        rev[i] = st
    return states, rev, trans


def lp_opt_single_P(q, m, L, P_bits, p_fn, suf_len=None):
    sp_states, sp_rev, sp_trans = build_sp_q(q, m, L, P_bits, suf_len=suf_len)
    nS = len(sp_states)
    nA = q ** m
    p_vecs = [[float(p_fn(sp_rev[s], x)) for x in range(q)] for s in range(nS)]
    supp = [[x for x in range(q) if p_vecs[s][x] > 0.0] for s in range(nS)]
    nM = q * nS
    n_vars = nA + 1 + nM
    rows, cols, vals = [], [], []
    row = 0
    for s in range(nS):
        for x in supp[s]:
            s1, im1, il1 = sp_trans[s][x]
            for y in range(q):
                s2, im2, il2 = sp_trans[s1][y]
                if im1 is not None:
                    rows.append(row); cols.append(im1); vals.append(-1.0)
                if im2 is not None:
                    rows.append(row); cols.append(im2); vals.append(-1.0)
                rb = il1 + il2
                if rb:
                    rows.append(row); cols.append(nA); vals.append(float(rb))
                rows.append(row); cols.append(nA + 1 + q * s + x); vals.append(-1.0)
                for z in supp[s2]:
                    rows.append(row); cols.append(nA + 1 + q * s2 + z); vals.append(p_vecs[s2][z])
                row += 1
    A_eq = lil_matrix((2, n_vars))
    for w in range(nA):
        A_eq[0, w] = 1.0
    A_eq[1, nA + 1] = 1.0
    c = np.zeros(n_vars)
    c[nA] = -1.0
    res = linprog(
        c,
        A_ub=coo_matrix((vals, (rows, cols)), shape=(row, n_vars)).tocsc(),
        b_ub=np.zeros(row),
        A_eq=A_eq.tocsc(),
        b_eq=np.array([1.0, 0.0]),
        bounds=[(0, 1)] * nA + [(0, 10)] + [(None, None)] * nM,
        method="highs",
    )
    assert res.success
    return float(res.x[nA])


# ==============================================================================
# 1. Universal Gap-2 Separation (Theorem 4.7, Lemmas 4.8-4.9, Theorem 4.10)
# ==============================================================================
print("=== [1] Universal Gap-2 Separation (Thm 4.7, Lemmas 4.8-4.9, Thm 4.10) ===")

# 1A. Subcase (p=1, j=2) potential psi((z, cd), x) in exact Fraction arithmetic
for q in (2, 3, 4, 5, 10, 50):
    lam0 = Fraction(q - 2, 2 * (q - 1))
    lam1 = Fraction(q, 2 * (q - 1))
    alpha0 = Fraction(q * q, 2 * (q - 1))
    assert lam0 + lam1 == 1 and lam0 >= 0 and lam1 > 0

    def step_p1j2(st, x, m):
        z, cd = st
        cd1 = min(cd + 1, m)
        ra0 = 0
        if x == 0:
            z1 = min(z + 1, m + 1)
            if z1 >= m and cd1 == m:
                ra0 = 1
                cd1 = 0
            return (z1, cd1), ra0, 0, 0
        ra1 = 1 if (x == 1 and z >= m - 1) else 0
        rb = 1 if (x == 1 and z == m + 1) else 0
        return (0, cd1), 0, ra1, rb

    def psi(st, x, m):
        z, cd = st
        if z <= m - 2 or x not in (0, 1):
            return Fraction(0)
        if z == m - 1:
            return lam1 if x == 0 else -lam1
        if z == m:
            return Fraction(q, 2) if x == 0 else -lam1
        # z == m + 1
        if x == 1 or cd <= m - 2:
            return Fraction(q, 2)
        return Fraction(q, 2) - lam0

    for m in range(3, 11):
        init = (0, m)
        seen = {init}
        qd = collections.deque([init])
        while qd:
            st = qd.popleft()
            for x in range(min(q, 3)):
                nst, _, _, _ = step_p1j2(st, x, m)
                if nst not in seen:
                    seen.add(nst)
                    qd.append(nst)
        E = {st: sum(psi(st, x, m) for x in range(min(q, 3))) / q for st in seen}
        assert E[init] == 0
        assert min(E.values()) == 0 and max(E.values()) == 1
        min_d = None
        for st in seen:
            for x in range(min(q, 3)):
                s1, ra0_1, ra1_1, rb_1 = step_p1j2(st, x, m)
                for y in range(min(q, 3)):
                    s2, ra0_2, ra1_2, rb_2 = step_p1j2(s1, y, m)
                    d = lam0 * (ra0_1 + ra0_2) + lam1 * (ra1_1 + ra1_2) - alpha0 * (rb_1 + rb_2) + psi(st, x, m) - E[s2]
                    assert d >= 0
                    min_d = d if min_d is None else min(min_d, d)
        assert min_d == 0

# Symbolic Q[t] checks for Theorem 4.7 (p >= 3, q >= 3) & dominance
assert Fraction(1, 3) + Fraction(9 + 3 + 1, 27 * 2) == Fraction(31, 54) < Fraction(2, 3)
lhs_1a = Rat(1, Q) + Rat(Q * Q + Q + 1, Q * Q * Q * (Q - 1))
(Rat(2, Q) - lhs_1a).check_pos_from(3)
(Rat(Q * Q * Q, Q * Q + Q + 1) - Rat(Q, 2)).check_pos_from(3)
(Rat(Q * Q, Q + 1) - Rat(Q, 2)).check_pos_from(3)

# Uniform-play LP checks on (2,1,3) and (2,2,4)
lp_213 = min(lp_opt_single_P(2, 1, 3, P, lambda st, x: Fraction(1, 2)) for P in itertools.product((0, 1), repeat=3))
lp_224 = min(lp_opt_single_P(2, 2, 4, P, lambda st, x: Fraction(1, 2)) for P in itertools.product((0, 1), repeat=4))
assert abs(lp_213 - 8 / 3) < 1e-6 and abs(lp_224 - 1.5) < 1e-6
print(f"  Thm 4.7: (p=1,j=2) exact Fraction, Q[t] dominance, & uniform LPs ({lp_213:.6f}, {lp_224:.6f}): PASSED")

# 1B. Step 1: Prefix-Extension Non-Firing Lemma (exhaustive m=4..12)
def is_Gm(w):
    m = len(w)
    return w in ((0,) * m, (1,) * m, tuple(i % 2 for i in range(m)), tuple((i + 1) % 2 for i in range(m)))

for m in range(4, 13):
    for mask in range(1 << m):
        w0 = tuple((mask >> (m - 1 - i)) & 1 for i in range(m))
        if is_Gm(w0):
            continue
        offs = [d for d in range(m) if w0[:m - d] == w0[d:]]
        for d in offs:
            base = w0 + w0[m - d:]  # length m + d
            for last_bit in (0, 1):
                S = base + (last_bit,)  # length m + d + 1
                for s in range(d + 2):
                    end = m + s
                    h = S[end - m:end]
                    if is_Gm(h):
                        # Must not have earlier greedy copy at lag k in [3..m-1]
                        for k in range(3, m):
                            if end - k - m >= 0 and S[end - k - m:end - k] == h:
                                raise AssertionError(f"Non-firing violation m={m} w0={w0} d={d} s={s} k={k}")

# 1B. Step 2: BFS reachable ag_{alt1}^{(0)} at greedy completions of alt0^{(m)} (m=4..8)
for m in range(4, 9):
    alt0 = tuple(i % 2 for i in range(m))
    alt1 = tuple((i + 1) % 2 for i in range(m))
    init = ((), m, m)
    seen = {init}
    qd = collections.deque([init])
    ages_at_alt0 = set()
    while qd:
        suf, a0, a1 = qd.popleft()
        for bit in (0, 1):
            ns = suf + (bit,)
            na0 = min(a0 + 1, m)
            na1 = min(a1 + 1, m)
            if len(ns) >= m:
                tail = ns[-m:]
                if tail == alt0 and na0 == m:
                    ages_at_alt0.add(na1)
                    na0 = 0
                elif tail == alt1 and na1 == m:
                    na1 = 0
            nst = (ns[-(m - 1):], na0, na1)
            if nst not in seen:
                seen.add(nst)
                qd.append(nst)
    exp_ages = {1, m - 1, m} if m % 2 == 0 else {1, m}
    assert ages_at_alt0 == exp_ages, (m, ages_at_alt0, exp_ages)

# 1B. Step 3: Exact Fraction q_1 minimax DP (m=6..12)
for m in range(6, 13):
    for p in range(3, m // 2 + 1):
        for j in (1, 2):
            Tlim = m - 1 if j == 1 else m
            @lru_cache(maxsize=None)
            def q1_dp(s, is_A_turn):
                if s > Tlim:
                    return Fraction(0)
                if is_A_turn:
                    # A chooses prob 1/2 continue vs 1/2 break
                    cont = q1_dp(s + 1, False)
                    if s >= j and (s - j) % p == 0:
                        # Either j == 2 (break finishes P) or j == 1 (B plays next ply s+1)
                        brk = Fraction(1)
                    else:
                        brk = Fraction(0)
                    return Fraction(1, 2) * (cont + brk)
                else:
                    cont = q1_dp(s + 1, True)
                    if s >= j and (s - j) % p == 0:
                        # For j == 2, break letter P[m+2] finishes P immediately; for j == 1, A plays s+1 with p_A = 1/2
                        brk = Fraction(1) if j == 2 else Fraction(1, 2)
                    else:
                        brk = Fraction(0)
                    return max(cont, brk)
            val = max(q1_dp(1, True), q1_dp(1, False))
            if p == 3:
                assert val <= Fraction(3, 4)
            else:
                assert val <= Fraction(2, 3)

# 1B. Step 4: Exact Fraction p=2 minimax DP (m=4..14)
worst_p2 = Fraction(0)
for m in range(4, 15):
    for j in (1, 2):
        Tlim = m - 1 if j == 1 else m
        has_J2 = (m % 2 == 1)
        for starter_A in (True, False):
            for ag1_0 in range(1, m + 1):
                @lru_cache(maxsize=None)
                def dp_p2(s, ag0, ag1, broken):
                    if broken:
                        return Fraction(0)
                    # Determine if A's turn at step s (relative to t_k; step 1 is t_k+1)
                    is_A = (s % 2 == 1) if starter_A else (s % 2 == 0)
                    # If s > Tlim: only J_k^(2) at s = m+1 when has_J2 (after B/A break at s=m)
                    if s == m + 1:
                        return Fraction(0)
                    nag0 = min(ag0 + 1, m)
                    nag1 = min(ag1 + 1, m)
                    # Check if s is even (before step s: suffix is alt1, checks ag1; after step s: alt0, updates ag0)
                    # or odd (before step s: suffix is alt0, checks ag0; after step s: alt1, updates ag1)
                    if s % 2 == 0:
                        forced_A = (3 <= ag1 < m)
                        res_ag0 = 0 if nag0 == m else nag0
                        res_ag1 = nag1
                    else:
                        forced_A = (3 <= ag0 < m)
                        res_ag0 = nag0
                        res_ag1 = 0 if nag1 == m else nag1
                    # What happens if broken at step s?
                    # If j==1: breaks at odd s <= m-1 give J1 via ply s+1 (unless has_J2 and s==m gives J2 via ply m+1)
                    # If j==2: breaks at even s <= m give J1 immediately at s; if has_J2 and s==m+1...
                    def break_val():
                        if j == 1:
                            if s % 2 == 1 and s <= m - 1:
                                # next ply s+1 has p_A = 1/2 if next is A-turn, else B chooses 1
                                return Fraction(1, 2) if (not is_A) else Fraction(1)
                            if has_J2 and s == m:
                                # s=m is odd; next ply m+1 is A-turn if is_A is False (i.e. B broke at m)
                                return Fraction(1, 2) if (not is_A) else Fraction(1)
                            return Fraction(0)
                        else:
                            if s % 2 == 0 and s <= m:
                                return Fraction(1)
                            return Fraction(0)
                    def cont_val():
                        if s == m:
                            if has_J2 and j == 2:
                                # at s=m (alt1), step m+1 breaks period 2 to match alt0[m-1].. wait: P ends at m+1
                                nxt_is_A = not is_A
                                return Fraction(1, 2) if (nxt_is_A and not (3 <= res_ag1 < m)) else (Fraction(0) if nxt_is_A else Fraction(1))
                            return Fraction(0)
                        return dp_p2(s + 1, res_ag0, res_ag1, False)
                    if is_A:
                        if forced_A:
                            return cont_val()
                        return Fraction(1, 2) * cont_val() + Fraction(1, 2) * break_val()
                    else:
                        return max(cont_val(), break_val())
                v = dp_p2(1, 0, ag1_0, False)
                assert v <= Fraction(3, 4), (m, j, starter_A, ag1_0, v)
                if v > worst_p2:
                    worst_p2 = v
assert worst_p2 == Fraction(3, 4)

# 1B. Step 5: Lemma 4.9(5) (p=1, j=2) and (p=1, j=1) M(s,x) under G_m (m=4..10)
def make_Gm_p(m):
    alt0 = (0, 1) * ((m + 1) // 2)
    alt0 = alt0[:m]
    alt1 = (1, 0) * ((m + 1) // 2)
    alt1 = alt1[:m]
    def p_fn(suf, ag0, ag1, aga0, aga1):
        if len(suf) >= m:
            tail = suf[-m:]
            if tail == (0,) * m and 3 <= ag0 < m:
                return Fraction(1), Fraction(0)
            if tail == (1,) * m and 3 <= ag1 < m:
                return Fraction(0), Fraction(1)
            if tail == alt0 and 3 <= aga0 < m:
                c = Fraction(1) if alt0[-2] == 0 else Fraction(0)
                return c, 1 - c
            if tail == alt1 and 3 <= aga1 < m:
                c = Fraction(1) if alt1[-2] == 0 else Fraction(0)
                return c, 1 - c
        return Fraction(1, 2), Fraction(1, 2)
    return alt0, alt1, p_fn

for m in range(4, 11):
    alt0, alt1, gm_fn = make_Gm_p(m)
    P = (0,) * (m + 1) + (1,)
    w1 = (0,) * (m - 1) + (1,)
    init = ((), m, m, m, m, m + 2)
    states = {init: 0}
    qd = collections.deque([init])
    trans = []
    while qd:
        suf, ag0, ag1, aa0, aa1, ap = qd.popleft()
        row = []
        for bit in (0, 1):
            ns = suf + (bit,)
            n0 = min(ag0 + 1, m); n1 = min(ag1 + 1, m)
            na0 = min(aa0 + 1, m); na1 = min(aa1 + 1, m)
            ra1 = 0
            if len(ns) >= m:
                t = ns[-m:]
                if t == (0,) * m and n0 == m: n0 = 0
                if t == (1,) * m and n1 == m: n1 = 0
                if t == alt0 and na0 == m: na0 = 0
                if t == alt1 and na1 == m: na1 = 0
                if t == w1: ra1 = 1
            nap = min(ap + 1, m + 2); rb = 0
            if len(ns) >= m + 2 and ns[-(m + 2):] == P and nap == m + 2:
                nap = 0; rb = 1
            nst = (ns[-(m + 1):], n0, n1, na0, na1, nap)
            if nst not in states:
                states[nst] = len(states); qd.append(nst)
            row.append((states[nst], ra1, rb))
        trans.append(row)
    rev = [None] * len(states)
    for st, i in states.items(): rev[i] = st
    def phi_c3(st, x):
        z = 0
        for b in reversed(st[0]):
            if b == 0: z += 1
            else: break
        if z in (m - 1, m): return Fraction(1) if x == 0 else Fraction(-1)
        if z == m + 1: return Fraction(1)
        return Fraction(0)
    p_s = [gm_fn(rev[s][0], rev[s][1], rev[s][2], rev[s][3], rev[s][4]) for s in range(len(states))]
    tphi = [p_s[s][0] * phi_c3(rev[s], 0) + p_s[s][1] * phi_c3(rev[s], 1) for s in range(len(states))]
    min_d = None
    for s in range(len(states)):
        for x in (0, 1):
            if p_s[s][x] == 0: continue
            s1, ra_1, rb_1 = trans[s][x]
            for y in (0, 1):
                s2, ra_2, rb_2 = trans[s1][y]
                d = Fraction(ra_1 + ra_2) - 2 * Fraction(rb_1 + rb_2) + phi_c3(rev[s], x) - tphi[s2]
                assert d >= 0
                min_d = d if min_d is None else min(min_d, d)
    assert min_d == 0

m10_counts = {}
for suf_cap_add in (1, 2):
    for m in range(4, 11):
        if suf_cap_add == 2 and m != 10:
            continue
        alt0, alt1, gm_fn = make_Gm_p(m)
        for c_bit in (0, 1):
            P = (0,) * m + (1, c_bit)
            w0 = (0,) * m
            init = ((), m, m, m, m, m + 2)
            states = {init: 0}
            qd = collections.deque([init])
            trans = []
            while qd:
                suf, ag0, ag1, aa0, aa1, ap = qd.popleft()
                row = []
                for bit in (0, 1):
                    ns = suf + (bit,)
                    n0 = min(ag0 + 1, m); n1 = min(ag1 + 1, m)
                    na0 = min(aa0 + 1, m); na1 = min(aa1 + 1, m)
                    ra0 = 0
                    if len(ns) >= m:
                        t = ns[-m:]
                        if t == w0 and n0 == m: n0 = 0; ra0 = 1
                        if t == (1,) * m and n1 == m: n1 = 0
                        if t == alt0 and na0 == m: na0 = 0
                        if t == alt1 and na1 == m: na1 = 0
                    nap = min(ap + 1, m + 2); rb = 0
                    if len(ns) >= m + 2 and ns[-(m + 2):] == P and nap == m + 2:
                        nap = 0; rb = 1
                    nst = (ns[-(m + suf_cap_add):], n0, n1, na0, na1, nap)
                    if nst not in states:
                        states[nst] = len(states); qd.append(nst)
                    row.append((states[nst], ra0, rb))
                trans.append(row)
            if m == 10:
                m10_counts[(suf_cap_add, c_bit)] = len(states)
            rev = [None] * len(states)
            for st, i in states.items(): rev[i] = st
            for suf, ag0, _, _, _, _ in states:
                if len(suf) >= m and suf[-m:] == w0:
                    assert ag0 < m
            def M_pot(st, x):
                suf, ag0, _, _, _, agP = st
                if len(suf) >= m + 1 and suf[-(m + 1):] == (0,) * m + (1,):
                    return Fraction(8, 7) if (agP >= m + 1 and x == c_bit) else Fraction(0)
                if len(suf) >= m and suf[-m:] == w0:
                    if x == 0:
                        if ag0 == 0 and agP >= m - 1 + c_bit: return Fraction(6, 7)
                        if ag0 == 1 and agP >= m + c_bit: return Fraction(4, 7)
                        if ag0 == 2 and agP >= m + 1 + c_bit: return Fraction(4, 7)
                        if 3 <= ag0 < m and agP == m + 2: return Fraction(4, 7)
                    elif x == 1 and ag0 in (0, 1, 2) and agP >= m:
                        return Fraction(8, 7)
                return Fraction(0)
            p_s = [gm_fn(rev[s][0], rev[s][1], rev[s][2], rev[s][3], rev[s][4]) for s in range(len(states))]
            tM = [p_s[s][0] * M_pot(rev[s], 0) + p_s[s][1] * M_pot(rev[s], 1) for s in range(len(states))]
            min_d = None
            for s in range(len(states)):
                for x in (0, 1):
                    if p_s[s][x] == 0: continue
                    s1, ra_1, rb_1 = trans[s][x]
                    for y in (0, 1):
                        s2, ra_2, rb_2 = trans[s1][y]
                        d = Fraction(ra_1 + ra_2) - Fraction(8, 7) * Fraction(rb_1 + rb_2) + M_pot(rev[s], x) - tM[s2]
                        assert d >= 0
                        min_d = d if min_d is None else min(min_d, d)
            assert min_d == 0
assert m10_counts == {(1, 0): 13040, (1, 1): 12786, (2, 0): 17135, (2, 1): 16881}
print(f"  Lemmas 4.8-4.9 & Thm 4.10: Non-firing (m=4..12), BFS (m=4..8), q1 DP (m=6..12), p=2 DP=3/4 (m=4..14), & G_m exact Fraction potentials (m10={m10_counts}): PASSED")


# ==============================================================================
# 2. Companion gap-1 checks: (q, 3, 4) and (3, 4, 5)
# ==============================================================================
print("\n=== [2] Companion Gap-1 Checks: (q, 3, 4) and (3, 4, 5) ===")

def verify_finite_bundle_cert(cert_dict, p_fn, expected_orbits, expected_checks, label, orbit_key=None):
    q = cert_dict["q"]; m = cert_dict["m"]; L = cert_dict["L"]
    alpha = Fraction(cert_dict["alpha_num"], cert_dict["alpha_den"])
    orbs = canonical_orbits(q, L)
    if orbit_key is None:
        orbit_key = "orbits" if "orbits" in cert_dict else "patterns"
    orbits_map = cert_dict[orbit_key]
    assert len(orbs) == expected_orbits == cert_dict["n_orbits"]
    assert set(orbits_map.keys()) == {"".join(map(str, o)) for o in orbs}
    min_sl_all = None
    max_sp_all = Fraction(0)
    max_w_all = Fraction(0)
    tot_chks = 0
    for P in orbs:
        P_str = "".join(map(str, P))
        pdata = orbits_map[P_str]
        sp_states, sp_rev, sp_trans = build_sp_q(q, m, L, P)
        nS = len(sp_states)
        assert nS == pdata["nS"]
        lam = [Fraction(v, pdata["D_lam"]) for v in pdata["lam_num"]]
        assert len(lam) == q ** m and all(v >= 0 for v in lam) and sum(lam) == 1
        phi = [Fraction(v, pdata["D_phi"]) for v in pdata["phi_num"]]
        assert len(phi) == q * nS and phi[0] == 0
        p_vecs = [[p_fn(sp_rev[s], x) for x in range(q)] for s in range(nS)]
        for s in range(nS):
            assert sum(p_vecs[s]) == 1 and all(v >= 0 for v in p_vecs[s])
        supp = [[x for x in range(q) if p_vecs[s][x] > 0] for s in range(nS)]
        tphi = [sum(p_vecs[s][z] * phi[q * s + z] for z in supp[s]) for s in range(nS)]
        span_P = max(tphi) - min(tphi)
        if "span" in pdata:
            assert span_P == Fraction(*pdata["span"])
        max_sp_all = max(max_sp_all, span_P)
        mn_sl = None; mn_inc = mx_inc = None
        chks_P = 0
        for s in range(nS):
            for x in supp[s]:
                s1, im1, il1 = sp_trans[s][x]
                for y in range(q):
                    s2, im2, il2 = sp_trans[s1][y]
                    chks_P += 1
                    rA = (lam[im1] if im1 is not None else Fraction(0)) + (lam[im2] if im2 is not None else Fraction(0))
                    rB = il1 + il2
                    sl = rA - alpha * rB + phi[q * s + x] - tphi[s2]
                    assert sl > 0, (label, P_str, sl)
                    mn_sl = sl if mn_sl is None else min(mn_sl, sl)
                    inc = rA - alpha * rB - tphi[s2] + tphi[s]
                    mn_inc = inc if mn_inc is None else min(mn_inc, inc)
                    mx_inc = inc if mx_inc is None else max(mx_inc, inc)
        assert chks_P == pdata["checks"]
        tot_chks += chks_P
        w_P = mx_inc - mn_inc
        if "min_slack" in pdata:
            assert mn_sl == Fraction(*pdata["min_slack"])
        if "W_supp" in pdata:
            assert w_P == Fraction(*pdata["W_supp"])
        min_sl_all = mn_sl if min_sl_all is None else min(min_sl_all, mn_sl)
        max_w_all = max(max_w_all, w_P)
    assert tot_chks == expected_checks == cert_dict["total_checks"]
    if "min_slack" in cert_dict:
        assert min_sl_all == Fraction(*cert_dict["min_slack"])
    else:
        assert min_sl_all == Fraction(*cert_dict["min_slack_common"])
    span_key = "max_span" if "max_span" in cert_dict else "span_A"
    w_key = "max_W_supp" if "max_W_supp" in cert_dict else "W_supp_A"
    assert max_sp_all == Fraction(*cert_dict[span_key])
    assert max_w_all == Fraction(*cert_dict[w_key])
    b0 = cert_dict["b0_a1"]
    def ah_ok(bval):
        Rmax = math.ceil(L * ((q ** L) * (bval - 1) + 1) / 2)
        return 1 + 1 + float(max_sp_all) + float(max_w_all) * math.sqrt(Rmax * math.log(q ** L) / 2) < float(alpha) * bval
    assert (not ah_ok(b0 - 1)) and ah_ok(b0)
    print(f"  {label}: orbs={len(orbs)}, checks={tot_chks}, alpha={alpha}, min_slack={min_sl_all}, span={max_sp_all}, W={max_w_all}, b0={b0}")
    return alpha, min_sl_all, max_sp_all, max_w_all, b0

def make_3suf_p(q, p0):
    rest = (1 - p0) / (q - 1)
    def p_fn(st, x):
        suf = st[0]
        if len(suf) >= 3 and suf[-3] == suf[-2] == suf[-1]:
            return p0 if x == suf[-1] else rest
        return Fraction(1, q)
    return p_fn

def make_2suf_p(q, p0):
    rest = (1 - p0) / (q - 1)
    def p_fn(st, x):
        suf = st[0]
        if len(suf) >= 2 and suf[-2] == suf[-1]:
            return p0 if x == suf[-1] else rest
        return Fraction(1, q)
    return p_fn

def p4_age_fn(st, x):
    suf, am, _ = st
    if len(suf) >= 3 and suf[-3] == suf[-2] == suf[-1]:
        a = suf[-1]
        if 1 <= am[a * 16 + a * 4 + a] < 3:
            return Fraction(1) if x == a else Fraction(0)
    return Fraction(1, 4)

if (CERT_DIR / "cert_334_434.json").is_file():
    c334 = json.loads((CERT_DIR / "cert_334_434.json").read_text())["regimes"]
    assert verify_finite_bundle_cert(c334["q3_3suf"], make_3suf_p(3, Fraction(2, 3)), 14, 53271, "cert_334_434[q3_3suf]") == (
        Fraction(109, 100), Fraction(1711, 6000000), Fraction(11980121, 1200000), Fraction(160307449, 15000000), 34240
    )
    assert verify_finite_bundle_cert(c334["q3_2suf"], make_2suf_p(3, Fraction(21, 50)), 14, 53271, "cert_334_434[q3_2suf]") == (
        Fraction(21, 20), Fraction(1917, 40000000), Fraction(255390767, 250000000), Fraction(1305092707, 1500000000), 250
    )
    assert verify_finite_bundle_cert(c334["q4_3suf"], make_3suf_p(4, Fraction(5, 8)), 15, 359920, "cert_334_434[q4_3suf]") == (
        Fraction(21, 20), Fraction(4487, 8000000), Fraction(49897553, 5000000), Fraction(430047749, 40000000), 148852
    )
    assert verify_finite_bundle_cert(c334["q4_age"], p4_age_fn, 15, 356044, "cert_334_434[q4_age]") == (
        Fraction(10623, 10000), Fraction(137, 40000000), Fraction(10), Fraction(114497169, 10000000), 164933
    )
    assert verify_finite_bundle_cert(c334["q4_2suf"], make_2suf_p(4, Fraction(5, 16)), 15, 359920, "cert_334_434[q4_2suf]") == (
        Fraction(103, 100), Fraction(953, 20000000), Fraction(9378781, 10000000), Fraction(134619501, 160000000), 952
    )
else:
    print("  [SKIP] cert_334_434.json (companion gap-1 certificate not bundled in this release)")

# Collapsed (k+2)-action automata for (q, 3, 4) (q >= 5) + symbolic Q(q) checks
def build_collapsed_34(P):
    k = max(P) + 1
    nA = (k + 1) ** 3
    init = ((), 0, (3,) * nA, 4)
    states = {init: 0}
    qd = collections.deque([init])
    trans = []
    # Actions: 0..k-1, k (k_same), k+1 (k_fresh)
    while qd:
        suf, er, am, ap = qd.popleft()
        row = []
        for act in range(k + 2):
            if act == k and er == 0:
                row.append(None)
                continue
            sym = k if act >= k else act
            ns = suf + (sym,)
            ner = min(er + 1, 3) if act == k else (1 if act == k + 1 else 0)
            nam = [min(a + 1, 3) for a in am]
            im = None
            if len(ns) >= 3:
                w = ns[-3] * (k + 1) ** 2 + ns[-2] * (k + 1) + ns[-1]
                # Only trigger collapsed reward on unbordered-external words or r=0, matching W_unb(k)
                if nam[w] == 3:
                    nam[w] = 0
                    im = w
            nap = min(ap + 1, 4)
            il = 0
            if len(ns) >= 4 and ns[-4:] == P and nap == 4:
                nap = 0
                il = 1
            nst = (ns[-3:], ner, tuple(nam), nap)
            if nst not in states:
                states[nst] = len(states)
                qd.append(nst)
            row.append((states[nst], im, il))
        trans.append(row)
    rev = [None] * len(states)
    for st, i in states.items():
        rev[i] = st
    return k, states, rev, trans

expected_collapsed_checks = {
    (0, 0, 0, 0): 866, (0, 0, 0, 1): 5620, (0, 0, 1, 0): 5610, (0, 0, 1, 1): 5576,
    (0, 0, 1, 2): 29776, (0, 1, 0, 0): 5654, (0, 1, 0, 1): 5692, (0, 1, 0, 2): 29866,
    (0, 1, 1, 0): 5610, (0, 1, 1, 1): 5576, (0, 1, 1, 2): 29776, (0, 1, 2, 0): 29849,
    (0, 1, 2, 1): 29776, (0, 1, 2, 2): 29776, (0, 1, 2, 3): 119378,
}
# Collapsed transition counts (`expected_collapsed_checks`) & full (*_A) Q(q) / Fraction duals are verified below by verify_q34_all15_and_exceptions().

# Symbolic Q[t] verification of alpha_P(q) >= alpha_0(q) > 1
D1 = Rat(Poly([-2, 5, -3, 2]))
alpha0_q = Rat(Poly([0, 1, -2, 2])) / D1
(alpha0_q - Rat(1)).check_pos_from(4)
assert alpha0_q.n.eval_at(5) * 198 == alpha0_q.d.eval_at(5) * 205
assert alpha0_q.n.eval_at(6) * 176 == alpha0_q.d.eval_at(6) * 183
assert alpha0_q.n.eval_at(7) * 572 == alpha0_q.d.eval_at(7) * 595

orbit_rates = [
    ((0, 0, 0, 0), Rat(Poly([0, 0, 2, -4, 10]), Poly([1, 1, 5, -9, 10])), 8),
    ((0, 0, 0, 1), Rat(Poly([-2, 3]), Poly([0, 2])), 5),
    ((0, 0, 1, 0), Rat(Poly([0, 2, 12, 4, 10]), Poly([1, 11, 7, -1, 10])), 5),
    ((0, 0, 1, 1), Rat(Poly([0, 0, 2, 4, 10]), Poly([-1, 1, 7, -1, 10])), 5),
    ((0, 1, 0, 0), Rat(Poly([-1, 1, 0, 4]), Poly([1, 3, -2, 4])), 6),
    ((0, 1, 0, 1), Rat(Poly([0, 0, 2, 2]), Poly([-1, 5, -1, 2])), 5),
    ((0, 1, 0, 2), Rat(Poly([0, 1, 0, 2]), Poly([1, 2, -1, 2])), 5),
    ((0, 1, 1, 0), Rat(Poly([0, -1, 4, -4, 2]), Poly([2, -6, 8, -5, 2])), 5),
    ((0, 1, 2, 0), Rat(Poly([0, -1, 2, -2, 2]), Poly([-1, -1, 5, -3, 2])), 5),
    ((0, 1, 1, 1), alpha0_q, 5),
    ((0, 1, 2, 3), alpha0_q, 6),
]
for P, al_sym, q0 in orbit_rates:
    (al_sym - alpha0_q).check_nonneg_from(q0)
    if P == (0, 1, 2, 0):
        assert Fraction(al_sym.n.eval_at(5), al_sym.d.eval_at(5)) == Fraction(1045, 994)

# Appendix A.1: 482-state closed-form (0,0,0,1) dual verified in Q(q) & exact Fraction
k, st0001, rev0001, tr0001 = build_collapsed_34((0, 0, 0, 1))
assert len(st0001) == 482
lam000_q = Rat(Poly([2, 1]), Poly([0, 2]))
lam001_q = Rat(Poly([-2, 1]), Poly([0, 2]))
assert lam000_q + lam001_q == Rat(1)
al0001_q = Rat(Poly([-2, 3]), Poly([0, 2]))

def phi0001_q(st, act):
    suf, er, am, _ = st
    if suf == (0, 0, 0):
        if act == 1 or (act == 0 and am[0] < 2):
            return Rat(1)
        if act == 0 and am[0] >= 2:
            return lam001_q
        return Rat(0)
    if len(suf) >= 2 and suf[-2:] == (0, 0) and suf != (0, 0, 0):
        if act == 0:
            return lam001_q
        if act == 1:
            return -lam001_q
    return Rat(0)

def p0001_q(st, act):
    suf, er, _, _ = st
    if er == 3:
        if act in (0, 1): return Rat(1, Poly([0, 2]))
        if act == 2: return Rat(Poly([1, 1]), Poly([0, 2]))
        return Rat(Poly([-3, 1]), Poly([0, 2]))
    if suf == (0, 0, 0) or suf == (1, 1, 1):
        a = suf[0]
        if act == a: return Rat(Poly([1, 1]), Poly([0, 2]))
        if act == 1 - a: return Rat(1, Poly([0, 2]))
        if act == 2: return Rat(0)
        return Rat(Poly([-2, 1]), Poly([0, 2]))
    if act in (0, 1): return Rat(1, Q)
    if act == 2: return Rat(1, Q) if er >= 1 else Rat(0)
    return Rat(Poly([-2 - (1 if er >= 1 else 0), 1]), Q)

tphi0001 = [sum(p0001_q(rev0001[s], a) * phi0001_q(rev0001[s], a) for a in range(4)) for s in range(482)]
chks_0001 = 0
for s in range(482):
    for a1 in range(4):
        if tr0001[s][a1] is None:
            continue
        s1, im1, il1 = tr0001[s][a1]
        for a2 in range(4):
            if tr0001[s1][a2] is None:
                continue
            chks_0001 += 1
            s2, im2, il2 = tr0001[s1][a2]
            rA = Rat(0)
            for im in (im1, im2):
                if im == 0: rA = rA + lam000_q
                elif im == 1: rA = rA + lam001_q
            sl_q = rA - al0001_q * Rat(il1 + il2) + phi0001_q(rev0001[s], a1) - tphi0001[s2]
            sl_q.check_nonneg_from(5)
assert chks_0001 == 5620

# Appendix A.1: (0,1,1,1) 5-word & 6-word and (0,0,0,0) lambda sums == 1
l5_sum = (Rat(Poly([0, -1, 1])) + Rat(Poly([2, -4, 3])) + Rat(Poly([0, 0, 1])) + Rat(2) * Rat(Poly([1, -2, 1]) * Poly([-2, 1]))) / D1
assert l5_sum == Rat(1)
l6_sum = (Rat(Poly([-1, 1])) + Rat(Poly([1, -2, 1])) + Rat(Poly([3, -5, 3])) + Rat(Poly([-1, 1, 1])) + Rat(Poly([4, -8, 5, -1]) * 0 + Poly([-1, 1]) * Poly([-2, 1]) * Poly([-2, 1])) + Rat(Poly([0, 1]) * Poly([-1, 1]) * Poly([-2, 1]))) / D1
assert l6_sum == Rat(1)
D0 = Rat(Poly([1, 1, 5, -9, 10]))
assert (Rat(Poly([0, 1, 3, -1, 5])) + Rat(Poly([1, 0, 2, -8, 5]))) / D0 == Rat(1)

def _poly_gcd(a, b):
    def content(p):
        g = 0
        for x in p.c:
            g = math.gcd(g, abs(x))
        return g if g else 1
    def prim(p):
        if p.c == (0,):
            return Poly([0])
        g = content(p)
        c = [x // g for x in p.c]
        if c[-1] < 0:
            c = [-x for x in c]
        return Poly(c)
    a, b = prim(a), prim(b)
    while b.c != (0,):
        r = list(a.c)
        db = len(b.c) - 1
        lb = b.c[-1]
        while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
            shift = len(r) - 1 - db
            lr = r[-1]
            r = [x * lb for x in r]
            for j, bj in enumerate(b.c):
                r[shift + j] -= lr * bj
            while len(r) > 1 and r[-1] == 0:
                r.pop()
        a, b = b, prim(Poly(r))
    return a

def _poly_exact_div(a, b):
    assert b.c != (0,)
    if a.c == (0,):
        return Poly([0])
    r = list(a.c)
    assert len(r) >= len(b.c)
    db = len(b.c) - 1
    lb = b.c[-1]
    qc = [0] * (len(r) - db)
    for shift in range(len(r) - 1 - db, -1, -1):
        lr = r[shift + db]
        assert lr % lb == 0
        coef = lr // lb
        qc[shift] = coef
        for j, bj in enumerate(b.c):
            r[shift + j] -= coef * bj
    assert all(x == 0 for x in r)
    return Poly(qc)

class RedRat:
    __slots__ = ("n", "d")
    def __init__(self, n, d=1):
        n = n if isinstance(n, Poly) else Poly([n])
        d = d if isinstance(d, Poly) else Poly([d])
        assert d.c != (0,)
        if d.c[-1] < 0:
            n, d = -n, -d
        if n.c == (0,):
            self.n, self.d = Poly([0]), Poly([1])
        else:
            g = _poly_gcd(n, d)
            n = _poly_exact_div(n, g)
            d = _poly_exact_div(d, g)
            cg = 0
            for x in n.c + d.c:
                cg = math.gcd(cg, abs(x))
            if cg > 1:
                n = Poly([x // cg for x in n.c])
                d = Poly([x // cg for x in d.c])
            self.n, self.d = n, d
    def __add__(self, o):
        o = o if isinstance(o, RedRat) else RedRat(o)
        return RedRat(self.n * o.d + o.n * self.d, self.d * o.d)
    def __radd__(self, o):
        return RedRat(o).__add__(self)
    def __sub__(self, o):
        o = o if isinstance(o, RedRat) else RedRat(o)
        return RedRat(self.n * o.d - o.n * self.d, self.d * o.d)
    def __rsub__(self, o):
        return RedRat(o).__sub__(self)
    def __neg__(self):
        return RedRat(-self.n, self.d)
    def __mul__(self, o):
        o = o if isinstance(o, RedRat) else RedRat(o)
        return RedRat(self.n * o.n, self.d * o.d)
    def __rmul__(self, o):
        return RedRat(o).__mul__(self)
    def __truediv__(self, o):
        o = o if isinstance(o, RedRat) else RedRat(o)
        return RedRat(self.n * o.d, self.d * o.n)
    def __rtruediv__(self, o):
        return RedRat(o).__truediv__(self)
    def __eq__(self, o):
        o = o if isinstance(o, RedRat) else RedRat(o)
        return (self.n * o.d - o.n * self.d).c == (0,)
    def check_nonneg_from(self, q0):
        assert self.d.nonneg_from(q0) and self.d.eval_at(q0) > 0
        assert self.n.nonneg_from(q0)
    def check_pos_from(self, q0):
        assert self.d.nonneg_from(q0) and self.d.eval_at(q0) > 0
        assert self.n.nonneg_from(q0) and self.n.eval_at(q0) > 0
    def eval_frac(self, qv):
        return Fraction(self.n.eval_at(qv), self.d.eval_at(qv))

def _w_unb(k):
    res = []
    for idx in range((k + 1) ** 3):
        a, b, c = idx // ((k + 1) ** 2), (idx // (k + 1)) % (k + 1), idx % (k + 1)
        r = (a == k) + (b == k) + (c == k)
        if r == 0 or (r == 1 and a != c):
            res.append((idx, r))
    return res

def _p_coll_redrat(st, act, k):
    suf, er, _, _ = st
    if act == k and er == 0:
        return RedRat(0)
    if er == 3:
        if act < k: return RedRat(1, Poly([0, 2]))
        if act == k: return RedRat(Poly([1, 1]), Poly([0, 2]))
        return RedRat(Poly([-k - 1, 1]), Poly([0, 2]))
    if len(suf) == 3 and suf[0] == suf[1] == suf[2] and suf[0] < k:
        a = suf[0]
        if act == a: return RedRat(Poly([1, 1]), Poly([0, 2]))
        if act < k: return RedRat(1, Poly([0, 2]))
        if act == k: return RedRat(0)
        return RedRat(Poly([-k, 1]), Poly([0, 2]))
    if act < k: return RedRat(1, Poly([0, 1]))
    if act == k: return RedRat(1, Poly([0, 1])) if er >= 1 else RedRat(0)
    return RedRat(Poly([-k - (1 if er >= 1 else 0), 1]), Poly([0, 1]))

def verify_q34_all15_and_exceptions():
    cert_path = CERT_DIR / "cert_q34_symbolic_all15.json"
    data = json.loads(cert_path.read_text())
    alpha0_rr = RedRat(Poly([0, 1, -2, 2]), Poly([-2, 5, -3, 2]))
    (alpha0_rr - RedRat(1)).check_nonneg_from(4)
    assert (alpha0_rr - RedRat(1)).eval_frac(4) > 0
    (alpha0_rr - RedRat(1)).check_pos_from(4)
    assert len(data["symbolic"]) == 15 and len(data["finite"]) == 6
    tot_sym = 0
    for entry in data["symbolic"]:
        P = tuple(entry["P"]); k = entry["k"]; q0 = entry["q0"]; use_ap = entry["use_ap"]
        al_rat = RedRat(Poly(entry["alpha"]["n"]), Poly(entry["alpha"]["d"]))
        (al_rat - alpha0_rr).check_nonneg_from(q0)
        _, states, rev, trans = build_collapsed_34(P)
        w0_idx = P[0] * (k + 1) ** 2 + P[1] * (k + 1) + P[2]
        nS = len(states); assert nS == entry["nS"]
        unb_r = dict(_w_unb(k))
        lam_map = {}; lam_sum = RedRat(0)
        for idx_s, rd in entry["nz_lam"].items():
            idx, r_chk = ast.literal_eval(idx_s)
            assert idx in unb_r and unb_r[idx] == r_chk
            rv = RedRat(Poly(rd["n"]), Poly(rd["d"]))
            rv.check_nonneg_from(q0)
            lam_map[idx] = (rv, r_chk)
            lam_sum = lam_sum + rv
        assert lam_sum == RedRat(1)
        phi_map = {(kp.split("|")[0], int(kp.split("|")[1])): RedRat(Poly(rd["n"]), Poly(rd["d"]))
                   for kp, rd in entry["nz_phi"].items()}
        def get_phi(s, act):
            st = rev[s]
            key = (st[0], st[1], st[2][0], st[2][w0_idx], st[3]) if use_ap else (st[0], st[1], st[2][0], st[2][w0_idx])
            return phi_map.get((str(key), act), RedRat(0))
        p_vecs = [[_p_coll_redrat(rev[s], a, k) for a in range(k + 2)] for s in range(nS)]
        tphi = [sum((p_vecs[s][a] * get_phi(s, a) for a in range(k + 2)), RedRat(0)) for s in range(nS)]
        assert tphi[0] == 0
        assert all(get_phi(0, a) == 0 for a in range(k + 2))
        chks = 0
        for s in range(nS):
            for a1 in range(k + 2):
                if p_vecs[s][a1].n.c == (0,): continue
                s1, im1, il1 = trans[s][a1]
                for a2 in range(k + 2):
                    if trans[s1][a2] is None: continue
                    chks += 1
                    s2, im2, il2 = trans[s1][a2]
                    rA = RedRat(0)
                    for im in (im1, im2):
                        if im is not None and im in lam_map:
                            lv, rp = lam_map[im]
                            dk = Poly([1])
                            for _ in range(rp): dk = dk * Poly([-k, 1])
                            rA = rA + lv / RedRat(dk)
                    (rA - al_rat * RedRat(il1 + il2) + get_phi(s, a1) - tphi[s2]).check_nonneg_from(q0)
        assert chks == entry["checks"] == expected_collapsed_checks[P]
        tot_sym += chks
    assert tot_sym == 338401
    tot_fin = 0
    for fe in data["finite"]:
        P = tuple(fe["P"]); qv = fe["q"]; al = Fraction(*fe["alpha"]); use_ap = fe["use_ap"]
        k = max(P) + 1; _, states, rev, trans = build_collapsed_34(P)
        w0_idx = P[0] * (k + 1) ** 2 + P[1] * (k + 1) + P[2]
        unb_r = dict(_w_unb(k))
        lam_map = {}
        for idx_s, fr in fe["nz_lam"].items():
            idx, r_chk = ast.literal_eval(idx_s); val = Fraction(*fr)
            assert idx in unb_r and unb_r[idx] == r_chk and val >= 0
            lam_map[idx] = (val, r_chk)
        assert sum(v for v, _ in lam_map.values()) == 1
        phi_map = {(kp.split("|")[0], int(kp.split("|")[1])): Fraction(*fr) for kp, fr in fe["nz_phi"].items()}
        def get_phi_f(s, act):
            st = rev[s]
            key = (st[0], st[1], st[2][0], st[2][w0_idx], st[3]) if use_ap else (st[0], st[1], st[2][0], st[2][w0_idx])
            return phi_map.get((str(key), act), Fraction(0))
        p_vecs = [[_p_coll_redrat(rev[s], a, k).eval_frac(qv) for a in range(k + 2)] for s in range(len(states))]
        tphi = [sum(p_vecs[s][a] * get_phi_f(s, a) for a in range(k + 2)) for s in range(len(states))]
        assert tphi[0] == 0
        assert all(get_phi_f(0, a) == 0 for a in range(k + 2))
        mn = None; chks = 0
        for s in range(len(states)):
            for a1 in range(k + 2):
                if p_vecs[s][a1] == 0: continue
                s1, im1, il1 = trans[s][a1]
                for a2 in range(k + 2):
                    if trans[s1][a2] is None: continue
                    if qv == 5 and k == 4 and a2 == k + 1 and rev[s1][1] >= 1: continue
                    chks += 1
                    s2, im2, il2 = trans[s1][a2]
                    rA = sum((lam_map[im][0] / ((qv - k) ** lam_map[im][1])
                              for im in (im1, im2) if im is not None and im in lam_map), Fraction(0))
                    sl = rA - al * (il1 + il2) + get_phi_f(s, a1) - tphi[s2]
                    assert sl >= 0
                    mn = sl if mn is None else min(mn, sl)
        assert chks == fe["checks"] and mn == Fraction(*fe["min_slack"])
        tot_fin += chks
    assert tot_fin == 225952
    # Also verify exact common-alpha_0 a=1 stopped b_0 thresholds for q=5..8
    def _eval_q34_b0(qv, target_al):
        max_span = Fraction(0)
        max_W = Fraction(0)
        for sym in data["symbolic"]:
            P = tuple(sym["P"]); k = sym["k"]; use_ap = sym["use_ap"]
            _, states, rev, trans = build_collapsed_34(P)
            w0_idx = P[0] * (k + 1) ** 2 + P[1] * (k + 1) + P[2]
            if qv >= sym["q0"]:
                lam_map = {ast.literal_eval(s)[0]: (RedRat(Poly(rd["n"]), Poly(rd["d"])).eval_frac(qv), ast.literal_eval(s)[1])
                           for s, rd in sym["nz_lam"].items()}
                phi_map = {(kp.split("|")[0], int(kp.split("|")[1])): RedRat(Poly(rd["n"]), Poly(rd["d"])).eval_frac(qv)
                           for kp, rd in sym["nz_phi"].items()}
            else:
                cands = sorted([fe for fe in data["finite"] if tuple(fe["P"]) == P and fe["q"] == qv and Fraction(*fe["alpha"]) >= target_al],
                               key=lambda fe: Fraction(*fe["alpha"]))
                fe = cands[0]
                use_ap = fe["use_ap"]
                lam_map = {ast.literal_eval(s)[0]: (Fraction(*fr), ast.literal_eval(s)[1]) for s, fr in fe["nz_lam"].items()}
                phi_map = {(kp.split("|")[0], int(kp.split("|")[1])): Fraction(*fr) for kp, fr in fe["nz_phi"].items()}
            def _gp(s, act):
                st = rev[s]
                key = (st[0], st[1], st[2][0], st[2][w0_idx], st[3]) if use_ap else (st[0], st[1], st[2][0], st[2][w0_idx])
                return phi_map.get((str(key), act), Fraction(0))
            p_vecs = [[_p_coll_redrat(rev[s], a, k).eval_frac(qv) for a in range(k + 2)] for s in range(len(states))]
            tphi = [sum(p_vecs[s][a] * _gp(s, a) for a in range(k + 2)) for s in range(len(states))]
            max_span = max(max_span, max(tphi) - min(tphi))
            mn = mx = None
            for s in range(len(states)):
                for a1 in range(k + 2):
                    if p_vecs[s][a1] == 0: continue
                    s1, im1, il1 = trans[s][a1]
                    for a2 in range(k + 2):
                        if trans[s1][a2] is None: continue
                        if qv == 5 and k == 4 and a2 == k + 1 and rev[s1][1] >= 1: continue
                        s2, im2, il2 = trans[s1][a2]
                        rA = sum((lam_map[im][0] / ((qv - k) ** lam_map[im][1])
                                  for im in (im1, im2) if im is not None and im in lam_map), Fraction(0))
                        dm = rA - target_al * (il1 + il2) - tphi[s2] + tphi[s]
                        mn = dm if mn is None else min(mn, dm)
                        mx = dm if mx is None else max(mx, dm)
            max_W = max(max_W, mx - mn)
        b = 1
        ln_b = math.log(qv ** 4)
        while True:
            Rmax = math.ceil(4 * (qv ** 4 * (b - 1) + 1) / 2)
            if 2 + float(max_span) + float(max_W) * math.sqrt(Rmax * ln_b / 2.0) < float(target_al) * b:
                return b
            b += 1
    assert _eval_q34_b0(5, Fraction(205, 198)) == 7738
    assert _eval_q34_b0(5, Fraction(103, 100)) == 7760
    assert _eval_q34_b0(6, alpha0_rr.eval_frac(6)) == 16608
    assert _eval_q34_b0(7, alpha0_rr.eval_frac(7)) == 33022
    assert _eval_q34_b0(8, alpha0_rr.eval_frac(8)) == 54968
    print(f"  cert_q34_symbolic_all15: sym_orbs=15, sym_checks={tot_sym}, fin_cases=6, fin_checks={tot_fin}: PASSED")

if (CERT_DIR / "cert_q34_symbolic_all15.json").is_file():
    verify_q34_all15_and_exceptions()
else:
    print("  [SKIP] cert_q34_symbolic_all15.json (companion gap-1 certificate not bundled in this release)")

# Companion (3,4,5) rule disjointness check
rule_counts = [0, 0, 0, 0]
for s0, s1, s2, s3 in itertools.product(range(3), repeat=4):
    hits = 0
    if s0 == s1 == s2 == s3:
        rule_counts[0] += 1; hits += 1
    if s0 == s2 and s1 == s3 and s0 != s1:
        rule_counts[1] += 1; hits += 1
    if s1 == s3 and s2 != s1 and s0 != s2:
        rule_counts[2] += 1; hits += 1
    if hits == 0:
        rule_counts[3] += 1
    assert hits <= 1
assert sum(rule_counts) == 81 and rule_counts == [3, 6, 12, 60]

def p345_vec_fn(st, x):
    suf, am, _ = st
    if len(suf) == 4:
        a, b, c, d = suf
        if a == b == c == d:
            ag = am[a * 27 + a * 9 + a * 3 + a]
            p_same = [Fraction(19, 20), Fraction(17, 20), Fraction(1), Fraction(1)][ag]
            return p_same if x == a else (1 - p_same) / 2
        if a == c and b == d and a != b:
            ag = am[a * 27 + b * 9 + a * 3 + b]
            p_a = [Fraction(1, 3), Fraction(7, 10), Fraction(1), Fraction(1)][ag]
            return p_a if x == a else (1 - p_a) / 2
        if b == d and c != b and a != c:
            return Fraction(17, 50) if x == c else Fraction(33, 100)
    return Fraction(1, 3)

if (CERT_DIR / "cert_345_41classes.json").is_file():
    c345 = json.loads((CERT_DIR / "cert_345_41classes.json").read_text())
    assert verify_finite_bundle_cert(c345, p345_vec_fn, 41, 1373925, "cert_345_41classes") == (
        Fraction(10009, 10000), Fraction(259, 600000000), Fraction(10), Fraction(10997192269, 1000000000), 201448
    )
else:
    print("  [SKIP] cert_345_41classes.json (companion gap-1 certificate not bundled in this release)")

if (CERT_DIR / "cert_345_41classes_per_orbit.json").is_file():
    c345_po = json.loads((CERT_DIR / "cert_345_41classes_per_orbit.json").read_text())
    assert c345_po["q"] == 3 and c345_po["m"] == 4 and c345_po["L"] == 5
    orbs_345 = canonical_orbits(3, 5)
    pats_345 = c345_po["patterns"]
    assert len(orbs_345) == c345_po["n_orbits"] == len(pats_345) == 41
    assert set(pats_345.keys()) == {"".join(map(str, o)) for o in orbs_345}
    tot_chks_po = 0
    min_sl_po = None
    max_sp_po = Fraction(0)
    max_w_po = Fraction(0)
    for P in orbs_345:
        P_str = "".join(map(str, P))
        pdata = pats_345[P_str]
        al_p = Fraction(pdata["alpha_num"], pdata["alpha_den"])
        assert al_p >= Fraction(10009, 10000)
        sp_states, sp_rev, sp_trans = build_sp_q(3, 4, 5, P)
        nS = len(sp_states)
        assert nS == pdata["nS"]
        lam = [Fraction(v, pdata["D_lam"]) for v in pdata["lam_num"]]
        assert len(lam) == 81 and all(v >= 0 for v in lam) and sum(lam) == 1
        phi = [Fraction(v, pdata["D_phi"]) for v in pdata["phi_num"]]
        assert len(phi) == 3 * nS and phi[0] == 0
        p_vecs = [[p345_vec_fn(sp_rev[s], x) for x in range(3)] for s in range(nS)]
        supp = [[x for x in range(3) if p_vecs[s][x] > 0] for s in range(nS)]
        tphi = [sum(p_vecs[s][z] * phi[3 * s + z] for z in supp[s]) for s in range(nS)]
        span_p = max(tphi) - min(tphi)
        assert span_p == Fraction(*pdata["span"])
        max_sp_po = max(max_sp_po, span_p)
        mn_sl = mn_inc = mx_inc = None
        chks_p = 0
        for s in range(nS):
            for x in supp[s]:
                s1, im1, il1 = sp_trans[s][x]
                for y in range(3):
                    s2, im2, il2 = sp_trans[s1][y]
                    chks_p += 1
                    rA = (lam[im1] if im1 is not None else Fraction(0)) + (lam[im2] if im2 is not None else Fraction(0))
                    rB = il1 + il2
                    sl = rA - al_p * rB + phi[3 * s + x] - tphi[s2]
                    assert sl > 0, (P_str, sl)
                    mn_sl = sl if mn_sl is None else min(mn_sl, sl)
                    inc = rA - al_p * rB - tphi[s2] + tphi[s]
                    mn_inc = inc if mn_inc is None else min(mn_inc, inc)
                    mx_inc = inc if mx_inc is None else max(mx_inc, inc)
        assert chks_p == pdata["checks"]
        assert mn_sl == Fraction(*pdata["min_slack"])
        w_p = mx_inc - mn_inc
        assert w_p == Fraction(*pdata["W_supp"])
        tot_chks_po += chks_p
        min_sl_po = mn_sl if min_sl_po is None else min(min_sl_po, mn_sl)
        max_w_po = max(max_w_po, w_p)
    assert tot_chks_po == c345_po["total_checks"] == 1373925
    print(f"  cert_345_41classes_per_orbit: orbs=41, checks={tot_chks_po}, min_slack={min_sl_po}, max_span={max_sp_po}, max_W={max_w_po}")
else:
    print("  [SKIP] cert_345_41classes_per_orbit.json (companion gap-1 certificate not bundled in this release)")

# Companion prefix-parity lock checks
for m, P_str in [(3, "0011"), (3, "0012"), (4, "01001"), (4, "01002")]:
    w = P_str[:-1]
    assert w[:-1] != w[1:] and (m % 2 == 1 or P_str[-1] != w[0])
print(f"  Companion collapsed/symbolic Q(q) & prefix-parity checks: PASSED")


# ==============================================================================
# 3. Companion gap-1 checks: (2, 5, 6) & Asymptotic Barriers
# ==============================================================================
print("\n=== [3] Companion Gap-1 Checks: (2,5,6) & Asymptotic Barriers ===")
if (CERT_DIR / "cert_56_6bit.json").is_file():
    c56 = json.loads((CERT_DIR / "cert_56_6bit.json").read_text())
    assert c56["q"] == 2 and c56["m"] == 5 and c56["L"] == 6
    alpha56 = Fraction(c56["alpha_num"], c56["alpha_den"])
    assert alpha56 == Fraction(81, 80)
    p56_tab = {tuple(int(ch) for ch in k): Fraction(*v) for k, v in c56["p_rule"].items()}
    assert len(p56_tab) == 64
    assert all(Fraction(11, 100) <= v <= Fraction(89, 100) for v in p56_tab.values())
    asym = sum(1 for k, v in p56_tab.items() if v + p56_tab[tuple(1 - b for b in k)] != 1)
    assert asym == 52

    def p56_fn(suf):
        return Fraction(1, 2) if len(suf) < 6 else p56_tab[suf[-6:]]

    def parse_frac(v):
        return Fraction(v) if isinstance(v, str) else Fraction(*v)

    tot_s56 = 0
    tot_tr56 = 0
    min_sl56 = None
    max_sp56 = Fraction(0)
    max_w56 = Fraction(0)
    for P_int in range(64):
        P_str = f"{P_int:06b}"
        P_bits = tuple(int(ch) for ch in P_str)
        pdata = c56["patterns"][P_str]
        sp_states, sp_rev, sp_trans = build_sp_q(2, 5, 6, P_bits, suf_len=6)
        nS = len(sp_states)
        assert nS == pdata["nS"]
        tot_s56 += nS
        lam = [Fraction(v, pdata["D_lam"]) for v in pdata["lam_num"]]
        assert len(lam) == 32 and all(v >= 0 for v in lam) and sum(lam) == 1
        phi = [Fraction(v, pdata["D_phi"]) for v in pdata["phi_num"]]
        assert len(phi) == 2 * nS and phi[0] == 0
        sp_p = [p56_fn(sp_rev[s][0]) for s in range(nS)]
        tphi = [(1 - sp_p[s]) * phi[2 * s] + sp_p[s] * phi[2 * s + 1] for s in range(nS)]
        span_P = max(tphi) - min(tphi)
        assert span_P == parse_frac(pdata["span"])
        max_sp56 = max(max_sp56, span_P)
        mn_sl = None; mn_inc = mx_inc = None
        for s in range(nS):
            for x in (0, 1):
                s1, im1, il1 = sp_trans[s][x]
                for y in (0, 1):
                    s2, im2, il2 = sp_trans[s1][y]
                    tot_tr56 += 1
                    rA = (lam[im1] if im1 is not None else Fraction(0)) + (lam[im2] if im2 is not None else Fraction(0))
                    rB = il1 + il2
                    sl = rA - alpha56 * rB + phi[2 * s + x] - tphi[s2]
                    assert sl > 0
                    mn_sl = sl if mn_sl is None else min(mn_sl, sl)
                    inc = rA - alpha56 * rB - tphi[s2] + tphi[s]
                    mn_inc = inc if mn_inc is None else min(mn_inc, inc)
                    mx_inc = inc if mx_inc is None else max(mx_inc, inc)
        assert mn_sl == parse_frac(pdata["min_slack"]) and (mx_inc - mn_inc) == parse_frac(pdata["W_supp"])
        min_sl56 = mn_sl if min_sl56 is None else min(min_sl56, mn_sl)
        max_w56 = max(max_w56, mx_inc - mn_inc)
    assert tot_s56 == 88724 and tot_tr56 == 354896
    c56_sum = c56.get("summary", c56)
    assert min_sl56 > 0 and min_sl56 == parse_frac(c56_sum["min_slack"])
    assert max_sp56 <= 40 and max_sp56 == parse_frac(c56_sum["span_A"])
    assert max_w56 == parse_frac(c56_sum["W_supp_A"])
    b0_56 = c56_sum["b0_a1"]
    assert b0_56 == 425
    for bval, exp_ok in ((424, False), (425, True)):
        Rmax = 3 * (64 * (bval - 1) + 1)
        ok = 1 + 1 + float(max_sp56) + float(max_w56) * math.sqrt(Rmax * math.log(64) / 2) < float(alpha56) * bval
        assert ok is exp_ok
    print(f"  cert_56_6bit: nS_total={tot_s56}, checks={tot_tr56}, min_slack={min_sl56}, span={max_sp56}, W={max_w56}, b0={b0_56}")

# Companion counterexample
C_inf = (0, 1, 0) * 10
w_ex = (0, 1, 0, 0, 1, 0, 0)
assert nu_w(C_inf[:7], w_ex) == 1 and nu_w(C_inf[:16], w_ex) == 2 and nu_w(C_inf[:25], w_ex) == 3

# Companion sigma_smear BFS (m=4..8), stationarity (m=4..12), Gaussian elim (m=4..7), even-m rate (r=2..4)
def sigma_smear_p1(suf):
    m = len(suf)
    if suf == (0,) * (m - 1) + (1,):
        return Fraction(1)
    if suf[-(m - 2):] == (0,) * (m - 2):
        return Fraction(0)
    if suf == (1,) + (0,) * (m - 2) + (1,):
        return Fraction(0)
    return Fraction(1, 2)

for m in range(4, 13):
    D = (1 << (m + 1)) + 8
    def d1_formula(s_bits):
        if s_bits in ((0,) * m, (0,) * (m - 1) + (1,)):
            return Fraction(3)
        if s_bits in ((0,) * (m - 2) + (1, 0), (0,) * (m - 2) + (1, 1)):
            return Fraction(0)
        if s_bits in ((0,) * (m - 3) + (1, 1, 0), (0,) * (m - 3) + (1, 1, 1)):
            return Fraction(2)
        k = 1
        while m - 2 * k - 3 >= 0:
            pref1 = (0,) * (m - 2 * k - 2) + (1,)
            if s_bits[:len(pref1)] == pref1:
                return Fraction(1) - Fraction(1, 4 ** k)
            pref2 = (0,) * (m - 2 * k - 3) + (1, 1)
            if s_bits[:len(pref2)] == pref2:
                return Fraction(1) + Fraction(1, 4 ** k)
            k += 1
        return Fraction(1)

    words = list(itertools.product((0, 1), repeat=m))
    d1_map = {w: d1_formula(w) for w in words}
    assert sum(d1_map.values()) == Fraction(D, 2)
    d0_map = {w: Fraction(0) for w in words}
    for w in words:
        p1 = sigma_smear_p1(w)
        d0_map[w[1:] + (0,)] += (1 - p1) * d1_map[w]
        d0_map[w[1:] + (1,)] += p1 * d1_map[w]
    for w in words:
        assert d1_map[w] == Fraction(1, 2) * (d0_map[(0,) + w[:-1]] + d0_map[(1,) + w[:-1]])
        if w != (0,) * m:
            assert d0_map[w] + d1_map[w] <= 3
    assert max(d0_map[w] + d1_map[w] for w in words if w != (0,) * m) == 3

    if m <= 8:
        all_st = [(w, t) for w in words for t in (0, 1)]
        transient = {((0,) * (m - 1) + (1,), 0), ((1,) + (0,) * (m - 2) + (1,), 0),
                     ((0,) * (m - 2) + (1, 0), 1), ((0,) * (m - 2) + (1, 1), 1)}
        R_true = set(all_st) - transient
        assert len(R_true) == (1 << (m + 1)) - 4
        tA = ((1,) * m, 0); tB = ((1,) * m, 1)
        max_both = 0; max_set = 0
        for st0 in all_st:
            dist = {st0: 0}
            qd = collections.deque([st0])
            while qd:
                w, trn = qd.popleft()
                if trn == 0:
                    nxts = [(w[1:] + (0,), 1), (w[1:] + (1,), 1)]
                else:
                    p1 = sigma_smear_p1(w)
                    nxts = []
                    if p1 < 1: nxts.append((w[1:] + (0,), 0))
                    if p1 > 0: nxts.append((w[1:] + (1,), 0))
                for nst in nxts:
                    if nst not in dist:
                        dist[nst] = dist[(w, trn)] + 1
                        qd.append(nst)
            assert R_true <= set(dist.keys())
            max_both = max(max_both, max(dist[tA], dist[tB]))
            max_set = max(max_set, min(dist[tA], dist[tB]))
        assert max_both == m + 3 and max_set == m + 2

    if m <= 7:
        # Exact Fraction Gaussian elimination for rate(0^m) under (p_A=1/2, sigma_smear)
        # Track (suf, turn, cd_0m) in recurrent states
        init_c = ((1,) * m, 0, m)
        c_st = {init_c: 0}; qd = collections.deque([init_c]); edges = []
        while qd:
            suf, trn, cd = qd.popleft()
            p1 = Fraction(1, 2) if trn == 0 else sigma_smear_p1(suf)
            row = []
            for bit, prob in ((0, 1 - p1), (1, p1)):
                if prob == 0: continue
                ns = suf[1:] + (bit,)
                ncd = min(cd + 1, m)
                hit = 0
                if ns == (0,) * m and ncd == m:
                    ncd = 0; hit = 1
                nst = (ns, 1 - trn, ncd)
                if nst not in c_st:
                    c_st[nst] = len(c_st); qd.append(nst)
                row.append((c_st[nst], prob, hit))
            edges.append(row)
        K = len(c_st)
        mat = [[Fraction(0)] * (K + 1) for _ in range(K)]
        for i in range(K):
            mat[i][i] -= 1
            for j, prob, _ in edges[i]:
                mat[j][i] += prob
        mat[0] = [Fraction(1)] * K + [Fraction(1)]
        for col in range(K):
            piv = next(r for r in range(col, K) if mat[r][col] != 0)
            mat[col], mat[piv] = mat[piv], mat[col]
            pv = mat[col][col]
            for c2 in range(col, K + 1): mat[col][c2] /= pv
            for r in range(K):
                if r != col and mat[r][col] != 0:
                    f = mat[r][col]
                    for c2 in range(col, K + 1): mat[r][c2] -= f * mat[col][c2]
        pi_c = [mat[i][K] for i in range(K)]
        rate_0m = sum(pi_c[i] * prob * hit for i in range(K) for _, prob, hit in edges[i])
        assert rate_0m <= Fraction(8, 3 * D) < Fraction(3, D)
        if m == 4:
            assert rate_0m == Fraction(1, 15) == Fraction(8, 3 * D)

for r in (2, 3, 4):
    h = [Fraction(2 ** r - 2 ** (k + 1)) for k in range(r)]
    assert h[r - 1] == 0
    for k in range(r - 1):
        assert h[k] == 1 + Fraction(1, 2) * h[k + 1] + Fraction(1, 2) * h[0]
    E_hit = r + sum(Fraction(1, 2 ** (k + 1)) * h[k] for k in range(r - 1))
    assert E_hit == 2 ** r - 1

# Companion small-memory Markov stalling spot-checks
assert min(lp_opt_single_P(2, 2, 3, P, lambda st, x: Fraction(1, 2)) for P in itertools.product((0, 1), repeat=3)) > 1.14
assert abs(lp_opt_single_P(2, 3, 4, (0, 0, 1, 1), lambda st, x: Fraction(1, 2)) - 1.0) < 1e-6
assert abs(lp_opt_single_P(2, 4, 5, (0, 0, 0, 1, 1), lambda st, x: Fraction(1, 2)) - 1.0) < 1e-6
p1bit_good = lambda st, x: (Fraction(1, 2) if not st[0] else (Fraction(9, 20) if st[0][-1] == 0 else Fraction(11, 20))) if x == 1 else (Fraction(1, 2) if not st[0] else (Fraction(11, 20) if st[0][-1] == 0 else Fraction(9, 20)))
assert min(lp_opt_single_P(2, 3, 4, P, p1bit_good) for P in itertools.product((0, 1), repeat=4)) > 1.008
assert abs(lp_opt_single_P(2, 4, 5, (0, 0, 0, 1, 1), p1bit_good) - 1.0) < 1e-6
print("  Companion asymptotic barrier checks: PASSED")


# ==============================================================================
# 4. Theorem 4.14: Constant-0 Upper Bound & Border-Counting Checks
# ==============================================================================
print("\n=== [4] Theorem 4.14: Constant-0 Upper Bound & Border Counting ===")

# const0 (y_t == 0) LP check on (2,2,5) and (3,1,4)
def const0_beta_inv(q, m, L):
    nA = q ** m; nB = q ** L
    init = ((), (m,) * nA, (L,) * nB)
    states = {init: 0}; qd = collections.deque([init]); trans = []
    while qd:
        suf, am, al = qd.popleft()
        row = []
        for bit in range(q):
            ns = suf + (bit,)
            nam = [min(a + 1, m) for a in am]; im = None
            if len(ns) >= m:
                w = 0
                for b in ns[-m:]: w = w * q + b
                if nam[w] == m: nam[w] = 0; im = w
            nal = [min(a + 1, L) for a in al]; il = None
            if len(ns) >= L:
                v = 0
                for b in ns[-L:]: v = v * q + b
                if nal[v] == L: nal[v] = 0; il = v
            nst = (ns[-(L - 1):], tuple(nam), tuple(nal))
            if nst not in states:
                states[nst] = len(states); qd.append(nst)
            row.append((states[nst], im, il))
        trans.append(row)
    nS = len(states)
    # Common mu version: max beta s.t. sum_P mu_P rB - beta rA_w + psi(s) - psi(s2) >= 0 for all w, s, x
    # Actually test single-w (w=0^m) and common-mu
    def solve_w(w_idx):
        n_vars = nB + 1 + nS
        rows, cols, vals = [], [], []
        row = 0
        for s in range(nS):
            for x in range(q):
                s1, im1, il1 = trans[s][x]
                s2, im2, il2 = trans[s1][0]
                if il1 is not None: rows.append(row); cols.append(il1); vals.append(-1.0)
                if il2 is not None: rows.append(row); cols.append(il2); vals.append(-1.0)
                rw = (1 if im1 == w_idx else 0) + (1 if im2 == w_idx else 0)
                if rw: rows.append(row); cols.append(nB); vals.append(float(rw))
                rows.append(row); cols.append(nB + 1 + s2); vals.append(1.0)
                rows.append(row); cols.append(nB + 1 + s); vals.append(-1.0)
                row += 1
        A_eq = lil_matrix((2, n_vars))
        for p_i in range(nB): A_eq[0, p_i] = 1.0
        A_eq[1, nB + 1] = 1.0
        c = np.zeros(n_vars); c[nB] = -1.0
        res = linprog(c, A_ub=coo_matrix((vals, (rows, cols)), shape=(row, n_vars)).tocsc(),
                      b_ub=np.zeros(row), A_eq=A_eq.tocsc(), b_eq=np.array([1.0, 0.0]),
                      bounds=[(0, 1)] * nB + [(0, 1)] + [(None, None)] * nS, method="highs")
        assert res.success
        return 1.0 / float(res.x[nB])
    return nS, solve_w(0)

nS225, b_inv225 = const0_beta_inv(2, 2, 5)
nS314, b_inv314 = const0_beta_inv(3, 1, 4)
assert nS225 == 1299 and abs(b_inv225 - 5.0) < 1e-5
assert nS314 == 3622 and abs(b_inv314 - 16.0) < 1e-5
# Common-mu const0 check on (2,2,5) (~ 8.0) & uniform-play (2,2,5) LP opt (~ 16/7)
lp_225_unif = min(lp_opt_single_P(2, 2, 5, P, lambda st, x: Fraction(1, 2)) for P in canonical_orbits(2, 5))
assert abs(lp_225_unif - 16 / 7) < 1e-5
def const0_common_mu_225():
    nA = 4; nB = 32
    init = ((), (2,) * nA, (5,) * nB)
    states = {init: 0}; qd = collections.deque([init]); trans = []
    while qd:
        suf, am, al = qd.popleft()
        row = []
        for bit in range(2):
            ns = suf + (bit,)
            nam = [min(a + 1, 2) for a in am]; im = None
            if len(ns) >= 2:
                w = ns[-2] * 2 + ns[-1]
                if nam[w] == 2: nam[w] = 0; im = w
            nal = [min(a + 1, 5) for a in al]; il = None
            if len(ns) >= 5:
                v = 0
                for b in ns[-5:]: v = v * 2 + b
                if nal[v] == 5: nal[v] = 0; il = v
            nst = (ns[-4:], tuple(nam), tuple(nal))
            if nst not in states:
                states[nst] = len(states); qd.append(nst)
            row.append((states[nst], im, il))
        trans.append(row)
    nS = len(states)
    n_vars = nB + 1 + nA * nS
    rows, cols, vals = [], [], []
    row = 0
    for w_idx in range(nA):
        base = nB + 1 + w_idx * nS
        for s in range(nS):
            for x in (0, 1):
                s1, im1, il1 = trans[s][x]
                s2, im2, il2 = trans[s1][0]
                if il1 is not None: rows.append(row); cols.append(il1); vals.append(-1.0)
                if il2 is not None: rows.append(row); cols.append(il2); vals.append(-1.0)
                rw = (1 if im1 == w_idx else 0) + (1 if im2 == w_idx else 0)
                if rw: rows.append(row); cols.append(nB); vals.append(float(rw))
                rows.append(row); cols.append(base + s2); vals.append(1.0)
                rows.append(row); cols.append(base + s); vals.append(-1.0)
                row += 1
    A_eq = lil_matrix((1 + nA, n_vars))
    for p_i in range(nB): A_eq[0, p_i] = 1.0
    for w_idx in range(nA): A_eq[1 + w_idx, nB + 1 + w_idx * nS] = 1.0
    b_eq = np.zeros(1 + nA); b_eq[0] = 1.0
    c = np.zeros(n_vars); c[nB] = -1.0
    res = linprog(c, A_ub=coo_matrix((vals, (rows, cols)), shape=(row, n_vars)).tocsc(),
                  b_ub=np.zeros(row), A_eq=A_eq.tocsc(), b_eq=b_eq,
                  bounds=[(0, 1)] * nB + [(0, 1)] + [(None, None)] * (nA * nS), method="highs-ipm")
    assert res.success
    return 1.0 / float(res.x[nB])
assert abs(const0_common_mu_225() - 8.0) < 1e-4
# Period-7 witness (0,0,1,0,1,0,0) on (2,2,5) against y_t == 0 -> interleaved 0,0, 0,0, 1,0, 0,0, 1,0, 0,0, 0,0
wit7 = [0, 0, 1, 0, 1, 0, 0]
seq7 = []
for _ in range(20):
    for x in wit7:
        seq7.extend([x, 0])
assert max(nu_w(tuple(seq7), w) for w in itertools.product((0, 1), repeat=2)) / max(nu_w(tuple(seq7), P) for P in itertools.product((0, 1), repeat=5)) <= 5.5

# Theorem 4.14: K_0(q, g) formula, uniform envelope, border counting, and small full-tree DFS
def K0(q, g):
    return sum((q ** (k // 2) + q ** ((k + 1) // 2) - 1) for k in range(g + 1))

def K1(q, m, g):
    return (q ** (g // 2) + q ** ((g + 1) // 2) - 1) * (1 + (g + m - 1) // m)

assert [K0(2, g) for g in range(1, 7)] == [3, 6, 11, 18, 29, 44]
for q in range(2, 25):
    for g in range(1, 21):
        k0 = K0(q, g)
        assert q ** ((g + 1) // 2) <= k0 <= 8 * (q ** ((g + 1) // 2))

# Exhaustive border-counting check on (q=2, m<=5, g<=6) and (q=3, m<=3, g<=4)
for q, max_m, max_g in [(2, 5, 6), (3, 3, 4)]:
    for m in range(1, max_m + 1):
        for g in range(1, max_g + 1):
            # Generate E_A U E_B of length g
            EA_EB = set()
            for v in itertools.product(range(q), repeat=g):
                if all(v[i] == 0 for i in range(1, g, 2)) or all(v[i] == 0 for i in range(0, g, 2)):
                    EA_EB.add(v)
            assert len(EA_EB) == q ** (g // 2) + q ** ((g + 1) // 2) - 1
            for w in itertools.product(range(q), repeat=m):
                for j in range(1, g + 1):
                    cnt = 0
                    for v in EA_EB:
                        P = w + v
                        if P[:j] == v[g - j:]:
                            cnt += 1
                    assert cnt <= q ** ((g - j) // 2) + q ** ((g - j + 1) // 2) - 1

# Full-tree DFS under y_t == 0 on small (q, m, g, b) tuples across both starters
for q, m, g, b in [(2, 1, 1, 1), (2, 1, 2, 1), (2, 2, 1, 1), (2, 2, 2, 1), (2, 1, 1, 2), (3, 1, 1, 1), (3, 1, 2, 1)]:
    L = m + g
    a_thr = min(K0(q, g), K1(q, m, g)) * (b - 1) + (g // m) + 2
    for starter_A in (True, False):
        def dfs_win(s, is_A):
            max_w = max(nu_w(s, w) for w in itertools.product(range(q), repeat=m)) if len(s) >= m else 0
            max_P = max(nu_w(s, P) for P in itertools.product(range(q), repeat=L)) if len(s) >= L else 0
            if max_P >= b:
                return max_w < a_thr
            if max_w >= a_thr:
                return False
            if is_A:
                return all(dfs_win(s + (x,), False) for x in range(q))
            return dfs_win(s + (0,), True)
        assert dfs_win((), starter_A)

print(f"  Theorem 4.14 checks (K0(2,1..6)={[K0(2,g) for g in range(1,7)]}, border-counting, DFS): PASSED")
print(f"\nALL GAP-2 AND UPPER-BOUND VERIFICATION CHECKS PASSED IN {time.time() - t_start:.2f}s WITH EXIT CODE 0.")
