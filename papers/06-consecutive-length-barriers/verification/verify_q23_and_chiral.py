#!/usr/bin/env python3
"""Pure-stdlib exact rational and symbolic Q(q) verification for (q, 2, 3):
  - Uniform-play separation for all q >= 2 (Theorem 3.10: binary 8/7 + all q >= 3 symbolic Q(q)),
  - All-q >= 3 S_q-symmetry obstruction and C_3 chiral separation (Theorem 3.11),
  - A-side Softmax-Hedge lift and exact limit lim_{q->infty} gamma(q, 2, 3) = 2 (Theorem 3.12)."""
import collections
import itertools
import math
import time
from fractions import Fraction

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


def verify_223_extension() -> None:
    """Verify Theorem 3.10 q = 2 case: (2, 2, 3) >= 8/7 across all 8 binary targets."""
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
    print(f"  Thm. 3.10 (q=2 case, (2,2,3)>=8/7): transitions={tot_tr}, span={max_span}, W={max_W}: PASSED")


def build_P_q(q, P_bits):
    init = ((), (2,) * (q ** 2), 3)
    states = {init: 0}
    queue = collections.deque([init])
    trans = []
    while queue:
        suf, am, ap = queue.popleft()
        row = []
        for bit in range(q):
            ns = suf + (bit,)
            nam = [min(a + 1, 2) for a in am]
            inc_m = None
            if len(ns) >= 2:
                w = ns[-2] * q + ns[-1]
                if nam[w] == 2: nam[w] = 0; inc_m = w
            nap = min(ap + 1, 3); inc_L = 0
            if len(ns) >= 3 and ns[-3:] == P_bits and nap == 3:
                nap = 0; inc_L = 1
            nst = (ns[-2:], tuple(nam), nap)
            if nst not in states:
                states[nst] = len(states); queue.append(nst)
            row.append((states[nst], inc_m, inc_L))
        trans.append(row)
    rev = [None] * len(states)
    for st, i in states.items(): rev[i] = st
    return states, rev, trans



def verify_q23_allq_symbolic() -> None:
    t0 = time.time()
    # Exact rational checks for q in {3, 4, 5}
    for q_v, exp_tr in ((3, 2412), (4, 8560), (5, 23550)):
        D0 = Fraction(q_v * q_v + 1)
        c0 = Fraction(q_v * q_v, (q_v - 1) * (q_v * q_v + 1))
        D3 = Fraction(q_v ** 3 + q_v - 1)
        c3 = Fraction(q_v * (q_v - 1))
        D4 = Fraction(q_v * q_v + 1)
        alpha0 = Fraction(q_v * (q_v * q_v + q_v - 1), q_v ** 3 + q_v - 1)
        certs = [
            ((0, 0, 0), Fraction(q_v * q_v + q_v + 1, q_v * q_v + 1),
             lambda a, b: (Fraction(1) / D0) if (a, b) == (0, 0) else (c0 if (a >= 1 and b == 0) else Fraction(0)),
             lambda suf, ap, x: Fraction(0) if x != 0 else (c0 if (suf == () or (suf == (0, 0) and ap == 0)) else (Fraction(q_v * q_v + q_v) / D0 + c0 if (suf == (0, 0) and ap >= 2) else (Fraction(q_v) * c0 if suf[-1] == 0 else Fraction(0))))),
            ((0, 0, 1), Fraction(2 * (q_v - 1), q_v),
             lambda a, b: Fraction(2, q_v) if (a, b) == (0, 0) else (Fraction(q_v - 2, q_v) if (a, b) == (0, 1) else Fraction(0)),
             lambda suf, ap, x: Fraction(1) if (suf == (0, 0) and x in (0, 1)) else (Fraction(q_v - 2, q_v) if (suf and suf[-1] == 0 and suf != (0, 0) and x == 0) else (-Fraction(q_v - 2, q_v) if (suf and suf[-1] == 0 and suf != (0, 0) and x == 1) else Fraction(0)))),
            ((0, 1, 0), Fraction(q_v + 1, q_v),
             lambda a, b: Fraction(1, q_v - 1) if (a >= 1 and b == 0) else Fraction(0),
             lambda suf, ap, x: (Fraction(1, q_v - 1) if x == 0 else Fraction(0)) if (suf == () or (suf == (1, 0) and ap == 0)) else ((Fraction(q_v + 1, q_v) if x == 0 else Fraction(0)) if (suf == (0, 1) and ap >= 2) else ((Fraction(1, q_v - 1) if x == 0 else (Fraction(1) if x == 1 else Fraction(0))) if (suf and suf[-1] == 0) else Fraction(0)))),
            ((0, 1, 1), alpha0,
             lambda a, b: Fraction(q_v * q_v + q_v - 1) / D3 if (a, b) == (0, 1) else (c3 / D3 if ((a, b) in ((0, 0), (1, 1)) or (a >= 2 and b == 0)) else Fraction(0)),
             lambda suf, ap, x: (c3 / D3 if x == 1 else Fraction(0)) if (suf == () or suf == (1, 1)) else ((alpha0 if x == 1 else Fraction(0)) if suf == (0, 1) else ((Fraction(q_v) * c3 / D3 if x == 1 else Fraction(0)) if suf[-1] == 0 else (Fraction(0) if suf[-1] == 1 else (-c3 / D3 if x == 0 else (c3 / D3 if x == 1 else Fraction(0))))))),
            ((0, 1, 2), Fraction(q_v * q_v + q_v) / D4,
             lambda a, b: Fraction(q_v + 1) / D4 if (a, b) == (0, 1) else (Fraction(q_v - 1) / D4 if ((a, b) in ((0, 0), (1, 2)) or (a >= 2 and b == 0)) else Fraction(0)),
             lambda suf, ap, x: (Fraction(q_v - 1) / D4 if x == 1 else Fraction(0)) if suf == () else ((Fraction(q_v - 1) / D4 if x == 1 else (Fraction(1) if x == 2 else Fraction(0))) if suf == (0, 1) else ((Fraction(q_v * (q_v - 1)) / D4 if x == 1 else Fraction(0)) if suf[-1] == 0 else ((Fraction(q_v - 1) / D4 if x == 1 else (-Fraction(q_v - 1) / D4 if x == 2 else Fraction(0))) if suf[-1] == 1 else (-Fraction(q_v - 1) / D4 if x == 0 else (Fraction(q_v - 1) / D4 if x == 1 else Fraction(0))))))),
        ]
        tot = 0
        max_sp = Fraction(0)
        for P_bits, al, lfn, pfn in certs:
            states, rev, trans = build_P_q(q_v, P_bits)
            nS = len(states)
            lam = [lfn(w // q_v, w % q_v) for w in range(q_v * q_v)]
            assert sum(lam) == 1 and all(v >= 0 for v in lam)
            phi = [[pfn(rev[s][0], rev[s][2], x) for x in range(q_v)] for s in range(nS)]
            pt = [sum(phi[s]) / q_v for s in range(nS)]
            max_sp = max(max_sp, max(pt) - min(pt))
            for s in range(nS):
                for x in range(q_v):
                    s1, im1, il1 = trans[s][x]
                    for y in range(q_v):
                        s2, im2, il2 = trans[s1][y]
                        rA = (lam[im1] if im1 is not None else Fraction(0)) + (lam[im2] if im2 is not None else Fraction(0))
                        rB = Fraction(il1 + il2)
                        assert rA - al * rB + phi[s][x] - pt[s2] >= 0
                        assert rA - alpha0 * rB + phi[s][x] - pt[s2] >= 0
                        tot += 1
        assert tot == exp_tr and max_sp == Fraction(2, q_v)
    # Symbolic Q(q) certificate for ALL q >= 5
    D0 = Rat(Q * Q + 1); c0 = Rat(Q * Q) / (Rat(Q - 1) * D0)
    D3 = Rat(Q * Q * Q + Q - 1); c3 = Rat(Q) * Rat(Q - 1)
    D4 = Rat(Q * Q + 1)
    alpha0_sym = Rat(Q) * Rat(Q * Q + Q - 1) / D3
    sym_certs = [
        ((0, 0, 0), Rat(Q * Q + Q + 1) / D0,
         lambda a, b: Rat(1) / D0 if (a, b) == (0, 0) else (c0 if (a >= 1 and b == 0) else Rat(0)),
         lambda suf, ap, x: Rat(0) if x != 0 else (c0 if (suf == () or (suf == (0, 0) and ap == 0)) else (Rat(Q * Q + Q) / D0 + c0 if (suf == (0, 0) and ap >= 2) else (Rat(Q) * c0 if suf[-1] == 0 else Rat(0))))),
        ((0, 0, 1), Rat(2) * Rat(Q - 1) / Rat(Q),
         lambda a, b: Rat(2) / Rat(Q) if (a, b) == (0, 0) else (Rat(Q - 2) / Rat(Q) if (a, b) == (0, 1) else Rat(0)),
         lambda suf, ap, x: Rat(1) if (suf == (0, 0) and x in (0, 1)) else (Rat(Q - 2) / Rat(Q) if (suf and suf[-1] == 0 and suf != (0, 0) and x == 0) else (-Rat(Q - 2) / Rat(Q) if (suf and suf[-1] == 0 and suf != (0, 0) and x == 1) else Rat(0)))),
        ((0, 1, 0), Rat(Q + 1) / Rat(Q),
         lambda a, b: Rat(1) / Rat(Q - 1) if (a >= 1 and b == 0) else Rat(0),
         lambda suf, ap, x: (Rat(1) / Rat(Q - 1) if x == 0 else Rat(0)) if (suf == () or (suf == (1, 0) and ap == 0)) else ((Rat(Q + 1) / Rat(Q) if x == 0 else Rat(0)) if (suf == (0, 1) and ap >= 2) else ((Rat(1) / Rat(Q - 1) if x == 0 else (Rat(1) if x == 1 else Rat(0))) if (suf and suf[-1] == 0) else Rat(0)))),
        ((0, 1, 1), alpha0_sym,
         lambda a, b: Rat(Q * Q + Q - 1) / D3 if (a, b) == (0, 1) else (c3 / D3 if ((a, b) in ((0, 0), (1, 1)) or (a >= 2 and b == 0)) else Rat(0)),
         lambda suf, ap, x: (c3 / D3 if x == 1 else Rat(0)) if (suf == () or suf == (1, 1)) else ((Rat(Q) * Rat(Q * Q + Q - 1) / D3 if x == 1 else Rat(0)) if suf == (0, 1) else ((Rat(Q) * c3 / D3 if x == 1 else Rat(0)) if suf[-1] == 0 else (Rat(0) if suf[-1] == 1 else (-c3 / D3 if x == 0 else (c3 / D3 if x == 1 else Rat(0))))))),
        ((0, 1, 2), Rat(Q * Q + Q) / D4,
         lambda a, b: Rat(Q + 1) / D4 if (a, b) == (0, 1) else (Rat(Q - 1) / D4 if ((a, b) in ((0, 0), (1, 2)) or (a >= 2 and b == 0)) else Rat(0)),
         lambda suf, ap, x: (Rat(Q - 1) / D4 if x == 1 else Rat(0)) if suf == () else ((Rat(Q - 1) / D4 if x == 1 else (Rat(1) if x == 2 else Rat(0))) if suf == (0, 1) else ((Rat(Q) * Rat(Q - 1) / D4 if x == 1 else Rat(0)) if suf[-1] == 0 else ((Rat(Q - 1) / D4 if x == 1 else (-Rat(Q - 1) / D4 if x == 2 else Rat(0))) if suf[-1] == 1 else (-Rat(Q - 1) / D4 if x == 0 else (Rat(Q - 1) / D4 if x == 1 else Rat(0))))))),
    ]
    for P_bits, al, lfn, pfn in sym_certs:
        states, rev, trans = build_P_q(5, P_bits)
        nS = len(states)
        lam = [lfn(w // 5, w % 5) for w in range(25)]
        phi = [[pfn(rev[s][0], rev[s][2], x) for x in range(5)] for s in range(nS)]
        for s in range(nS):
            assert phi[s][3] == phi[s][4]
        pt = [(phi[s][0] + phi[s][1] + phi[s][2] + (Rat(Q) - 3) * phi[s][3]) / Rat(Q) for s in range(nS)]
        for s in range(nS):
            for x in range(5):
                s1, im1, il1 = trans[s][x]
                for y in range(5):
                    s2, im2, il2 = trans[s1][y]
                    rA = (lam[im1] if im1 is not None else Rat(0)) + (lam[im2] if im2 is not None else Rat(0))
                    rB = Rat(il1 + il2)
                    (rA - al * rB + phi[s][x] - pt[s2]).check_nonneg_from(5)
                    (rA - alpha0_sym * rB + phi[s][x] - pt[s2]).check_nonneg_from(5)
                    dm_p = rA - al * rB - pt[s2] + pt[s]
                    (Rat(2) - dm_p).check_nonneg_from(5)
                    (dm_p + Rat(2)).check_nonneg_from(5)
                    dm_0 = rA - alpha0_sym * rB - pt[s2] + pt[s]
                    (Rat(2) - dm_0).check_nonneg_from(5)
                    (dm_0 + Rat(2)).check_nonneg_from(5)
        for s1 in range(nS):
            for s2 in range(nS):
                (Rat(2) / Rat(Q) - (pt[s1] - pt[s2])).check_nonneg_from(5)
        (al - alpha0_sym).check_nonneg_from(3)
    print("  Symbolic Q(q) certificate for ALL q>=5 (both alpha_P and alpha_0): PASSED")
    
    print(f"  [PASS] (q, 2, 3) exact rational (q=3..5) & symbolic Q(q) (all q>=5) verified ({time.time() - t0:.2f}s).")


def build_S323():
    """Exact both-starter canonical greedy scorer S(3, 2, 3) (46 states)."""
    def canon(suf, cdm, cdp):
        ncdp = list(cdp)
        for p in range(27):
            r = cdp[p]
            if r > 0:
                pb = (p // 9, (p // 3) % 3, p % 3)
                if not any(len(suf) >= (3 - s) and suf[-(3 - s):] == pb[:3 - s] for s in range(1, r + 1)):
                    ncdp[p] = 0
        return (suf, cdm, tuple(ncdp))

    init = ((), 0, (0,) * 27)
    si = {init: 0}
    sts = [init]
    q = collections.deque([0])
    tr = []
    while q:
        u = q.popleft()
        suf, cdm, cdp = sts[u]
        row = []
        for ch in range(3):
            ns = suf + (ch,)
            hW = None
            if len(ns) >= 2:
                if ns[-2] == ns[-1]:
                    if cdm == 0:
                        hW = ns[-2] * 3 + ch
                        ncdm = 1
                    else:
                        ncdm = 0
                else:
                    hW = ns[-2] * 3 + ch
                    ncdm = 0
            else:
                ncdm = 0
            hP = None
            ncdp = [max(0, r - 1) for r in cdp]
            if len(ns) >= 3:
                p = ns[-3] * 9 + ns[-2] * 3 + ns[-1]
                if cdp[p] == 0:
                    hP = p
                    ncdp[p] = 2
            nst = canon(ns[-2:], ncdm, ncdp)
            if nst not in si:
                si[nst] = len(sts)
                sts.append(nst)
                q.append(si[nst])
            row.append((si[nst], hW, hP))
        tr.append(row)
    return sts, tr


def verify_suite4_q23_symmetry() -> None:
    t0 = time.time()
    print("\n=== Suite 4: All-q (q >= 3) S_q-Symmetry Obstruction for (q, 2, 3) < 2 & Chiral C_3 Separation ===")

    # Suite 4a: Exact both-starter verification of 1-line A-strategy sigma_A^(run5) for q in {3, 4, 5, 6}
    #   sigma_A^(run5): open with 0; else let a = S[-1] and r >= 1 trailing a-run length,
    #                   play a if r in {1, 3} else (a + 1) mod q.
    # Verifies ALL 5 S_q-orbit extreme measures {aaa, baa, aab, aba, abc} against rho_mono / 2
    # using exact non-overlapping aaa cooldown and overlapping upper bounds for non-aaa 3-words!
    tot_4a_checks = 0
    for q in (3, 4, 5, 6):
        def step(st, ch):
            turn, prev2, r, cdm, cda = st
            ns = prev2 + (ch,)
            h_mono = 0
            if len(prev2) >= 1 and ch == prev2[-1]:
                if cdm == 0:
                    h_mono = 1
                    ncdm = 1
                else:
                    ncdm = 0
                nr = min(6, r + 1)
            else:
                ncdm = 0
                nr = 1
            orb = None
            ncda = max(0, cda - 1)
            if len(ns) == 3:
                a, b, c = ns
                if a == b == c:
                    if cda == 0:
                        orb = "aaa"
                        ncda = 2
                elif a != b and b == c:
                    orb = "baa"
                elif a == b and b != c:
                    orb = "aab"
                elif a == c and a != b:
                    orb = "aba"
                else:
                    orb = "abc"
            return (1 - turn, ns[-2:], nr, ncdm, ncda), h_mono, orb

        def a_move(st):
            _, prev2, r, _, _ = st
            if not prev2:
                return 0
            a = prev2[-1]
            return a if r in (1, 3) else (a + 1) % q

        seeds = [(0, (), 0, 0, 0), (1, (), 0, 0, 0)]
        si = {s: i for i, s in enumerate(seeds)}
        sts = list(seeds)
        qd = collections.deque(seeds)
        edges = []
        while qd:
            s = qd.popleft()
            u = si[s]
            xs = [a_move(s)] if s[0] == 0 else list(range(q))
            for ch in xs:
                ns, hm, orb = step(s, ch)
                if ns not in si:
                    si[ns] = len(sts)
                    sts.append(ns)
                    qd.append(ns)
                edges.append((u, si[ns], hm, orb))
        nV = len(sts)
        # Verify structural run-length invariant: no run length ever reaches 6!
        assert all(s[2] <= 5 for s in sts)

        orb_wt = {
            "aaa": Fraction(1, q),
            "baa": Fraction(1, q * (q - 1)),
            "aab": Fraction(1, q * (q - 1)),
            "aba": Fraction(1, q * (q - 1)),
            "abc": Fraction(1, q * (q - 1) * (q - 2)),
        }
        for target_orb, wt in orb_wt.items():
            phi = [Fraction(0)] * nV
            for it in range(nV + 1):
                changed = False
                for u, v, hm, orb in edges:
                    gain = (wt if orb == target_orb else Fraction(0)) - Fraction(hm, 2 * q)
                    if phi[u] + gain > phi[v]:
                        assert it < nV, f"Positive cycle for q={q}, orb={target_orb}"
                        phi[v] = phi[u] + gain
                        changed = True
                if not changed:
                    break
            for u, v, hm, orb in edges:
                gain = (wt if orb == target_orb else Fraction(0)) - Fraction(hm, 2 * q)
                assert gain + phi[u] - phi[v] <= 0
                tot_4a_checks += 1
        print(f"  [PASS 4a] q={q}: sigma_A^(run5) both-starter automaton ({nV} states, {len(edges)} edges) — all 5 S_{q}-orbits <= 0 vs rho_mono/2.")

    # Suite 4b: Chiral C_3 symmetry-breaking separation on (3, 2, 3) Delta_mono!
    # 1-line deterministic B-rule sigma_B^(chiral):
    #   If last two letters are (a, (a - 1) mod 3), repeat S[-1]; else play (S[-1] - 1) mod 3 (0 if empty).
    # Enforces mu_chiral - beta * rho_mono >= delta > 0 on exact both-starter S(3, 2, 3) at beta = 7/10 >> 1/2!
    sts3, tr3 = build_S323()
    c3_orb = [(((p // 3) % 3 - p // 9) % 3) * 3 + ((p % 3 - p // 9) % 3) for p in range(27)]
    mono_W = {0, 4, 8}
    # mu_chiral = (1/4)*(022+100+211) + (1/12)*(020+101+212) -> orbit 8 has 3/4, orbit 6 has 1/4!
    wd_chiral = {8: Fraction(3, 4), 6: Fraction(1, 4)}

    def b_chiral(suf):
        if not suf:
            return 0
        if len(suf) == 2 and suf[1] == (suf[0] - 1) % 3:
            return suf[1]
        return (suf[-1] - 1) % 3

    seeds = [0, tr3[0][0][0], tr3[0][1][0], tr3[0][2][0]]
    pm = {s: i for i, s in enumerate(seeds)}
    qd = collections.deque(seeds)
    edges_c = []
    while qd:
        s = qd.popleft()
        u = pm[s]
        for x in range(3):
            s1, w1, p1 = tr3[s][x]
            y = b_chiral(sts3[s1][0])
            s2, w2, p2 = tr3[s1][y]
            if s2 not in pm:
                pm[s2] = len(pm)
                qd.append(s2)
            edges_c.append((u, pm[s2], w1, w2, p1, p2))
    nVc = len(pm)
    assert nVc == 19 and len(edges_c) == 57

    for beta, delta in [(Fraction(2, 3), Fraction(1, 100)), (Fraction(7, 10), Fraction(1, 1000))]:
        phi = [Fraction(0)] * nVc
        for it in range(nVc + 1):
            changed = False
            for u, v, w1, w2, p1, p2 in edges_c:
                r = Fraction(0)
                for p in (p1, p2):
                    if p is not None:
                        r += wd_chiral.get(c3_orb[p], Fraction(0)) / 3
                for w in (w1, w2):
                    if w in mono_W:
                        r -= beta / 3
                if phi[u] + r - delta < phi[v]:
                    assert it < nVc, f"Chiral C_3 failed at beta={beta}"
                    phi[v] = phi[u] + r - delta
                    changed = True
            if not changed:
                break
        for u, v, w1, w2, p1, p2 in edges_c:
            r = Fraction(0)
            for p in (p1, p2):
                if p is not None:
                    r += wd_chiral.get(c3_orb[p], Fraction(0)) / 3
            for w in (w1, w2):
                if w in mono_W:
                    r -= beta / 3
            assert r + phi[u] - phi[v] >= delta
    print(
        f"  [PASS 4b] Chiral C_3 separation on S(3,2,3): 1-line B-rule sigma_B^(chiral) "
        f"({nVc} states, {len(edges_c)} edges) clears rho_mono at beta=2/3 (delta>=1/100) "
        f"and beta=7/10 (delta>=1/1000) >> 1/2! ({tot_4a_checks:,} Suite-4a + 114 Suite-4b exact checks)."
    )
    print(f"  Suite 4 complete in {time.time() - t0:.2f}s.")

def int_isqrt(n: int) -> int:
    if n < 0:
        raise ValueError("negative argument to int_isqrt")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            assert x * x <= n < (x + 1) * (x + 1)
            return x
        x = y


def fmt_frac(fr: Fraction, digits: int = 6) -> str:
    sign = "-" if fr < 0 else ""
    a = -fr if fr < 0 else fr
    scale = 10 ** digits
    scaled = (a.numerator * scale) // a.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def elapsed_ms(t0_ns: int) -> str:
    ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    s, rem = divmod(ms, 1000)
    return f"{s}.{rem:03d}s"


def ceil_frac(fr: Fraction) -> int:
    q, r = divmod(fr.numerator, fr.denominator)
    return q + (1 if r > 0 else 0)


def check_hoeffding_secant_exact(delta: Fraction, H: Fraction) -> tuple[int, Fraction]:
    """Verify exact elementary supermartingale inequality e^u <= 1 + u + u^2 (|u| <= 1):
    For epoch length L = ceil(2H / delta) and learning rate eta = delta / (8L):
      - A := 2 * eta * L <= 1
      - -eta * (delta * L - H) + 4 * eta^2 * L^2 <= 0
    """
    assert delta > 0 and H >= 0
    L = max(1, ceil_frac(Fraction(2) * H / delta))
    eta = delta / Fraction(8 * L)
    A = Fraction(2) * eta * Fraction(L)
    assert A <= Fraction(1), f"A={A} > 1"
    drift = -eta * (delta * Fraction(L) - H) + Fraction(4) * eta * eta * Fraction(L * L)
    assert drift <= 0, f"drift={drift} > 0"
    return L, eta


def verify_general_6_ineqs(q: int, alpha: Fraction, s: Fraction, t: Fraction,
                           R: Fraction, Q: Fraction, eta0: Fraction) -> tuple[Fraction, Fraction, int, Fraction]:
    """Verify all 6 general-parameter analytic Bellman inequalities of Theorem 3.12(2)
    plus both Subcase B2 endpoints and exact Theorem 2.6 Hoeffding-Secant parameters.
    Certifies underline_gamma(q, 2, 3) >= (1 - eta0) * alpha over ALL mu in Delta(Sigma_q^3).
    """
    assert q >= 3
    assert Fraction(1) < alpha <= Fraction(2)
    assert Fraction(0) < s < Fraction(1) and Fraction(0) < t < Fraction(1)
    assert R > 0 and Q > 0 and Fraction(0) < eta0 < Fraction(1)

    p_max = max(R / (Fraction(q - 2) + R), Q / (Fraction(q - 2) + R + Q), Fraction(1) / (Fraction(q - 2) + R))
    s_eff = s - alpha * p_max
    c_eff = Fraction(1) - s + s_eff
    assert s_eff >= 0, f"s_eff={s_eff} < 0 at q={q}"
    assert c_eff > 0, f"c_eff={c_eff} <= 0 at q={q}"
    assert (Fraction(1) - t) >= (alpha - t) / Fraction(q - 1), f"Ineq(2) FAIL at q={q}"
    assert (Fraction(1) - s) >= (alpha - s) / Fraction(q - 1), f"Ineq(3) FAIL at q={q}"
    assert R * (Fraction(1) - s) >= alpha - s, f"Ineq(4) FAIL at q={q}"
    assert (alpha - s) * (alpha - Fraction(1)) <= t * c_eff, f"Ineq(5) FAIL at q={q}"
    assert Q * t >= R * (alpha - Fraction(1)), f"Ineq(6) FAIL at q={q}"
    # Verify both endpoints of Subcase B2 explicitly
    c_cut = (alpha - Fraction(1)) / c_eff
    end0 = R * (Fraction(1) - alpha) + Q * t
    end1 = end0 + (R * c_eff - Q * (alpha - s)) * c_cut
    assert end0 >= 0 and end1 >= 0, f"Subcase B2 endpoints FAIL at q={q}"

    alpha_eff = (Fraction(1) - eta0) * alpha
    delta = eta0 / Fraction(q * q)
    L, eta = check_hoeffding_secant_exact(delta, Fraction(4))
    return alpha_eff, delta, L, eta


def verify_closed_form_q(q: int, eta0: Fraction) -> tuple[Fraction, Fraction, int, Fraction]:
    """Given q >= 7 and mixing eta0 in (0, 1), construct exact rational eps_q in (eps*(q), sqrt(2/q))
    and verify all 6 exact Bellman inequalities + Hoeffding-Secant supermartingale parameters.
    """
    assert q >= 7 and Fraction(0) < eta0 < Fraction(1)
    A = q * q - 3 * q + 3
    B = q - 4
    C = 2 * q - 5
    disc = B * B + 4 * A * C
    assert disc == 8 * q * q * q - 43 * q * q + 76 * q - 44

    # Rational upper bound on sqrt(disc): r_up / K > sqrt(disc)
    K = 1_000_000
    r_up = int_isqrt(K * K * disc) + 1
    assert r_up * r_up > K * K * disc
    eps = Fraction(-B * K + r_up, 2 * A * K)
    # Verify eps*(q) < eps < sqrt(2/q)
    Pq = Fraction(A) * eps * eps + Fraction(B) * eps - Fraction(C)
    assert Pq > 0, f"P_q(eps) <= 0 at q={q}"
    assert eps * eps < Fraction(2, q), f"eps >= sqrt(2/q) at q={q}"
    assert eps * eps > Fraction(1, q), f"eps <= 1/sqrt(q) at q={q}"

    alpha = Fraction(2) - eps
    s = Fraction(1) - eps
    t = Fraction(1) - (Fraction(1) - eps) / Fraction(q - 2)
    R = Fraction(1) / eps
    Q = R * (alpha - Fraction(1)) / t

    p_max = max(R / (Fraction(q - 2) + R), Q / (Fraction(q - 2) + R + Q), Fraction(1) / (Fraction(q - 2) + R))
    assert p_max == R / (Fraction(q - 2) + R)
    assert s - alpha * p_max > 0, f"s_eff <= 0 at q={q}"
    return verify_general_6_ineqs(q, alpha, s, t, R, Q, eta0)


def verify_full_uncollapsed_mu_q23(q: int, alpha: Fraction, s: Fraction, t: Fraction,
                                   R: Fraction, S: Fraction, eta0: Fraction,
                                   mu: list[Fraction]) -> tuple[int, Fraction]:
    """Full un-collapsed reachable A-turn state graph verification from BOTH starters
    with exact (suf_2, rlen, cd_aa, sparse_cd_P) — ZERO symmetry shortcuts!
    """
    assert len(mu) == q ** 3 and sum(mu) == Fraction(1) and all(v >= 0 for v in mu)
    p_max = max(R / (Fraction(q - 2) + R), S / (Fraction(q - 2) + R + S), Fraction(1) / (Fraction(q - 2) + R))
    s_eff = s - alpha * p_max
    c_eff = Fraction(1) - s + s_eff
    assert s_eff >= 0

    A_arr = [Fraction(0)] * q
    B_arr = [[Fraction(0)] * q for _ in range(q)]
    B_tot = [Fraction(0)] * q
    C_arr = [[Fraction(0)] * q for _ in range(q)]
    C_tot = [Fraction(0)] * q
    for a in range(q):
        A_arr[a] = mu[a * q * q + a * q + a]
        for b in range(q):
            if b != a:
                B_arr[a][b] = mu[a * q * q + a * q + b]
                B_tot[a] += B_arr[a][b]
                cs = Fraction(0)
                for c in range(q):
                    cs += mu[a * q * q + b * q + c]
                C_arr[a][b] = cs
                C_tot[a] += cs

    one_m_e = Fraction(1) - eta0
    unif_term = eta0 / Fraction(q * q)
    lam_tilde = [unif_term] * (q * q)
    for a in range(q):
        lam_tilde[a * q + a] += one_m_e * (A_arr[a] + (Fraction(1) - t) * B_tot[a] + (Fraction(1) - s) * C_tot[a])
        for b in range(q):
            if b != a:
                lam_tilde[a * q + b] += one_m_e * (t * B_arr[a][b] + s * C_arr[a][b])
    assert sum(lam_tilde) == Fraction(1)

    pi_r1 = []
    M_plus = []
    for a in range(q):
        b_star = None
        best_M = None
        for b in range(q):
            if b == a:
                continue
            val = (alpha - t) * B_arr[a][b] - s_eff * C_arr[a][b]
            if best_M is None or val > best_M:
                best_M = val
                b_star = b
        mp = best_M if best_M > 0 else Fraction(0)
        M_plus.append(mp)
        if mp == 0 or c_eff * C_arr[a][b_star] >= (alpha - Fraction(1)) * B_arr[a][b_star]:
            Sa = Fraction(0)
        else:
            Sa = S
        Za = Fraction(q - 2) + R + Sa
        row = [Fraction(0)] * q
        for x in range(q):
            if x == a:
                row[x] = R / Za
            elif x == b_star:
                row[x] = Sa / Za
            else:
                row[x] = Fraction(1) / Za
        assert sum(row) == Fraction(1) and all(Fraction(0) <= v <= p_max for v in row)
        pi_r1.append(row)

    def psi_fn(suf: tuple[int, ...], rlen: int) -> Fraction:
        if rlen == 0 or len(suf) == 1:
            return Fraction(0)
        if rlen == 1:
            return one_m_e * (-alpha * p_max * C_arr[suf[0]][suf[1]])
        a = suf[1]
        if rlen in (2, 4, 5):
            return one_m_e * (-((alpha - t) * B_tot[a] + (alpha - s) * C_tot[a]) / Fraction(q - 1))
        if rlen == 3:
            U = (Fraction(1) - t) * B_tot[a] + (Fraction(1) - s) * C_tot[a]
            mn_term = U - M_plus[a] if U - M_plus[a] < 0 else Fraction(0)
            return one_m_e * (A_arr[a] + mn_term)
        raise AssertionError(f"Unexpected rlen {rlen}")

    alpha_eff = one_m_e * alpha
    delta_req = eta0 / Fraction(q * q)

    def step_ply(st, ch: int):
        suf, rlen, cdm, cdp_tuple = st
        ns = suf + (ch,)
        nr = 1 if (len(suf) == 0 or ch != suf[-1]) else min(5, rlen + 1)
        hW = None
        if len(ns) >= 2:
            if ns[-2] == ns[-1]:
                if cdm == 0:
                    hW = ns[-2] * q + ch
                    ncdm = 1
                else:
                    ncdm = 0
            else:
                hW = ns[-2] * q + ch
                ncdm = 0
        else:
            ncdm = 0
        old_cdp = dict(cdp_tuple)
        cdp = {p: r - 1 for p, r in cdp_tuple if r > 1}
        hP = None
        if len(ns) >= 3:
            p = ns[-3] * (q * q) + ns[-2] * q + ns[-1]
            if old_cdp.get(p, 0) == 0:
                hP = p
                cdp[p] = 2
        ns2 = ns[-2:]
        pruned = []
        for p, r in sorted(cdp.items()):
            pb = (p // (q * q), (p // q) % q, p % q)
            if any(len(ns2) >= (3 - sh) and ns2[-(3 - sh):] == pb[:3 - sh] for sh in range(1, r + 1)):
                pruned.append((p, r))
        return (ns2, nr, ncdm, tuple(pruned)), hW, hP

    s_empty = ((), 0, 0, ())
    seen = {s_empty}
    dq = collections.deque([s_empty])
    for b0 in range(q):
        st1, _, _ = step_ply(s_empty, b0)
        if st1 not in seen:
            seen.add(st1)
            dq.append(st1)

    min_slack = None
    max_abs_psi = Fraction(0)
    n_states = 0
    while dq:
        st = dq.popleft()
        n_states += 1
        suf, rlen, cdm, cdp_tuple = st
        ps_cur = psi_fn(suf, rlen)
        aps = -ps_cur if ps_cur < 0 else ps_cur
        if aps > max_abs_psi:
            max_abs_psi = aps
        if rlen == 0:
            probs = [(x, Fraction(1, q)) for x in range(q)]
        elif rlen == 1:
            a = suf[-1]
            probs = [(x, pi_r1[a][x]) for x in range(q) if pi_r1[a][x] > 0]
        elif rlen == 3:
            probs = [(suf[-1], Fraction(1))]
        else:
            a = suf[-1]
            probs = [(x, Fraction(1, q - 1)) for x in range(q) if x != a]

        exp_val = Fraction(0)
        for x, px in probs:
            st1, hW1, hP1 = step_ply(st, x)
            worst_y = None
            for y in range(q):
                st2, hW2, hP2 = step_ply(st1, y)
                if st2 not in seen:
                    seen.add(st2)
                    dq.append(st2)
                rew = Fraction(0)
                if hW1 is not None:
                    rew += lam_tilde[hW1]
                if hW2 is not None:
                    rew += lam_tilde[hW2]
                if hP1 is not None:
                    rew -= alpha_eff * mu[hP1]
                if hP2 is not None:
                    rew -= alpha_eff * mu[hP2]
                val_y = rew + psi_fn(st2[0], st2[1])
                if worst_y is None or val_y < worst_y:
                    worst_y = val_y
            exp_val += px * worst_y
        sl = exp_val - ps_cur
        assert sl >= delta_req, f"Uncollapsed Bellman FAIL q={q}, st={st}: sl={sl} < {delta_req}"
        if min_slack is None or sl < min_slack:
            min_slack = sl
    assert max_abs_psi <= Fraction(2), f"|psi|={max_abs_psi} > 2"
    return n_states, min_slack


def check1_large_q_limit2() -> None:
    t0 = time.monotonic_ns()
    # 1a. Pure-integer proof that alpha*(12) > phi = (1 + sqrt(5))/2:
    # 2 * P_12(2 - phi) = 763 - 341*sqrt(5) > 0  <=>  763^2 > 5 * 341^2
    assert 763 * 763 == 582169 and 5 * 341 * 341 == 581405 and 763 * 763 > 5 * 341 * 341
    # Check exact rational closed-form certificates for ALL 9,994 integers q in 7..10000
    scales = range(7, 10001)
    a12_eff = None
    a10k_eff = None
    for q in scales:
        eta0 = Fraction(1, 10000) if q >= 12 else Fraction(1, 1000)
        aeff, delta, L, eta = verify_closed_form_q(q, eta0)
        if q >= 12:
            # Strict check aeff > phi <=> (2*aeff - 1)^2 > 5 and 2*aeff > 1
            tphi = Fraction(2) * aeff - Fraction(1)
            assert tphi > 0 and tphi * tphi > Fraction(5), f"q={q} failed > phi: {aeff}"
        if q == 12:
            a12_eff = aeff
        if q == 10000:
            a10k_eff = aeff
    assert a10k_eff > Fraction(19856, 10000)

    # 1b. Theorem 3.12(2) free-parameter 6-inequality certification (ALL mu in Delta(Sigma_q^3))
    #     + direct un-collapsed positive-support transducer checks (both starters, exact cooldowns!) at q = 3, 4, 5, 12
    uncoll_cases = [
        (3, Fraction(6, 5), Fraction(4, 5), Fraction(4, 5), Fraction(2), Fraction(1, 2), Fraction(1, 100), 5),
        (4, Fraction(27, 20), Fraction(73, 100), Fraction(41, 50), Fraction(62, 27), Fraction(1), Fraction(1, 100), 5),
        (5, Fraction(7, 5), Fraction(5, 8), Fraction(6, 7), Fraction(31, 15), Fraction(1), Fraction(1, 100), 5),
        (12, Fraction(65, 40), Fraction(7, 10), Fraction(15, 16), Fraction(37, 12), Fraction(25, 12), Fraction(1, 1000), 3),
    ]
    uncoll_summary = []
    for q, alpha, s, t, R, Q, eta0, n_mu in uncoll_cases:
        # First certify ALL 6 general-parameter Bellman inequalities + Hoeffding-Secant lift over ALL mu!
        aeff, _, _, _ = verify_general_6_ineqs(q, alpha, s, t, R, Q, eta0)
        Z1 = q ** 3
        mus = [
            [Fraction(1, Z1)] * Z1,
            [Fraction(1) if p == 1 else Fraction(0) for p in range(Z1)],
            [Fraction(5, 8) if p == 1 else (Fraction(3, 8) if p == q + 1 else Fraction(0)) for p in range(Z1)],
            [Fraction(1, 4) if p in (0, 1, q, q + 2) else Fraction(0) for p in range(Z1)],
        ]
        # Deterministic LCG sparse rational mu
        x = 1234567
        raw = []
        for _ in range(Z1):
            x = (1103515245 * x + 12345) & 0x7FFFFFFF
            raw.append((x % 17) if (x % 5 == 0) else 0)
        tot = sum(raw) or 1
        mus.append([Fraction(r, tot) for r in raw])

        max_ns = 0
        for mu in mus[:n_mu]:
            ns_seen, ms = verify_full_uncollapsed_mu_q23(q, alpha, s, t, R, Q, eta0, mu)
            if ns_seen > max_ns:
                max_ns = ns_seen
        if q == 12:
            assert aeff == Fraction(12987, 8000)
            tphi = Fraction(2) * aeff - Fraction(1)
            assert tphi > 0 and tphi * tphi > Fraction(5)
        uncoll_summary.append(f"q={q}:6-ineq+<={max_ns}st({fmt_frac(aeff)})")

    print(
        f"[Check 1 PASS] Thm 3.12: lim_{{q->inf}} gamma(q,2,3)=2; all 9,994 integers q in 7..10000 certified "
        f"(q=12:{fmt_frac(a12_eff)}>phi, q=10000:{fmt_frac(a10k_eff)}); "
        f"free-param=[{', '.join(uncoll_summary)}] [{elapsed_ms(t0)}]"
    )


def rat_exp_neg(u: Fraction, terms: int = 8) -> Fraction:
    """Pure-Fraction approximation to exp(-u) for u >= 0 via 1 / sum_{k=0}^{terms} u^k / k!
    Strictly positive, monotone decreasing, exact rational, ZERO floats!
    """
    if u <= 0:
        return Fraction(1)
    if u > Fraction(20):
        return Fraction(1, 10 ** 9)
    denom = Fraction(1)
    term = Fraction(1)
    for k in range(1, terms + 1):
        term = term * u / Fraction(k)
        denom += term
    return Fraction(1) / denom


def replay_alice_softmax_hedge(q: int, alpha: Fraction, s: Fraction, t: Fraction,
                               R: Fraction, S: Fraction, eta0: Fraction,
                               bob_rule: str, n_epochs: int, L_ep: int, seed: int) -> tuple[int, int, Fraction]:
    """Live full-q zero-float replay of our Theorem 3.12 A-side Softmax-Hedge policy
    against concrete adversarial B strategies on the full un-abstracted q-symbol game!
    """
    p_max = max(R / (Fraction(q - 2) + R), S / (Fraction(q - 2) + R + S), Fraction(1) / (Fraction(q - 2) + R))
    s_eff = s - alpha * p_max
    c_eff = Fraction(1) - s + s_eff
    one_m_e = Fraction(1) - eta0
    alpha_eff = one_m_e * alpha
    eta_play = Fraction(1, 5)  # sharp practical learning rate for live finite-horizon replay

    # Exact disjoint counts and cooldowns
    cntA: dict[tuple[int, int], int] = {}
    cntB: dict[tuple[int, int, int], int] = {}
    cd_aa = 0
    cdB: dict[tuple[int, int, int], int] = {}
    # Sparse cumulative deficits D[P] for trigrams that have fired at least once
    fired_P: set[tuple[int, int, int]] = set()

    # Maintain exact bigram suffix and run length
    suf: list[int] = [0]  # B-starts with 0
    rlen = 1
    cyc_b = 2
    rng = seed

    def next_rng() -> int:
        nonlocal rng
        rng = (1103515245 * rng + 12345) & 0x7FFFFFFF
        return rng

    def record_ply(ch: int):
        nonlocal cd_aa, rlen
        prev = suf[-1]
        rlen = (rlen + 1) if ch == prev else 1
        suf.append(ch)
        if len(suf) > 3:
            del suf[0]
        # Bigram count
        a, b = suf[-2], suf[-1]
        if a == b:
            if cd_aa == 0:
                cntA[(a, a)] = cntA.get((a, a), 0) + 1
                cd_aa = 1
            else:
                cd_aa = 0
        else:
            cntA[(a, b)] = cntA.get((a, b), 0) + 1
            cd_aa = 0
        # Trigram count (check old cooldown BEFORE decrementing)
        old_cdB = dict(cdB)
        for p in list(cdB):
            if cdB[p] <= 1:
                del cdB[p]
            else:
                cdB[p] -= 1
        if len(suf) >= 3:
            p = (suf[-3], suf[-2], suf[-1])
            if old_cdB.get(p, 0) == 0:
                cntB[p] = cntB.get(p, 0) + 1
                fired_P.add(p)
                cdB[p] = 2

    def bob_move() -> int:
        nonlocal cyc_b
        if bob_rule == "const0":
            return 0
        if bob_rule == "001":
            return 1 if (len(suf) >= 2 and suf[-2] == 0 and suf[-1] == 0) else 0
        if bob_rule == "011_cyc":
            if len(suf) >= 2 and suf[-2] == 0 and suf[-1] == 1:
                return 1
            if suf[-1] == 0:
                v = cyc_b
                cyc_b = 2 if cyc_b == q - 1 else cyc_b + 1
                return v
            return 0
        if bob_rule == "010_alt":
            return 1 if suf[-1] == 0 else 0
        if bob_rule == "lcg_greedy":
            # Mixes 0, 1, 2 to attack top fired trigram
            return 1 if (len(suf) >= 2 and suf[-2] == 0 and suf[-1] == 0) else (0 if (next_rng() % 3) != 0 else 2)
        raise AssertionError(bob_rule)

    # Precompute integer weights for fast exact sampling at r = 1
    for ep in range(n_epochs):
        # Compute sparse mu_e over fired_P (unfired trigrams have deficit <= 0; give tiny floor weight)
        D_map: dict[tuple[int, int, int], Fraction] = {}
        max_D = Fraction(0)
        unif_sum = sum(cntA.values())
        unif_share = eta0 * Fraction(unif_sum, q * q)
        for p in fired_P:
            a, b, c = p
            na_aa = cntA.get((a, a), 0)
            na_ab = cntA.get((a, b), 0)
            if a == b == c:
                lam_dot = one_m_e * Fraction(na_aa) + unif_share
            elif a == b:
                lam_dot = one_m_e * ((Fraction(1) - t) * Fraction(na_aa) + t * Fraction(na_ab)) + unif_share
            else:
                lam_dot = one_m_e * ((Fraction(1) - s) * Fraction(na_aa) + s * Fraction(na_ab)) + unif_share
            dv = alpha_eff * Fraction(cntB[p]) - lam_dot
            D_map[p] = dv
            if dv > max_D:
                max_D = dv

        # Exact rational weights w[p] = rat_exp_neg(eta_play * (max_D - D[p]))
        B_w: dict[tuple[int, int], Fraction] = {}
        C_w: dict[tuple[int, int], Fraction] = {}
        for p, dv in D_map.items():
            wp = rat_exp_neg(eta_play * (max_D - dv), terms=6)
            a, b, c = p
            if a == b and b != c:
                B_w[(a, c)] = B_w.get((a, c), Fraction(0)) + wp
            elif a != b:
                C_w[(a, b)] = C_w.get((a, b), Fraction(0)) + wp

        # Precompute (b_star[a], Sa[a]) for each a that appears in B_w or C_w
        b_star_map: dict[int, tuple[int, Fraction]] = {}
        active_a = {a for (a, _) in B_w} | {a for (a, _) in C_w}
        for a in active_a:
            best_b = 1 if a == 0 else 0
            best_val = Fraction(0)
            cand_bs = {b for (aa, b) in B_w if aa == a} | {b for (aa, b) in C_w if aa == a}
            for b in sorted(cand_bs):
                val = (alpha - t) * B_w.get((a, b), Fraction(0)) - s_eff * C_w.get((a, b), Fraction(0))
                if val > best_val:
                    best_val = val
                    best_b = b
            if best_val <= 0 or c_eff * C_w.get((a, best_b), Fraction(0)) >= (alpha - Fraction(1)) * B_w.get((a, best_b), Fraction(0)):
                b_star_map[a] = (best_b, Fraction(0))
            else:
                b_star_map[a] = (best_b, S)

        # Play L_ep rounds!
        for _ in range(L_ep):
            a = suf[-1]
            if rlen == 3:
                x = a
            elif rlen in (2, 4, 5):
                idx = next_rng() % (q - 1)
                x = idx if idx < a else idx + 1
            else:  # rlen == 1
                bs, Sa = b_star_map.get(a, (1 if a == 0 else 0, Fraction(0)))
                Za = Fraction(q - 2) + R + Sa
                # Sample using exact Fraction threshold u in [0, 1)
                u = Fraction(next_rng(), 1 << 31)
                p_a = R / Za
                p_bs = Sa / Za
                if u < p_a:
                    x = a
                elif u < p_a + p_bs:
                    x = bs
                else:
                    # Uniform among remaining q - 2 symbols != a, bs
                    idx = next_rng() % (q - 2)
                    lo, hi = (a, bs) if a < bs else (bs, a)
                    x = idx
                    if x >= lo:
                        x += 1
                    if x >= hi:
                        x += 1
            record_ply(x)
            record_ply(bob_move())

    mA = max(cntA.values()) if cntA else 0
    mB = max(cntB.values()) if cntB else 0
    rat = Fraction(mA, mB) if mB > 0 else Fraction(99)
    return mA, mB, rat


def check5_trial1_softmax_hedge() -> None:
    t0 = time.monotonic_ns()
    # High-range exact rational certification at q = 12, 20, 50, 100, 1000, 10000
    hr_str = []
    for q in [12, 20, 50, 100, 1000, 10000]:
        aeff, _, _, _ = verify_closed_form_q(q, Fraction(1, 10000))
        hr_str.append(f"q={q}:{fmt_frac(aeff)}")
    # Live zero-float end-to-end replay at q=12 (Thm. 3.12(2) certified) and q=20 (Thm. 3.12(2) eps=3/10 certified!)
    replay_configs = [
        (12, Fraction(65, 40), Fraction(7, 10), Fraction(15, 16), Fraction(37, 12), Fraction(25, 12), Fraction(1, 1000)),
        (20, Fraction(17, 10), Fraction(7, 10), Fraction(173, 180), Fraction(10, 3), Fraction(420, 173), Fraction(1, 1000)),
    ]
    bob_rules = ["const0", "001", "011_cyc", "010_alt", "lcg_greedy"]
    min_rat = None
    n_games = 0
    n_above_phi = 0
    for q, alpha, s, t, R, Q, eta0 in replay_configs:
        # Explicitly certify ALL 6 Bellman inequalities + Hoeffding-Secant parameters before replaying!
        aeff, _, _, _ = verify_general_6_ineqs(q, alpha, s, t, R, Q, eta0)
        tphi_th = Fraction(2) * aeff - Fraction(1)
        assert tphi_th > 0 and tphi_th * tphi_th > Fraction(5)
        for ri, br in enumerate(bob_rules):
            mA, mB, rat = replay_alice_softmax_hedge(q, alpha, s, t, R, Q, eta0, br, n_epochs=40, L_ep=50, seed=1000 * q + ri + 1)
            # Finite-horizon 2,000-round empirical sanity check (strictly > 3/2; report exact min & count > phi)
            assert rat > Fraction(3, 2), f"Live replay weak at q={q}, B_rule={br}: {mA}/{mB}={fmt_frac(rat)}"
            tr_phi = Fraction(2) * rat - Fraction(1)
            if tr_phi > 0 and tr_phi * tr_phi > Fraction(5):
                n_above_phi += 1
            if min_rat is None or rat < min_rat:
                min_rat = rat
            n_games += 1
    print(
        f"[Check 5 PASS] Full-q replay (A-side Softmax-Hedge, Thm. 3.12): exact high-range [{', '.join(hr_str)}]; "
        f"{n_games}/{n_games} live full-q games PASS ({n_above_phi}/{n_games}>phi, "
        f"min={min_rat.numerator}/{min_rat.denominator}={fmt_frac(min_rat)} trunc) [{elapsed_ms(t0)}]"
    )


def main() -> int:
    t0 = time.time()
    verify_223_extension()
    verify_q23_allq_symbolic()
    verify_suite4_q23_symmetry()
    check1_large_q_limit2()
    check5_trial1_softmax_hedge()
    print(f"ALL (q,2,3), CHIRAL, AND LIMIT-2 CHECKS PASSED ({time.time() - t0:.2f}s).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
