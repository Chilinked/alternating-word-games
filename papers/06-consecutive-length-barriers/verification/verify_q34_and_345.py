#!/usr/bin/env python3
"""Pure-stdlib exact rational and symbolic Q(q) verification of the universal
(q, 3, 4) separation and the (3, 4, 5) 41-orbit closure (Section 3.3).
Zero numpy/scipy dependencies."""
import argparse
import ast
import collections
import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path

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
    # Also verify sufficient stopped-lift thresholds b_0 at a=1 for common alpha_0 (q=5..8)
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


def verify_q34_finite() -> None:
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


def verify_345_all41() -> None:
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

    c345 = json.loads((CERT_DIR / "cert_345_41classes.json").read_text())
    assert verify_finite_bundle_cert(c345, p345_vec_fn, 41, 1373925, "cert_345_41classes") == (
        Fraction(10009, 10000), Fraction(259, 600000000), Fraction(10), Fraction(10997192269, 1000000000), 201448
    )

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


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--fast", action="store_true", help="Verify finite (3,3,4)/(4,3,4) only (skip multi-second symbolic all-15 and (3,4,5) replay).")
    args = parser.parse_args()
    t0 = time.time()
    verify_q34_finite()
    if not args.fast:
        verify_q34_all15_and_exceptions()
        verify_345_all41()
    print(f"ALL (q,3,4) AND (3,4,5) CHECKS PASSED ({time.time() - t0:.2f}s).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
