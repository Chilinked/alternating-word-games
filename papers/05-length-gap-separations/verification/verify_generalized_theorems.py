#!/usr/bin/env python3
"""Self-contained exact-rational and LP-assisted verifier for Lemma 2.1, Lemma 4.1(2), Lemma 4.2,
Lemma 4.3(3)-(4), Lemma 4.4(2), Lemma 4.6, and companion gap-1 checks."""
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
# Shared Automaton Builders & Rational Quantization Helpers
# ==============================================================================
def quantize_simplex(vec, D):
    vec = np.maximum(vec, 0.0)
    vec = vec / vec.sum()
    scaled = vec * D
    floors = np.floor(scaled).astype(int)
    rem = D - int(floors.sum())
    if rem > 0:
        for i in np.argsort(-(scaled - floors))[:rem]:
            floors[i] += 1
    elif rem < 0:
        for i in np.argsort(scaled - floors)[:-rem]:
            if floors[i] > 0:
                floors[i] -= 1
    assert int(floors.sum()) == D and np.all(floors >= 0)
    return [int(x) for x in floors]


def build_full_scorer(m, L, suf_len=None):
    if suf_len is None:
        suf_len = L - 1
    init = ((), (m,) * (1 << m), (L,) * (1 << L))
    states = {init: 0}
    queue = collections.deque([init])
    trans = []
    while queue:
        suf, am, al = queue.popleft()
        row = []
        for bit in (0, 1):
            ns = suf + (bit,)
            nam = [min(a + 1, m) for a in am]
            im = None
            if len(ns) >= m:
                w = 0
                for b in ns[-m:]:
                    w = (w << 1) | b
                if nam[w] == m:
                    nam[w] = 0
                    im = w
            nal = [min(a + 1, L) for a in al]
            il = None
            if len(ns) >= L:
                v = 0
                for b in ns[-L:]:
                    v = (v << 1) | b
                if nal[v] == L:
                    nal[v] = 0
                    il = v
            nst = (ns[-suf_len:], tuple(nam), tuple(nal))
            if nst not in states:
                states[nst] = len(states)
                queue.append(nst)
            row.append((states[nst], im, il))
        trans.append(row)
    rev = [None] * len(states)
    for st, i in states.items():
        rev[i] = st
    return states, rev, trans


def build_single_P_index_map(m, L, P_int, full_rev):
    P_bits = tuple((P_int >> (L - 1 - i)) & 1 for i in range(L))
    init = ((), (m,) * (1 << m), L)
    sp_states = {init: 0}
    queue = collections.deque([init])
    while queue:
        suf, am, ap = queue.popleft()
        for bit in (0, 1):
            ns = suf + (bit,)
            nam = [min(a + 1, m) for a in am]
            if len(ns) >= m:
                w = 0
                for b in ns[-m:]:
                    w = (w << 1) | b
                if nam[w] == m:
                    nam[w] = 0
            nap = min(ap + 1, L)
            if len(ns) >= L and ns[-L:] == P_bits and nap == L:
                nap = 0
            nst = (ns[-(L - 1):], tuple(nam), nap)
            if nst not in sp_states:
                sp_states[nst] = len(sp_states)
                queue.append(nst)
    sp_rev = [None] * len(sp_states)
    for st, i in sp_states.items():
        sp_rev[i] = st
    return sp_states, sp_rev, [sp_states[(st[0], st[1], st[2][P_int])] for st in full_rev]


def build_single_w_B_suf4(m, L, w_bits):
    init = ((), m, (L,) * (1 << L))
    states = {init: 0}
    queue = collections.deque([init])
    trans = []
    while queue:
        suf, aw, al = queue.popleft()
        row = []
        for bit in (0, 1):
            ns = suf + (bit,)
            naw = min(aw + 1, m)
            inc_w = 0
            if len(ns) >= m and ns[-m:] == w_bits and naw == m:
                naw = 0
                inc_w = 1
            nal = [min(a + 1, L) for a in al]
            inc_L = None
            if len(ns) >= L:
                v = 0
                for b in ns[-L:]:
                    v = (v << 1) | b
                if nal[v] == L:
                    nal[v] = 0
                    inc_L = v
            nst = (ns[-max(L - 1, 4):], naw, tuple(nal))
            if nst not in states:
                states[nst] = len(states)
                queue.append(nst)
            row.append((states[nst], inc_w, inc_L))
        trans.append(row)
    rev = [None] * len(states)
    for st, i in states.items():
        rev[i] = st
    return states, rev, trans


# ==============================================================================
# 1. Companion stopped-martingale threshold checks (skipped when certs absent)
# ==============================================================================
print("=== [1] Companion Stopped-Martingale Threshold Checks ===")
p_rules = {
    "cert_34_oblivious.json": lambda sf: Fraction(0) if len(sf) < 2 else (Fraction(3, 5) if sf[-2] == 1 else Fraction(2, 5)),
    "cert_34_3bit.json": lambda sf: Fraction(1, 2) if len(sf) < 3 else (
        {(0, 0, 0): Fraction(21, 100), (0, 0, 1): Fraction(48, 100), (0, 1, 0): Fraction(62, 100), (0, 1, 1): Fraction(49, 100)}[sf[-3:]]
        if sf[-3] == 0 else 1 - {(0, 0, 0): Fraction(21, 100), (0, 0, 1): Fraction(48, 100), (0, 1, 0): Fraction(62, 100), (0, 1, 1): Fraction(49, 100)}[tuple(1 - b for b in sf[-3:])]
    ),
    "cert_45_4bit.json": lambda sf: Fraction(1, 2) if len(sf) < 4 else (
        {
            (0, 0, 0, 0): Fraction(136, 1000), (0, 0, 0, 1): Fraction(358, 1000),
            (0, 0, 1, 0): Fraction(460, 1000), (0, 0, 1, 1): Fraction(545, 1000),
            (0, 1, 0, 0): Fraction(472, 1000), (0, 1, 0, 1): Fraction(243, 1000),
            (0, 1, 1, 0): Fraction(273, 1000), (0, 1, 1, 1): Fraction(434, 1000),
        }[sf[-4:]]
        if sf[-4] == 0 else 1 - {
            (0, 0, 0, 0): Fraction(136, 1000), (0, 0, 0, 1): Fraction(358, 1000),
            (0, 0, 1, 0): Fraction(460, 1000), (0, 0, 1, 1): Fraction(545, 1000),
            (0, 1, 0, 0): Fraction(472, 1000), (0, 1, 0, 1): Fraction(243, 1000),
            (0, 1, 1, 0): Fraction(273, 1000), (0, 1, 1, 1): Fraction(434, 1000),
        }[tuple(1 - b for b in sf[-4:])]
    ),
}
expected_app2a = {
    "cert_34_oblivious.json": (355, Fraction(13, 12), Fraction(59, 1200000), Fraction(10), Fraction(100377731, 9375000), 25638, 4355, 26359),
    "cert_34_3bit.json": (355, Fraction(47, 40), Fraction(128091, 200000000), Fraction(10), Fraction(10659648067, 10**9), 21363, 3671, 21683),
    "cert_45_4bit.json": (1631, Fraction(11, 10), Fraction(16713, 500000000), Fraction(10), Fraction(5440959103, 5 * 10**8), 74667, 13588, 77126),
}

for fname, exp in expected_app2a.items():
    cert_path = CERT_DIR / fname
    if not cert_path.is_file():
        print(f"  [SKIP] {fname} (companion gap-1 certificate not bundled in this release)")
        continue
    with open(cert_path) as f:
        data = json.load(f)
    m, L = data["m"], data["L"]
    alpha = Fraction(data["alpha_num"], data["alpha_den"])
    states, full_rev, trans = build_full_scorer(m, L)
    nS = len(states)
    assert nS == exp[0] and alpha == exp[1]
    p_fn = p_rules[fname]
    min_slack = None
    max_span = Fraction(0)
    max_W = Fraction(0)
    for P_int in range(1 << L):
        pdata = data["patterns"][f"{P_int:0{L}b}"]
        lam = [Fraction(x, pdata["D_lam"]) for x in pdata["lam_num"]]
        assert sum(lam) == 1 and all(v >= 0 for v in lam)
        sp_states, sp_rev, sp_map = build_single_P_index_map(m, L, P_int, full_rev)
        phi_sp = [Fraction(x, pdata["D_phi"]) for x in pdata["phi_num"]]
        assert phi_sp[0] == 0
        p_sp = [p_fn(sp_rev[i][0]) for i in range(len(sp_states))]
        tphi_sp = [(1 - p_sp[i]) * phi_sp[2 * i] + p_sp[i] * phi_sp[2 * i + 1] for i in range(len(sp_states))]
        max_span = max(max_span, max(tphi_sp) - min(tphi_sp))
        mn_inc = mx_inc = None
        for s in range(nS):
            sp_s = sp_map[s]
            for x in (0, 1):
                s1, im1, il1 = trans[s][x]
                for y in (0, 1):
                    s2, im2, il2 = trans[s1][y]
                    sp_s2 = sp_map[s2]
                    rA = (lam[im1] if im1 is not None else Fraction(0)) + (lam[im2] if im2 is not None else Fraction(0))
                    rB = (1 if il1 == P_int else 0) + (1 if il2 == P_int else 0)
                    sl = rA - alpha * rB + phi_sp[2 * sp_s + x] - tphi_sp[sp_s2]
                    assert sl >= 0
                    min_slack = sl if min_slack is None else min(min_slack, sl)
                    inc = rA - alpha * rB - tphi_sp[sp_s2] + tphi_sp[sp_s]
                    mn_inc = inc if mn_inc is None else min(mn_inc, inc)
                    mx_inc = inc if mx_inc is None else max(mx_inc, inc)
        max_W = max(max_W, mx_inc - mn_inc)
    assert min_slack == exp[2] and max_span == exp[3] and max_W == exp[4]
    W_f, S_f, al_f = float(max_W), float(max_span), float(alpha)

    def min_b0(stopped):
        b = 2
        while True:
            Rb = math.ceil(L * ((1 << L) * (b - 1) + 1) / 2)
            u = al_f * b - 2.0 - S_f
            pref = (1 << L) if stopped else (1 << L) * Rb
            if u > 0 and pref * math.exp(-2.0 * u * u / (Rb * W_f * W_f)) < 1.0:
                return b
            b += 1

    b0_un = min_b0(False)
    b0_st = min_b0(True)
    assert b0_un == exp[5] and b0_st == exp[6]
    b_man = exp[7]
    Rb_man = math.ceil(L * ((1 << L) * (b_man - 1) + 1) / 2)
    a_man = math.floor(al_f * b_man - W_f * math.sqrt(Rb_man * math.log((1 << L) * Rb_man) / 2.0) - S_f - 1.0 - 1e-9)
    assert a_man >= 1
    print(f"  {fname}: nS={nS}, min_slack={min_slack}, span={max_span}, W={max_W}, old_b0={b0_un}, stopped_b0={b0_st} ({b0_un/b0_st:.2f}x), manuscript_witness=({b_man}, a={a_man})")


# ==============================================================================
# 2. Companion check: gamma(2, 3, 4) <= 12/7 (Exact Fraction LP Check)
# ==============================================================================
print("\n=== [2] Companion Check: gamma(2, 3, 4) <= 12/7 ===")
p_table_0 = {
    (0,): Fraction(0), (0, 0): Fraction(0), (0, 1): Fraction(0),
    (0, 0, 0): Fraction(2, 5), (0, 0, 1): Fraction(1),
    (0, 1, 0): Fraction(1), (0, 1, 1): Fraction(1),
    (0, 0, 0, 0): Fraction(9, 20), (0, 0, 0, 1): Fraction(1),
    (0, 0, 1, 0): Fraction(9, 10), (0, 0, 1, 1): Fraction(1),
    (0, 1, 0, 0): Fraction(0), (0, 1, 0, 1): Fraction(1, 9),
    (0, 1, 1, 0): Fraction(0), (0, 1, 1, 1): Fraction(1),
}

def pB_frac(suf):
    if not suf:
        return Fraction(1, 2)
    if suf[0] == 0:
        return p_table_0[suf]
    return 1 - p_table_0[tuple(1 - b for b in suf)]

full_states, full_rev, full_trans = build_full_scorer(3, 4, suf_len=4)
nS_full = len(full_states)
assert nS_full == 355
beta_target = Fraction(7, 12)
D_mu, D_psi = 10 ** 6, 10 ** 7
min_slack_b = None
max_span_b = Fraction(0)
max_w_all = Fraction(0)
max_w_supp = Fraction(0)
tot_b_checks = 0

for w_int in range(8):
    w_bits = tuple((w_int >> (2 - i)) & 1 for i in range(3))
    sp_states, sp_rev, sp_trans = build_single_w_B_suf4(3, 4, w_bits)
    nS = len(sp_states)
    nB = 16
    n_vars = nB + 1 + nS
    n_rows = 2 * nS
    A_eq = lil_matrix((2, n_vars))
    for P in range(nB):
        A_eq[0, P] = 1.0
    A_eq[1, nB + 1] = 1.0
    rows2, cols2, vals2 = [], [], []
    b_ub2 = np.zeros(n_rows)
    row = 0
    for s in range(nS):
        for x in (0, 1):
            s1, iw1, il1 = sp_trans[s][x]
            p = float(pB_frac(sp_rev[s1][0]))
            rw_exp = 0.0
            for y, prob in ((0, 1.0 - p), (1, p)):
                s2, iw2, il2 = sp_trans[s1][y]
                if il1 is not None:
                    rows2.append(row); cols2.append(il1); vals2.append(-prob)
                if il2 is not None:
                    rows2.append(row); cols2.append(il2); vals2.append(-prob)
                rw_exp += prob * (iw1 + iw2)
                rows2.append(row); cols2.append(nB + 1 + s2); vals2.append(prob)
            rows2.append(row); cols2.append(nB); vals2.append(1.0)
            rows2.append(row); cols2.append(nB + 1 + s); vals2.append(-1.0)
            b_ub2[row] = -float(beta_target) * rw_exp
            row += 1
    A2 = coo_matrix((vals2, (rows2, cols2)), shape=(n_rows, n_vars)).tocsc()
    res2 = linprog(np.array([0.0] * nB + [-1.0] + [0.0] * nS), A_ub=A2, b_ub=b_ub2,
                   A_eq=A_eq.tocsc(), b_eq=np.array([1.0, 0.0]),
                   bounds=[(0, 1)] * nB + [(0, 1)] + [(-5, 5)] * nS, method="highs")
    assert res2.success and res2.x[nB] > 1e-6
    mu_frac = [Fraction(num, D_mu) for num in quantize_simplex(res2.x[:nB], D_mu)]
    psi_num = [int(round(v * D_psi)) for v in res2.x[nB + 1:]]
    psi_num[0] = 0
    psi_frac = [Fraction(num, D_psi) for num in psi_num]
    assert sum(mu_frac) == 1 and all(v >= 0 for v in mu_frac)
    sp_idx = [sp_states[(full_rev[s][0], full_rev[s][1][w_int], full_rev[s][2])] for s in range(nS_full)]
    for s in range(nS_full):
        for x in (0, 1):
            s1, im1, il1 = full_trans[s][x]
            p_f = pB_frac(full_rev[s1][0])
            s2_0, im2_0, il2_0 = full_trans[s1][0]
            s2_1, im2_1, il2_1 = full_trans[s1][1]
            sp_s, sp_0, sp_1 = sp_idx[s], sp_idx[s2_0], sp_idx[s2_1]
            exp_rB = ((mu_frac[il1] if il1 is not None else Fraction(0))
                      + (1 - p_f) * (mu_frac[il2_0] if il2_0 is not None else Fraction(0))
                      + p_f * (mu_frac[il2_1] if il2_1 is not None else Fraction(0)))
            exp_rA = ((1 if im1 == w_int else 0)
                      + (1 - p_f) * (1 if im2_0 == w_int else 0)
                      + p_f * (1 if im2_1 == w_int else 0))
            exp_psi = (1 - p_f) * psi_frac[sp_0] + p_f * psi_frac[sp_1]
            slack = exp_rB - beta_target * exp_rA + psi_frac[sp_s] - exp_psi
            assert slack >= 0
            min_slack_b = slack if min_slack_b is None else min(min_slack_b, slack)
            inc0 = ((mu_frac[il1] if il1 is not None else Fraction(0))
                    + (mu_frac[il2_0] if il2_0 is not None else Fraction(0))
                    - beta_target * ((1 if im1 == w_int else 0) + (1 if im2_0 == w_int else 0))
                    - psi_frac[sp_0] + psi_frac[sp_s])
            inc1 = ((mu_frac[il1] if il1 is not None else Fraction(0))
                    + (mu_frac[il2_1] if il2_1 is not None else Fraction(0))
                    - beta_target * ((1 if im1 == w_int else 0) + (1 if im2_1 == w_int else 0))
                    - psi_frac[sp_1] + psi_frac[sp_s])
            cw = abs(inc1 - inc0)
            max_w_all = max(max_w_all, cw)
            if 0 < p_f < 1:
                max_w_supp = max(max_w_supp, cw)
            tot_b_checks += 1
    max_span_b = max(max_span_b, max(psi_frac) - min(psi_frac))

assert tot_b_checks == 5680
assert min_slack_b == Fraction(17, 250000)
assert max_span_b == Fraction(10)
assert max_w_supp == Fraction(23176807, 30000000)
assert max_w_all == Fraction(31757521, 3000000)

def cor21_a0(W_val, stopped):
    a = 2
    while True:
        R_max = math.ceil(3 * (8 * (a - 1) + 1) / 2)
        u = float(beta_target) * a - 2.0 - float(max_span_b)
        pref = 8 if stopped else 8 * R_max
        if u > 0 and pref * math.exp(-2.0 * u * u / (R_max * float(W_val) ** 2)) < 1.0:
            return a
        a += 1

a0_supp = cor21_a0(max_w_supp, True)
a0_all_st = cor21_a0(max_w_all, True)
a0_all_un = cor21_a0(max_w_all, False)
assert (a0_supp, a0_all_st, a0_all_un) == (56, 4150, 29388)
print(f"  checks={tot_b_checks}, min_slack={min_slack_b}, span={max_span_b}, W_supp={max_w_supp}, W_all={max_w_all}, a0=({a0_supp}, {a0_all_st}, {a0_all_un})")


# ==============================================================================
# 3. Lemmas 4.1(2), 4.2, 4.3(3)-(4), 4.4(2), and 4.6
# ==============================================================================
print("\n=== [3] Lemmas 4.1(2), 4.2, 4.3(3)-(4), 4.4(2), and 4.6 ===")
# Lemma 4.1(2): (2, 2, 5) under p_A = 1/2 at 9/4 on full S(2, 5)
states25, _, trans25 = build_full_scorer(2, 5)
nS25 = len(states25)
assert nS25 == 1299
alpha25 = Fraction(9, 4)
min_slack_25 = None
max_span_25 = Fraction(0)
max_w_25 = Fraction(0)
checks_25 = 0
for P_int in range(32):
    nA = 4; nM = 2 * nS25; n_vars = nA + nM; n_rows = 4 * nS25
    rows, cols, vals, rhs = [], [], [], []
    r = 0
    for s in range(nS25):
        for x in (0, 1):
            s1, im1, il1 = trans25[s][x]
            for y in (0, 1):
                s2, im2, il2 = trans25[s1][y]
                if im1 is not None: rows.append(r); cols.append(im1); vals.append(-1.0)
                if im2 is not None: rows.append(r); cols.append(im2); vals.append(-1.0)
                rb = (1 if il1 == P_int else 0) + (1 if il2 == P_int else 0)
                rows.append(r); cols.append(nA + 2 * s + x); vals.append(-1.0)
                rows.append(r); cols.append(nA + 2 * s2); vals.append(0.5)
                rows.append(r); cols.append(nA + 2 * s2 + 1); vals.append(0.5)
                rhs.append(-float(alpha25) * rb)
                r += 1
    c_sl = np.zeros(n_vars + 1); c_sl[n_vars] = -1.0
    A_sl = coo_matrix((vals + [1.0] * n_rows, (rows + list(range(n_rows)), cols + [n_vars] * n_rows)), shape=(n_rows, n_vars + 1)).tocsc()
    A_eq_sl = lil_matrix((2, n_vars + 1))
    for i in range(nA): A_eq_sl[0, i] = 1.0
    A_eq_sl[1, nA] = 1.0
    res2 = linprog(c_sl, A_ub=A_sl, b_ub=np.array(rhs), A_eq=A_eq_sl.tocsc(), b_eq=np.array([1.0, 0.0]),
                   bounds=[(0, 1)] * nA + [(None, None)] * nM + [(0, 10)], method="highs")
    assert res2.success and res2.x[n_vars] > 1e-4
    D = 1000000
    lam_int = quantize_simplex(res2.x[:nA], D)
    lam_F = [Fraction(v, D) for v in lam_int]
    assert sum(lam_F) == 1 and all(v >= 0 for v in lam_F)
    phi_F = [Fraction(int(round(float(v) * D)), D) for v in res2.x[nA:n_vars]]
    phi_F[0] = Fraction(0)
    tphi_F = [Fraction(1, 2) * (phi_F[2 * s] + phi_F[2 * s + 1]) for s in range(nS25)]
    max_span_25 = max(max_span_25, max(tphi_F) - min(tphi_F))
    dM_min = dM_max = None
    for s in range(nS25):
        for x in (0, 1):
            s1, im1, il1 = trans25[s][x]
            for y in (0, 1):
                s2, im2, il2 = trans25[s1][y]
                ra = (lam_F[im1] if im1 is not None else Fraction(0)) + (lam_F[im2] if im2 is not None else Fraction(0))
                rb = (1 if il1 == P_int else 0) + (1 if il2 == P_int else 0)
                lhs = ra - alpha25 * rb + phi_F[2 * s + x] - tphi_F[s2]
                assert lhs >= 0
                min_slack_25 = lhs if min_slack_25 is None else min(min_slack_25, lhs)
                dM = ra - alpha25 * rb - tphi_F[s2] + tphi_F[s]
                dM_min = dM if dM_min is None else min(dM_min, dM)
                dM_max = dM if dM_max is None else max(dM_max, dM)
                checks_25 += 1
    max_w_25 = max(max_w_25, dM_max - dM_min)
# Note: exact rational slack, span, and W depend on the LP solver basis (1/160, 33/4, 12 on .venv-mac HiGHS); any valid basis satisfies min_slack_25 > 0.
assert checks_25 == 166272 and min_slack_25 > 0
print(f"  Lemma 4.1(2) (2,2,5): nS={nS25}, checks={checks_25}, min_slack={min_slack_25}, span={max_span_25}, W={max_w_25}")

# Lemma 4.3(3): binary p=1, j=2 break potential (m=3..25)
for m in range(3, 26):
    def phi_c3(z, x):
        if z in (m - 1, m): return Fraction(1) if x == 0 else Fraction(-1)
        if z == m + 1: return Fraction(1)
        return Fraction(0)
    def step_c3(z, b):
        if b == 1: return 0, (1 if z >= m - 1 else 0), (1 if z == m + 1 else 0)
        return min(z + 1, m + 1), 0, 0
    for z in range(m + 2):
        for x in (0, 1):
            z1, ra1, rb1 = step_c3(z, x)
            for y in (0, 1):
                z2, ra2, rb2 = step_c3(z1, y)
                tphi2 = Fraction(1, 2) * (phi_c3(z2, 0) + phi_c3(z2, 1))
                assert Fraction(ra1 + ra2) - 2 * Fraction(rb1 + rb2) + phi_c3(z, x) - tphi2 >= 0
print("  Lemma 4.3(3) (p=1, j=2): PASSED m=3..25")

# Lemma 4.3(4): binary p=2, j=2 break potential (m=4..25)
for m in range(4, 26):
    x_break = m % 2
    for c_bit in (0, 1):
        init = (0, 0, m, 0)
        states = {init: 0}
        q_bfs = collections.deque([init])
        trans = []
        while q_bfs:
            alen, lb, cd, armed = q_bfs.popleft()
            row = []
            for b in (0, 1):
                ncd = min(cd + 1, m); ra = 0
                rb = 1 if (armed == 1 and b == c_bit) else 0
                if alen == 0:
                    nalen, nlb, narmed = 1, b, 0
                elif b != lb:
                    nalen, nlb, narmed = min(alen + 1, m + 1), b, 0
                else:
                    if b == x_break and alen >= m - 1 and ncd == m:
                        ra = 1; ncd = 0
                    narmed = 1 if (b == x_break and alen == m + 1) else 0
                    nalen, nlb = 1, b
                nst = (nalen, nlb, ncd, narmed)
                if nst not in states:
                    states[nst] = len(states); q_bfs.append(nst)
                row.append((states[nst], ra, rb))
            trans.append(row)
        rev = [None] * len(states)
        for st, i in states.items(): rev[i] = st
        def phi_c4(st, x):
            alen, lb, cd, armed = st
            val = Fraction(3, 2) if (armed == 1 and x == c_bit) else Fraction(0)
            if m % 2 == 0 and lb == 0 and alen == cd + 1 and 0 <= cd <= m - 2 and cd % 2 == 0:
                if x == 1: val += Fraction(1, 1 << ((m - cd) // 2))
            elif lb == x_break and (m - 1 <= alen <= m) and cd >= m - 1:
                val += Fraction(-1, 2) if x == x_break else Fraction(1, 2)
            elif lb == x_break and alen == m + 1 and cd == m:
                val += Fraction(1, 2)
            return val
        for s in range(len(states)):
            st = rev[s]
            for x in (0, 1):
                s1, ra1, rb1 = trans[s][x]
                for y in (0, 1):
                    s2, ra2, rb2 = trans[s1][y]
                    tphi2 = Fraction(1, 2) * (phi_c4(rev[s2], 0) + phi_c4(rev[s2], 1))
                    assert Fraction(ra1 + ra2) - Fraction(3, 2) * Fraction(rb1 + rb2) + phi_c4(st, x) - tphi2 >= 0
print("  Lemma 4.3(4) (p=2, j=2): PASSED m=4..25")

# Lemmas 4.2 and 4.6: geometric series bounds
for q in range(2, 7):
    for m in range(3, 31):
        for p in range(m // 2 + 1, m + 1):
            assert Fraction(1, q) + sum(Fraction(1, q ** ((d + 3) // 2)) for d in range(p, m)) <= Fraction(q + 1, q * q)
            assert Fraction(1, q) + sum(Fraction(1, q ** ((d + 2) // 2)) for d in range(p, m)) <= (Fraction(7, 8) if q == 2 else Fraction(q * q + q + 1, q ** 3))
        for p in range(1, m // 2 + 1):
            assert sum(Fraction(1, q ** ((d + 3) // 2)) for d in range(m - p + 1, m)) <= Fraction(q + 1, q ** 4)
            assert sum(Fraction(1, q ** ((d + 2) // 2)) for d in range(m - p + 1, m)) <= Fraction(1, q * q)
print("  Lemmas 4.2 & 4.6 geometric sums (g=2,3, q=2..6, m=3..30): PASSED")

# Lemma 4.4(2): dyadic Fine-Wilf border capacity B(m,g) exhaustive check
def B_dyadic(m, g):
    if m == 1:
        return 1
    J = (m - 1).bit_length() - 1
    return 1 + sum(min(1 << j, m - (1 << j), g + 1) for j in range(J + 1))

for m in range(1, 9):
    for g in range(1, 5):
        if m + g > 11:
            continue
        bnd = B_dyadic(m, g)
        assert bnd <= m
        if m >= 2:
            assert bnd <= 1 + (g + 1) * ((m - 1).bit_length())
        for mask in range(1 << (m + g)):
            P = tuple((mask >> (m + g - 1 - i)) & 1 for i in range(m + g))
            u = P[:m]
            bs = [b for b in range(1, m) if u[:b] == u[m - b:]] + [m]
            assert len({P[b:b + g] for b in bs}) <= bnd

assert B_dyadic(10**6, 18) == 317 <= 381
for (m, L), (b_exp, max_exp) in [
    ((4, 10), (Fraction(2), Fraction(8, 3))),
    ((6, 12), (Fraction(4, 3), Fraction(8, 3))),
    ((8, 16), (Fraction(2), Fraction(16, 3))),
    ((12, 24), (Fraction(16, 3), Fraction(64, 3))),
]:
    g = L - m
    assert Fraction(2 ** (g // 2), B_dyadic(m, g)) == b_exp
    assert max(Fraction(2 ** (g // 2), B_dyadic(m, g)), Fraction(2 ** (g // 2), 3)) == max_exp
print("  Lemma 4.4(2) dyadic border capacity B(m,g): PASSED")


# ==============================================================================
# 4. Companion check: (q, 2, 3) Exact Fraction (q=3,4,5) & Symbolic Q(q)
# ==============================================================================
print("\n=== [4] Companion Check: (q, 2, 3) ===")
class Poly:
    def __init__(self, coeffs):
        c = list(coeffs)
        while len(c) > 1 and c[-1] == 0:
            c.pop()
        self.c = tuple(c) if c else (0,)
    def __add__(self, o):
        o = o if isinstance(o, Poly) else Poly([o])
        n = max(len(self.c), len(o.c))
        return Poly([(self.c[i] if i < len(self.c) else 0) + (o.c[i] if i < len(o.c) else 0) for i in range(n)])
    def __sub__(self, o):
        o = o if isinstance(o, Poly) else Poly([o])
        n = max(len(self.c), len(o.c))
        return Poly([(self.c[i] if i < len(self.c) else 0) - (o.c[i] if i < len(o.c) else 0) for i in range(n)])
    def __neg__(self):
        return Poly([-x for x in self.c])
    def __mul__(self, o):
        o = o if isinstance(o, Poly) else Poly([o])
        res = [0] * (len(self.c) + len(o.c) - 1)
        for i, a in enumerate(self.c):
            for j, b in enumerate(o.c):
                res[i + j] += a * b
        return Poly(res)
    def eval_at(self, q_val):
        return sum(c * (q_val ** i) for i, c in enumerate(self.c))
    def nonneg_from(self, q0):
        t = Poly([q0, 1]); res = Poly([0]); pw = Poly([1])
        for c in self.c:
            res = res + Poly([c]) * pw; pw = pw * t
        return all(x >= 0 for x in res.c)

Q = Poly([0, 1])

class Rat:
    def __init__(self, num, den=1):
        self.n = num if isinstance(num, Poly) else Poly([num])
        self.d = den if isinstance(den, Poly) else Poly([den])
        if self.d.eval_at(5) < 0:
            self.n = -self.n; self.d = -self.d
    def __eq__(self, o):
        o = o if isinstance(o, Rat) else Rat(o)
        return (self.n * o.d - o.n * self.d).c == (0,)
    def __add__(self, o):
        o = o if isinstance(o, Rat) else Rat(o)
        return Rat(self.n * o.d + o.n * self.d, self.d * o.d)
    def __sub__(self, o):
        o = o if isinstance(o, Rat) else Rat(o)
        return Rat(self.n * o.d - o.n * self.d, self.d * o.d)
    def __neg__(self):
        return Rat(-self.n, self.d)
    def __mul__(self, o):
        o = o if isinstance(o, Rat) else Rat(o)
        return Rat(self.n * o.n, self.d * o.d)
    def __truediv__(self, o):
        o = o if isinstance(o, Rat) else Rat(o)
        return Rat(self.n * o.d, self.d * o.n)
    def check_nonneg_from(self, q0):
        assert self.d.nonneg_from(q0) and self.d.eval_at(q0) > 0
        assert self.n.nonneg_from(q0)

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

expected_c1 = {
    3: (2412, Fraction(33, 29), Fraction(2, 3), Fraction(863, 580), Fraction(5, 3)),
    4: (8560, Fraction(76, 67), Fraction(1, 2), Fraction(4747, 3417), Fraction(3, 2)),
    5: (23550, Fraction(145, 129), Fraction(2, 5), Fraction(17789, 13416), Fraction(7, 5)),
}
for q, (exp_tot, exp_al, exp_sp, exp_Wc, exp_Wp) in expected_c1.items():
    alpha0 = Fraction(q * (q * q + q - 1), q ** 3 + q - 1)
    assert alpha0 == exp_al
    def phi_010_q(suf, ap, x):
        if suf == () or (suf == (1, 0) and ap == 0):
            return Fraction(1, q - 1) if x == 0 else Fraction(0)
        if suf == (0, 1) and ap >= 2:
            return Fraction(q + 1, q) if x == 0 else Fraction(0)
        if suf and suf[-1] == 0:
            return Fraction(1, q - 1) if x == 0 else (Fraction(1) if x == 1 else Fraction(0))
        return Fraction(0)
    certs_f = [
        ((0, 0, 0), Fraction(q * q + q + 1, q * q + 1),
         lambda a, b: Fraction(1, q * q + 1) if (a, b) == (0, 0) else (Fraction(q * q, (q - 1) * (q * q + 1)) if a >= 1 and b == 0 else Fraction(0)),
         lambda suf, ap, x: Fraction(0) if x != 0 else (Fraction(q * q, (q - 1) * (q * q + 1)) if (suf == () or (suf == (0, 0) and ap == 0)) else (Fraction(q * q + q, q * q + 1) + Fraction(q * q, (q - 1) * (q * q + 1)) if (suf == (0, 0) and ap >= 2) else (Fraction(q ** 3, (q - 1) * (q * q + 1)) if suf and suf[-1] == 0 else Fraction(0))))),
        ((0, 0, 1), Fraction(2 * (q - 1), q),
         lambda a, b: Fraction(2, q) if (a, b) == (0, 0) else (Fraction(q - 2, q) if (a, b) == (0, 1) else Fraction(0)),
         lambda suf, ap, x: Fraction(1) if (suf == (0, 0) and x in (0, 1)) else (Fraction(q - 2, q) if (suf and suf[-1] == 0 and suf != (0, 0) and x == 0) else (Fraction(-(q - 2), q) if (suf and suf[-1] == 0 and suf != (0, 0) and x == 1) else Fraction(0)))),
        ((0, 1, 0), Fraction(q + 1, q),
         lambda a, b: Fraction(1, q - 1) if (a >= 1 and b == 0) else Fraction(0),
         phi_010_q),
        ((0, 1, 1), alpha0,
         lambda a, b: Fraction(q * q + q - 1, q ** 3 + q - 1) if (a, b) == (0, 1) else (Fraction(q * (q - 1), q ** 3 + q - 1) if ((a, b) in ((0, 0), (1, 1)) or (a >= 2 and b == 0)) else Fraction(0)),
         lambda suf, ap, x: (Fraction(q * (q - 1), q ** 3 + q - 1) if x == 1 else Fraction(0)) if suf == () or suf == (1, 1) else ((Fraction(q * (q * q + q - 1), q ** 3 + q - 1) if x == 1 else Fraction(0)) if suf == (0, 1) else ((Fraction(q * q * (q - 1), q ** 3 + q - 1) if x == 1 else Fraction(0)) if suf[-1] == 0 else (Fraction(0) if suf[-1] == 1 else (Fraction(-q * (q - 1), q ** 3 + q - 1) if x == 0 else (Fraction(q * (q - 1), q ** 3 + q - 1) if x == 1 else Fraction(0))))))),
        ((0, 1, 2), Fraction(q * q + q, q * q + 1),
         lambda a, b: Fraction(q + 1, q * q + 1) if (a, b) == (0, 1) else (Fraction(q - 1, q * q + 1) if ((a, b) in ((0, 0), (1, 2)) or (a >= 2 and b == 0)) else Fraction(0)),
         lambda suf, ap, x: (Fraction(q - 1, q * q + 1) if x == 1 else Fraction(0)) if suf == () else ((Fraction(q - 1, q * q + 1) if x == 1 else (Fraction(1) if x == 2 else Fraction(0))) if suf == (0, 1) else ((Fraction(q * (q - 1), q * q + 1) if x == 1 else Fraction(0)) if suf[-1] == 0 else ((Fraction(q - 1, q * q + 1) if x == 1 else (Fraction(-(q - 1), q * q + 1) if x == 2 else Fraction(0))) if suf[-1] == 1 else (Fraction(-(q - 1), q * q + 1) if x == 0 else (Fraction(q - 1, q * q + 1) if x == 1 else Fraction(0))))))),
    ]
    W_common = Fraction(0); W_pat = Fraction(0); span_q = Fraction(0); tot = 0
    for P_bits, alP, lfn, pfn in certs_f:
        states, rev, trans = build_P_q(q, P_bits)
        lam = [lfn(w // q, w % q) for w in range(q * q)]
        assert sum(lam) == 1 and all(v >= 0 for v in lam)
        nS = len(states)
        phi = [[pfn(rev[s][0], rev[s][2], x) for x in range(q)] for s in range(nS)]
        pt = [sum(phi[s][x] for x in range(q)) / q for s in range(nS)]
        span_q = max(span_q, max(pt) - min(pt))
        mn_c = mx_c = mn_p = mx_p = None
        for s in range(nS):
            for x in range(q):
                s1, im1, il1 = trans[s][x]
                for y in range(q):
                    s2, im2, il2 = trans[s1][y]
                    rA = (lam[im1] if im1 is not None else Fraction(0)) + (lam[im2] if im2 is not None else Fraction(0))
                    rB = il1 + il2
                    assert rA - alP * rB + phi[s][x] - pt[s2] >= 0
                    assert rA - alpha0 * rB + phi[s][x] - pt[s2] >= 0
                    dm_c = rA - alpha0 * rB - pt[s2] + pt[s]
                    dm_p = rA - alP * rB - pt[s2] + pt[s]
                    mn_c = dm_c if mn_c is None else min(mn_c, dm_c)
                    mx_c = dm_c if mx_c is None else max(mx_c, dm_c)
                    mn_p = dm_p if mn_p is None else min(mn_p, dm_p)
                    mx_p = dm_p if mx_p is None else max(mx_p, dm_p)
                    tot += 1
        W_common = max(W_common, mx_c - mn_c)
        W_pat = max(W_pat, mx_p - mn_p)
    assert (tot, span_q, W_common, W_pat) == (exp_tot, exp_sp, exp_Wc, exp_Wp)
    print(f"  q={q}: checks={tot}, alpha0={alpha0}, span={span_q}, W_common={W_common}, W_pat={W_pat}")

# Full S(3,2,3) and S(4,2,3) reachable state counts
for q_full, exp_nS_full, exp_chk_full in [(3, 409, 18405), (4, 1461, 116880)]:
    init = ((), (2,) * (q_full * q_full), (3,) * (q_full ** 3))
    st_f = {init: 0}; qd_f = collections.deque([init])
    while qd_f:
        suf, am, al = qd_f.popleft()
        for bit in range(q_full):
            ns = suf + (bit,)
            nam = [min(a + 1, 2) for a in am]
            if len(ns) >= 2:
                w = ns[-2] * q_full + ns[-1]
                if nam[w] == 2: nam[w] = 0
            nal = [min(a + 1, 3) for a in al]
            if len(ns) >= 3:
                v = ns[-3] * q_full * q_full + ns[-2] * q_full + ns[-1]
                if nal[v] == 3: nal[v] = 0
            nst = (ns[-2:], tuple(nam), tuple(nal))
            if nst not in st_f: st_f[nst] = len(st_f); qd_f.append(nst)
    assert len(st_f) == exp_nS_full and len(st_f) * (q_full * q_full) * 5 == exp_chk_full
print("  Full S(3,2,3)=409 (18,405 checks) & S(4,2,3)=1,461 (116,880 checks): PASSED")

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


# ==============================================================================
# 5. Companion check: (q, 1, 2) Minimax DP & B-Complement All-b Check
# ==============================================================================
print("\n=== [5] Companion Check: (q, 1, 2) ===")
def dp_1_2(q, b):
    @lru_cache(maxsize=None)
    def val(turn, last, dbl, a_cnt, b_cnt, prev_max):
        if max(b_cnt) >= b:
            return prev_max + max(a_cnt)
        cur = max(a_cnt)
        best = -1 if turn == 0 else 10 ** 9
        for c in range(q):
            na = list(a_cnt); na[c] += 1
            nb = list(b_cnt); ndbl = False
            if last != -1 and not (dbl and c == last):
                nb[last * q + c] += 1; ndbl = (c == last)
            v = val(1 - turn, c, ndbl, tuple(na), tuple(nb), cur)
            best = max(best, v) if turn == 0 else min(best, v)
        return best
    return val(0, -1, False, (0,) * q, (0,) * (q * q), 0), val(1, -1, False, (0,) * q, (0,) * (q * q), 0)

for q, bs in [(2, [1, 2, 3, 4]), (3, [1, 2]), (4, [1, 2])]:
    for b in bs:
        va, vb = dp_1_2(q, b)
        assert va == 4 * b - 2 and 4 * b - 1 <= vb <= 4 * b

def sole_win_A_b_start(q, b, a):
    perms = list(itertools.permutations(range(q)))
    @lru_cache(maxsize=None)
    def win_A(turn, last, dbl, a_cnt, b_cnt):
        if last != -1:
            best_key = None
            for p in perms:
                inv = [0] * q
                for i, pi in enumerate(p): inv[pi] = i
                na = tuple(a_cnt[inv[i]] for i in range(q))
                nb = tuple(b_cnt[inv[u] * q + inv[v]] for u in range(q) for v in range(q))
                key = (p[last], na, nb)
                if best_key is None or key < best_key: best_key = key
            last, a_cnt, b_cnt = best_key
        if turn == 0:
            for c in range(q):
                ndbl = False; inc = None; b_hit = False
                if last != -1 and not (dbl and c == last):
                    idx = last * q + c
                    if b_cnt[idx] + 1 >= b: b_hit = True
                    inc = idx; ndbl = (c == last)
                if b_hit: continue
                if a_cnt[c] + 1 >= a: return True
                na = list(a_cnt); na[c] += 1; nb = list(b_cnt)
                if inc is not None: nb[inc] += 1
                if win_A(1, c, ndbl, tuple(na), tuple(nb)): return True
            return False
        else:
            for c in range(q):
                ndbl = False; inc = None; b_hit = False
                if last != -1 and not (dbl and c == last):
                    idx = last * q + c
                    if b_cnt[idx] + 1 >= b: b_hit = True
                    inc = idx; ndbl = (c == last)
                if b_hit: return False
                if a_cnt[c] + 1 >= a: continue
                na = list(a_cnt); na[c] += 1; nb = list(b_cnt)
                if inc is not None: nb[inc] += 1
                if not win_A(0, c, ndbl, tuple(na), tuple(nb)): return False
            return True
    return win_A(1, -1, False, (0,) * q, (0,) * (q * q))

expected_vb = {
    (2, 1): 3, (2, 2): 7, (2, 3): 11, (2, 4): 15,
    (3, 1): 3, (3, 2): 7, (3, 3): 11, (3, 4): 16, (3, 5): 20,
    (4, 1): 3, (4, 2): 7, (4, 3): 12,
}
for (q, b), exp in sorted(expected_vb.items()):
    vb_val = 4 * b if sole_win_A_b_start(q, b, 2 * b) else 4 * b - 1
    assert vb_val == exp

def nu_w(s, w):
    m = len(w); cnt = 0; i = 0
    while i <= len(s) - m:
        if s[i:i + m] == w: cnt += 1; i += m
        else: i += 1
    return cnt

# Exhaustive check of B's complement strategy y_t = 1 - x_t for q=2, b=1..8
for b in range(1, 9):
    worst_val = 0
    for xs in itertools.product((0, 1), repeat=2 * b):
        s = [0]
        for x in xs:
            s.append(x)
            s.append(1 - x)
        U = None
        for n in range(2, len(s) + 1):
            pref = s[:n]
            if max(nu_w(pref, bg) for bg in ([0, 0], [0, 1], [1, 0], [1, 1])) >= b:
                U = n; break
        assert U is not None and U <= 4 * b - 1
        f_prev = max(s[:U - 1].count(0), s[:U - 1].count(1))
        f_curr = max(s[:U].count(0), s[:U].count(1))
        worst_val = max(worst_val, f_prev + f_curr)
    assert worst_val == 4 * b - 1
print("  Companion (q,1,2) DP + B-complement strategy (b=1..8): PASSED")


# ==============================================================================
# 6. Companion check: F_k Sharp (3/2) Z_k Bound
# ==============================================================================
print("\n=== [6] Companion Check: F_k Bound ===")
def min_per(v):
    k = len(v)
    for d in range(1, k + 1):
        if all(v[i] == v[i + d] for i in range(k - d)):
            return d
    return k

for k in range(2, 9):
    Z_k = sum((k + min_per(w) - 1) // min_per(w) for w in itertools.product((0, 1), repeat=k))
    assert Z_k % 2 == 0
    assert sum(Fraction((k + min_per(w) - 1) // min_per(w)) * (1 + Fraction(sum(w), k))
               for w in itertools.product((0, 1), repeat=k)) == Fraction(3, 2) * Z_k
    if k <= 4:
        words = list(itertools.product((0, 1), repeat=k))
        max_ex = -10 ** 9
        for n in range(0, 12):
            for u in itertools.product((0, 1), repeat=n):
                M = max(nu_w(u, w) for w in words) if n >= k else 0
                ex = Fraction(n + sum(u)) - Fraction(3, 2) * Z_k * M
                if ex > max_ex: max_ex = ex
        assert max_ex == 2 * k - 2
print("  Companion F_k identity (k=2..8) & exhaustive n<=11 (k=2..4): PASSED")


# ==============================================================================
# 7. Lemma 2.1 capacities (G(2,1..6)) & companion BFS / LP checks
# ==============================================================================
print("\n=== [7] Lemma 2.1 Capacities & Companion BFS/LP Checks ===")
def dp_D_1(q, a):
    @lru_cache(maxsize=None)
    def dval(turn, cnts):
        if max(cnts) >= a: return 0
        best = 10 ** 9 if turn == 0 else -1
        for c in range(q):
            nc = list(cnts); nc[c] += 1; nc.sort()
            v = 1 + dval(1 - turn, tuple(nc))
            best = min(best, v) if turn == 0 else max(best, v)
        return best
    return dval(0, (0,) * q), dval(1, (0,) * q)

for q in (2, 3):
    for a in (1, 2, 3, 4):
        da, db = dp_D_1(q, a)
        assert da == 2 * a - 1 and db == (1 if a == 1 else 2 * a - 2)

# G(2, 1..6) and (G-closed) checks
G2_exact = [sum((k + 1 + min_per(w) - 1) // min_per(w) for w in itertools.product((0, 1), repeat=k)) for k in range(1, 7)]
assert G2_exact == [4, 10, 20, 40, 74, 148]
for k, Gv in enumerate(G2_exact, start=1):
    assert Gv <= 3 * (2 ** k)
for q in range(2, 5):
    for k in range(1, 5):
        Cqk = sum((k + min_per(w) - 1) // min_per(w) for w in itertools.product(range(q), repeat=k))
        Gqk = sum((k + 1 + min_per(w) - 1) // min_per(w) for w in itertools.product(range(q), repeat=k))
        D_bnd = 2 * (q ** k) + (k - 2) * (q ** ((k - 1) // 2 + 1) - q) // (q - 1)
        G_bnd = 2 * (q ** k) + (k - 1) * (q ** (k // 2 + 1) - q) // (q - 1)
        assert Cqk <= D_bnd and Gqk <= G_bnd
for q in range(3, 7):
    for k in range(2, 21):
        assert Fraction(k - 1, q - 1) * Fraction(1, q ** ((k + 1) // 2 - 1)) <= 1
for k in range(7, 31):
    assert Fraction(k - 1, 1) * Fraction(1, 2 ** ((k + 1) // 2 - 1)) <= 1

# Companion collision bound vs exact D_t(2, 3, a) for a=1..9
exact_D23 = {
    1: (3, 3), 2: (9, 8), 3: (15, 16), 4: (23, 22), 5: (31, 30),
    6: (37, 36), 7: (45, 44), 8: (52, 52), 9: (59, 59),
}
for a, (dA, dB) in exact_D23.items():
    for starter_B, d_exact in [(False, dA), (True, dB)]:
        for n in range(3 * a, 60):
            M = n - 2 * a
            nB = (M + 1) // 2 if starter_B else M // 2
            nA = M - nB
            lhs = sum(math.comb(nA, j) * (2 ** j) * math.comb(nB, a - j) for j in range(a + 1))
            if lhs < (2 ** (2 * (a - 1))):
                assert d_exact > n

# Companion prefix-parity lock replay up to 12 plies across binary patterns in (3,4),(4,5),(5,6)
def play_lock_check(m, w, c, starter_A=True, max_n=12):
    wm1 = w[:-1]
    def dfs(s, turn_A):
        assert nu_w(s, w + (c,)) >= nu_w(s, w) - 1
        if len(s) >= max_n:
            return
        if turn_A:
            for bit in (0, 1): dfs(s + (bit,), False)
        else:
            if len(s) >= m and s[-m:] == w: y = c
            elif len(s) >= m - 1 and s[-(m - 1):] == wm1: y = 1 - w[-1]
            else: y = 0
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

# Section 7 g=1 round-boundary BFS on P = 0^{m-1}11 vs w = 0^{m-1}1 for m=3..6 (A-starts & B-starts with opening 0/1)
bfs_counts = {}
bfs_counts_B = {}
for m in (3, 4, 5, 6):
    w = (0,) * (m - 1) + (1,)
    P = (0,) * (m - 1) + (1, 1)
    def run_g1_bfs(seeds):
        seen = set(seeds)
        q_bfs = collections.deque(seeds)
        max_round = max_mid = 0
        while q_bfs:
            suf, aw, ap, diff = q_bfs.popleft()
            max_round = max(max_round, diff)
            for x in (0, 1):
                ns1 = suf + (x,)
                naw1 = min(aw + 1, m); dw1 = 1 if (len(ns1) >= m and ns1[-m:] == w and naw1 == m) else 0
                if dw1: naw1 = 0
                nap1 = min(ap + 1, m + 1); dp1 = 1 if (len(ns1) >= m + 1 and ns1[-(m + 1):] == P and nap1 == m + 1) else 0
                if dp1: nap1 = 0
                diff1 = diff + dw1 - dp1
                max_mid = max(max_mid, diff1)
                y = 1 if (len(suf) >= m - 1 and suf[-(m - 1):] == (0,) * (m - 1) and x == 1) else 0
                ns2 = ns1 + (y,)
                naw2 = min(naw1 + 1, m); dw2 = 1 if (len(ns2) >= m and ns2[-m:] == w and naw2 == m) else 0
                if dw2: naw2 = 0
                nap2 = min(nap1 + 1, m + 1); dp2 = 1 if (len(ns2) >= m + 1 and ns2[-(m + 1):] == P and nap2 == m + 1) else 0
                if dp2: nap2 = 0
                nxt = (ns2[-m:], naw2, nap2, diff1 + dw2 - dp2)
                if nxt not in seen:
                    seen.add(nxt); q_bfs.append(nxt)
        assert max_round == 0 and max_mid == 1
        return len(seen)
    bfs_counts[m] = run_g1_bfs([((), m, m + 1, 0)])
    bfs_counts_B[m] = run_g1_bfs([((0,), m, m + 1, 0), ((1,), m, m + 1, 0)])
assert bfs_counts == {3: 8, 4: 14, 5: 18, 6: 30}
assert bfs_counts_B == {3: 9, 4: 17, 5: 21, 6: 37}

# Section 7 g=2 BFS counterexample: nu_w - nu_{0^m 11} grows unboundedly under g=1 reply
for m in range(3, 7):
    w = (0,) * (m - 1) + (1,)
    P = (0,) * m + (1, 1)
    init = ((), m, m + 2, 0)
    seen = {init}; qd = collections.deque([init]); max_diff = 0
    def step_g2(st, bit):
        suf, aw, ap, diff = st; ns = suf + (bit,)
        naw = min(aw + 1, m); dw = 1 if (len(ns) >= m and ns[-m:] == w and naw == m) else 0
        if dw: naw = 0
        nap = min(ap + 1, m + 2); dp = 1 if (len(ns) >= m + 2 and ns[-(m + 2):] == P and nap == m + 2) else 0
        if dp: nap = 0
        return (ns[-(m + 1):], naw, nap, diff + dw - dp)
    while qd:
        st = qd.popleft(); max_diff = max(max_diff, st[3])
        if max_diff >= 5: break
        for x in (0, 1):
            s1 = step_g2(st, x)
            y = 1 if (len(s1[0]) >= m and s1[0][-m:] == w) else 0
            s2 = step_g2(s1, y)
            if s2 not in seen and -2 <= s2[3] <= 5:
                seen.add(s2); qd.append(s2)
    assert max_diff >= 5

# Section 7 g=2 LP rates for P = 0^m 11 against {0^m, 0^{m-1}1} under p_A = 1/2 (m=3..8)
# Note: uses float HiGHS LP feasibility within numerical tolerance (-1e-9 / +-1e-6..1e-7 bracket) around exact al_exp.
for m in range(3, 9):
    w0 = (0,) * m; w1 = (0,) * (m - 1) + (1,); P = (0,) * m + (1, 1)
    init = ((), m, m, m + 2)
    st_map = {init: 0}; q_bfs = collections.deque([init]); trans = []
    while q_bfs:
        suf, a0, a1, ap = q_bfs.popleft()
        row = []
        for bit in (0, 1):
            ns = suf + (bit,)
            na0 = min(a0 + 1, m); i0 = 1 if (len(ns) >= m and ns[-m:] == w0 and na0 == m) else 0
            if i0: na0 = 0
            na1 = min(a1 + 1, m); i1 = 1 if (len(ns) >= m and ns[-m:] == w1 and na1 == m) else 0
            if i1: na1 = 0
            nap = min(ap + 1, m + 2); ip = 1 if (len(ns) >= m + 2 and ns[-(m + 2):] == P and nap == m + 2) else 0
            if ip: nap = 0
            nst = (ns[-(m + 1):], na0, na1, nap)
            if nst not in st_map:
                st_map[nst] = len(st_map); q_bfs.append(nst)
            row.append((st_map[nst], i0, i1, ip))
        trans.append(row)
    nS = len(st_map)
    al_exp = 1.0 + 1.0 / (2 ** (m // 2 + 1) - 1)
    def feasible(al):
        nv = 2 + 2 * nS + 1
        rows, cols, vals, rhs = [], [], [], []
        r = 0
        for s in range(nS):
            for x in (0, 1):
                s1, i0_1, i1_1, ip_1 = trans[s][x]
                for y in (0, 1):
                    s2, i0_2, i1_2, ip_2 = trans[s1][y]
                    rows.append(r); cols.append(0); vals.append(-(i0_1 + i0_2))
                    rows.append(r); cols.append(1); vals.append(-(i1_1 + i1_2))
                    rows.append(r); cols.append(2 + 2 * s + x); vals.append(-1.0)
                    rows.append(r); cols.append(2 + 2 * s2); vals.append(0.5)
                    rows.append(r); cols.append(2 + 2 * s2 + 1); vals.append(0.5)
                    rows.append(r); cols.append(nv - 1); vals.append(1.0)
                    rhs.append(-al * (ip_1 + ip_2))
                    r += 1
        c = np.zeros(nv); c[-1] = -1.0
        A = coo_matrix((vals, (rows, cols)), shape=(r, nv)).tocsc()
        Aeq = lil_matrix((2, nv)); Aeq[0, 0] = 1.0; Aeq[0, 1] = 1.0; Aeq[1, 2] = 1.0
        res = linprog(c, A_ub=A, b_ub=np.array(rhs), A_eq=Aeq.tocsc(), b_eq=np.array([1.0, 0.0]),
                      bounds=[(0, 1), (0, 1)] + [(-20, 20)] * (2 * nS) + [(-1, 1)], method="highs")
        return res.success and res.x[-1] >= -1e-9
    assert feasible(al_exp - 1e-7) and not feasible(al_exp + 1e-6)

# Section 7 (2,5,6) best56_dict saddle & single-key boundary-tweak check
# Note: eval_56_pattern checks individual target patterns under float HiGHS LP.
best56_base = {
    "0": 0.5, "00": 0.5, "01": 0.5, "000": 0.5, "001": 0.5, "010": 0.5, "011": 0.5,
    "0000": 0.3181, "0001": 0.4287, "0010": 0.4802, "0011": 0.5224,
    "0100": 0.4859, "0101": 0.3712, "0110": 0.3864, "0111": 0.4670,
    "00000": 0.3181, "00001": 0.4287, "00010": 0.4802, "00011": 0.5224,
    "00100": 0.4859, "00101": 0.3712, "00110": 0.3864, "00111": 0.4670,
    "01000": 0.5330, "01001": 0.6136, "01010": 0.6288, "01011": 0.5141,
    "01100": 0.4776, "01101": 0.5198, "01110": 0.5713, "01111": 0.6819,
}
assert min(best56_base.values()) == 0.3181 and max(best56_base.values()) == 0.6819

def eval_56_pattern(P_int, overrides=None):
    d = dict(best56_base)
    if overrides:
        d.update(overrides)
    def p56(suf):
        if not suf: return 0.5
        s = "".join(map(str, suf[-5:]))
        if s in d: return d[s]
        return 1.0 - d["".join("1" if ch == "0" else "0" for ch in s)]
    P_bits = tuple((P_int >> (5 - i)) & 1 for i in range(6))
    init = ((), (5,) * 32, 6)
    st = {init: 0}; qd = collections.deque([init]); tr = []
    while qd:
        suf, am, ap = qd.popleft(); row = []
        for bit in (0, 1):
            ns = suf + (bit,)
            nam = [min(a + 1, 5) for a in am]; im = None
            if len(ns) >= 5:
                w = sum(b << (4 - i) for i, b in enumerate(ns[-5:]))
                if nam[w] == 5: nam[w] = 0; im = w
            nap = min(ap + 1, 6); il = 0
            if len(ns) >= 6 and ns[-6:] == P_bits and nap == 6: nap = 0; il = 1
            nst = (ns[-5:], tuple(nam), nap)
            if nst not in st: st[nst] = len(st); qd.append(nst)
            row.append((st[nst], im, il))
        tr.append(row)
    rev = [None] * len(st)
    for k_st, v_st in st.items(): rev[v_st] = k_st
    nS = len(st); nA = 32; nM = 2 * nS; n_vars = nA + 1 + nM; n_rows = 4 * nS
    rows, cols, vals = [], [], []; row = 0
    for s in range(nS):
        for x in (0, 1):
            s1, im1, il1 = tr[s][x]
            for y in (0, 1):
                s2, im2, il2 = tr[s1][y]
                p_s2 = p56(rev[s2][0])
                if im1 is not None: rows.append(row); cols.append(im1); vals.append(-1.0)
                if im2 is not None: rows.append(row); cols.append(im2); vals.append(-1.0)
                if il1 + il2: rows.append(row); cols.append(nA); vals.append(float(il1 + il2))
                rows.append(row); cols.append(nA + 1 + 2 * s + x); vals.append(-1.0)
                rows.append(row); cols.append(nA + 1 + 2 * s2); vals.append(1.0 - p_s2)
                rows.append(row); cols.append(nA + 1 + 2 * s2 + 1); vals.append(p_s2)
                row += 1
    A_eq = lil_matrix((2, n_vars))
    for w in range(nA): A_eq[0, w] = 1.0
    A_eq[1, nA + 1] = 1.0
    res = linprog(np.array([0.0] * nA + [-1.0] + [0.0] * nM),
                  A_ub=coo_matrix((vals, (rows, cols)), shape=(n_rows, n_vars)).tocsc(),
                  b_ub=np.zeros(n_rows), A_eq=A_eq.tocsc(), b_eq=np.array([1.0, 0.0]),
                  bounds=[(0, 1)] * nA + [(0, 5)] + [(None, None)] * nM, method="highs")
    assert res.success
    return res.x[nA]

tied_56 = [f"{P_int:06b}" for P_int in range(32) if eval_56_pattern(P_int) <= 1.0 + 1e-6]
assert tied_56 == ["001111", "011000", "011001"]
assert abs(eval_56_pattern(0b001111, {"01100": 1.0}) - 1.341491) < 1e-5
assert abs(eval_56_pattern(0b011000, {"01001": 0.0}) - 1.192514) < 1e-5
assert abs(eval_56_pattern(0b011001, {"01001": 0.0}) - 1.304227) < 1e-5

print(f"  Lemma 2.1 G(2,1..6)={G2_exact}, capacity bounds, & companion BFS/LP checks: PASSED")
print(f"\nALL VERIFICATION CHECKS PASSED IN {time.time() - t_start:.2f}s WITH EXIT CODE 0.")
