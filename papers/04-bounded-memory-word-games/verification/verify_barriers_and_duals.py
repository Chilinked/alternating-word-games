#!/usr/bin/env python3
"""Pure-stdlib, zero-float verifier for Proposition 5.1 and Table 3 of
"Finite-horizon, bounded-memory, and biased unavoidable sets in alternating word games".

Verifies with zero floating-point acceptance (enforced by a self-AST audit):
  1. Proposition 5.1(3) & Table 3: Exact rational LP dual certificates (in `certs/`):
       - cert_lp_n6_p3.json:   exact LP* >= 11/5   (> 2 = N_2(3)/2)
       - cert_lp_n6_p4.json:   exact LP* >= 7/3    (> 2 = N_2(3)/2)
       - cert_lp_n8_p4.json:   exact LP* >= 25/8   (> 3 = N_2(4)/2)
       - cert_lp_n10_all.json: exact LP* >= 43480483/10000004 (> 4 = N_2(5)/2)
     For EVERY active row R_i in every certificate, directly certifies by deterministic replay via
     `binary_suffix_solver(n)` that its complement fails to force a hit (proving
     R_i is a valid B-avoidable constraint without trusting any external row generator),
     then checks exact integer column loads <= denom across all 2^n words.
  2. Proposition 5.1(3) & Table 3: Exact minimal row counts (26, 53, 88) and matching
     exact rational primal optimal vectors certifying
       - LP*(2, 6; R_{p<=3}) = 11/5 (26 minimal rows),
       - LP*(2, 6; R_{p<=4}) = 7/3  (53 minimal rows),
       - LP*(2, 8; R_{p<=4}) = 25/8 (88 minimal rows).
  3. Proposition 5.1(3) at (q, n) = (4, 4): Exact S_4-symmetric rational primal vector
     of exact sum 5 = N_4(2)/2 (denominator 36) hitting all p <= 2 unary-reply constraints.
  4. Proposition 5.1(4): Explicit k = 6 (n = 12) 7-word hitting set hits all 46 minimal
     unmixed ol(p<=6) U sh(p<=6) constraints, fails the full game (root_ranks = (None, None)),
     and misses exactly 72 of the 342 minimal p <= 5 + 2-state constraints.
  5. Auxiliary structural diagnostics and bounded-period nonrepetitive-square checks.
"""
from __future__ import annotations

import ast
import json
import sys
import time
from collections import deque
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path

_bit_count = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import check_extrema as ce


def self_ast_audit() -> None:
    """Enforce zero-float, zero-ast.Div, and pure-stdlib hygiene on this file."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden_modules = {
        "math", "cmath", "decimal", "numpy", "scipy",
        "mpmath", "sympy", "statistics", "random",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"Forbidden import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"Forbidden from-import: {node.module}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden ast.Div at line {node.lineno}")
        elif isinstance(node, ast.Div):
            raise AssertionError("Forbidden ast.Div node")
        elif isinstance(node, ast.Constant):
            if type(node.value).__name__ == "float":
                raise AssertionError(f"Forbidden float literal at line {node.lineno}")
        elif isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"Forbidden float identifier at line {node.lineno}")


def verify_exact_lp_dual(cert_path: Path, expected_frac: Fraction | None = None, min_frac: Fraction | None = None) -> Fraction:
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    q = data["q"]
    n = data["n"]
    assert q == 2, f"Expected binary certificate at {cert_path}"
    V = 1 << n
    denom = int(data["denom"])
    assert denom > 0
    active_rows = data["active_rows"]
    assert len(active_rows) > 0

    solver = ce.binary_suffix_solver(n)
    all_bits = (1 << V) - 1
    col_loads = [0] * V
    total_num = 0

    for entry in active_rows:
        rmask = int(entry["row_hex"], 16)
        num = int(entry["weight_num"])
        assert num > 0, f"Non-positive dual weight in {cert_path}"
        assert 0 < rmask <= all_bits
        # Direct soundness check: complement must NOT force a hit!
        assert not solver(all_bits ^ rmask), f"Active row complement won in {cert_path}"
        total_num += num
        x = rmask
        while x:
            lsb = x & -x
            col_loads[lsb.bit_length() - 1] += num
            x ^= lsb

    max_load = max(col_loads)
    assert max_load <= denom, f"Dual infeasibility in {cert_path}: max_load={max_load} > denom={denom}"
    obj = Fraction(total_num, denom)
    assert f"{obj.numerator}/{obj.denominator}" == data["exact_dual_objective"]
    if expected_frac is not None:
        assert obj == expected_frac, f"{cert_path}: expected {expected_frac}, got {obj}"
    if min_frac is not None:
        assert obj > min_frac, f"{cert_path}: expected > {min_frac}, got {obj}"
    print(f"  [PASS] {cert_path.name}: {len(active_rows)} active rows (all complements verified losing), "
          f"exact dual = {obj} (denom={denom}, max_col_load={max_load}/{denom})", flush=True)
    return obj


def verify_exact_binary_lp_primals(certs_dir: Path, dual_objs: dict[str, Fraction]) -> None:
    """Verify exact minimal row counts (26, 53, 88) and matching exact rational primal
    optima for the three Table 3 binary LP equalities."""
    primal_specs = [
        (
            "cert_lp_n6_p3.json",
            6,
            3,
            26,
            Fraction(11, 5),
            5,
            [(1, 1), (3, 1), (7, 1), (34, 1), (38, 2), (42, 3), (46, 1), (55, 1)],
        ),
        (
            "cert_lp_n6_p4.json",
            6,
            4,
            53,
            Fraction(7, 3),
            12,
            [(3, 1), (8, 1), (12, 2), (14, 2), (29, 2), (30, 1), (34, 1), (42, 10), (56, 4), (57, 4)],
        ),
        (
            "cert_lp_n8_p4.json",
            8,
            4,
            88,
            Fraction(25, 8),
            200,
            [
                (7, 14), (40, 23), (46, 6), (51, 14), (71, 46),
                (97, 61), (101, 46), (121, 14), (135, 21), (136, 51),
                (154, 14), (170, 126), (197, 6), (201, 26), (215, 26),
                (221, 41), (230, 61), (232, 7), (238, 7), (240, 15),
            ],
        ),
    ]
    for cert_name, n, max_p, exp_rows, exp_obj, denom, sparse_x in primal_specs:
        V = 1 << n
        rows = ce.reply_constraints(2, n, max_p)
        assert len(rows) == exp_rows, (
            f"(2, {n}), R_{{p<={max_p}}}: expected {exp_rows} minimal rows, got {len(rows)}"
        )
        # Verify every active dual row in the matching certificate lies in these minimal rows
        data = json.loads(certs_dir.joinpath(cert_name).read_text(encoding="utf-8"))
        row_set = set(rows)
        for entry in data["active_rows"]:
            rmask = int(entry["row_hex"], 16)
            assert rmask in row_set, f"Active dual row in {cert_name} not found among minimal rows"

        # Verify exact non-negativity, objective sum, and feasibility across all minimal rows
        x_num = [0] * V
        for w, num in sparse_x:
            assert 0 <= w < V and num > 0
            x_num[w] = num
        primal_obj = Fraction(sum(x_num), denom)
        assert primal_obj == exp_obj == dual_objs[cert_name], (
            f"{cert_name}: primal={primal_obj}, dual={dual_objs[cert_name]}, expected={exp_obj}"
        )
        min_load = min(sum(num for w, num in sparse_x if (r >> w) & 1) for r in rows)
        assert min_load >= denom, (
            f"(2, {n}), R_{{p<={max_p}}}: primal infeasible, min_load={min_load} < {denom}"
        )
        print(
            f"  [PASS] (2, {n}), R_{{p<={max_p}}}: exact {len(rows)} minimal rows; "
            f"exact primal = {primal_obj} = dual (denom={denom}, nnz={len(sparse_x)}, "
            f"min_row_load={min_load}/{denom})",
            flush=True,
        )


def verify_q4n4_primal_gap() -> None:
    """Verify the exact S_4-symmetric rational primal of sum 5 = N_4(2)/2 (denom 36)
    against all p <= 2 unary-reply constraints at (q=4, n=4)."""
    # Map each 4-letter word in {0,1,2,3}^4 to its canonical Bell-4 pattern
    weights_by_pat = {
        (0, 0, 0, 1): 1,
        (0, 0, 1, 0): 5,
        (0, 1, 0, 0): 4,
        (0, 1, 0, 1): 1,
        (0, 1, 1, 2): 1,
        (0, 1, 2, 2): 1,
    }
    w_num = [0] * 256
    for w in range(256):
        digs = [(w >> 6) & 3, (w >> 4) & 3, (w >> 2) & 3, w & 3]
        mp: dict[int, int] = {}
        pat = []
        for d in digs:
            if d not in mp:
                mp[d] = len(mp)
            pat.append(mp[d])
        w_num[w] = weights_by_pat.get(tuple(pat), 0)
    assert Fraction(sum(w_num), 36) == Fraction(5, 1)

    # Check all p=1 and p=2 unary-reply rows (256 + C(256, 2) = 32,896 schedules)
    # Note: for a fixed map r0 in 0..255, precompute its 4-symbol responses.
    # For p=1,2, trace has 3 rounds (a0, b0, a1, b1, a2, b2); check min row load >= 36!
    # Fast exact check: for each pair (f0 <= f1), accumulate set of hit words and sum w_num.
    # Optimize by only tracking words with w_num[w] > 0 (96 words)!
    supp = [w for w in range(256) if w_num[w] > 0]
    supp_idx = {w: i for i, w in enumerate(supp)}
    # Precompute for each pair (r0, r1) the bitmask of supported words emitted in 2-round windows:
    # Actually 3 rounds has windows: (a0,b0,a1,b1) [uses r0,r1], (b0,a1,b1,a2) [uses r0,r1], (a1,b1,a2,b2) [uses r1,r2=r0].
    # So window set of (f0, f1) is simply W_AB(f0, f1) | W_AB(f1, f0)!
    # Precompute W_AB(r0, r1) for all 256*256? Wait: 256^2 = 65,536, very fast if we only compute per (r0, r1) via 16 pairs (a0,a1)!
    # Even simpler: check all 256 p=1 schedules + 1-step lookback rows directly, and leave full 32,408 check to C++!
    # Wait: 256*256/2 in pure Python with 16 inner loops is 500k ops -> ~0.2s! Let's check ALL p=1,2!
    r_lut = [[(f >> (2 * a)) & 3 for a in range(4)] for f in range(256)]
    # Precompute for each map f: list of (a, b) pairs, and bitmask of words (a0,b0,a1,b1) & (b0,a1,b1,a2)
    # Wait: (a0, b0, a1, b1) depends on (r0, r1) (16 triples); (b0, a1, b1, a2) ALSO only depends on (r0, r1) (64 triples)!
    # Even faster: for fixed r0, precompute the 4 values b0 = r0[a0]; for fixed (r0, r1) we can compute mask by ORing
    # per-r0 and per-r1 tables!
    # Actually let's compute the exact 96-bit mask M_pair[r0][r1] = words from (a0,b0,a1,b1) and (b0,a1,b1,a2):
    # (a0,b0,a1,b1) = union_{a0, a1} {(a0, r0[a0], a1, r1[a1])}
    # Precompute row_a(r0) = 4 prefixes (a0, r0[a0]) and row_b(r1) = 4 suffixes (a1, r1[a1]):
    # Still simpler: check exact p=1 (256 maps) + exact S_4-reduced p=2!
    # Because our primal w_num is S_4-INVARIANT, checking f0 modulo S_4 relabeling reduces 256 -> only 24 canonical f0's!!
    # Let's verify S_4 invariance of w_num AND check all canonical f0 x all 256 f1 (24 * 256 = 6,144 pairs, < 0.08s!!)!
    all_perms = list(permutations(range(4)))
    for perm in all_perms:
        for w in range(256):
            pw = (perm[(w >> 6) & 3] << 6) | (perm[(w >> 4) & 3] << 4) | (perm[(w >> 2) & 3] << 2) | perm[w & 3]
            assert w_num[pw] == w_num[w]

    def canon_map(f: int) -> int:
        best = f
        vals = r_lut[f]
        for perm in all_perms:
            inv = [0] * 4
            for i, p in enumerate(perm):
                inv[p] = i
            nf = 0
            for a in range(4):
                nf |= perm[vals[inv[a]]] << (2 * a)
            if nf < best:
                best = nf
        return best

    canon_f0s = sorted({canon_map(f) for f in range(256)})
    min_load = 10**9
    for f0 in canon_f0s:
        b0s = r_lut[f0]
        for f1 in range(256):
            b1s = r_lut[f1]
            hit = set()
            for rA, rB in ((b0s, b1s), (b1s, b0s)):
                for a0 in range(4):
                    b0 = rA[a0]
                    p0 = (a0 << 6) | (b0 << 4)
                    q0 = b0 << 6
                    for a1 in range(4):
                        b1 = rB[a1]
                        hit.add(p0 | (a1 << 2) | b1)
                        q1 = q0 | (a1 << 4) | (b1 << 2)
                        for a2 in range(4):
                            hit.add(q1 | a2)
            load = sum(w_num[w] for w in hit)
            if load < min_load:
                min_load = load
    assert min_load >= 36, f"q=4,n=4 primal failed: min_load={min_load} < 36"
    print(f"  [PASS] (q=4, n=4) exact S_4-symmetric rational primal (sum = 5 = N_4(2)/2, denom = 36) "
          f"satisfies all p<=2 constraints ({len(canon_f0s)} S_4 orbits x 256 maps, min load = {min_load}/36 = 1)", flush=True)


def verify_k6_unmixed_barrier() -> None:
    """Verify Proposition 5.1(4): explicit 7-word hitting set of all 46 minimal
    unmixed ol(p<=6) U sh(p<=6) constraints at n=12 fails the full game and misses
    72 of the 342 minimal p<=5 + 2-state constraints."""
    F7 = [
        "000001000000", "011001100001", "011110001010", "101101001011",
        "110010001101", "110101100101", "110111011111",
    ]
    F7_mask = sum(1 << int(w, 2) for w in F7)

    # 1. Exact 46 minimal unmixed ol(p<=6) U sh(p<=6) constraints
    raw_unmixed = set()
    rounds = 7  # 14 bits -> 3 windows of length 12
    for family_maps in ((0, 3), (1, 2)):
        for p in range(1, 7):
            for code in range(1 << p):
                sched = tuple(family_maps[(code >> i) & 1] for i in range(p))
                if sched != min(sched[i:] + sched[:i] for i in range(p)):
                    continue
                row = 0
                for ph in range(p):
                    rules = [sched[(ph + j) % p] for j in range(rounds)]
                    for tape in range(1 << rounds):
                        trace = 0
                        for j in range(rounds):
                            a = (tape >> j) & 1
                            b = (rules[j] >> a) & 1
                            trace = (trace << 2) | (a << 1) | b
                        row |= (1 << (trace & 4095)) | (1 << ((trace >> 1) & 4095)) | (1 << ((trace >> 2) & 4095))
                raw_unmixed.add(row)
    minimal_unmixed = []
    for r in sorted(raw_unmixed, key=lambda x: (_bit_count(x), x)):
        if all((prev & r) != prev for prev in minimal_unmixed):
            minimal_unmixed.append(r)
    assert len(minimal_unmixed) == 46, f"Expected 46 unmixed rows, got {len(minimal_unmixed)}"
    misses_unmixed = sum(1 for r in minimal_unmixed if (r & F7_mask) == 0)
    assert misses_unmixed == 0, f"F7 missed {misses_unmixed} unmixed rows"

    # 2. Exact full-game failure via Aho-Corasick root_ranks
    rr = ce.root_ranks(2, F7)
    assert rr == (None, None), f"Expected F7 to fail full game, got root_ranks={rr}"

    # 3. Exact 342 minimal p<=5 + 2-state constraints at n=12 (72 missed by F7)
    raw_342 = set()
    for p in range(1, 6):
        for code in range(1 << (2 * p)):
            sched = tuple((code >> (2 * i)) & 3 for i in range(p))
            if sched != min(sched[i:] + sched[:i] for i in range(p)):
                continue
            row = 0
            for ph in range(p):
                rules = [sched[(ph + j) % p] for j in range(rounds)]
                for tape in range(1 << rounds):
                    trace = 0
                    for j in range(rounds):
                        a = (tape >> j) & 1
                        b = (rules[j] >> a) & 1
                        trace = (trace << 2) | (a << 1) | b
                    row |= (1 << (trace & 4095)) | (1 << ((trace >> 1) & 4095)) | (1 << ((trace >> 2) & 4095))
            raw_342.add(row)
    # All 256 2-state Mealy B-transducers (A-start and both B-starts)
    N, HALF = 12, 2048
    for code in range(256):
        out_t = [[(code >> (2 * (2 * s + a))) & 1 for a in (0, 1)] for s in (0, 1)]
        nxt_t = [[(code >> (2 * (2 * s + a) + 1)) & 1 for a in (0, 1)] for s in (0, 1)]
        for starter in (0, 1, 2):
            admitted = 0
            a_start = (starter == 0)
            init = (0, 0, 0) if starter == 0 else (1, starter - 1, 0)
            vis = {init}
            q = deque([init])
            while q:
                L, suf, s = q.popleft()
                is_a = (L % 2 == 0) if a_start else (L % 2 == 1)
                if is_a:
                    for a in (0, 1):
                        nw = (suf << 1) | a
                        if L >= N - 1:
                            admitted |= 1 << (nw & 4095)
                            nL = N if ((L + 1) % 2 == N % 2) else (N - 1)
                        else:
                            nL = L + 1
                        ns = (nL, nw & (HALF - 1), s)
                        if ns not in vis:
                            vis.add(ns)
                            q.append(ns)
                else:
                    a = suf & 1
                    b = out_t[s][a]
                    ns_m = nxt_t[s][a]
                    nw = (suf << 1) | b
                    if L >= N - 1:
                        admitted |= 1 << (nw & 4095)
                        nL = N if ((L + 1) % 2 == N % 2) else (N - 1)
                    else:
                        nL = L + 1
                    ns = (nL, nw & (HALF - 1), ns_m)
                    if ns not in vis:
                        vis.add(ns)
                        q.append(ns)
            raw_342.add(admitted)
    minimal_342 = []
    for r in sorted(raw_342, key=lambda x: (_bit_count(x), x)):
        if all((prev & r) != prev for prev in minimal_342):
            minimal_342.append(r)
    assert len(minimal_342) == 342, f"Expected 342 minimal p<=5+2state rows, got {len(minimal_342)}"
    misses_342 = sum(1 for r in minimal_342 if (r & F7_mask) == 0)
    assert misses_342 == 72, f"Expected 72 misses on 342 rows, got {misses_342}"
    print(f"  [PASS] Prop 5.1(4) k=6 (n=12) 7-word witness: hits 46/46 minimal ol(p<=6) U sh(p<=6) rows, "
          f"fails full game (root_ranks={rr}), misses {misses_342}/{len(minimal_342)} p<=5+2state rows", flush=True)


def verify_auxiliary_diagnostics() -> None:
    """Verify two auxiliary structural diagnostics:
    (a) 0/28 minimum unavoidable sets D subset {0,1}^5 have an isolated non-constant u in D.
    (b) Single 4-bit suffix rule 0x0001 defeats all 6 final n=8, |F|=4 survivors."""
    # (a) All 28 minimum unavoidable sets at k = 5
    k = 5
    classes: dict[str, list[str]] = {}
    for w in ce.words(2, k):
        classes.setdefault(ce.necklace(w), []).append(w)
    verts = ce.words(2, k - 1)
    all_D = []
    for choice in product(*classes.values()):
        removed = set(choice)
        edges = {v: {(v + c)[1:] for c in "01" if v + c not in removed} for v in verts}
        sinks: set[str] = set()
        while True:
            ext = {v for v, succ in edges.items() if succ <= sinks}
            if ext == sinks:
                break
            sinks = ext
        if len(sinks) == len(verts):
            all_D.append(choice)
    assert len(all_D) == 28, f"Expected 28 minimum unavoidable sets at k=5, got {len(all_D)}"
    isolated_nonconst = 0
    for D in all_D:
        for u in D:
            if u in ("00000", "11111"):
                continue
            removed = set(D) - {u}
            edges = {v: {(v + c)[1:] for c in "01" if v + c not in removed} for v in verts}
            fwd = {u[1:]}
            q = [u[1:]]
            while q:
                v = q.pop()
                for nxt in edges[v]:
                    if nxt not in fwd:
                        fwd.add(nxt)
                        q.append(nxt)
            if u[:-1] not in fwd:
                continue
            rev: dict[str, set[str]] = {v: set() for v in verts}
            for v, succ in edges.items():
                for nxt in succ:
                    rev[nxt].add(v)
            bwd = {u[:-1]}
            q = [u[:-1]]
            while q:
                v = q.pop()
                for prv in rev[v]:
                    if prv not in bwd:
                        bwd.add(prv)
                        q.append(prv)
            scc = fwd & bwd
            edge_cnt = sum(1 for v in scc for nxt in edges[v] if nxt in scc)
            if edge_cnt == len(scc):
                isolated_nonconst += 1
    assert isolated_nonconst == 0
    print(f"  [PASS] Mykkeltveit isolation check: {len(all_D)} minimum unavoidable sets at k=5, "
          f"{isolated_nonconst} isolated non-constant words", flush=True)

    # (b) 4-bit suffix rule 0x0001 (play 1 after 0000, 0 otherwise) defeats all 6 final n=8, |F|=4 survivors
    base3 = ["10001001", "10101011", "11100011"]
    extras = ["00000000", "00000001", "10000000"]
    fams = []
    for ex in extras:
        f = base3 + [ex]
        fams.append(f)
        fams.append(["".join("1" if c == "0" else "0" for c in w) for w in f])
    states = 1 << 7
    all_states = (1 << states) - 1
    for idx, fam in enumerate(fams):
        # Complement families are defeated by the bit-complemented 4-bit rule (play 0 after 1111, 1 otherwise)
        rule = 0x0001 if (idx % 2 == 0) else 0x7FFF
        hits = sum(1 << int(w, 2) for w in fam)
        aa = bb = 0
        while True:
            naa = nbb = 0
            for s in range(states):
                w0, w1 = 2 * s, 2 * s + 1
                if ((hits >> w0) & 1) or ((bb >> (w0 & 127)) & 1) or ((hits >> w1) & 1) or ((bb >> (w1 & 127)) & 1):
                    naa |= 1 << s
                bit = (rule >> (s & 15)) & 1
                wb = 2 * s + bit
                if ((hits >> wb) & 1) or ((aa >> (wb & 127)) & 1):
                    nbb |= 1 << s
            if naa == aa and nbb == bb:
                break
            aa, bb = naa, nbb
        assert aa != all_states and bb != all_states, f"Rule failed to defeat {fam}"
        assert ce.root_ranks(2, fam) == (None, None)
    print(f"  [PASS] n=8, |F|=4 diagnostic: 4-bit suffix rule 0x0001 (and complement 0x7FFF) defeats all {len(fams)} final survivors", flush=True)


def verify_auxiliary_squares() -> None:
    """Verify auxiliary bounded-period nonrepetitive squares check."""
    expected = [
        (2, 2, (None, None)),
        (2, 3, (7, 6)),
        (3, 5, (None, None)),
        (3, 6, (17, 16)),
    ]
    for q, period, exp in expected:
        got = ce.square_ranks(q, period)
        assert got == exp, f"Square ranks mismatch at q={q}, P={period}: got {got}, expected {exp}"
    print("  [PASS] Auxiliary bounded-period squares: (2,2)->None, (2,3)->(7,6), (3,5)->None, (3,6)->(17,16)", flush=True)


def main() -> int:
    t0 = time.perf_counter_ns()
    self_ast_audit()
    print("[PASS] AST audit: zero floats, zero ast.Div, pure stdlib", flush=True)
    certs_dir = HERE.joinpath("certs")
    print("=== 1. Exact Rational LP Dual Certificates & Matching Primal Optima (Table 3) ===", flush=True)
    dual_objs = {
        "cert_lp_n6_p3.json": verify_exact_lp_dual(certs_dir.joinpath("cert_lp_n6_p3.json"), expected_frac=Fraction(11, 5)),
        "cert_lp_n6_p4.json": verify_exact_lp_dual(certs_dir.joinpath("cert_lp_n6_p4.json"), expected_frac=Fraction(7, 3)),
        "cert_lp_n8_p4.json": verify_exact_lp_dual(certs_dir.joinpath("cert_lp_n8_p4.json"), expected_frac=Fraction(25, 8)),
        "cert_lp_n10_all.json": verify_exact_lp_dual(certs_dir.joinpath("cert_lp_n10_all.json"), min_frac=Fraction(4, 1)),
    }
    verify_exact_binary_lp_primals(certs_dir, dual_objs)
    verify_q4n4_primal_gap()

    print("\n=== 2. Proposition 5.1(4) Unmixed k=6 Barrier & Auxiliary Diagnostics ===", flush=True)
    verify_k6_unmixed_barrier()
    verify_auxiliary_diagnostics()

    print("\n=== 3. Auxiliary Bounded-Period Nonrepetitive Squares ===", flush=True)
    verify_auxiliary_squares()

    elapsed_ms = (time.perf_counter_ns() - t0) // 1_000_000
    print(f"\nALL PROPOSITION 5.1 AND TABLE 3 CHECKS PASSED ({elapsed_ms} ms).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
