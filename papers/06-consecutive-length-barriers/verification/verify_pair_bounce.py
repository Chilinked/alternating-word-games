#!/usr/bin/env python3
"""Zero-float exact verification of the unified all-alphabet odd-m 5/3 ceiling
via 1-bit pair-bounce capped copy-last (Theorem 3.5). Pure Python 3 stdlib."""
import itertools
import time
from fractions import Fraction

def greedy_counts(S: tuple[int, ...], length: int) -> dict[tuple[int, ...], int]:
    n = len(S)
    res: dict[tuple[int, ...], tuple[int, int]] = {}
    for i in range(n - length + 1):
        w = S[i : i + length]
        prev = res.get(w)
        if prev is None:
            res[w] = (1, i)
        else:
            cnt, last = prev
            if i >= last + length:
                res[w] = (cnt + 1, i)
    return {w: c for w, (c, _) in res.items()}


def max_greedy_count(S: tuple[int, ...] | list[int], length: int) -> int:
    n = len(S)
    if n < length:
        return 0
    T = tuple(S)
    res: dict[tuple[int, ...], tuple[int, int]] = {}
    best = 0
    for i in range(n - length + 1):
        w = T[i : i + length]
        prev = res.get(w)
        if prev is None:
            res[w] = (1, i)
            if 1 > best:
                best = 1
        else:
            cnt, last = prev
            if i >= last + length:
                nc = cnt + 1
                res[w] = (nc, i)
                if nc > best:
                    best = nc
    return best


def floor_frac(x: Fraction) -> int:
    return x.numerator // x.denominator


def run_pair_bounce(q: int, m: int, starter: str, A_moves: list[int] | tuple[int, ...]):
    """Exact simulation of 1-bit pair-bounce capped copy-last (T = 3, z_cp2 = 4m + 5)."""
    T = 3
    z_cp2 = 4 * (m + 1) + 1
    rc = [0] * q
    prim_caps = [0] * q
    S: list[int] = []
    cs = 0
    partner = 0
    z = 0
    if starter == "B":
        S.append(0)
        cs = 1
        partner = 1
        z = 1
    for x in A_moves:
        if S and S[-1] == x:
            z += 1
        else:
            z = 1
            cs = 0
        S.append(x)
        c = S[-1]
        if cs == 1 and z == m - 1:
            y = partner
            partner = c
            cs = 1
            z = 1
        elif cs == 0 and z == 2 * m - 1:
            old = rc[c]
            rc[c] = (rc[c] + 1) % T
            if old == 0:
                y = (c + 1) % q
                partner = c
                cs = 1
                z = 1
                prim_caps[c] += 1
            else:
                y = c
                z += 1
        elif cs == 0 and z == z_cp2:
            y = (c + 1) % q
            partner = c
            cs = 1
            z = 1
            prim_caps[c] += 1
        else:
            y = c
            z += 1
        S.append(y)
    return tuple(S), prim_caps


def check3_theorem3() -> int:
    checks = 0

    # 3(a) Exact Step-3 monochromatic run-excess lemma for T = 3 across all odd m = 3..51
    for m in range(3, 52, 2):
        z_cp2 = 4 * m + 5
        for ell in range(1, z_cp2 + 1):
            nm = ell // m
            nmp1 = ell // (m + 1)
            # delta = 3 * nm - 5 * nmp1
            delta3 = 3 * nm - 5 * nmp1
            if ell <= m - 1:
                assert delta3 == 0
            elif ell == m:
                assert delta3 == 3
            elif m + 1 <= ell <= 2 * m - 1:
                assert delta3 == -2  # -2/3 = -(T-1)/T
            else:
                # Type 2 (ell in [2m, 4m+5]): delta <= +1/3 -> 3*delta <= 1!
                assert delta3 <= 1, f"Step-3 failed at m={m}, ell={ell}: delta3={delta3}"
            checks += 1

    # 3(b) Exhaustive check on (q=3, m=3) (3^8 x 2 x 2 = 26,244 prefixes) and (q=2, m=3) (2^12 x 2 x 2 = 16,384)
    for q, rounds in ((3, 8), (2, 12)):
        m = 3
        for starter in ("A", "B"):
            b_bonus = 3 if starter == "B" else 0
            for seq in itertools.product(range(q), repeat=rounds):
                S_full, prim_caps = run_pair_bounce(q, m, starter, seq)
                # Check primary cap count inequality on full string
                c_mp1_full = greedy_counts(S_full, m + 1)
                for c in range(q):
                    assert prim_caps[c] <= (c_mp1_full.get((c,) * (m + 1), 0) + 2) // 3
                for trim in (0, 1):
                    S = S_full[: len(S_full) - trim]
                    cm = greedy_counts(S, m)
                    c_mp1 = greedy_counts(S, m + 1)
                    fmp1 = max(c_mp1.values(), default=0)
                    rhs_global = (5 * fmp1 + 10 + b_bonus) // 3
                    rhs_caseA = (4 * fmp1 + 8 + b_bonus) // 3
                    for w, cnt in cm.items():
                        assert cnt <= rhs_global, f"5/3 fail ({q},{m}) {starter} w={w}: {cnt} > {rhs_global}"
                        # Check bonus Case-A 4/3 bound for q >= 3 (even leading run k >= 2)
                        if q >= 3 and len(set(w)) > 1:
                            k_lead = 1
                            while k_lead < m and w[k_lead] == w[0]:
                                k_lead += 1
                            if k_lead % 2 == 0:
                                assert cnt <= rhs_caseA, f"4/3 Case-A fail ({q},{m}) {starter} w={w}: {cnt} > {rhs_caseA}"
                    checks += 1

    # 3(c) Deterministic adversarial long-horizon stress across even & odd q >= 3, odd m >= 3
    stress_pairs = [(3, 3), (3, 5), (3, 7), (4, 3), (5, 3), (5, 5), (7, 3)]
    for q, m in stress_pairs:
        seed = 31337 * q + 997 * m
        for trial in range(40):
            moves: list[int] = []
            mode = trial % 5
            cur = trial % q
            while len(moves) < 90:
                seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
                if mode == 0:
                    choices = [1, m // 2, m, m + 1, 2 * m]
                    L_run = choices[seed % len(choices)]
                    moves.extend([cur] * L_run)
                    cur = (cur + 1 + (seed // 7) % (q - 1)) % q
                elif mode == 1:
                    moves.extend([0] * m)
                    moves.extend([1] * (m // 2))
                    moves.extend([0] * (m // 2))
                    moves.extend([2 % q] * m)
                elif mode == 2:
                    moves.extend([cur] * (m + 1))
                    cur = (cur + 1) % q
                elif mode == 3:
                    # Dual-pair Case B attack on symbol 0 from {q-1,0} and {0,1}
                    moves.extend([q - 1] * m)
                    moves.extend([0] * max(1, m // 2 - 1))
                    moves.append(2 % q)
                    moves.extend([0] * m)
                    moves.extend([1] * (m // 2))
                    moves.extend([0] * max(1, m // 2 - 1))
                    moves.append(2 % q)
                else:
                    moves.append(seed % q)
            moves = moves[:90]
            for starter in ("A", "B"):
                b_bonus = 3 if starter == "B" else 0
                S, prim_caps = run_pair_bounce(q, m, starter, moves)
                cm = greedy_counts(S, m)
                c_mp1 = greedy_counts(S, m + 1)
                fmp1 = max(c_mp1.values(), default=0)
                for c in range(q):
                    assert prim_caps[c] <= (c_mp1.get((c,) * (m + 1), 0) + 2) // 3
                rhs_global = (5 * fmp1 + 10 + b_bonus) // 3
                rhs_caseA = (4 * fmp1 + 8 + b_bonus) // 3
                for w, cnt in cm.items():
                    assert cnt <= rhs_global
                    if q >= 3 and len(set(w)) > 1:
                        k_lead = 1
                        while k_lead < m and w[k_lead] == w[0]:
                            k_lead += 1
                        if k_lead % 2 == 0:
                            assert cnt <= rhs_caseA
                checks += 1
    return checks


def main() -> int:
    t0 = time.time()
    n = check3_theorem3()
    print(f"ALL PAIR-BOUNCE 5/3 VERIFICATION CHECKS PASSED ({n:,} checks, {time.time() - t0:.2f}s).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
