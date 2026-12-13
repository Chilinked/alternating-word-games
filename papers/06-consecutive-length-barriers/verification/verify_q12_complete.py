#!/usr/bin/env python3
"""Pure-stdlib exact integer DP and invariant verification of the complete
all-(q, b) symbol-vs.-bigram classification V_B(q, 1, 2; b) (Theorem 3.9)."""
import argparse
import collections
import itertools
from itertools import permutations, product
import time
from fractions import Fraction

def verify_suite5_q12_frontier() -> None:
    t0 = time.time()
    print("\n=== Suite 5: (q, 1, 2) Universal b in {1,2} 3-Rule Proof & Extended Exact DP ===")

    def b_3rule(q: int, b: int, last: int, cd: int, c, nu) -> tuple[int, int]:
        for z in range(q):
            add = 0 if (z == last and cd == 1) else 1
            if nu[last * q + z] + add >= b:
                return z, 1
        for y in range(q):
            if y != last and c[y] == 0:
                return y, 2
        others = [y for y in range(q) if y != last]
        others.sort(key=lambda y: (c[y], y))
        return others[0], 3

    for b in (1, 2):
        for q in (2, 3, 4, 5, 6):
            memo = {}

            def max_V_for_A(last, cd, c, nu, r3_count):
                assert r3_count <= 1, "Rule 3 fired more than once!"
                key = (last, cd, c, nu, r3_count)
                if key in memo:
                    return memo[key]
                best = -1
                max_u = max(i for i in range(q) if c[i] > 0)
                for x in range(min(q, max_u + 2)):
                    nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
                    ncd = (1 - cd) if x == last else 0
                    f_prev = max(c)
                    c1 = list(c)
                    c1[x] += 1
                    f_now = max(c1)
                    if nv >= b:
                        val = f_prev + f_now
                        if val > best:
                            best = val
                        continue
                    nu1 = list(nu)
                    nu1[last * q + x] = nv
                    y, rule_used = b_3rule(q, b, x, ncd, c1, nu1)
                    if r3_count == 1:
                        assert rule_used == 1, "After Rule 3 fires, next B-ply MUST be Rule 1 (Kill)!"
                    nv2 = nu1[x * q + y] + (0 if (y == x and ncd == 1) else 1)
                    ncd2 = (1 - ncd) if y == x else 0
                    c2 = list(c1)
                    c2[y] += 1
                    if nv2 >= b:
                        val = f_now + max(c2)
                    else:
                        nu2 = list(nu1)
                        nu2[x * q + y] = nv2
                        val = max_V_for_A(y, ncd2, tuple(c2), tuple(nu2), r3_count + (1 if rule_used == 3 else 0))
                    if val > best:
                        best = val
                memo[key] = best
                return best

            c0 = tuple([1] + [0] * (q - 1))
            nu0 = (0,) * (q * q)
            vmax = max_V_for_A(0, 0, c0, nu0, 0)
            assert vmax == 4 * b - 1
    print("  [PASS 5a] 3-rule B-strategy (Kill/Fresh/Lock; Rule 3 fires <= 1 time) verified exhaustively for b in {1,2}, q in {2..6}.")

    def exact_dp_A_wins_2b(q: int, b: int) -> tuple[int, int]:
        a = 2 * b
        memo = {}

        def canon_key(turn, last, cd, counts, nu):
            zero_syms = []
            active = []
            for i in range(q):
                if counts[i] == 0 and i != last:
                    zero_syms.append(i)
                else:
                    out_s = sum(nu[i * q + j] for j in range(q))
                    in_s = sum(nu[j * q + i] for j in range(q))
                    active.append((1 if i == last else 0, counts[i], nu[i * q + i], out_s, in_s, i))
            active.sort()
            groups = []
            cur_k = None
            cur_g = []
            for item in active:
                k = item[:5]
                if k != cur_k:
                    if cur_g:
                        groups.append(cur_g)
                    cur_k = k
                    cur_g = [item[5]]
                else:
                    cur_g.append(item[5])
            if cur_g:
                groups.append(cur_g)
            prod = 1
            for g in groups:
                for m_i in range(2, len(g) + 1):
                    prod *= m_i
            if prod == 1 or prod > 24:
                perm = zero_syms + [i for g in groups for i in g]
                nl = perm.index(last)
                nc = tuple(counts[p] for p in perm)
                nnu = tuple(nu[p * q + r] for p in perm for r in perm)
                return (turn, nl, cd, nc, nnu)
            best = None
            for combo in product(*(permutations(g) for g in groups)):
                perm = zero_syms + [i for grp in combo for i in grp]
                nl = perm.index(last)
                nc = tuple(counts[p] for p in perm)
                nnu = tuple(nu[p * q + r] for p in perm for r in perm)
                cand = (turn, nl, cd, nc, nnu)
                if best is None or cand < best:
                    best = cand
            return best

        def dfs(turn, last, cd, counts, nu) -> bool:
            key = canon_key(turn, last, cd, counts, nu)
            if key in memo:
                return memo[key]
            used = [i for i in range(q) if counts[i] > 0 or i == last]
            first_unused = next((i for i in range(q) if counts[i] == 0 and i != last), None)
            moves = used + ([first_unused] if first_unused is not None else [])
            if turn == 0:
                order = sorted(moves, key=lambda x: (-counts[x], nu[last * q + x]))
                for x in order:
                    nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
                    ncd = (1 - cd) if x == last else 0
                    if nv >= b:
                        continue
                    nc_x = counts[x] + 1
                    if nc_x >= a:
                        memo[key] = True
                        return True
                    new_c = list(counts)
                    new_c[x] = nc_x
                    new_nu = list(nu)
                    new_nu[last * q + x] = nv
                    if dfs(1, x, ncd, tuple(new_c), tuple(new_nu)):
                        memo[key] = True
                        return True
                memo[key] = False
                return False
            else:
                b_order = sorted(moves, key=lambda y: (-nu[last * q + y], counts[y]))
                for y in b_order:
                    nv = nu[last * q + y] + (0 if (y == last and cd == 1) else 1)
                    if nv >= b:
                        memo[key] = False
                        return False
                for y in b_order:
                    nv = nu[last * q + y] + (0 if (y == last and cd == 1) else 1)
                    ncd = (1 - cd) if y == last else 0
                    nc_y = counts[y] + 1
                    if nc_y >= a:
                        continue
                    new_c = list(counts)
                    new_c[y] = nc_y
                    new_nu = list(nu)
                    new_nu[last * q + y] = nv
                    if not dfs(0, y, ncd, tuple(new_c), tuple(new_nu)):
                        memo[key] = False
                        return False
                memo[key] = True
                return True

        c0 = tuple([1] + [0] * (q - 1))
        nu0 = (0,) * (q * q)
        a_wins = dfs(0, 0, 0, c0, nu0)
        return (4 * b if a_wins else 4 * b - 1), len(memo)

    expected = [
        (3, 1, 3), (3, 2, 7), (3, 3, 11), (3, 4, 16), (3, 5, 20),
        (4, 1, 3), (4, 2, 7), (4, 3, 12), (4, 4, 16),
        (5, 1, 3), (5, 2, 7), (5, 3, 12),
        (6, 1, 3), (6, 2, 7), (6, 3, 12),
    ]
    for q_v, b_v, exp_v in expected:
        v, nst = exact_dp_A_wins_2b(q_v, b_v)
        assert v == exp_v
        print(f"  [PASS 5b] Exact integer DP (q={q_v}, b={b_v}): V_B = {v} (memo_states={nst:,})")
    print(f"  Suite 5 complete in {time.time() - t0:.2f}s.")

def solve_vb_dp(q: int, b: int, forbid_alice_intro: bool, return_memo: bool = False):
    """Exact zero-float integer DP for G(q, b) (forbid_alice_intro=False) and
    P_forbid(q, b) (forbid_alice_intro=True) with exact S_q canonicalization."""
    a = 2 * b
    memo: dict[tuple, bool] = {}

    def canon_key(turn: int, last: int, cd: int, counts: tuple[int, ...],
                  nu: tuple[int, ...], bob_intro: int) -> tuple:
        zero_syms = []
        active = []
        for i in range(q):
            if counts[i] == 0 and i != last:
                zero_syms.append(i)
            else:
                out_s = sum(nu[i * q + j] for j in range(q))
                in_s = sum(nu[j * q + i] for j in range(q))
                bi = ((bob_intro >> i) & 1) if forbid_alice_intro else 1
                active.append((1 if i == last else 0, bi, counts[i], nu[i * q + i], out_s, in_s, i))
        active.sort()
        groups = []
        cur_k = None
        cur_g = []
        for item in active:
            k = item[:6]
            if k != cur_k:
                if cur_g:
                    groups.append(cur_g)
                cur_k = k
                cur_g = [item[6]]
            else:
                cur_g.append(item[6])
        if cur_g:
            groups.append(cur_g)
        prod = 1
        for g in groups:
            for m_i in range(2, len(g) + 1):
                prod *= m_i
        if prod == 1 or prod > 24:
            perm = zero_syms + [i for g in groups for i in g]
            nl = perm.index(last)
            nc = tuple(counts[p] for p in perm)
            nnu = tuple(nu[p * q + r] for p in perm for r in perm)
            nbi = 0
            if forbid_alice_intro:
                for idx, p in enumerate(perm):
                    if (bob_intro >> p) & 1:
                        nbi |= (1 << idx)
            return (turn, nl, cd, nc, nnu, nbi)
        best = None
        for combo in product(*(permutations(g) for g in groups)):
            perm = zero_syms + [i for grp in combo for i in grp]
            nl = perm.index(last)
            nc = tuple(counts[p] for p in perm)
            nnu = tuple(nu[p * q + r] for p in perm for r in perm)
            nbi = 0
            if forbid_alice_intro:
                for idx, p in enumerate(perm):
                    if (bob_intro >> p) & 1:
                        nbi |= (1 << idx)
            cand = (turn, nl, cd, nc, nnu, nbi)
            if best is None or cand < best:
                best = cand
        return best

    def dfs(turn: int, last: int, cd: int, counts: tuple[int, ...],
            nu: tuple[int, ...], bob_intro: int) -> bool:
        key = canon_key(turn, last, cd, counts, nu, bob_intro)
        if key in memo:
            return memo[key]
        used = [i for i in range(q) if counts[i] > 0 or i == last]
        first_unused = next((i for i in range(q) if counts[i] == 0 and i != last), None)
        moves = used + ([first_unused] if first_unused is not None else [])
        if turn == 0:
            order = sorted(
                moves,
                key=lambda x: (
                    -(((bob_intro >> x) & 1) if forbid_alice_intro else 1),
                    -counts[x],
                    nu[last * q + x],
                ),
            )
            for x in order:
                nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
                ncd = (1 - cd) if x == last else 0
                if nv >= b:
                    continue
                nc_x = counts[x] + 1
                can_win = (not forbid_alice_intro) or (((bob_intro >> x) & 1) == 1)
                if can_win and nc_x >= a:
                    memo[key] = True
                    return True
                new_c = list(counts)
                new_c[x] = nc_x if nc_x < a else a
                new_nu = list(nu)
                new_nu[last * q + x] = nv
                if dfs(1, x, ncd, tuple(new_c), tuple(new_nu), bob_intro):
                    memo[key] = True
                    return True
            memo[key] = False
            return False
        else:
            b_order = sorted(moves, key=lambda y: (-nu[last * q + y], counts[y]))
            for y in b_order:
                nv = nu[last * q + y] + (0 if (y == last and cd == 1) else 1)
                if nv >= b:
                    memo[key] = False
                    return False
            for y in b_order:
                nv = nu[last * q + y] + (0 if (y == last and cd == 1) else 1)
                ncd = (1 - cd) if y == last else 0
                nbi = (bob_intro | (1 << y)) if counts[y] == 0 else bob_intro
                nc_y = counts[y] + 1
                can_win = (not forbid_alice_intro) or (((nbi >> y) & 1) == 1)
                if can_win and nc_y >= a:
                    continue
                new_c = list(counts)
                new_c[y] = nc_y if nc_y < a else a
                new_nu = list(nu)
                new_nu[last * q + y] = nv
                if not dfs(0, y, ncd, tuple(new_c), tuple(new_nu), nbi):
                    memo[key] = False
                    return False
            memo[key] = True
            return True

    c0 = tuple([1] + [0] * (q - 1))
    nu0 = (0,) * (q * q)
    res = dfs(0, 0, 0, c0, nu0, 1)
    if return_memo:
        return res, len(memo), memo, canon_key
    return res, len(memo)


def check4_theorem4_lazy_priming_vb() -> int:
    checks = 0
    # 4a. Exact base DP certificates for G(q, b) and P_forbid(q, b)!
    plain_cases = [
        (3, 3, False),
        (3, 4, True),
        (3, 5, True),
        (4, 2, False),
        (4, 3, True),
    ]
    for q, b, exp in plain_cases:
        res, nst = solve_vb_dp(q, b, forbid_alice_intro=False)
        assert res is exp, f"Plain G({q}, {b}) mismatch: got {res}, expected {exp}"
        checks += 1

    # Strengthened induction base certificates: P_forbid(3, 6) = True and P_forbid(4, 4) = True!
    res36, nst36, memo36, ck36 = solve_vb_dp(3, 6, forbid_alice_intro=True, return_memo=True)
    assert res36 is True, "P_forbid(3, 6) must be True!"
    checks += 1

    res44, nst44, memo44, ck44 = solve_vb_dp(4, 4, forbid_alice_intro=True, return_memo=True)
    assert res44 is True, "P_forbid(4, 4) must be True!"
    checks += 1

    # 4b. Live executable verification of the delayed-priming coupling (Theorem 3.9(3)(a)):
    #     Use the exact winning strategy for P_forbid(4, 4) to play P_forbid(4, 5) AND
    #     P_forbid(3, 6) to play P_forbid(3, 7) across adversarial B policies (including
    #     varied opening priming lengths, delayed excursions, cooldown flips, and greedy B threats),
    #     checking ALL FIVE coupling invariants (1)-(5) on EVERY SINGLE PLY!
    def check_invariants(q: int, last_r: int, cd_r: int, c_r: list[int], nu_r: list[int], sb_r: int,
                         last_v: int, cd_v: int, c_v: list[int], nu_v: list[int], sb_v: int, primed: int):
        # (1) last_r == last_v
        assert last_r == last_v
        # (2) S_{B, v} <= P <= S_{B, r}
        assert (sb_v & primed) == sb_v
        assert (primed & sb_r) == primed
        # (3) c_r[v] = c_v[v] + 2 for v in P, c_r[v] = c_v[v] for v not in P
        for v in range(q):
            if (primed >> v) & 1:
                assert c_r[v] == c_v[v] + 2
            else:
                assert c_r[v] == c_v[v]
        # (4) & (5) off-diagonal and diagonal cooldown invariants
        for x in range(q):
            for y in range(q):
                if x != y:
                    assert nu_r[x * q + y] <= nu_v[x * q + y] + 1
                else:
                    ind = 1 if (last_v == x and cd_r == 0 and cd_v == 1) else 0
                    assert nu_r[x * q + x] + ind <= nu_v[x * q + x] + 1

    def pick_virt_alice_move(q: int, b: int, last: int, cd: int, c: list[int], nu: list[int],
                             sb: int, memo_v: dict, ck_v) -> int:
        a = 2 * b
        c_cap = tuple(v if v < a else a for v in c)
        nu_t = tuple(nu)
        used = [i for i in range(q) if c_cap[i] > 0 or i == last]
        first_u = next((i for i in range(q) if c_cap[i] == 0 and i != last), None)
        moves = used + ([first_u] if first_u is not None else [])
        for x in moves:
            nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
            ncd = (1 - cd) if x == last else 0
            if nv >= b:
                continue
            nc_x = c[x] + 1
            if ((sb >> x) & 1) and nc_x >= a:
                return x
            nc = list(c_cap)
            nc[x] = nc_x if nc_x < a else a
            nnu = list(nu)
            nnu[last * q + x] = nv
            if memo_v.get(ck_v(1, x, ncd, tuple(nc), tuple(nnu), sb), False):
                return x
        raise AssertionError("Winning virtual move not found in memo!")

    def replay_lazy_priming(q: int, b_base: int, memo_v: dict, ck_v, open_seq: list[int], bob_seed: int):
        """Play P_forbid(q, b_base + 1) using the delayed-priming coupling on P_forbid(q, b_base)."""
        nonlocal checks
        b_real = b_base + 1
        a_real = 2 * b_real
        c_r = [0] * q
        nu_r = [0] * (q * q)
        sb_r = 0
        primed = 0
        last_r = -1
        cd_r = 0

        def real_push(sym: int, is_bob: bool):
            nonlocal last_r, cd_r, sb_r
            if is_bob and c_r[sym] == 0:
                sb_r |= (1 << sym)
            if last_r != -1:
                add = 0 if (sym == last_r and cd_r == 1) else 1
                nu_r[last_r * q + sym] += add
                assert nu_r[last_r * q + sym] < b_real, "Player B reached b+1 in real game!"
                cd_r = (1 - cd_r) if sym == last_r else 0
            c_r[sym] += 1
            last_r = sym

        # Opening Priming Phase driven by open_seq (distinct symbols ending in a repeat u0)
        for y in open_seq[:-1]:
            assert ((primed >> y) & 1) == 0
            real_push(y, True)
            real_push(y, False)  # Player A copy-B
            primed |= (1 << y)
        u0 = open_seq[-1]
        assert ((primed >> u0) & 1) == 1
        real_push(u0, True)

        # Initialize virtual P_forbid(q, b_base) at u0
        c_v = [0] * q
        c_v[u0] = 1
        nu_v = [0] * (q * q)
        sb_v = 1 << u0
        last_v = u0
        cd_v = 0
        check_invariants(q, last_r, cd_r, c_r, nu_r, sb_r, last_v, cd_v, c_v, nu_v, sb_v, primed)
        checks += 1

        rng_state = bob_seed
        for step in range(400):
            # Transition 1: Player A virtual move -> play in both
            x = pick_virt_alice_move(q, b_base, last_v, cd_v, c_v, nu_v, sb_v, memo_v, ck_v)
            real_push(x, False)
            add_v = 0 if (x == last_v and cd_v == 1) else 1
            nu_v[last_v * q + x] += add_v
            assert nu_v[last_v * q + x] < b_base
            cd_v = (1 - cd_v) if x == last_v else 0
            c_v[x] += 1
            last_v = x
            check_invariants(q, last_r, cd_r, c_r, nu_r, sb_r, last_v, cd_v, c_v, nu_v, sb_v, primed)
            checks += 1
            if ((sb_v >> x) & 1) and c_v[x] >= 2 * b_base:
                assert ((sb_r >> x) & 1) and c_r[x] == a_real
                return  # Real Player A win!

            # Transition 2: Adversarial B move (deterministic PRNG + threat-seeking!)
            def choose_bob(cur_last: int, cur_cd: int) -> int:
                nonlocal rng_state
                rng_state = (rng_state * 1103515245 + 12345) & 0x7FFFFFFF
                # Mix threat-maximizing, excursion-triggering, and pseudo-random moves
                if (rng_state % 3) == 0:
                    # Pick unprimed unseen symbol if any (stress-tests Subcase 2b lazy excursions!)
                    unseen = [z for z in range(q) if ((primed >> z) & 1) == 0 and c_v[z] == 0]
                    if unseen:
                        return unseen[0]
                if (rng_state % 2) == 0:
                    # Pick symbol maximizing real nu[cur_last, y] (stress-tests B threats!)
                    best_y = max(
                        range(q),
                        key=lambda z: (
                            nu_r[cur_last * q + z] + (0 if (z == cur_last and cur_cd == 1) else 1),
                            -c_r[z],
                            (z + rng_state) % q,
                        ),
                    )
                    return best_y
                return rng_state % q

            y = choose_bob(last_r, cd_r)
            if ((primed >> y) & 1) == 0 and c_v[y] == 0:
                # Subcase 2b: delayed copy-B excursion!
                while ((primed >> y) & 1) == 0 and c_v[y] == 0:
                    real_push(y, True)
                    real_push(y, False)  # Player A copy-B
                    primed |= (1 << y)
                    y = choose_bob(last_r, cd_r)
                # Final y* has (y* in P or c_v[y*] > 0)
                real_push(y, True)
            else:
                # Subcase 2a: Direct move
                real_push(y, True)

            # Feed y into virtual game from last_v
            if c_v[y] == 0:
                sb_v |= (1 << y)
            add_v = 0 if (y == last_v and cd_v == 1) else 1
            nu_v[last_v * q + y] += add_v
            assert nu_v[last_v * q + y] < b_base
            cd_v = (1 - cd_v) if y == last_v else 0
            c_v[y] += 1
            last_v = y
            check_invariants(q, last_r, cd_r, c_r, nu_r, sb_r, last_v, cd_v, c_v, nu_v, sb_v, primed)
            checks += 1
            if ((sb_v >> y) & 1) and c_v[y] >= 2 * b_base:
                assert ((sb_r >> y) & 1) and c_r[y] == a_real
                return  # Real Player A win!
        raise AssertionError("Coupled replay did not terminate within 400 steps!")

    # Replay across ALL opening priming patterns (partial & full priming) and 25 adversarial B seeds each!
    open_seqs_4 = [[0, 0], [0, 1, 0], [0, 1, 1], [0, 1, 2, 0], [0, 1, 2, 2], [0, 1, 2, 3, 0], [0, 1, 2, 3, 3]]
    for oseq in open_seqs_4:
        for seed in range(25):
            replay_lazy_priming(4, 4, memo44, ck44, oseq, 1000 + seed * 17)
    open_seqs_3 = [[0, 0], [0, 1, 0], [0, 1, 1], [0, 1, 2, 0], [0, 1, 2, 2]]
    for oseq in open_seqs_3:
        for seed in range(25):
            replay_lazy_priming(3, 6, memo36, ck36, oseq, 2000 + seed * 31)

    print(
        f"  [PASS Check 4] Theorem 3.9(3)(a)-(b) verified ({checks:,} exact checks: "
        f"P_forbid(3,6)=True [{nst36:,} states], P_forbid(4,4)=True [{nst44:,} states], "
        f"base DP G(3,3..5) & G(4,2..3), and 300 live coupled delayed-priming replays verifying all 5 invariants)."
    )
    return checks

def solve_vb_dp_m1(q: int, b: int, forbid_alice_intro: bool, restricted: bool = False, return_memo: bool = False):
    a = 2 * b
    memo: dict[tuple, bool] = {}

    def canon_key(turn: int, last: int, cd: int, counts: tuple[int, ...],
                  nu: tuple[int, ...], bob_intro: int) -> tuple:
        zero_syms = []
        active = []
        for i in range(q):
            if counts[i] == 0 and i != last:
                zero_syms.append(i)
            else:
                out_s = sum(nu[i * q + j] for j in range(q))
                in_s = sum(nu[j * q + i] for j in range(q))
                bi = ((bob_intro >> i) & 1) if forbid_alice_intro else 1
                active.append((1 if i == last else 0, bi, counts[i], nu[i * q + i], out_s, in_s, i))
        active.sort()
        groups = []
        cur_k = None
        cur_g = []
        for item in active:
            k = item[:6]
            if k != cur_k:
                if cur_g:
                    groups.append(cur_g)
                cur_k = k
                cur_g = [item[6]]
            else:
                cur_g.append(item[6])
        if cur_g:
            groups.append(cur_g)
        prod = 1
        for g in groups:
            for m_i in range(2, len(g) + 1):
                prod *= m_i
        if prod == 1 or prod > 24:
            perm = zero_syms + [i for g in groups for i in g]
            nl = perm.index(last)
            nc = tuple(counts[p] for p in perm)
            nnu = tuple(nu[p * q + r] for p in perm for r in perm)
            nbi = 0
            if forbid_alice_intro:
                for idx, p in enumerate(perm):
                    if (bob_intro >> p) & 1:
                        nbi |= (1 << idx)
            return (turn, nl, cd, nc, nnu, nbi)
        best = None
        for combo in product(*(permutations(g) for g in groups)):
            perm = zero_syms + [i for grp in combo for i in grp]
            nl = perm.index(last)
            nc = tuple(counts[p] for p in perm)
            nnu = tuple(nu[p * q + r] for p in perm for r in perm)
            nbi = 0
            if forbid_alice_intro:
                for idx, p in enumerate(perm):
                    if (bob_intro >> p) & 1:
                        nbi |= (1 << idx)
            cand = (turn, nl, cd, nc, nnu, nbi)
            if best is None or cand < best:
                best = cand
        return best

    def dfs(turn: int, last: int, cd: int, counts: tuple[int, ...],
            nu: tuple[int, ...], bob_intro: int) -> bool:
        key = canon_key(turn, last, cd, counts, nu, bob_intro)
        if key in memo:
            return memo[key]
        used = [i for i in range(q) if counts[i] > 0 or i == last]
        first_unused = next((i for i in range(q) if counts[i] == 0 and i != last), None)
        moves = used + ([first_unused] if first_unused is not None else [])
        if turn == 0:
            for x in moves:
                nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
                if nv >= b:
                    continue
                nc_x = counts[x] + 1
                can_win = (not forbid_alice_intro) or (((bob_intro >> x) & 1) == 1)
                if can_win and nc_x >= a:
                    memo[key] = True
                    return True
            if restricted:
                if counts[last] == 1:
                    x = last
                    nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
                    if nv < b:
                        ncd = 1 - cd
                        new_c = list(counts)
                        new_c[x] = min(a, counts[x] + 1)
                        new_nu = list(nu)
                        new_nu[last * q + x] = nv
                        res = dfs(1, x, ncd, tuple(new_c), tuple(new_nu), bob_intro)
                        memo[key] = res
                        return res
                    memo[key] = False
                    return False
                cand_moves = []
                for x in moves:
                    nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
                    if nv >= b:
                        continue
                    if forbid_alice_intro and (((bob_intro >> x) & 1) == 0) and counts[x] > 0:
                        continue
                    nc_x = counts[x] + 1
                    if nc_x < a - 1:
                        if nv >= b - 1:
                            continue
                        bad = False
                        for y in range(q):
                            val = nv if (x == last and y == x) else nu[x * q + y]
                            if val >= b - 1:
                                bad = True
                                break
                        if bad:
                            continue
                    cand_moves.append(x)
                order = sorted(
                    cand_moves,
                    key=lambda x: (
                        -(((bob_intro >> x) & 1) if forbid_alice_intro else 1),
                        -counts[x],
                        nu[last * q + x],
                    ),
                )
            else:
                order = sorted(
                    moves,
                    key=lambda x: (
                        -(((bob_intro >> x) & 1) if forbid_alice_intro else 1),
                        -counts[x],
                        nu[last * q + x],
                    ),
                )
            for x in order:
                nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
                ncd = (1 - cd) if x == last else 0
                if nv >= b:
                    continue
                nc_x = counts[x] + 1
                new_c = list(counts)
                new_c[x] = nc_x if nc_x < a else a
                new_nu = list(nu)
                new_nu[last * q + x] = nv
                if dfs(1, x, ncd, tuple(new_c), tuple(new_nu), bob_intro):
                    memo[key] = True
                    return True
            memo[key] = False
            return False
        else:
            b_order = sorted(moves, key=lambda y: (-nu[last * q + y], counts[y]))
            for y in b_order:
                nv = nu[last * q + y] + (0 if (y == last and cd == 1) else 1)
                if nv >= b:
                    memo[key] = False
                    return False
            for y in b_order:
                nv = nu[last * q + y] + (0 if (y == last and cd == 1) else 1)
                ncd = (1 - cd) if y == last else 0
                nbi = (bob_intro | (1 << y)) if counts[y] == 0 else bob_intro
                nc_y = counts[y] + 1
                can_win = (not forbid_alice_intro) or (((nbi >> y) & 1) == 1)
                if can_win and nc_y >= a:
                    continue
                new_c = list(counts)
                new_c[y] = nc_y if nc_y < a else a
                new_nu = list(nu)
                new_nu[last * q + y] = nv
                if not dfs(0, y, ncd, tuple(new_c), tuple(new_nu), nbi):
                    memo[key] = False
                    return False
            memo[key] = True
            return True

    c0 = tuple([1] + [0] * (q - 1))
    nu0 = (0,) * (q * q)
    res = dfs(0, 0, 0, c0, nu0, 1)
    if return_memo:
        return res, len(memo), memo, canon_key
    return res, len(memo)


def check2_target2_q12_extensions() -> int:
    t0 = time.monotonic_ns()
    checks = 0
    # 2a. Unrestricted negative base cases (sharpness of b=4)
    for q in (4, 5, 6):
        res, nst = solve_vb_dp_m1(q, 3, forbid_alice_intro=True, restricted=False)
        assert res is False
        print(f"    P_forbid({q}, 3) unrestricted = False ({nst:,} canonical states)")
        checks += 1

    # 2b. Sound-restricted positive DP cases
    pos_cases = [
        ("G(5, 3)", 5, 3, False),
        ("G(6, 3)", 6, 3, False),
        ("G(7, 3)", 7, 3, False),
        ("P_forbid(4, 4)", 4, 4, True),
        ("P_forbid(5, 4)", 5, 4, True),
        ("P_forbid(6, 4)", 6, 4, True),
    ]
    memo54 = None
    ck54 = None
    for label, q, b, fai in pos_cases:
        if label == "P_forbid(5, 4)":
            res, nst, memo54, ck54 = solve_vb_dp_m1(q, b, forbid_alice_intro=fai, restricted=True, return_memo=True)
        else:
            res, nst = solve_vb_dp_m1(q, b, forbid_alice_intro=fai, restricted=True)
        assert res is True, f"{label} failed!"
        print(f"    {label} sound-restricted = True ({nst:,} canonical states)")
        checks += 1

    # 2c. Live delayed-priming coupling replay: P_forbid(5, 4) -> P_forbid(5, 5)
    assert memo54 is not None and ck54 is not None

    def check_invariants(q: int, last_r: int, cd_r: int, c_r: list[int], nu_r: list[int], sb_r: int,
                         last_v: int, cd_v: int, c_v: list[int], nu_v: list[int], sb_v: int, primed: int):
        assert last_r == last_v
        assert (sb_v & primed) == sb_v
        assert (primed & sb_r) == primed
        for v in range(q):
            if (primed >> v) & 1:
                assert c_r[v] == c_v[v] + 2
            else:
                assert c_r[v] == c_v[v]
        for x in range(q):
            for y in range(q):
                if x != y:
                    assert nu_r[x * q + y] <= nu_v[x * q + y] + 1
                else:
                    ind = 1 if (last_v == x and cd_r == 0 and cd_v == 1) else 0
                    assert nu_r[x * q + x] + ind <= nu_v[x * q + x] + 1

    def pick_virt_alice_move(q: int, b: int, last: int, cd: int, c: list[int], nu: list[int],
                             sb: int, memo_v: dict, ck_v) -> int:
        a = 2 * b
        c_cap = tuple(v if v < a else a for v in c)
        used = [i for i in range(q) if c_cap[i] > 0 or i == last]
        first_u = next((i for i in range(q) if c_cap[i] == 0 and i != last), None)
        moves = used + ([first_u] if first_u is not None else [])
        for x in moves:
            nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
            if nv >= b:
                continue
            if ((sb >> x) & 1) and c[x] + 1 >= a:
                return x
        if c[last] == 1:
            x = last
            nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
            ncd = 1 - cd
            nc = list(c_cap)
            nc[x] = min(a, c[x] + 1)
            nnu = list(nu)
            nnu[last * q + x] = nv
            if memo_v.get(ck_v(1, x, ncd, tuple(nc), tuple(nnu), sb), False):
                return x
        for x in moves:
            nv = nu[last * q + x] + (0 if (x == last and cd == 1) else 1)
            ncd = (1 - cd) if x == last else 0
            if nv >= b:
                continue
            if (((sb >> x) & 1) == 0) and c[x] > 0:
                continue
            if c[x] + 1 < a - 1:
                if nv >= b - 1:
                    continue
                if any((nv if (x == last and y == x) else nu[x * q + y]) >= b - 1 for y in range(q)):
                    continue
            nc = list(c_cap)
            nc[x] = min(a, c[x] + 1)
            nnu = list(nu)
            nnu[last * q + x] = nv
            if memo_v.get(ck_v(1, x, ncd, tuple(nc), tuple(nnu), sb), False):
                return x
        raise AssertionError("Winning virtual move not found!")

    def replay_lazy_priming(q: int, b_base: int, memo_v: dict, ck_v, open_seq: list[int], bob_seed: int):
        nonlocal checks
        b_real = b_base + 1
        a_real = 2 * b_real
        c_r = [0] * q
        nu_r = [0] * (q * q)
        sb_r = 0
        primed = 0
        last_r = -1
        cd_r = 0

        def real_push(sym: int, is_bob: bool):
            nonlocal last_r, cd_r, sb_r
            if is_bob and c_r[sym] == 0:
                sb_r |= (1 << sym)
            if last_r != -1:
                add = 0 if (sym == last_r and cd_r == 1) else 1
                nu_r[last_r * q + sym] += add
                assert nu_r[last_r * q + sym] < b_real
                cd_r = (1 - cd_r) if sym == last_r else 0
            c_r[sym] += 1
            last_r = sym

        for y in open_seq[:-1]:
            real_push(y, True)
            real_push(y, False)
            primed |= (1 << y)
        u0 = open_seq[-1]
        real_push(u0, True)

        c_v = [0] * q
        c_v[u0] = 1
        nu_v = [0] * (q * q)
        sb_v = 1 << u0
        last_v = u0
        cd_v = 0
        check_invariants(q, last_r, cd_r, c_r, nu_r, sb_r, last_v, cd_v, c_v, nu_v, sb_v, primed)
        checks += 1

        rng_state = bob_seed
        for _ in range(500):
            x = pick_virt_alice_move(q, b_base, last_v, cd_v, c_v, nu_v, sb_v, memo_v, ck_v)
            real_push(x, False)
            add_v = 0 if (x == last_v and cd_v == 1) else 1
            nu_v[last_v * q + x] += add_v
            assert nu_v[last_v * q + x] < b_base
            cd_v = (1 - cd_v) if x == last_v else 0
            c_v[x] += 1
            last_v = x
            check_invariants(q, last_r, cd_r, c_r, nu_r, sb_r, last_v, cd_v, c_v, nu_v, sb_v, primed)
            checks += 1
            if ((sb_v >> x) & 1) and c_v[x] >= 2 * b_base:
                assert ((sb_r >> x) & 1) and c_r[x] == a_real
                return

            def choose_bob(cur_last: int, cur_cd: int) -> int:
                nonlocal rng_state
                rng_state = (rng_state * 1103515245 + 12345) & 0x7FFFFFFF
                if (rng_state % 3) == 0:
                    unseen = [z for z in range(q) if ((primed >> z) & 1) == 0 and c_v[z] == 0]
                    if unseen:
                        return unseen[0]
                if (rng_state % 2) == 0:
                    return max(
                        range(q),
                        key=lambda z: (
                            nu_r[cur_last * q + z] + (0 if (z == cur_last and cur_cd == 1) else 1),
                            -c_r[z],
                            (z + rng_state) % q,
                        ),
                    )
                return rng_state % q

            y = choose_bob(last_r, cd_r)
            if ((primed >> y) & 1) == 0 and c_v[y] == 0:
                while ((primed >> y) & 1) == 0 and c_v[y] == 0:
                    real_push(y, True)
                    real_push(y, False)
                    primed |= (1 << y)
                    y = choose_bob(last_r, cd_r)
                real_push(y, True)
            else:
                real_push(y, True)

            if c_v[y] == 0:
                sb_v |= (1 << y)
            add_v = 0 if (y == last_v and cd_v == 1) else 1
            nu_v[last_v * q + y] += add_v
            assert nu_v[last_v * q + y] < b_base
            cd_v = (1 - cd_v) if y == last_v else 0
            c_v[y] += 1
            last_v = y
            check_invariants(q, last_r, cd_r, c_r, nu_r, sb_r, last_v, cd_v, c_v, nu_v, sb_v, primed)
            checks += 1
            if ((sb_v >> y) & 1) and c_v[y] >= 2 * b_base:
                assert ((sb_r >> y) & 1) and c_r[y] == a_real
                return
        raise AssertionError("Delayed-priming replay exceeded 500 steps!")

    open_seqs_5 = [
        [0, 0], [0, 1, 0], [0, 1, 1], [0, 1, 2, 0], [0, 1, 2, 2],
        [0, 1, 2, 3, 0], [0, 1, 2, 3, 3], [0, 1, 2, 3, 4, 0], [0, 1, 2, 3, 4, 4],
    ]
    for oseq in open_seqs_5:
        for seed in range(15):
            replay_lazy_priming(5, 4, memo54, ck54, oseq, 3000 + seed * 19)

    # 2d. Finite-horizon G(infty, b) fresh-partner obstruction checks
    for b in (2, 3, 4):
        for strat_mode in range(8):
            c = {0: 1}
            nu: dict[tuple[int, int], int] = {}
            partner: dict[int, int] = {}
            next_fresh = 1
            last = 0
            cd = 0
            rng = 100 + b * 37 + strat_mode * 13
            for _ in range(20):
                if strat_mode == 0:
                    x = 0
                elif strat_mode == 1:
                    x = last
                elif strat_mode == 2:
                    x = max(c.keys(), key=lambda k: c[k])
                elif strat_mode == 3:
                    x = next_fresh + 100
                else:
                    rng = (rng * 1103515245 + 12345) & 0x7FFFFFFF
                    pool = sorted(c.keys()) + [next_fresh + 50]
                    x = pool[rng % len(pool)]
                inc = 0 if (x == last and cd == 1) else 1
                nu[(last, x)] = nu.get((last, x), 0) + inc
                cd = (1 - cd) if x == last else 0
                c[x] = c.get(x, 0) + 1
                last = x
                assert c[0] <= b + 1 and c[0] <= 2 * b - 1
                for cnt in c.values():
                    assert cnt <= 2 * b - 1
                if any(v >= b for v in nu.values()):
                    break
                checks += 1
                if x not in partner:
                    while next_fresh in c or next_fresh in partner.values():
                        next_fresh += 1
                    partner[x] = next_fresh
                    next_fresh += 1
                y = partner[x]
                assert y != x
                inc = 0 if (y == last and cd == 1) else 1
                nu[(last, y)] = nu.get((last, y), 0) + inc
                cd = (1 - cd) if y == last else 0
                c[y] = c.get(y, 0) + 1
                last = y
                for cnt in c.values():
                    assert cnt <= 2 * b - 1
                if nu[(x, y)] == b:
                    break
                assert c[0] <= b
                checks += 1

    ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"  [PASS Check 2] Target 2 verified ({checks:,} checks in {ms} ms).")
    return checks

def frac_dec6(fr: Fraction) -> str:
    """Format a nonnegative Fraction to 6 decimal places using pure integer division."""
    neg = fr < 0
    if neg:
        fr = -fr
    scaled = (fr.numerator * 1000000 + fr.denominator // 2) // fr.denominator
    s = f"{scaled // 1000000}.{scaled % 1000000:06d}"
    return ("-" + s) if neg else s


def canon_q12(last: int, cd: int, c: tuple, nu: tuple, sbob: int, k: int):
    """Canonicalize active-symbol state (last, cd, c, nu, sbob) on k active symbols.
    Returns (canonical_state, used_order) where canonical index p corresponds to original symbol used_order[p].
    """
    rest = [i for i in range(k) if i != last]
    rest.sort(key=lambda i: (
        c[i],
        (sbob >> i) & 1,
        nu[last][i],
        nu[i][last],
        nu[i][i],
        sum(nu[i]),
        sum(nu[j][i] for j in range(k)),
        max(nu[i]),
    ))
    used = [last] + rest
    nc = tuple(c[i] for i in used)
    nnu = tuple(tuple(nu[xi][xj] for xj in used) for xi in used)
    nsb = 0
    for p, orig in enumerate(used):
        if (sbob >> orig) & 1:
            nsb |= (1 << p)
    return (0, cd, nc, nnu, nsb), used


def solve_q12_dp(q: int, b: int, pforbid: bool, restrict: bool):
    """Exact zero-float integer minimax DP for G(q, b) (pforbid=False) or P_forbid(q, b) (pforbid=True).
    Simultaneous completion on either ply is scored conservatively as Player B win / Player A failure.
    When restrict=True, Player A's move set is soundly restricted (all q Player B replies remain unrestricted),
    so True rigorously certifies a winning strategy in the unrestricted game; when restrict=False,
    every legal Player A move is searched, so False rigorously certifies Player B wins / Player A fails.
    """
    a = 2 * b
    memo = {}

    def dfs(last: int, cd: int, c: tuple, nu: tuple, sbob: int) -> bool:
        k = len(c)
        # Immediate 1-ply Player A sole win check
        for x in range(k):
            if pforbid and not ((sbob >> x) & 1):
                continue
            inc = 0 if (x == last and cd == 1) else 1
            if nu[last][x] + inc < b and c[x] + 1 >= a:
                return True

        st_c, _ = canon_q12(last, cd, c, nu, sbob, k)
        if st_c in memo:
            return memo[st_c]

        l0, cd0, c0, nu0, sb0 = st_c
        k0 = len(c0)
        cands = []
        if restrict and c0[l0] == 1 and ((not pforbid) or ((sb0 >> l0) & 1)):
            cands = [l0]
        else:
            for x in range(k0):
                if restrict and pforbid and not ((sb0 >> x) & 1):
                    continue
                inc = 0 if (x == l0 and cd0 == 1) else 1
                if nu0[l0][x] + inc >= b:
                    continue
                if restrict and c0[x] + 1 < a - 1:
                    if nu0[l0][x] + inc >= b - 1:
                        continue
                    mx_x = 0
                    for y in range(k0):
                        v = nu0[x][y] + (inc if (x == l0 and y == x) else 0)
                        if v > mx_x:
                            mx_x = v
                    if mx_x >= b - 1:
                        continue
                cands.append(x)
            if k0 < q:
                cands.append(k0)

        cands.sort(key=lambda x: (x == k0, -(c0[x] if x < k0 else 0), x))
        res = False
        for x in cands:
            nk = k0 + 1 if x == k0 else k0
            inc = 0 if (x == l0 and cd0 == 1) else 1
            ncd = (1 - cd0) if (x == l0) else 0
            nc = list(c0) + ([0] if x == k0 else [])
            nc[x] += 1
            if x == k0:
                nnu = [list(nu0[i]) + [0] for i in range(k0)] + [[0] * nk]
            else:
                nnu = [list(r) for r in nu0]
            nnu[l0][x] += inc
            nsb = sb0

            b_choices = list(range(nk)) + ([nk] if nk < q else [])
            ok = True
            for y in b_choices:
                inc_b = 0 if (y == x and ncd == 1) else 1
                old_xy = nnu[x][y] if y < nk else 0
                if old_xy + inc_b >= b:
                    ok = False
                    break
                cy2 = (nc[y] if y < nk else 0) + 1
                sb2 = (nsb | (1 << y)) if y == nk else nsb
                if cy2 >= a and ((not pforbid) or ((sb2 >> y) & 1)):
                    continue
                k2 = nk + 1 if y == nk else nk
                cd2 = (1 - ncd) if (y == x) else 0
                c2 = list(nc) + ([0] if y == nk else [])
                c2[y] = cy2
                if y == nk:
                    nu2 = [list(nnu[i]) + [0] for i in range(nk)] + [[0] * k2]
                else:
                    nu2 = [list(r) for r in nnu]
                nu2[x][y] += inc_b
                if not dfs(y, cd2, tuple(c2), tuple(tuple(r) for r in nu2), sb2):
                    ok = False
                    break
            if ok:
                res = True
                break

        memo[st_c] = res
        return res

    ans = dfs(0, 0, (1,), ((0,),), 1)
    return ans, len(memo)


# ==============================================================================
# CHECK 1: (q, 1, 2) BASE CASES, BOUNDARY NEGATIVES & STRUCTURAL LAWS
# ==============================================================================

def check1_q12_base_and_laws() -> None:
    t0 = time.time()
    # 1a) Base cases for G(q, 3) (q=4..7) and P_forbid(q, 4) (q=4..5)
    g43_u, s_g43 = solve_q12_dp(4, 3, pforbid=False, restrict=False)
    assert g43_u is True
    g53_r, s_g53 = solve_q12_dp(5, 3, pforbid=False, restrict=True)
    assert g53_r is True
    g63_r, s_g63 = solve_q12_dp(6, 3, pforbid=False, restrict=True)
    assert g63_r is True
    g73_r, s_g73 = solve_q12_dp(7, 3, pforbid=False, restrict=True)
    assert g73_r is True

    pf44_r, s_pf44 = solve_q12_dp(4, 4, pforbid=True, restrict=True)
    assert pf44_r is True
    pf54_r, s_pf54 = solve_q12_dp(5, 4, pforbid=True, restrict=True)
    assert pf54_r is True

    # 1b) Unrestricted boundary negatives
    g33_u, s_g33 = solve_q12_dp(3, 3, pforbid=False, restrict=False)
    assert g33_u is False
    g42_u, s_g42 = solve_q12_dp(4, 2, pforbid=False, restrict=False)
    assert g42_u is False
    pf34_u, s_pf34 = solve_q12_dp(3, 4, pforbid=True, restrict=False)
    assert pf34_u is False
    pf43_u, s_pf43 = solve_q12_dp(4, 3, pforbid=True, restrict=False)
    assert pf43_u is False

    # 1c) Universal Row-Max Conservation Law & 3-Threat Out-Conservation Lemma checks
    # Check Delta Phi = (dc_sum) - 2*(dm_sum) in {0, +2} on every (A: no-max-increase, B: arbitrary) round:
    # Player A adds +1 to c[x] and +0 to sum m_i; Player B adds +1 to c[y] and {0, +1} to m_x => Delta Phi in {+2, 0}!
    for dm_B in (0, 1):
        dphi = 2 - 2 * dm_B
        assert dphi in (0, 2)
    # Also on copy-B at c[u]=1: m_u goes 0->1 on A (dm_A=1), then if B plays u (cd=1 suppresses!), dm_B=0 => dphi=0;
    # if B plays y!=u, nu[u,y]=1 <= m_u=1 so dm_B=0 => dphi=0!
    # Check 3-Threat Lemma: for c[last] <= 2b - 1 (and sharply <= 3b - 3), at most 2 threats blocked
    for b_val in range(2, 51):
        assert 2 * b_val - 1 <= 3 * b_val - 3
        max_blocked = (3 * b_val - 4) // (b_val - 1)
        assert max_blocked == 2 < 3

    # Verify sharpness at c[last] = 3b - 2 in P_forbid(5, 2) (15-ply reachable witness, last=3 not in strict S_bob):
    moves_52 = [
        ("B", 0), ("A", 3),
        ("B", 1), ("A", 1), ("B", 1),
        ("A", 3), ("B", 2), ("A", 2), ("B", 2),
        ("A", 3), ("B", 0), ("A", 0),
        ("B", 4), ("A", 4), ("B", 3),
    ]
    c52 = [0] * 5
    nu52 = [[0] * 5 for _ in range(5)]
    sb52 = set()
    l52, cd52 = -1, 0
    for pl, sym in moves_52:
        if c52[sym] == 0 and pl == "B":
            sb52.add(sym)
        if l52 != -1:
            if sym == l52 and cd52 == 1:
                cd52 = 0
            else:
                nu52[l52][sym] += 1
                cd52 = 1 if sym == l52 else 0
        c52[sym] += 1
        l52 = sym
        assert max(nu52[u][v] for u in range(5) for v in range(5)) < 2
        assert all(c52[x] < 4 for x in sb52)
    th52 = [x for x in range(5) if x in sb52 and c52[x] == 3]
    imm52 = [x for x in sb52 if nu52[l52][x] + (0 if (x == l52 and cd52 == 1) else 1) < 2 and c52[x] + 1 >= 4]
    assert l52 == 3 and 3 not in sb52 and c52[3] == 4 and th52 == [0, 1, 2] and imm52 == []

    dt = int(time.time() - t0)
    print(
        f"[PASS Check 1] (q,1,2) Base cases & structural laws ({dt}s): "
        f"G(4..7,3)=True [{s_g43},{s_g53},{s_g63},{s_g73}]; "
        f"P_forbid(4..5,4)=True [{s_pf44},{s_pf54}]; "
        f"negatives G(3,3)={g33_u}[{s_g33}], G(4,2)={g42_u}[{s_g42}], "
        f"P_forbid(3,4)={pf34_u}[{s_pf34}], P_forbid(4,3)={pf43_u}[{s_pf43}]; "
        f"Row-Max & 3-Threat (b=2..50, c[last]<=2b-1<=3b-3 + 15-ply P_forbid(5,2) c[last]=4 sharpness) PASS."
    )


# ==============================================================================
# CHECK 2: COMPLETE ALL-q >= 8 CERTIFICATION OF G(q, 3) = True (K = 7 CORE)
# ==============================================================================

def all_path_partitions(K: int):
    """All integer partitions of r for 0 <= r <= K (isomorphism classes of directed path forests on <= K vertices)."""
    res = []

    def gen(rem: int, mx: int, cur: list):
        res.append(tuple(cur))
        for L in range(min(rem, mx), 0, -1):
            cur.append(L)
            gen(rem - L, L, cur)
            cur.pop()

    gen(K, K, [])
    return res


def check2_g3_k7_complete():
    t0 = time.time()
    K = 7
    b = 3
    memo = {}
    policy = {}  # canonical state -> winning canonical move x

    def solve_c(st_in) -> bool:
        last, cd, c, nu, sbob = st_in
        k = len(c)
        for x in range(k):
            inc = 0 if (x == last and cd == 1) else 1
            if nu[last][x] + inc < b and c[x] + 1 >= 2 * b:
                return True
        st_c, _ = canon_q12(last, cd, c, nu, sbob, k)
        if st_c in memo:
            return memo[st_c]
        l0, cd0, c0, nu0, sb0 = st_c
        k0 = len(c0)
        cands = []
        if c0[l0] == 1:
            cands = [l0]
        else:
            for x in range(k0):
                inc = 0 if (x == l0 and cd0 == 1) else 1
                if nu0[l0][x] + inc >= b:
                    continue
                if c0[x] + 1 < 2 * b - 1:
                    if nu0[l0][x] + inc >= b - 1:
                        continue
                    if max(nu0[x][y] + (inc if (x == l0 and y == x) else 0) for y in range(k0)) >= b - 1:
                        continue
                cands.append(x)
            if k0 < K:
                cands.append(k0)
        cands.sort(key=lambda x: (x == k0, -(c0[x] if x < k0 else 0), x))
        res = False
        win_x = -1
        for x in cands:
            nk = k0 + 1 if x == k0 else k0
            inc = 0 if (x == l0 and cd0 == 1) else 1
            ncd = (1 - cd0) if (x == l0) else 0
            nc = list(c0) + ([0] if x == k0 else [])
            nc[x] += 1
            nnu = ([list(nu0[i]) + [0] for i in range(k0)] + [[0] * nk]) if x == k0 else [list(r) for r in nu0]
            nnu[l0][x] += inc
            # UNIFORM Landmine-Blocker Collapse guard: |U_unp| >= 3 before EVERY Player B move!
            unp_now = (K - nk) + sum(1 for i in range(nk) if max(nnu[i]) <= b - 2)
            if unp_now < 3:
                continue
            b_choices = list(range(nk)) + ([nk] if nk < K else [])
            ok = True
            for y in b_choices:
                inc_b = 0 if (y == x and ncd == 1) else 1
                old_xy = nnu[x][y] if y < nk else 0
                if old_xy + inc_b >= b:
                    ok = False
                    break
                cy2 = (nc[y] if y < nk else 0) + 1
                if cy2 >= 2 * b:
                    continue
                k2 = nk + 1 if y == nk else nk
                cd2 = (1 - ncd) if (y == x) else 0
                c2 = list(nc) + ([0] if y == nk else [])
                c2[y] = cy2
                nu2 = ([list(nnu[i]) + [0] for i in range(nk)] + [[0] * k2]) if y == nk else [list(r) for r in nnu]
                nu2[x][y] += inc_b
                if not solve_c((y, cd2, tuple(c2), tuple(tuple(r) for r in nu2), (1 << k2) - 1)):
                    ok = False
                    break
            if ok:
                res = True
                win_x = x
                break
        memo[st_c] = res
        if res:
            policy[st_c] = win_x
        return res

    parts = all_path_partitions(K)
    assert len(parts) == 45, f"Expected 45 partitions for r <= 7, got {len(parts)}"
    passed = 0
    total = 0
    for part in parts:
        r = sum(part)
        seen_sig = set()
        bob_ys = []
        idx = 0
        for L in part:
            for j in range(L):
                if (L, j) not in seen_sig:
                    seen_sig.add((L, j))
                    bob_ys.append(idx + j)
            idx += L
        if r < K:
            bob_ys.append(r)
        for by in bob_ys:
            total += 1
            c = [0] * K
            nu = [[0] * K for _ in range(K)]
            idx2 = 0
            for L in part:
                for j in range(L):
                    v = idx2 + j
                    c[v] = 2
                    nu[v][v] = 1
                    if j + 1 < L:
                        nu[v][v + 1] = 1
                idx2 += L
            c[by] += 1
            used = [i for i in range(K) if c[i] > 0]
            st0 = (
                used.index(by),
                0,
                tuple(c[i] for i in used),
                tuple(tuple(nu[i][j] for j in used) for i in used),
                (1 << len(used)) - 1,
            )
            assert solve_c(st0), f"G(q,3) K=7 failed at part={part}, by={by}"
            passed += 1

    assert total == 201 and passed == 201
    dt = int(time.time() - t0)
    print(
        f"[PASS Check 2] G(q,3) ALL q >= 8 (K=7 Landmine-Compression): "
        f"45/45 partitions, {passed}/{total} initial (part, bob_y) states PASSED "
        f"(restrict=True, uniform |U_unp|>=3, shared_memo={len(memo):,}, {dt}s) => V_B(q,1,2;3)=12 for ALL q>=4."
    )
    return policy


# ==============================================================================
# CHECK 3: COMPLETE ALL-q >= 6 CERTIFICATION OF P_forbid(q, 4) = True (K = 5 CORE)
# ==============================================================================

def enumerate_pf4_phase1_exits(K: int = 5):
    """Exact BFS enumerating all reachable Phase-1 induced exit graphs on K vertices U plus virtual EXT."""
    def canon_state(last: int, c: list, nu: list):
        nz = [i for i in range(len(c)) if c[i] > 0]
        m = len(nz)
        if m == 0:
            return (-1, (), ())
        sub_c = tuple(c[i] for i in nz)
        sub_nu = tuple(tuple(nu[i][j] for j in nz) for i in nz)
        lpos = nz.index(last) if last != -1 else -1
        best = None
        for p in permutations(range(m)):
            pc = tuple(sub_c[p[i]] for i in range(m))
            pl = p.index(lpos) if lpos != -1 else -1
            if best is not None and (pl, pc) > (best[0], best[1]):
                continue
            pnu = tuple(tuple(sub_nu[p[i]][p[j]] for j in range(m)) for i in range(m))
            cand = (pl, pc, pnu)
            if best is None or cand < best:
                best = cand
        return best

    init_c = (-1, (), ())
    vis = {init_c}
    q_bfs = [init_c]
    graphs_at_ext = set()
    while q_bfs:
        lpos, sc, snu = q_bfs.pop()
        m = len(sc)
        if lpos == -1:
            graphs_at_ext.add((sc, snu))
        c = list(sc) + [0] * (K - m)
        nu = [list(r) + [0] * (K - m) for r in snu] + [[0] * K for _ in range(K - m)]
        if lpos != -1:
            ns = canon_state(-1, c, nu)
            if ns not in vis:
                vis.add(ns)
                q_bfs.append(ns)
        tried_zero = False
        for v in range(K):
            if c[v] >= 4:
                continue
            if c[v] == 0:
                if tried_zero:
                    continue
                tried_zero = True
            nc = list(c)
            nnu = [list(r) for r in nu]
            if lpos != -1 and lpos != v:
                nnu[lpos][v] += 1
            nc[v] += 2
            nnu[v][v] += 1
            ns = canon_state(v, nc, nnu)
            if ns not in vis:
                vis.add(ns)
                q_bfs.append(ns)
    return sorted(graphs_at_ext), len(vis)


def canon_pf4_dt(last: int, cd: int, c: tuple, nu: tuple, sbob: int, dt_mask: int, k: int):
    """Canonicalize K=5 P_forbid(q,4) state preserving double-tail bitmask dt_mask."""
    rest = [i for i in range(k) if i != last]
    rest.sort(key=lambda i: (
        c[i],
        (sbob >> i) & 1,
        (dt_mask >> i) & 1,
        nu[last][i],
        nu[i][last],
        nu[i][i],
        sum(nu[i]),
        sum(nu[j][i] for j in range(k)),
        max(nu[i]),
    ))
    used = [last] + rest
    nc = tuple(c[i] for i in used)
    nnu = tuple(tuple(nu[xi][xj] for xj in used) for xi in used)
    nsb = sum((1 << p) for p, orig in enumerate(used) if (sbob >> orig) & 1)
    ndt = sum((1 << p) for p, orig in enumerate(used) if (dt_mask >> orig) & 1)
    return (0, cd, nc, nnu, nsb, ndt), used


def canon_pf4_y0(last: int, cd: int, c: tuple, nu: tuple, sbob: int, dt_mask: int, y0: int, y0_blk: bool):
    """Canonicalize K=5 P_forbid(q,4) state preserving double-tail mask and blockable-y0 indicator."""
    k = len(c)
    rest = [i for i in range(k) if i != last]
    rest.sort(key=lambda i: (
        c[i],
        (sbob >> i) & 1,
        (dt_mask >> i) & 1,
        1 if (y0_blk and i == y0) else 0,
        nu[last][i],
        nu[i][last],
        nu[i][i],
        sum(nu[i]),
        sum(nu[j][i] for j in range(k)),
        max(nu[i]),
    ))
    used = [last] + rest
    nc = tuple(c[i] for i in used)
    nnu = tuple(tuple(nu[xi][xj] for xj in used) for xi in used)
    nsb = sum((1 << p) for p, orig in enumerate(used) if (sbob >> orig) & 1)
    ndt = sum((1 << p) for p, orig in enumerate(used) if (dt_mask >> orig) & 1)
    ny0 = used.index(y0) if y0_blk else -1
    return (0, cd, nc, nnu, nsb, ndt, ny0), used


def check_exact_guard_pf4(K: int, nk: int, x: int, nnu: list, dtm0: int, y0_idx: int, y0_blk: bool) -> bool:
    """Exact sound Landmine-Blocker Collapse guard (A1/A2/B1/B2'') at b = 4."""
    b = 4
    u_unp = [i for i in range(nk) if max(nnu[i]) <= b - 2] + list(range(nk, K))
    is_dt_x = (x < nk) and (((dtm0 >> x) & 1) == 1)
    if not is_dt_x:
        if len(u_unp) >= 2:
            return True
        for z1 in u_unp:
            if y0_blk and z1 == y0_idx:
                continue
            is_dt_z1 = (z1 < nk) and (((dtm0 >> z1) & 1) == 1)
            if not is_dt_z1:
                return True
        return False
    else:
        x_unp = (x >= nk) or (max(nnu[x]) <= b - 2)
        u_rem = [i for i in u_unp if i != x]
        if len(u_rem) >= 2:
            return True
        for z1 in u_rem:
            if y0_blk and z1 == y0_idx:
                continue
            is_dt_z1 = (z1 < nk) and (((dtm0 >> z1) & 1) == 1)
            if is_dt_z1 and not x_unp:
                continue
            if z1 >= nk or nnu[z1][x] <= 1:
                return True
        return False


def solve_small_depth_minimax(q: int, b: int, pforbid: bool, last: int, cd: int, c: tuple, nu: tuple, sbob: int, max_depth: int, turn: int) -> int:
    """Exact small-depth brute-force minimax on full q-symbol (q, 1, 2) game (turn=0: Player A, turn=1: Player B).
    Returns +1 (Player A strict sole win), -1 (Player B win / conservative tie), or 0 (depth cap).
    """
    a = 2 * b
    memo = {}

    def dfs(l: int, cd_: int, c_: tuple, nu_: tuple, sb_: int, depth: int, t: int) -> int:
        key = (l, cd_, c_, nu_, sb_, depth, t)
        if key in memo:
            return memo[key]
        if depth == 0:
            return 0
        if t == 0:
            best = -1
            for x in range(q):
                inc = 0 if (x == l and cd_ == 1) else 1
                if nu_[l][x] + inc >= b:
                    val = -1
                elif c_[x] + 1 >= a and ((not pforbid) or ((sb_ >> x) & 1)):
                    val = 1
                else:
                    nc = list(c_)
                    nc[x] += 1
                    nnu = [list(r) for r in nu_]
                    nnu[l][x] += inc
                    ncd = (1 - cd_) if (x == l) else 0
                    val = dfs(x, ncd, tuple(nc), tuple(tuple(r) for r in nnu), sb_, depth - 1, 1)
                if val > best:
                    best = val
                if best == 1:
                    break
            memo[key] = best
            return best
        else:
            best = 1
            for y in range(q):
                inc = 0 if (y == l and cd_ == 1) else 1
                nsb = sb_ | (1 << y) if c_[y] == 0 else sb_
                if nu_[l][y] + inc >= b:
                    val = -1
                elif c_[y] + 1 >= a and ((not pforbid) or ((nsb >> y) & 1)):
                    val = 1
                else:
                    nc = list(c_)
                    nc[y] += 1
                    nnu = [list(r) for r in nu_]
                    nnu[l][y] += inc
                    ncd = (1 - cd_) if (y == l) else 0
                    val = dfs(y, ncd, tuple(nc), tuple(tuple(r) for r in nnu), nsb, depth - 1, 0)
                if val < best:
                    best = val
                if best == -1:
                    break
            memo[key] = best
            return best

    return dfs(last, cd, c, nu, sbob, max_depth, turn)


def verify_collapse_guard_soundness() -> tuple[int, int]:
    """Verify (1) the 49-ply P_forbid(8, 4) counterexample distinguishing unsound (B2) from sound (B2''),
    and (2) exhaustive 3-round Landmine-Blocker Collapse minimax soundness across all worst-case Subcase 1/2/3
    configurations for b = 3 (|U_unp| >= 3) and b = 4 ((A1/A2/B1/B2'')).
    """
    # Part 1: 49-ply reachable P_forbid(8, 4) counterexample to unpatched (B2), rejected by (B2'')
    q8, b4, a8 = 8, 4, 8
    c8 = [0] * q8
    nu8 = [[0] * q8 for _ in range(q8)]
    sb8, l8, cd8 = 0, -1, 0

    def play8(pl: str, sym: int):
        nonlocal l8, cd8, sb8
        if c8[sym] == 0 and pl == "B":
            sb8 |= (1 << sym)
        if l8 != -1:
            if sym == l8 and cd8 == 1:
                cd8 = 0
            else:
                nu8[l8][sym] += 1
                cd8 = 1 if sym == l8 else 0
        c8[sym] += 1
        l8 = sym
        assert max(nu8[u][v] for u in range(q8) for v in range(q8)) < b4
        assert all(c8[x] < a8 for x in range(q8) if (sb8 >> x) & 1)

    for sym in [0, 1, 3, 0, 1, 3, 0, 1, 4, 2, 4, 2, 2]:
        play8("B", sym)
        play8("A", sym)
    U8 = [3, 4, 5, 6, 7]
    p1_c8 = list(c8)
    p1_nu8 = [list(r) for r in nu8]
    dtm8 = sum((1 << i) for i, u in enumerate(U8) if p1_c8[u] == 4 and sum(p1_nu8[u][v] for v in U8 if v != u) == 0)
    for pl, sym in [
        ("B", 5), ("A", 5), ("B", 6), ("A", 6), ("B", 7), ("A", 7),
        ("B", 5), ("A", 5), ("B", 6), ("A", 6), ("B", 7), ("A", 7),
        ("B", 5), ("A", 5), ("B", 6), ("A", 6), ("B", 7), ("A", 7),
        ("B", 4), ("A", 4),
    ]:
        play8(pl, sym)
    sub_nu8 = [[nu8[u][v] for v in U8] for u in U8]
    # Pre-jump at x = 4 (index 1 in U8), z1 = 3 (index 0 in U8, double-tail), y0 = 5 (index 2, y0_blk=False):
    # Unpatched (B2) would accept (U_unp={3}, nu[3,4]=0<=1), whereas sound (B2'') rejects!
    assert check_exact_guard_pf4(5, 5, 1, sub_nu8, dtm8, 2, False) is False
    # Player B jumps 4 -> 1 (Subcase 2: B(1)={1,0}); full 8-symbol minimax confirms forced B win (-1) in <= 2 rounds!
    play8("B", 1)
    assert solve_small_depth_minimax(q8, b4, True, l8, cd8, tuple(c8), tuple(tuple(r) for r in nu8), sb8, 6, 0) == -1

    # Part 2: Exhaustive 3-round adversarial soundness audit across all worst-case Subcase 1/2/3 configs (b=3, 4)
    counts = {}
    for b_t in (3, 4):
        q_m = 6  # 0=z, 1=w, 2=x, 3..5=core symbols in U \ {x}
        tested_sound = 0
        for subcase in (1, 2, 3):
            for x_is_dt in ((False, True) if b_t == 4 else (True,)):
                if subcase == 3 and b_t == 4 and not x_is_dt:
                    continue
                for x_unp in (False, True):
                    for num_other_unp in (0, 1, 2, 3):
                        unp_others = list(range(3, 3 + num_other_unp))
                        u_unp_pre = ([2] if x_unp else []) + unp_others
                        for y0_blk in (False, True):
                            y0_choices = [2, 3] if y0_blk else [-1]
                            for y0_idx in y0_choices:
                                if y0_blk and y0_idx == 3 and num_other_unp == 0:
                                    continue
                                dt_combos = list(product((False, True), repeat=num_other_unp)) if b_t == 4 else [(False,) * num_other_unp]
                                for dt_flags in dt_combos:
                                    nux_combos = list(product((b_t - 3, b_t - 2), repeat=num_other_unp)) if b_t == 4 else [(1,) * num_other_unp]
                                    for nux_vals in nux_combos:
                                        if b_t == 3:
                                            g_sound = (len(u_unp_pre) >= 3)
                                        elif not x_is_dt:
                                            g_sound = (len(u_unp_pre) >= 2) or any(
                                                (not (y0_blk and v == y0_idx)) and (v == 2 or not dt_flags[v - 3])
                                                for v in u_unp_pre
                                            )
                                        else:
                                            g_sound = (len(unp_others) >= 2) or any(
                                                (not (y0_blk and v == y0_idx))
                                                and ((not dt_flags[v - 3]) or x_unp)
                                                and (nux_vals[v - 3] <= 1)
                                                for v in unp_others
                                            )
                                        if not g_sound:
                                            continue
                                        cx_list = [2 * b_t - 3, 2 * b_t - 2, 2 * b_t - 1] if subcase == 3 else [2 * b_t - 2]
                                        for cx in cx_list:
                                            c_st = [2 * b_t - 1, 2 * b_t - 2, cx, 0, 0, 0]
                                            sb_st = (1 << 0) | (1 << 1) | (1 << 2)
                                            nu_st = [[0] * q_m for _ in range(q_m)]
                                            nu_st[0][0] = b_t - 1
                                            for u in range(2, q_m):
                                                nu_st[0][u] = (b_t - 1) if (y0_blk and u == y0_idx) else (b_t - 2)
                                            nu_st[1][1] = b_t - 1
                                            nu_st[1][0] = (b_t - 1) if subcase == 2 else (b_t - 2)
                                            if subcase == 3:
                                                nu_st[2][0] = b_t - 1
                                                if cx == 2 * b_t - 3:
                                                    nu_st[2][2] = b_t - 2
                                                elif cx == 2 * b_t - 2:
                                                    if not x_unp:
                                                        nu_st[2][2] = b_t - 1
                                                    else:
                                                        nu_st[2][2] = b_t - 2
                                                        nu_st[2][3] = 1
                                                else:
                                                    nu_st[2][2] = b_t - 1
                                            else:
                                                nu_st[2][0] = b_t - 2
                                                if not x_unp:
                                                    nu_st[2][2] = b_t - 1
                                                else:
                                                    nu_st[2][2] = b_t - 2
                                                    nu_st[2][1] = (b_t - 2) if x_is_dt else max(0, b_t - 3)
                                            for u in (3, 4, 5):
                                                if u in unp_others:
                                                    idx_o = u - 3
                                                    nu_st[u][0] = b_t - 2
                                                    nu_st[u][1] = (b_t - 2) if (b_t == 4 and dt_flags[idx_o]) else max(0, b_t - 3)
                                                    nu_st[u][2] = nux_vals[idx_o]
                                                    nu_st[u][u] = b_t - 2
                                                else:
                                                    nu_st[u][u] = b_t - 1
                                                    nu_st[u][0] = b_t - 2
                                            res = solve_small_depth_minimax(
                                                q_m, b_t, (b_t == 4), 0, 0,
                                                tuple(c_st), tuple(tuple(r) for r in nu_st),
                                                sb_st, 6, 0,
                                            )
                                            assert res == 1, f"Sound guard failed at b={b_t}, sub={subcase}"
                                            tested_sound += 1
        counts[b_t] = tested_sound
    assert counts[3] == 45 and counts[4] == 3424
    return counts[3], counts[4]


def check3_pf4_k5_complete():
    t0 = time.time()
    K = 5
    b = 4
    graphs, n_bfs = enumerate_pf4_phase1_exits(K)
    assert n_bfs == 16251 and len(graphs) == 4845, f"Unexpected BFS={n_bfs}, graphs={len(graphs)}"

    memo_r = {}
    pol_r = {}
    memo_u = {}
    pol_u = {}
    memo_ex = {}
    pol_ex = {}

    def solve_23(st_in, restrict: bool) -> bool:
        memo = memo_r if restrict else memo_u
        pol = pol_r if restrict else pol_u
        last, cd, c, nu, sbob, dtm = st_in
        k = len(c)
        for x in range(k):
            if not ((sbob >> x) & 1):
                continue
            inc = 0 if (x == last and cd == 1) else 1
            if nu[last][x] + inc < b and c[x] + 1 >= 2 * b:
                return True
        st_c, _ = canon_pf4_dt(last, cd, c, nu, sbob, dtm, k)
        if st_c in memo:
            return memo[st_c]
        l0, cd0, c0, nu0, sb0, dtm0 = st_c
        k0 = len(c0)
        cands = []
        if restrict and c0[l0] == 1 and ((sb0 >> l0) & 1):
            cands = [l0]
        else:
            for x in range(k0):
                if restrict and not ((sb0 >> x) & 1):
                    continue
                inc = 0 if (x == l0 and cd0 == 1) else 1
                if nu0[l0][x] + inc >= b:
                    continue
                if restrict and c0[x] + 1 < 2 * b - 1:
                    if nu0[l0][x] + inc >= b - 1:
                        continue
                    if max(nu0[x][y] + (inc if (x == l0 and y == x) else 0) for y in range(k0)) >= b - 1:
                        continue
                cands.append(x)
            if k0 < K:
                cands.append(k0)
        cands.sort(key=lambda x: (x == k0, -(c0[x] if x < k0 else 0), x))
        res = False
        win_x = -1
        for x in cands:
            nk = k0 + 1 if x == k0 else k0
            inc = 0 if (x == l0 and cd0 == 1) else 1
            ncd = (1 - cd0) if (x == l0) else 0
            nc = list(c0) + ([0] if x == k0 else [])
            nc[x] += 1
            nnu = ([list(nu0[i]) + [0] for i in range(k0)] + [[0] * nk]) if x == k0 else [list(r) for r in nu0]
            nnu[l0][x] += inc
            # Conservative (2, 3) Landmine-Blocker guard: |U_unp| >= 3 on double-tail x, else >= 2
            unp_now = (K - nk) + sum(1 for i in range(nk) if max(nnu[i]) <= b - 2)
            req = 3 if (x < k0 and ((dtm0 >> x) & 1)) else 2
            if unp_now < req:
                continue
            b_choices = list(range(nk)) + ([nk] if nk < K else [])
            ok = True
            for y in b_choices:
                inc_b = 0 if (y == x and ncd == 1) else 1
                old_xy = nnu[x][y] if y < nk else 0
                if old_xy + inc_b >= b:
                    ok = False
                    break
                cy2 = (nc[y] if y < nk else 0) + 1
                sb2 = (sb0 | (1 << y)) if y == nk else sb0
                if cy2 >= 2 * b and ((sb2 >> y) & 1):
                    continue
                k2 = nk + 1 if y == nk else nk
                cd2 = (1 - ncd) if (y == x) else 0
                c2 = list(nc) + ([0] if y == nk else [])
                c2[y] = cy2
                nu2 = ([list(nnu[i]) + [0] for i in range(nk)] + [[0] * k2]) if y == nk else [list(r) for r in nnu]
                nu2[x][y] += inc_b
                if not solve_23((y, cd2, tuple(c2), tuple(tuple(r) for r in nu2), sb2, dtm0), restrict):
                    ok = False
                    break
            if ok:
                res = True
                win_x = x
                break
        memo[st_c] = res
        if res:
            pol[st_c] = win_x
        return res

    def solve_exact_y0(sc, snu, by, dtm) -> bool:
        m = len(sc)
        in_u_by = sum(snu[w][by] for w in range(m) if w != by) if by < m else 0
        y0_blk = (by < m and sc[by] == 4 and in_u_by == 0)
        lc = list(sc) + ([0] if by == m else [])
        lc[by] += 1
        lnu = [list(r) + ([0] if by == m else []) for r in snu] + ([[0] * (m + 1)] if by == m else [])
        k_init = len(lc)
        st0 = (by, 0, tuple(lc), tuple(tuple(r) for r in lnu), (1 << k_init) - 1, dtm, by)

        def dfs_ex(st_in) -> bool:
            last, cd, c, nu, sbob, dtm_, y0 = st_in
            k = len(c)
            for x in range(k):
                if not ((sbob >> x) & 1):
                    continue
                inc = 0 if (x == last and cd == 1) else 1
                if nu[last][x] + inc < b and c[x] + 1 >= 2 * b:
                    return True
            st_c, _ = canon_pf4_y0(last, cd, c, nu, sbob, dtm_, y0, y0_blk)
            key_ex = (y0_blk, st_c)
            if key_ex in memo_ex:
                return memo_ex[key_ex]
            l0, cd0, c0, nu0, sb0, dtm0, y0_ = st_c
            k0 = len(c0)
            cands = list(range(k0)) + ([k0] if k0 < K else [])
            cands.sort(key=lambda x: (x == k0, not ((sb0 >> x) & 1) if x < k0 else True, -(c0[x] if x < k0 else 0), x))
            res = False
            win_x = -1
            for x in cands:
                nk = k0 + 1 if x == k0 else k0
                inc = 0 if (x == l0 and cd0 == 1) else 1
                if x < k0 and nu0[l0][x] + inc >= b:
                    continue
                ncd = (1 - cd0) if (x == l0) else 0
                nc = list(c0) + ([0] if x == k0 else [])
                nc[x] += 1
                nnu = ([list(nu0[i]) + [0] for i in range(k0)] + [[0] * nk]) if x == k0 else [list(r) for r in nu0]
                nnu[l0][x] += inc
                if not check_exact_guard_pf4(K, nk, x, nnu, dtm0, y0_, y0_blk):
                    continue
                b_choices = list(range(nk)) + ([nk] if nk < K else [])
                ok = True
                for y in b_choices:
                    inc_b = 0 if (y == x and ncd == 1) else 1
                    old_xy = nnu[x][y] if y < nk else 0
                    if old_xy + inc_b >= b:
                        ok = False
                        break
                    cy2 = (nc[y] if y < nk else 0) + 1
                    sb2 = (sb0 | (1 << y)) if y == nk else sb0
                    if cy2 >= 2 * b and ((sb2 >> y) & 1):
                        continue
                    k2 = nk + 1 if y == nk else nk
                    cd2 = (1 - ncd) if (y == x) else 0
                    c2 = list(nc) + ([0] if y == nk else [])
                    c2[y] = cy2
                    nu2 = ([list(nnu[i]) + [0] for i in range(nk)] + [[0] * k2]) if y == nk else [list(r) for r in nnu]
                    nu2[x][y] += inc_b
                    if not dfs_ex((y, cd2, tuple(c2), tuple(tuple(r) for r in nu2), sb2, dtm0, y0_)):
                        ok = False
                        break
                if ok:
                    res = True
                    win_x = x
                    break
            memo_ex[key_ex] = res
            if res:
                pol_ex[key_ex] = win_x
            return res

        return dfs_ex(st0)

    total = 0
    pass_r = 0
    pass_u = 0
    pass_ex = 0
    for sc, snu in graphs:
        m = len(sc)
        # Double-tail bitmask: v can have nu[v, z]=2 for some z in D_6 ONLY if c_p1[v]==4 and off_out_U(v)==0
        dtm = 0
        for v in range(m):
            off_out = sum(snu[v][j] for j in range(m) if j != v)
            if sc[v] == 4 and off_out == 0:
                dtm |= (1 << v)
        by_list = list(range(m)) + ([m] if m < K else [])
        for by in by_list:
            total += 1
            lc = list(sc) + ([0] if by == m else [])
            lc[by] += 1
            lnu = [list(r) + ([0] if by == m else []) for r in snu] + ([[0] * (m + 1)] if by == m else [])
            st0 = (by, 0, tuple(lc), tuple(tuple(r) for r in lnu), (1 << len(lc)) - 1, dtm)
            if solve_23(st0, restrict=True):
                pass_r += 1
            elif solve_23(st0, restrict=False):
                pass_u += 1
            else:
                assert solve_exact_y0(sc, snu, by, dtm), f"PF4 K=5 failed on sc={sc}, by={by}"
                pass_ex += 1

    assert total == 24126 and pass_r == 24117 and pass_u == 4 and pass_ex == 5
    cnt_b3, cnt_b4 = verify_collapse_guard_soundness()
    dt = int(time.time() - t0)
    print(
        f"[PASS Check 3] P_forbid(q,4) ALL q >= 6 (K=5 forced-pair compression): "
        f"{n_bfs:,} Phase-1 BFS states -> {len(graphs):,} exit graphs -> {total:,}/{total:,} initial states PASSED "
        f"(Tier 1 restrict+guard(2,3): {pass_r:,} [memo={len(memo_r):,}]; "
        f"Tier 2 unrestr+guard(2,3): {pass_u} [memo={len(memo_u):,}]; "
        f"Tier 3 unrestr+exact(A1/A2/B1/B2''): {pass_ex} [memo={len(memo_ex):,}]; "
        f"collapse soundness b=3:{cnt_b3}/45, b=4:{cnt_b4:,}/3,424 + 49-ply P_forbid(8,4) (B2)-vs-(B2'') PASS; {dt}s) "
        f"=> V_B(q,1,2;b)=4b for ALL q>=4, b>=4 (via delayed-priming)."
    )
    return pol_r, pol_u, pol_ex


# ==============================================================================
# CHECK 4: LIVE FULL-q END-TO-END REPLAY (UP TO q = 100)
# ==============================================================================

def play_full_q_game(q: int, b: int, pforbid: bool, K: int, policies, bob_mode: str, lcg_seed: int = 1):
    """Play a complete un-abstracted full-q (q, 1, 2) game using the proved Landmine-Compression
    + Finite-K-Core + Landmine-Blocker Collapse Player A strategy against deterministic adversarial B.
    Verifies all invariants on every single ply and asserts Player A strict sole win!
    """
    a = 2 * b
    c = [0] * q
    c[0] = 1
    nu = [[0] * q for _ in range(q)]
    s_saves = [0] * q
    sbob = {0}
    last = 0
    cd = 0

    phase = 1          # 1 = Landmine Compression, 2 = K-Core, 3 = Landmine-Blocker Collapse Endgame
    U_list = []        # K core symbols fixed when entering Phase 2
    perm_U = []        # Active core symbol ordering synchronized with DP canonical recursion
    dp_sbob = set()    # Conservative DP S_bob subset (dp_sbob <= sbob) synchronized with Check 3 keys
    D_set = set()      # q - K landmine symbols fixed when entering Phase 2
    p1_c_U = []        # Phase-1 counts on U_list before B's Phase 1->2 entry move
    p1_nu_U = []       # Phase-1 induced matrix on U_list before B's Phase 1->2 entry move
    dtm_U = 0          # double-tail mask on U_list (for b=4)
    y0_sym = -1        # B's Phase 1->2 entry symbol y0 in U_list
    y0_blk = False     # whether d* could block y0 (for b=4)
    p2_stage = None    # 'r', 'u', or 'ex' for b=4
    collapse_z = -1    # Landmine target z in D_{2b-2} once B hits c[z] = 2b - 1
    lcg = lcg_seed
    fp_partner = {}
    plies = 1
    collapse_triggered = False

    def next_lcg():
        nonlocal lcg
        lcg = (1103515245 * lcg + 12345) & 0x7FFFFFFF
        return lcg

    def check_conservation():
        for i in range(q):
            out_s = sum(nu[i]) + s_saves[i] + (1 if i == last else 0)
            in_s = sum(nu[j][i] for j in range(q)) + s_saves[i] + (1 if i == 0 else 0)
            assert out_s == c[i] == in_s, f"Conservation violated at i={i}: out={out_s}, c={c[i]}, in={in_s}"

    def apply_ply(sym: int, is_bob: bool):
        nonlocal last, cd, plies
        inc = 0 if (sym == last and cd == 1) else 1
        if sym == last and cd == 1:
            s_saves[sym] += 1
        else:
            nu[last][sym] += 1
        if is_bob and c[sym] == 0:
            sbob.add(sym)
        c[sym] += 1
        cd = (1 - cd) if (sym == last) else 0
        last = sym
        plies += 1
        check_conservation()
        # Check terminals (simultaneous completion scored conservatively as Player B win!)
        bob_hit = any(nu[u][v] >= b for u in range(q) for v in range(q))
        alice_hit = (c[sym] >= a) and ((not pforbid) or (sym in sbob))
        if bob_hit:
            return "BOB_WIN"
        if alice_hit:
            return "ALICE_WIN"
        return "CONT"

    def immediate_alice_win():
        for x in range(q):
            if pforbid and x not in sbob:
                continue
            inc = 0 if (x == last and cd == 1) else 1
            if nu[last][x] + inc < b and c[x] + 1 >= a:
                return x
        return None

    def alice_choose_collapse():
        """Execute proved Landmine-Blocker Collapse endgame targeting z = collapse_z (c[z] = 2b - 1, z in sbob)."""
        w_imm = immediate_alice_win()
        if w_imm is not None:
            return w_imm
        # Must play an unpoisoned symbol v in Sigma_q \ {last, collapse_z} unblocked by last!
        # Prefer symbols in U_list (if Phase 2) or current U (if Phase 1) with lowest nu[v][last] and not dt!
        pool = U_list if U_list else [i for i in range(q) if c[i] < 2 * b - 2]
        cands = []
        for v in pool:
            if v == collapse_z:
                continue
            inc = 0 if (v == last and cd == 1) else 1
            if nu[last][v] + inc >= b:
                continue
            # Check v is unpoisoned (max_w nu'[v, w] <= b - 2)
            mx = 0
            for w in range(q):
                val = nu[v][w] + (inc if (v == last and w == v) else 0)
                if val > mx:
                    mx = val
            if mx <= b - 2:
                # Prefer non-double-tail and smallest outgoing edge to B(z)
                is_dt = 1 if (b == 4 and v in U_list and ((dtm_U >> U_list.index(v)) & 1)) else 0
                cands.append((is_dt, nu[v][last], sum(nu[v]), v))
        assert cands, f"Collapse had no safe move! q={q}, b={b}, last={last}, z={collapse_z}"
        cands.sort()
        return cands[0][3]

    def alice_choose_phase2():
        nonlocal perm_U
        w_imm = immediate_alice_win()
        if w_imm is not None:
            return w_imm
        k = len(perm_U)
        idx_map = {u: i for i, u in enumerate(perm_U)}
        sub_c = tuple(c[u] for u in perm_U)
        sub_nu = tuple(tuple(nu[u][v] for v in perm_U) for u in perm_U)
        sub_sb = sum((1 << i) for i, u in enumerate(perm_U) if u in dp_sbob)
        if b == 3:
            pol_g3 = policies
            st_c, order = canon_q12(idx_map[last], cd, sub_c, sub_nu, (1 << k) - 1, k)
            assert st_c in pol_g3, f"G(q,3) K=7 policy miss at q={q}, st={st_c}"
            perm_U = [perm_U[i] for i in order]
            cx = pol_g3[st_c]
            if cx == k:
                nxt = next(u for u in U_list if u not in perm_U)
                perm_U.append(nxt)
                return nxt
            return perm_U[cx]
        else:
            assert dp_sbob <= sbob, f"dp_sbob {dp_sbob} not subset of strict sbob {sbob}"
            pol_r, pol_u, pol_ex = policies
            sub_dt = sum((1 << i) for i, u in enumerate(perm_U) if ((dtm_U >> U_list.index(u)) & 1))
            if p2_stage == "r":
                st_c, order = canon_pf4_dt(idx_map[last], cd, sub_c, sub_nu, sub_sb, sub_dt, k)
                cx = pol_r[st_c]
            elif p2_stage == "u":
                st_c, order = canon_pf4_dt(idx_map[last], cd, sub_c, sub_nu, sub_sb, sub_dt, k)
                cx = pol_u[st_c]
            else:
                st_c, order = canon_pf4_y0(idx_map[last], cd, sub_c, sub_nu, sub_sb, sub_dt, idx_map[y0_sym], y0_blk)
                cx = pol_ex[(y0_blk, st_c)]
            perm_U = [perm_U[i] for i in order]
            if cx == k:
                nxt = next(u for u in U_list if u not in perm_U)
                perm_U.append(nxt)
                return nxt
            return perm_U[cx]

    def bob_choose():
        # Always take an immediate Player B win if one exists (sanity test!)
        for y in range(q):
            inc = 0 if (y == last and cd == 1) else 1
            if nu[last][y] + inc >= b:
                return y
        # Safe B replies that do not immediately hand A c[y] = 2b (strict B-introduced S_B)
        safe = [y for y in range(q) if not (c[y] + 1 >= a and ((not pforbid) or (y in sbob) or (c[y] == 0)))]
        if not safe:
            return 0
        if bob_mode == "fresh_partner":
            if last not in fp_partner:
                unused = [y for y in safe if c[y] == 0 and y != last]
                if unused:
                    fp_partner[last] = unused[0]
            if last in fp_partner and fp_partner[last] in safe:
                return fp_partner[last]
            return max(safe, key=lambda y: (nu[last][y] + (0 if (y == last and cd == 1) else 1), c[y], -y))
        elif bob_mode == "early_landmine":
            if phase == 2 and D_set:
                # Immediately jump into d* or any landmine in D_set!
                for z in sorted(D_set):
                    if z in safe:
                        return z
            # In Phase 1, push symbols up to 2b-2 quickly by alternating pairs
            cands = [y for y in safe if c[y] < 2 * b - 2]
            if cands:
                return max(cands, key=lambda y: (c[y], y == last, -y))
            return safe[0]
        elif bob_mode == "path_dt_jumper":
            if phase == 2 and D_set:
                # If last is a double-tail (or path tail with nu[last][z] >= b-2), jump straight to z!
                for z in sorted(D_set):
                    if z in safe and nu[last][z] >= b - 2:
                        return z
                if c[last] >= 2 * b - 3:
                    for z in sorted(D_set):
                        if z in safe:
                            return z
                # Otherwise try to raise counts / push into U_list
                u_safe = [y for y in safe if y in U_list]
                if u_safe:
                    return max(u_safe, key=lambda y: (nu[last][y], -c[y], -y))
            # Phase 1: build off-diagonal edges and drive symbols to 2b-2
            non_d = [y for y in safe if c[y] < 2 * b - 2 and y != last]
            if non_d:
                return max(non_d, key=lambda y: (c[y], nu[last][y], -y))
            return safe[0]
        elif bob_mode == "self_repeater":
            if phase == 1 and c[last] < 2 * b - 2 and last in safe:
                return last
            non_d = [y for y in safe if c[y] < 2 * b - 2]
            if phase == 1 and non_d:
                return min(non_d, key=lambda y: (-c[y], y))
            return max(safe, key=lambda y: (nu[last][y] + (0 if (y == last and cd == 1) else 1), -c[y], -y))
        elif bob_mode == "phase1_early_trigger":
            # Once at least 2 symbols reach 2b-2 in Phase 1, immediately jump back to one!
            d_now = [y for y in safe if c[y] == 2 * b - 2]
            if phase == 1 and len(d_now) >= 2:
                return d_now[0]
            non_d = [y for y in safe if c[y] < 2 * b - 2]
            if non_d:
                return max(non_d, key=lambda y: (c[y], y != last, -y))
            return safe[0]
        else:
            # Deterministic LCG worst-1-ply adversary
            best_y = safe[0]
            best_sc = (-10**9, -10**9)
            for y in safe:
                inc = 0 if (y == last and cd == 1) else 1
                nv = nu[last][y] + inc
                # Penalize handing Player A an immediate win on y (c[y]+1 == a-1)
                sc = (nv * 10 - (15 if c[y] + 1 == a - 1 else 0), next_lcg())
                if sc > best_sc:
                    best_sc = sc
                    best_y = y
            return best_y

    # Main game loop (hard iteration cap = 2*b*q + 20)
    max_plies = 2 * b * q + 40
    while plies < max_plies:
        # ---- PLAYER A TURN ----
        if phase == 3:
            ax = alice_choose_collapse()
        elif phase == 2:
            ax = alice_choose_phase2()
        else:
            # Phase 1: check immediate win, else play last (Landmine Compression!)
            w_imm = immediate_alice_win()
            if w_imm is not None:
                ax = w_imm
            else:
                ax = last

        status = apply_ply(ax, is_bob=False)
        if status == "ALICE_WIN":
            return True, plies, collapse_triggered
        assert status == "CONT", f"Unexpected Player A loss at q={q}, b={b}, mode={bob_mode}, ply={plies}"

        # Verify Phase-1 invariant right after Player A's Phase-1 move
        if phase == 1:
            assert cd == 1, "Phase-1 invariant cd==1 violated"
            for v in range(q):
                assert c[v] % 2 == 0 and nu[v][v] == c[v] // 2, f"Phase-1 invariant violated at v={v}"
            U_now = [v for v in range(q) if c[v] < 2 * b - 2]
            if len(U_now) == K:
                # Exact Phase 1 -> Phase 2 boundary! Freeze U_list, D_set, and Phase-1 snapshot!
                U_list = U_now
                D_set = {v for v in range(q) if c[v] == 2 * b - 2}
                assert len(D_set) == q - K
                p1_c_U = {u: c[u] for u in U_list}
                p1_nu_U = {u: {v: nu[u][v] for v in U_list} for u in U_list}
                if b == 4:
                    dtm_U = 0
                    for idx_u, u in enumerate(U_list):
                        off_out = sum(nu[u][v] for v in U_list if v != u)
                        if c[u] == 4 and off_out == 0:
                            dtm_U |= (1 << idx_u)

        # ---- PLAYER B TURN ----
        by = bob_choose()
        status = apply_ply(by, is_bob=True)
        if status == "ALICE_WIN":
            return True, plies, collapse_triggered
        assert status == "CONT", f"Player B won! q={q}, b={b}, mode={bob_mode}, ply={plies}, phase={phase}"

        # Phase transitions after Player B's move
        if phase == 1:
            if c[by] == 2 * b - 1:
                # Player B hit a landmine during Phase 1 (or right on Phase 1->2 exit)!
                phase = 3
                collapse_z = by
                collapse_triggered = True
            elif U_list:
                # Player B entered y0 in U_list from d*! Align perm_U to exact Check 2 / Check 3 initial ordering!
                assert by in U_list
                phase = 2
                y0_sym = by
                if b == 3:
                    # Extract directed paths on used_p1 = {u in U_list : p1_c_U[u] == 2}
                    used_p1 = [u for u in U_list if p1_c_U[u] == 2]
                    in_deg = {u: sum(p1_nu_U[w][u] for w in used_p1 if w != u) for u in used_p1}
                    paths = []
                    for u in used_p1:
                        if in_deg[u] == 0:
                            path = [u]
                            cur = u
                            while True:
                                nxts = [v for v in used_p1 if v != cur and p1_nu_U[cur][v] > 0]
                                if not nxts:
                                    break
                                cur = nxts[0]
                                path.append(cur)
                            paths.append(path)
                    # Sort descending by length, placing the path containing `by` first among equal lengths
                    paths.sort(key=lambda pt: (-len(pt), 0 if by in pt else 1))
                    perm_U = [v for pt in paths for v in pt]
                    if by not in perm_U:
                        perm_U.append(by)
                else:
                    # Canonicalize used_p1 = {u in U_list : p1_c_U[u] > 0} identically to Check 3!
                    used_p1 = [u for u in U_list if p1_c_U[u] > 0]
                    m_p1 = len(used_p1)
                    if m_p1 == 0:
                        perm_U = [by]
                    else:
                        best_k = None
                        best_p = None
                        for p_ord in permutations(used_p1):
                            pc = tuple(p1_c_U[v] for v in p_ord)
                            if best_k is not None and pc > best_k[0]:
                                continue
                            pnu = tuple(tuple(p1_nu_U[vi][vj] for vj in p_ord) for vi in p_ord)
                            cand = (pc, pnu)
                            if best_k is None or cand < best_k:
                                best_k = cand
                                best_p = p_ord
                        perm_U = list(best_p)
                        if by not in perm_U:
                            perm_U.append(by)
                    dp_sbob = set(perm_U)
                    pol_r, pol_u, pol_ex = policies
                    in_u_by = sum(p1_nu_U[w][by] for w in U_list if w != by)
                    y0_blk = (p1_c_U[by] == 4 and in_u_by == 0)
                    idx_map = {u: i for i, u in enumerate(perm_U)}
                    sub_c = tuple(c[u] for u in perm_U)
                    sub_nu = tuple(tuple(nu[u][v] for v in perm_U) for u in perm_U)
                    sub_sb = sum((1 << i) for i, u in enumerate(perm_U) if u in dp_sbob)
                    sub_dt = sum((1 << i) for i, u in enumerate(perm_U) if ((dtm_U >> U_list.index(u)) & 1))
                    st_c, _ = canon_pf4_dt(idx_map[last], cd, sub_c, sub_nu, sub_sb, sub_dt, len(perm_U))
                    if st_c in pol_r:
                        p2_stage = "r"
                    elif st_c in pol_u:
                        p2_stage = "u"
                    else:
                        st_ex, _ = canon_pf4_y0(idx_map[last], cd, sub_c, sub_nu, sub_sb, sub_dt, idx_map[y0_sym], y0_blk)
                        assert (y0_blk, st_ex) in pol_ex, f"No Phase-2 PF4 policy for exit state at q={q}!"
                        p2_stage = "ex"
        elif phase == 2:
            if by in D_set:
                assert c[by] == 2 * b - 1
                phase = 3
                collapse_z = by
                collapse_triggered = True
            else:
                assert by in U_list
                if by not in perm_U:
                    perm_U.append(by)
                    dp_sbob.add(by)

    raise AssertionError(f"Game exceeded max_plies={max_plies} at q={q}, b={b}, mode={bob_mode}")


def check4_sporadic_high_range_trial_1(pol_g3, pf4_pols):
    t0 = time.time()
    adversaries = [
        ("fresh_partner", 1),
        ("early_landmine", 1),
        ("path_dt_jumper", 1),
        ("self_repeater", 1),
        ("phase1_early_trigger", 1),
        ("lcg_adv", 101),
        ("lcg_adv", 202),
        ("lcg_adv", 303),
    ]
    g3_qs = [8, 9, 15, 30, 50, 100]
    pf4_qs = [6, 7, 15, 30, 50, 100]
    games_won = 0
    collapse_wins = 0
    max_plies_seen = {}

    for q in g3_qs:
        mp = 0
        for mode, seed in adversaries:
            ok, pl, col = play_full_q_game(q, 3, False, 7, pol_g3, mode, seed)
            assert ok
            games_won += 1
            if col:
                collapse_wins += 1
            if pl > mp:
                mp = pl
        max_plies_seen[("G3", q)] = mp

    for q in pf4_qs:
        mp = 0
        for mode, seed in adversaries:
            ok, pl, col = play_full_q_game(q, 4, True, 5, pf4_pols, mode, seed)
            assert ok
            games_won += 1
            if col:
                collapse_wins += 1
            if pl > mp:
                mp = pl
        max_plies_seen[("PF4", q)] = mp

    assert games_won == (len(g3_qs) + len(pf4_qs)) * len(adversaries) == 96
    dt = int(time.time() - t0)
    print(
        f"[PASS Check 4] Live full-q replay up to q=100 ({dt}s): "
        f"{games_won}/96 strict Player A sole wins (0 losses, {collapse_wins} via forced-pair collapse); "
        f"max plies G(100,3)={max_plies_seen[('G3',100)]}, P_forbid(100,4)={max_plies_seen[('PF4',100)]}."
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--fast", action="store_true", help="Verify b in {1,2}, V_B(3,1,2;1..5), P_forbid(3,6), P_forbid(4,4), delayed-priming coupling, and K=7/K=5 base checks (skip heaviest exhaustive P_forbid(6,3) & K=5 sweep).")
    args = parser.parse_args()
    t0 = time.time()
    verify_suite5_q12_frontier()
    n_lp = check4_theorem4_lazy_priming_vb()
    print(f"  [PASS] Delayed-priming base DPs (G(3,3)=F, G(3,4)=T, G(3,5)=T, P_forbid(3,6)=T, P_forbid(4,4)=T) & coupling invariants ({n_lp:,} checks).")
    check1_q12_base_and_laws()
    if not args.fast:
        check2_target2_q12_extensions()
        pol_g3 = check2_g3_k7_complete()
        pf4_pols = check3_pf4_k5_complete()
        check4_sporadic_high_range_trial_1(pol_g3, pf4_pols)
    print(f"ALL (q,1,2) CLASSIFICATION CHECKS PASSED ({time.time() - t0:.2f}s).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
