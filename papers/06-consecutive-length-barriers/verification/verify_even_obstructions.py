#!/usr/bin/env python3
"""Pure-stdlib exact arithmetic verifier for even-m >= 4 structural obstructions
(Theorem 3.6):

  1. Theorem (Even-m Context-Splitting Pair-Word Obstruction, all even m >= 4):
     For copy-last: U_m = 0^m 1^m 0^{m-2} 1^2 (period 3m) has:
       - max monochromatic run length == m (strictly < m + 1);
       - all 3m cyclic length-(m+1) factors pairwise distinct (so F_{m+1}(U_m^k) <= k);
       - nu_{0^{m-2} 1^2}(U_m^k) == 2k (disjoint occurrences at [3..m+2] and [2m+1..3m]),
       giving exact asymptotic ratio 2 against ANY run-capped copy-last with threshold >= m+1.
     For Complement-A: V_m = Phi(U_m) (XOR alternating mask 1010...10) has:
       - max alternating-run length == m (strictly < m + 1);
       - all 3m cyclic length-(m+1) factors pairwise distinct (so F_{m+1}(V_m^k) <= k);
       - nu_{w_alt}(V_m^k) == 2k for w_alt = Phi_odd(0^{m-2} 1^2),
       giving exact asymptotic ratio 2 against ANY alternating-run-capped Complement-A with threshold >= m+1.
     Verified exhaustively for all even m in {4, 6, ..., 40}, plus physical game replay from both starters!

  2. Exact deterministic 3-bit B-rule exhaustion on (2, 4, 5):
     Every one of the 2^8 = 256 deterministic 3-bit B-rules is defeated at ratio >= 2
     (beta <= 1/2) by an explicit periodic/finite-cycle A-strategy!
     (Verified by exact integer cycle search in pure stdlib — zero floating point!)
"""
import collections
from fractions import Fraction
import itertools
import random
import time


def greedy_nu(seq, pat):
    L = len(pat)
    n = len(seq)
    cnt = i = 0
    while i + L <= n:
        if seq[i:i + L] == pat:
            cnt += 1
            i += L
        else:
            i += 1
    return cnt


def check_even_copy_and_comp_obstructions():
    for m in range(4, 42, 2):
        r = m // 2
        L = m + 1
        # 1. copy-last word U_m = 0^m 1^m 0^{m-2} 1^2
        U = (0,) * m + (1,) * m + (0,) * (m - 2) + (1, 1)
        assert len(U) == 3 * m
        # Check max monochromatic run in U+U
        UU = U + U
        cur = max_run = 1
        for i in range(1, len(UU)):
            if UU[i] == UU[i - 1]:
                cur += 1
                if cur > max_run:
                    max_run = cur
            else:
                cur = 1
        assert max_run == m, f"m={m}: max_run={max_run}"

        # Check all 3m cyclic (m+1)-factors of U are pairwise distinct!
        cyc_U = {UU[i:i + L] for i in range(3 * m)}
        assert len(cyc_U) == 3 * m, f"m={m}: only {len(cyc_U)}/{3*m} distinct (m+1)-factors in U"

        # Check w = 0^{m-2} 1^2 occurs at [2..m+1] and [2m..3m-1] (0-indexed!)
        w = (0,) * (m - 2) + (1, 1)
        assert U[2:2 + m] == w and U[2 * m:3 * m] == w
        # Replay k=5 periods and check exact counts
        k = 5
        S = U * k
        assert greedy_nu(S, w) == 2 * k
        max_L_cnt = max(greedy_nu(S, P) for P in cyc_U)
        assert max_L_cnt == k

        # Check B-start prefix (0 followed by A playing 1 -> 011 + U^k; or 1 + U^k)
        for b0 in (0, 1):
            pref = ((0, 1, 1) if b0 == 0 else (1,)) + S
            # Max run length in pref must STILL be <= m!
            cur = mr = 1
            for i in range(1, len(pref)):
                if pref[i] == pref[i - 1]:
                    cur += 1
                    if cur > mr: mr = cur
                else:
                    cur = 1
            assert mr == m, f"m={m}, b0={b0}: mr={mr}"

        # 2. Complement-A dual V_m = Phi(U_m) with 1-indexed XOR (i mod 2) = 0-indexed XOR ((i+1) mod 2)
        V = tuple(U[i] ^ ((i + 1) & 1) for i in range(3 * m))
        VV = V + V
        # Check max alternating run in VV
        cur = max_alt = 1
        for i in range(1, len(VV)):
            if VV[i] != VV[i - 1]:
                cur += 1
                if cur > max_alt:
                    max_alt = cur
            else:
                cur = 1
        assert max_alt == m, f"m={m}: max_alt={max_alt}"

        # Check all 3m cyclic (m+1)-factors of V are pairwise distinct!
        cyc_V = {VV[i:i + L] for i in range(3 * m)}
        assert len(cyc_V) == 3 * m, f"m={m}: only {len(cyc_V)}/{3*m} distinct (m+1)-factors in V"

        # Both starts of w in U are 0-indexed even (2 and 2m), i.e., 1-indexed odd (3 and 2m+1),
        # so both map to the EXACT same word w_alt = (w[j] ^ ((j+1) & 1))!
        w_alt = tuple(w[j] ^ ((j + 1) & 1) for j in range(m))
        assert V[2:2 + m] == w_alt and V[2 * m:3 * m] == w_alt
        SV = V * k
        assert greedy_nu(SV, w_alt) == 2 * k
        assert max(greedy_nu(SV, P) for P in cyc_V) == k
        # Check B-start Complement-A prefixes (b0=0 -> 001 + V^k; b0=1 -> 1 + V^k)
        for b0 in (0, 1):
            prefV = ((0, 0, 1) if b0 == 0 else (1,)) + SV
            # Verify Complement-A at every B-turn after ply 1 (1-indexed odd plies 3,5,7,... = 0-indexed 2,4,6,...)
            for idx in range(2, len(prefV), 2):
                assert prefV[idx] == (1 - prefV[idx - 1]), f"Complement-A failed at m={m}, b0={b0}, idx={idx}"
            # Verify max alternating run length is still == m
            cur = ma = 1
            for i in range(1, len(prefV)):
                if prefV[i] != prefV[i - 1]:
                    cur += 1
                    if cur > ma: ma = cur
                else:
                    cur = 1
            assert ma == m, f"m={m}, b0={b0}: ma={ma}"
    print("[PASS] Check 1: Even-m copy-last & complement-reply pair-word ratio-2 obstructions verified for ALL even m in {4, 6, ..., 40} (both starters).")


def check_all_256_det_3bit_B_245():
    """Exact integer proof that EVERY deterministic 3-bit B-rule on (2, 4, 5) has an explicit
    pure-periodic A-move cycle C (length <= 16 rounds) achieving nu_w / max_P nu_P >= 2!
    Uses zero floating point: evaluates exact asymptotic cycle counts on the strongly connected
    cycle of the deterministic (suf_3) -> (A_move, B_reply) transducer!
    """
    m, L = 4, 5
    # For a fixed 3-bit deterministic rule f: {0..7} -> {0,1} (applied once len(S) >= 3; for len < 3 play 0):
    # A's move at any 3-bit state u in {0..7} produces two bits (x, y) where y = f((u<<1 | x) & 7) and next state v = ((u<<2) | (x<<1) | y) & 7!
    # Wait: the graph on 8 states has out-degree 2 (16 edges)!
    # A simple cycle (or figure-8 union of 2 simple cycles of small length <= 8 rounds = 16 plies) in this 8-state graph
    # gives an infinite periodic binary word S = C^infty!
    # For any periodic word C^infty of length N (even), its exact asymptotic greedy count per period of any pattern P is:
    #   lim_{k->infty} greedy_nu(C^k, P) / k = exact rational!
    # Wait: greedy packing of P on C^infty enters a periodic phase on {0..N-1}, so exact rate = p / q where q <= N!
    def exact_periodic_rate(C, pat):
        """Exact asymptotic greedy_nu(C^k, pat) / k as a tuple (num, den) using cycle detection on offset mod len(C)."""
        N = len(C)
        Lp = len(pat)
        # Repeat C enough times to cover matches starting at any offset i in 0..N-1
        reps = (Lp // N) + 3
        CC = C * reps
        # From offset i in 0..N-1, find next greedy match of pat at or after i:
        # Check if pat occurs at all in C^infty:
        occ = [i for i in range(N) if CC[i:i + Lp] == pat]
        if not occ:
            return (0, 1)
        # Next match position >= i (mod N, with wrap count):
        nxt = {}
        for i in range(N):
            # Find smallest j >= i such that (j % N) in occ
            j = i
            while (j % N) not in occ:
                j += 1
            end = j + Lp
            nxt[i] = (end % N, end // N)  # (next_offset, periods_advanced)
        # Walk from 0 until cycle detected!
        seen = {}
        cur = 0
        matches = 0
        periods = 0
        while cur not in seen:
            seen[cur] = (matches, periods)
            nc, dp = nxt[cur]
            cur = nc
            matches += 1
            periods += dp
        m0, p0 = seen[cur]
        return (matches - m0, periods - p0)  # exact matches per period!

    def test_cycle_beats_2(C):
        """Return (w, (wn, wd), (pn, pd)) if C^infty achieves rate(w) >= 2 * max_P rate(P) in exact integer cross-mult!"""
        N = len(C)
        CC = C * ((L // N) + 3)
        # Find max L-rate over all L-patterns occurring in C^infty
        L_pats = {CC[i:i + L] for i in range(N)}
        best_pn, best_pd = 0, 1
        for P in L_pats:
            pn, pd = exact_periodic_rate(C, P)
            if pn * best_pd > best_pn * pd:
                best_pn, best_pd = pn, pd
        if best_pn == 0:
            return None
        w_pats = {CC[i:i + m] for i in range(N)}
        for w in w_pats:
            wn, wd = exact_periodic_rate(C, w)
            # Check wn / wd >= 2 * (best_pn / best_pd)  <=>  wn * best_pd >= 2 * best_pn * wd
            if wn * best_pd >= 2 * best_pn * wd:
                return (w, (wn, wd), (best_pn, best_pd))
        return None

    # Exhaustively verify ALL 256 deterministic 3-bit rules (no symmetry reduction) across all 8 initial states!
    defeated = 0
    max_cycle_len = 0
    for r_int in range(256):
        # f(v) for v in 0..7
        f = [(r_int >> i) & 1 for i in range(8)]
        # Build 8-state transition graph (state = last 3 bits before A moves)
        adj = []
        for u in range(8):
            row = []
            for x in (0, 1):
                s1 = ((u << 1) | x) & 7
                y = f[s1]
                v = ((s1 << 1) | y) & 7
                row.append((v, x, y))
            adj.append(row)
        # BFS/DFS for a short closed walk C (length 1..8 rounds = 2..16 plies) in the 8-state graph
        # reachable from EVERY start state (actually verify reachability from both starter roots too!).
        # First check simple cycles of length 1..8 rounds, then 2-cycle combinations if needed.
        found = None
        for start in range(8):
            if found is not None:
                break
            # Enumerate closed walks from `start` of length 1..7 rounds
            # Length 1..6: at most 2^6 = 64 walks per start (super fast!)
            for length in range(1, 7):
                for moves in itertools.product((0, 1), repeat=length):
                    cur = start
                    bits = []
                    for x in moves:
                        cur, bx, by = adj[cur][x]
                        bits.append(bx); bits.append(by)
                    if cur == start:
                        wit = test_cycle_beats_2(tuple(bits))
                        if wit is not None:
                            found = (start, moves, tuple(bits), wit)
                            break
                if found is not None:
                    break
        assert found is not None, f"Rule {r_int:08b} NOT defeated by any cycle of len <= 6 rounds!"
        # Check that from EVERY initial 3-bit state u0 in 0..7 (hence arbitrary transient prefix
        # behavior on |S| < 3 and both starters!), some ratio >= 2 cycle is reachable!
        def reachable_from(u0):
            vis = {u0}
            dq = collections.deque([u0])
            while dq:
                u = dq.popleft()
                for x in (0, 1):
                    v, _, _ = adj[u][x]
                    if v not in vis:
                        vis.add(v); dq.append(v)
            return vis

        # Find all sinks / strongly reachable sets: for every u0 in 0..7, find a reachable ratio >= 2 cycle!
        for u0 in range(8):
            reach = reachable_from(u0)
            if found is not None and found[0] in reach:
                continue
            wit_u0 = None
            for start in sorted(reach):
                if wit_u0 is not None:
                    break
                for length in range(1, 9):
                    for moves in itertools.product((0, 1), repeat=length):
                        cur = start; bits = []
                        for x in moves:
                            cur, bx, by = adj[cur][x]
                            bits.append(bx); bits.append(by)
                        if cur == start:
                            wit = test_cycle_beats_2(tuple(bits))
                            if wit is not None:
                                wit_u0 = (start, moves, tuple(bits), wit); break
                    if wit_u0 is not None:
                        break
            assert wit_u0 is not None, f"Rule {r_int:08b} has no ratio>=2 cycle reachable from u0={u0:03b}!"
            if len(wit_u0[1]) > max_cycle_len:
                max_cycle_len = len(wit_u0[1])
        if len(found[1]) > max_cycle_len:
            max_cycle_len = len(found[1])
        defeated += 1
    assert defeated == 256
    print(f"[PASS] Check 2: All {defeated} deterministic 3-bit B-rules on (2,4,5) (no symmetry reduction; arbitrary transient prefix on |S|<3, both starters) "
          f"explicitly defeated at exact ratio >= 2 from EVERY initial 3-bit state u0 in {{0..7}} (2,048 pairs, max period <= {max_cycle_len} rounds = {2*max_cycle_len} plies).")



def exact_periodic_rate(C: tuple[int, ...], pat: tuple[int, ...]) -> Fraction:
    N = len(C)
    Lp = len(pat)
    CC = C * ((Lp // N) + 3)
    occ = {i for i in range(N) if CC[i:i + Lp] == pat}
    if not occ:
        return Fraction(0)
    nxt = {}
    for i in range(N):
        j = i
        while (j % N) not in occ:
            j += 1
        end = j + Lp
        nxt[i] = (end % N, end // N)
    seen = {}
    cur = 0
    matches = 0
    periods = 0
    while cur not in seen:
        seen[cur] = (matches, periods)
        cur, dp = nxt[cur]
        matches += 1
        periods += dp
    m0, p0 = seen[cur]
    return Fraction(matches - m0, periods - p0)


def cyc_factors(W: tuple[int, ...], L: int) -> set[tuple[int, ...]]:
    n = len(W)
    WW = W * ((L // n) + 3)
    return {WW[i:i + L] for i in range(n)}


def verify_even_m_obstructions_extended() -> None:
    t0 = time.time()
    checked_m = 0
    for m in range(4, 32, 2):
        r = m // 2
        L = m + 1
        # 1. Primitive cycle W_r for all T >= 4 capped copy-last
        if r == 2:
            W = (0, 0, 1, 1)
        elif r % 2 == 1:
            W = (0, 0, 0, 0, 1, 1) + (0, 0, 1, 1) * ((r - 3) // 2)
        else:
            W = (0, 0, 0, 0, 1, 1, 1, 1) + (0, 0, 1, 1) * ((r - 4) // 2)
        assert len(W) == m
        WW = W + W
        assert all(WW[k:k + m] != W for k in range(1, m)), f"W_{r} not primitive!"
        # Check every cyclic run is in {2, 4} (so max run before B-turn <= 3 < 4 <= T)
        cur = 1
        runs = []
        for i in range(1, len(WW)):
            if WW[i] == WW[i - 1]:
                cur += 1
            else:
                runs.append(cur)
                cur = 1
        assert all(rl in (2, 4) for rl in runs[1:]) and max(runs) <= 4
        # Check exact 2:1 rate on W_r^\infty (pairwise distinct cyclic (m+1)-factors)
        cyc_W = cyc_factors(W, L)
        assert len(cyc_W) == m
        assert exact_periodic_rate(W, W) == Fraction(1)
        assert max(exact_periodic_rate(W, P) for P in cyc_W) == Fraction(1, 2)
        # Check starter-B opening prefixes b0 in {0, 1}: prepend (0, 1, 1) or (1,) before W^3; max run <= 4
        for b0 in (0, 1):
            pref = ((0, 1, 1) if b0 == 0 else (1,)) + W * 3
            c_run = 1
            for i in range(1, len(pref)):
                if pref[i] == pref[i - 1]:
                    c_run += 1
                    assert c_run <= 4
                else:
                    c_run = 1
            # Also check every B-turn ply (even indices 2,4,...) copies previous bit and sees trailing run <= 3
            t_run = 1
            for i in range(1, len(pref)):
                if i % 2 == 0:
                    assert t_run <= 3 and pref[i] == pref[i - 1]
                t_run = (t_run + 1) if pref[i] == pref[i - 1] else 1

        # 2. Explicit T = 3 (z >= 3 cap) copy-last primitive cycle W_r^{(3)}
        if r == 2:
            W3 = (0, 1, 0, 0)
        elif r == 3:
            W3 = (1, 1, 1, 0, 0, 0)
        elif r % 2 == 0:
            W3 = (0, 1, 0, 0) + (1, 1, 0, 0) * ((r - 2) // 2)
        else:
            W3 = (0, 1, 0, 0, 1, 1, 1, 0, 0, 0) + (1, 1, 0, 0) * ((r - 5) // 2)
        assert len(W3) == m
        W3W3 = W3 + W3
        assert all(W3W3[k:k + m] != W3 for k in range(1, m))
        # Simulate z >= 3 cap rule from state (0, 0)
        st2 = (0, 0)
        out3 = []
        for i in range(0, m, 2):
            x = W3[i]
            y = (1 - x) if (st2[0] == st2[1] == x) else x
            out3.extend([x, y])
            st2 = (x, y)
        assert tuple(out3) == W3 and st2 == (0, 0)
        cyc_W3 = cyc_factors(W3, L)
        assert len(cyc_W3) == m
        assert exact_periodic_rate(W3, W3) == Fraction(1)
        assert max(exact_periodic_rate(W3, P) for P in cyc_W3) == Fraction(1, 2)

        # 3. Explicit T = 2 (z >= 2 cap) copy-last 2:1 cycle C_r^{(2)}
        if r % 2 == 0:
            k2 = r // 2
            C2 = (1, 1, 1, 0) * (k2 - 1) + (1, 1, 0, 0)
        else:
            k2 = (r - 1) // 2
            C2 = (1, 1, 1, 0) * 2 + (0, 1, 1, 0) * k2 + (1, 1, 0, 0) * k2
        st1 = 0
        out2 = []
        for i in range(0, len(C2), 2):
            x = C2[i]
            y = (1 - x) if (x == st1) else x
            out2.extend([x, y])
            st1 = y
        assert tuple(out2) == C2 and st1 == 0
        cyc_C2 = cyc_factors(C2, L)
        if r % 2 == 1:
            assert len(C2) == 8 * k2 + 8 and L == 4 * k2 + 3
            assert len(cyc_C2) == len(C2), f"C_{r}^(2) cyclic {L}-windows not distinct at m={m}"
        max_L_C2 = max(exact_periodic_rate(C2, P) for P in cyc_C2)
        max_m_C2 = max(exact_periodic_rate(C2, w) for w in cyc_factors(C2, m))
        assert max_m_C2 >= 2 * max_L_C2 > 0

        # 4. Footprint disjointness for adaptive non-clairvoyant probe & K=3 No-Go
        S1 = cyc_factors((1, 0) * m + (0, 0), L) | cyc_factors((0, 1) * m + (1, 1), L)
        assert len(S1 & cyc_W) == 0, f"S1 & S2_cap(W_r) nonempty at m={m}"

        U_m = (0,) * m + (1,) * m + (0,) * (m - 2) + (1, 1)
        S2 = cyc_factors(U_m, L)
        assert len(S1 & S2) == 0, f"S1 & S2(U_m) nonempty at m={m}"

        V_m = tuple(U_m[i] ^ ((i + 1) & 1) for i in range(3 * m))
        S3_V = cyc_factors(V_m, L)
        assert len(S1 & S3_V) == 4, f"Expected |S1 & S3_V| == 4 at m={m}"

        if m >= 6:
            PW = tuple(W[i] ^ ((i + 1) & 1) for i in range(m))
            S3_PW = cyc_factors(PW, L)
            assert len(S1 & S3_PW) == 0, f"S1 & S3* nonempty at m={m}"
            assert len(cyc_W & S3_PW) == 0, f"S2_cap(W_r) & S3* nonempty at m={m}"
            assert len(S2 & S3_PW) == 0, f"S2(U_m) & S3* nonempty at m={m}"
            # Verify PW is primitive, cyclic max alternating run == 4 (<= 4), and achieves 2:1 under Comp-A
            PWW = PW + PW
            assert all(PWW[k:k + m] != PW for k in range(1, m))
            alt_run = 1
            max_alt_run = 1
            for i in range(1, len(PWW)):
                if PWW[i] != PWW[i - 1]:
                    alt_run += 1
                    if alt_run > max_alt_run:
                        max_alt_run = alt_run
                else:
                    alt_run = 1
            assert max_alt_run <= 4 and max_alt_run == 4, f"Expected max alternating run == 4 at m={m}, got {max_alt_run}"
            assert exact_periodic_rate(PW, PW) == Fraction(1)
            assert max(exact_periodic_rate(PW, P) for P in S3_PW) == Fraction(1, 2)
        checked_m += 1

    print(
        f"[PASS] Check 3 (Uniform Even-m Obstructions, {checked_m} even lengths m=4..30, {time.time() - t0:.2f}s): "
        f"all T>=2 capped copy-last rules defeated at exact 2:1; S1&S2_cap=S1&S2=0 (m>=4); "
        f"S1&S3*=S2_cap&S3*=S2&S3*=0 (m>=6); |S1&S3_V|=4."
    )


def make_W_cycle(m: int) -> tuple[int, ...]:
    r = m // 2
    if r == 2:
        return (0, 0, 1, 1)
    if r % 2 == 1:
        return (0, 0, 0, 0, 1, 1) + (0, 0, 1, 1) * ((r - 3) // 2)
    return (0, 0, 0, 0, 1, 1, 1, 1) + (0, 0, 1, 1) * ((r - 4) // 2)


def b_local_reply(rule: str, T: int, hist: tuple[int, ...], x: int) -> int:
    if rule == "const0":
        return 0
    if rule == "const1":
        return 1
    if rule == "alt01":
        return (len(hist) // 2) & 1
    if rule == "alt10":
        return ((len(hist) // 2) + 1) & 1
    s = hist + (x,)
    if rule == "copyA":
        z = 1
        for i in range(len(s) - 2, -1, -1):
            if s[i] == s[-1]:
                z += 1
            else:
                break
        return (1 - x) if z >= T else x
    if rule == "compA":
        z = 1
        for i in range(len(s) - 2, -1, -1):
            if s[i] != s[i + 1]:
                z += 1
            else:
                break
        return x if z >= T else (1 - x)
    raise AssertionError(f"Unknown rule: {rule}")


def greedy_max_count(seq: tuple[int, ...], wlen: int) -> int:
    counts = {}
    last_end = {}
    for i in range(len(seq) - wlen + 1):
        w = seq[i:i + wlen]
        if i >= last_end.get(w, 0):
            counts[w] = counts.get(w, 0) + 1
            last_end[w] = i + wlen
    return max(counts.values()) if counts else 0


def simulate_thm4_online(
    m: int,
    schedule: list[tuple[str, int, int]],
    starter: str = "A",
    b0: int = 0,
    allow_compA: bool = True,
) -> tuple[tuple[int, ...], int]:
    """Simulate non-clairvoyant A with mismatch trigger, X_sep=1 probe (0,1), and 0-alignment.

    schedule is a list of (rule, T, nrounds) blocks (one round = A-ply then B-ply).
    """
    r = m // 2
    W = make_W_cycle(m)
    PW = tuple(W[i] ^ ((i + 1) & 1) for i in range(m))
    A_seq = {
        "const0": (1,) * m + (0,),
        "const1": (0,) * m + (1,),
        "copyA": tuple(W[2 * i] for i in range(r)),
        "compA": tuple(PW[2 * i] for i in range(r)),
    }
    phase = "PROBE_SEP"
    y1 = -1
    hyp = ""
    idx = 0
    hist = (b0,) if starter == "B" else ()
    reprobes = 0
    for rule, T, nrounds in schedule:
        for _ in range(nrounds):
            if phase == "PROBE_SEP":
                x = 1
                y = b_local_reply(rule, T, hist, x)
                hist = hist + (x, y)
                phase = "PROBE_0"
            elif phase == "PROBE_0":
                x = 0
                y = b_local_reply(rule, T, hist, x)
                hist = hist + (x, y)
                y1 = y
                phase = "PROBE_1"
            elif phase == "PROBE_1":
                x = 1
                y = b_local_reply(rule, T, hist, x)
                hist = hist + (x, y)
                pair = (y1, y)
                if pair == (0, 0):
                    hyp = "const0"
                    idx = 0
                    phase = "RUN"
                elif pair == (1, 1):
                    hyp = "const1"
                    idx = 0
                    phase = "RUN"
                elif pair == (0, 1):
                    hyp = "copyA"
                    idx = 0
                    phase = "RUN"
                elif pair == (1, 0):
                    if allow_compA:
                        phase = "ALIGN_0"
                    else:
                        # At m = 4, alt-(0,1) on the opposite parity yields (1, 0):
                        # immediately enter phase-shifted W_2 = (1, 0, 1, 0, ...)
                        # generating (1100)^inf = 11(0011)^inf inside S_2^cap.
                        hyp = "copyA"
                        idx = 1
                        phase = "RUN"
                else:
                    raise AssertionError(f"Impossible reply pair {pair}")
            elif phase == "ALIGN_0":
                x = 0
                y = b_local_reply(rule, T, hist, x)
                hist = hist + (x, y)
                if y != 1:
                    reprobes += 1
                    phase = "PROBE_SEP"
                else:
                    hyp = "compA"
                    idx = 0
                    phase = "RUN"
            elif phase == "RUN":
                seq = A_seq[hyp]
                x = seq[idx % len(seq)]
                idx += 1
                y = b_local_reply(rule, T, hist, x)
                hist = hist + (x, y)
                if hyp == "const0":
                    exp_y = 0
                elif hyp == "const1":
                    exp_y = 1
                elif hyp == "copyA":
                    exp_y = x
                else:
                    exp_y = 1 - x
                if y != exp_y:
                    reprobes += 1
                    phase = "PROBE_SEP"
    return hist, reprobes


def verify_thm4_online_probe_and_alignment() -> None:
    t0 = time.time()
    # 1. Exhaustive X_sep=1 + (0, 1) probe uniqueness across all 127 histories (len 0..6) and T in {4,5,6,8,12}
    #    including arbitrary Y_sep in {0, 1} for copyA/compA (robustness to rule switch after X_sep).
    expected_probe = {"const0": (0, 0), "const1": (1, 1), "copyA": (0, 1), "compA": (1, 0)}
    probe_checks = 0
    for hlen in range(7):
        for mask in range(1 << hlen):
            h = tuple((mask >> k) & 1 for k in range(hlen))
            for T in (4, 5, 6, 8, 12):
                for rule in ("const0", "const1", "copyA", "compA"):
                    ysep_real = b_local_reply(rule, T, h, 1)
                    ysep_choices = (ysep_real,) if rule in ("const0", "const1") else (0, 1)
                    for ysep in ysep_choices:
                        h1 = h + (1, ysep)
                        y1 = b_local_reply(rule, T, h1, 0)
                        h2 = h1 + (0, y1)
                        y2 = b_local_reply(rule, T, h2, 1)
                        assert (y1, y2) == expected_probe[rule], (h, T, rule, ysep, y1, y2)
                        probe_checks += 1

    # 1b. Exhaustive m = 4 alt-(0,1) probe + phase-shifted entry check across both parities & all 127 histories
    W2 = make_W_cycle(4)
    S2_cap_4 = cyc_factors(W2, 5)
    for hlen in range(7):
        for mask in range(1 << hlen):
            h = tuple((mask >> k) & 1 for k in range(hlen))
            for rule in ("alt01", "alt10"):
                h1 = h + (1, b_local_reply(rule, 4, h, 1))
                y1 = b_local_reply(rule, 4, h1, 0)
                h2 = h1 + (0, y1)
                y2 = b_local_reply(rule, 4, h2, 1)
                h3 = h2 + (1, y2)
                assert (y1, y2) in ((0, 1), (1, 0)), (h, rule, y1, y2)
                start_idx = 0 if (y1, y2) == (0, 1) else 1
                gen = []
                hc = h3
                for step in range(6):
                    x = W2[(2 * (start_idx + step)) % 4]
                    y_got = b_local_reply(rule, 4, hc, x)
                    assert y_got == x, (h, rule, start_idx, step, x, y_got)
                    gen.extend([x, y_got])
                    hc = hc + (x, y_got)
                # Every 5-factor of the generated cycle lies in S_2^cap
                assert cyc_factors(tuple(gen), 5) == S2_cap_4
                probe_checks += 1

    # 2. Entry alignment zero-cap check across all 127 histories (len 0..6), m in {4,6,8,10,12}, T in {4,5,6,m}
    align_checks = 0
    for m in (4, 6, 8, 10, 12):
        r = m // 2
        W = make_W_cycle(m)
        PW = tuple(W[i] ^ ((i + 1) & 1) for i in range(m))
        t_vals = tuple(sorted({4, 5, 6, m}))
        for hlen in range(7):
            for mask in range(1 << hlen):
                h = tuple((mask >> k) & 1 for k in range(hlen))
                for T in t_vals:
                    # copy-last entry directly into W_r^inf after (X_sep=1, 0, 1)
                    hc = h + (1, b_local_reply("copyA", T, h, 1))
                    hc = hc + (0, b_local_reply("copyA", T, hc, 0))
                    hc = hc + (1, b_local_reply("copyA", T, hc, 1))
                    assert hc[-4:] == (0, 0, 1, 1)
                    for step in range(3 * r):
                        x = W[(2 * step) % m]
                        y_exp = W[(2 * step + 1) % m]
                        assert x == y_exp
                        y_got = b_local_reply("copyA", T, hc, x)
                        assert y_got == y_exp, (m, T, h, step, y_got, y_exp)
                        hc = hc + (x, y_got)
                    align_checks += 1

                    # Comp-A 1-round 0-alignment after (X_sep=1, 0, 1) -> (1, 0) for m >= 6
                    if m >= 6:
                        ha = h + (1, b_local_reply("compA", T, h, 1))
                        ha = ha + (0, b_local_reply("compA", T, ha, 0))
                        ha = ha + (1, b_local_reply("compA", T, ha, 1))
                        assert ha[-4:] == (0, 1, 1, 0)
                        y_al = b_local_reply("compA", T, ha, 0)
                        assert y_al == 1, (m, T, h, y_al)
                        ha = ha + (0, y_al)
                        assert ha[-3:] == (0, 0, 1)
                        for step in range(3 * r):
                            x = PW[(2 * step) % m]
                            y_exp = PW[(2 * step + 1) % m]
                            assert y_exp == 1 - x
                            y_got = b_local_reply("compA", T, ha, x)
                            assert y_got == y_exp, (m, T, h, step, y_got, y_exp)
                            ha = ha + (x, y_got)
                        align_checks += 1

    # 3. Full online trigger + probe + alignment multi-epoch simulations (both starters, including alt-(0,1) at m=4)
    sim_checks = 0
    for m in (4, 6, 8, 10, 12):
        t_vals = (4, 5, m) if m >= 6 else (4, 5)
        b_vals = (40 * m, 40 * m + 1) if m == 4 else (40 * m,)
        for B in b_vals:
            for T in t_vals:
                if m == 4:
                    rules = ("const0", "alt01", "copyA", "const1", "alt10", "copyA", "alt01", "const0", "alt10", "const1")
                    allow_comp = False
                else:
                    rules = ("const0", "compA", "const1", "copyA", "compA", "const0", "copyA", "const1", "compA")
                    allow_comp = True
                sched = [(ru, T, B) for ru in rules]
                for starter, b0 in (("A", 0), ("B", 0), ("B", 1)):
                    hist, reprobes = simulate_thm4_online(m, sched, starter=starter, b0=b0, allow_compA=allow_comp)
                    if m == 4:
                        assert reprobes <= len(rules) - 1, (m, B, T, starter, b0, reprobes)
                    else:
                        assert reprobes == len(rules) - 1, (m, B, T, starter, b0, reprobes)
                    fm = greedy_max_count(hist, m)
                    fL = greedy_max_count(hist, m + 1)
                    assert fL > 0 and Fraction(fm, fL) >= Fraction(19, 10), (m, B, T, starter, b0, fm, fL)
                    sim_checks += 1

    # Mid-probe rule-switch recovery check (m = 4 with alt01/alt10, and m = 6, 8 with compA)
    for m in (4, 6, 8):
        B = 40 * m
        if m == 4:
            mid_sched = [("const0", 4, 2), ("alt01", 4, B), ("alt10", 4, B + 1), ("copyA", 4, B), ("const1", 4, B)]
            hist, reprobes = simulate_thm4_online(m, mid_sched, starter="A", allow_compA=False)
            assert reprobes <= 4, (m, reprobes)
        else:
            mid_sched = [("const0", 4, 2), ("compA", 4, B), ("copyA", 4, B), ("const1", 4, B)]
            hist, reprobes = simulate_thm4_online(m, mid_sched, starter="A", allow_compA=True)
            assert reprobes <= 3, (m, reprobes)
        fm = greedy_max_count(hist, m)
        fL = greedy_max_count(hist, m + 1)
        assert Fraction(fm, fL) >= Fraction(19, 10), (m, fm, fL)
        sim_checks += 1

    print(
        f"[PASS] Check 4 (Thm. 3.6(4) Online Probe/Align/Trigger, {probe_checks:,} probes, "
        f"{align_checks:,} entries, {sim_checks} multi-epoch sims, {time.time() - t0:.2f}s): "
        f"X_sep=1+(0,1) + m=4 alt-(0,1) phase-shift & m>=6 0-align 100% unique/zero-cap, F_m/F_{{m+1}} >= 19/10."
    )

def verify_disjoint_footprint_obs():
    def exact_cycle_rates(cycle_bits, length):
        N = len(cycle_bits)
        ext = cycle_bits * 4
        rates = {}
        for w in range(1 << length):
            pat = [(w >> (length - 1 - j)) & 1 for j in range(length)]
            seen = {}
            pos = 0
            hits_at = []
            while (pos % N) not in seen:
                seen[pos % N] = (len(hits_at), pos)
                cur = pos
                found = False
                for _ in range(N + length):
                    if ext[(cur % N) : (cur % N) + length] == pat:
                        hits_at.append(cur + length)
                        pos = cur + length
                        found = True
                        break
                    cur += 1
                if not found:
                    break
            else:
                idx0, pos0 = seen[pos % N]
                n_hits = len(hits_at) - idx0
                n_plies = pos - pos0
                if n_hits > 0:
                    rates["".join(map(str, pat))] = Fraction(n_hits, n_plies)
        return rates

    # A-start exact realizations: even 1-based plies are B's replies
    c1 = [1, 0, 1, 0, 1, 0, 1, 0, 0, 0]        # ((10)^4 00)^inf vs const-0 -> w=0101 at exact 2:1
    c2 = [0, 1, 0, 1, 0, 1, 0, 1, 1, 1]        # ((01)^4 11)^inf vs const-1 -> w=0101 at exact 2:1
    c3 = [0, 0, 1, 1]                          # (0011)^inf vs alt-(0,1) -> w=0011 at exact 2:1
    c4 = [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1]  # U_4^inf vs run-capped copy-last -> w=0011 at exact 2:1

    assert all(c1[2 * i + 1] == 0 for i in range(5))
    assert all(c2[2 * i + 1] == 1 for i in range(5))
    assert all(c3[2 * i + 1] == (i % 2) for i in range(2))

    r1_4, r1_5 = exact_cycle_rates(c1, 4), exact_cycle_rates(c1, 5)
    r2_4, r2_5 = exact_cycle_rates(c2, 4), exact_cycle_rates(c2, 5)
    r3_4, r3_5 = exact_cycle_rates(c3, 4), exact_cycle_rates(c3, 5)
    r4_4, r4_5 = exact_cycle_rates(c4, 4), exact_cycle_rates(c4, 5)

    assert r1_4["0101"] == 2 * max(r1_5.values())
    assert r2_4["0101"] == 2 * max(r2_5.values())
    assert r3_4["0011"] == 2 * max(r3_5.values())
    assert r4_4["0011"] == 2 * max(r4_5.values())

    S_alt = set(r1_5.keys()) | set(r2_5.keys())
    S_pair = set(r3_5.keys()) | set(r4_5.keys())
    assert S_alt.isdisjoint(S_pair), f"Overlap: {S_alt & S_pair}"
    print(
        f"[PASS] Disjoint-Footprint PF No-Go on (2,4,5): "
        f"|S_alt|={len(S_alt)}, |S_pair|={len(S_pair)}, disjoint == True."
    )



def main() -> int:
    t0 = time.time()
    check_even_copy_and_comp_obstructions()
    check_all_256_det_3bit_B_245()
    verify_even_m_obstructions_extended()
    verify_thm4_online_probe_and_alignment()
    verify_disjoint_footprint_obs()
    print(f"ALL EVEN-m OBSTRUCTION CHECKS PASSED ({time.time() - t0:.2f}s).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
