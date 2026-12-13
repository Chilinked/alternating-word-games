"""Deterministic finite-case and exact-rational verification suite for
'Uniform length-gap bounds and fourth-quadrant thresholds for alternating pattern races'.

Pure Python 3 standard library only (no third-party packages, no external files).
Run with assertions enabled: python3 verify.py
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def all_prefix_scores(word, length):
    """Earliest-ending interval scheduling, separately for each literal factor."""
    last_end = {}
    counts = Counter()
    scores = [0]
    for end in range(1, len(word) + 1):
        best = scores[-1]
        if end >= length:
            pattern = word[end - length:end]
            if last_end.get(pattern, 0) <= end - length:
                last_end[pattern] = end
                counts[pattern] += 1
                best = max(best, counts[pattern])
        scores.append(best)
    return scores


def plays(letters, reply, alphabet):
    rounds = tuple(y for x in letters for y in (x, reply[x]))
    yield rounds
    for opening in range(alphabet):
        yield (opening,) + rounds


def sample_words(q, n):
    yield from product(range(q), repeat=n)
    # Longer periodic words exercise the disjoint-copy condition across laps.
    for period in range(1, min(5, n + 1)):
        for block in product(range(q), repeat=period):
            yield block * ((24 + period - 1) // period)


def tree_probability(w, extensions, next_a, q, avoid):
    """Maximise success over all B responses. Return numerator and base exponent."""
    horizon = max(map(len, extensions), default=0)
    choices = q - int(avoid)
    a_turns = sum((j % 2 == 0) == next_a for j in range(horizon))

    def rec(history, live, a_turn, remaining):
        if not live:
            return 0
        if () in live:
            return choices**remaining
        alphabet = [x for x in range(q) if not (avoid and a_turn and x == history[-1])]
        children = [
            rec(history + (x,), [tail[1:] for tail in live if tail[0] == x],
                not a_turn, remaining - int(a_turn))
            for x in alphabet
        ]
        return sum(children) if a_turn else max(children)

    return rec(w, extensions, next_a, a_turns), a_turns


def check_cluster():
    """Suite 1: Lemma 2.1 and Proposition 2.2 exact conditional extension events."""
    events = 0
    tested = {
        2: ((1, 1), (1, 2), (2, 1), (2, 2), (3, 2), (3, 3), (4, 2)),
        3: ((1, 2), (2, 1), (2, 2), (3, 1), (3, 2)),
        4: ((2, 1), (2, 2)),
    }
    for q, lengths in tested.items():
        for m, g in lengths:
            for pattern in product(range(q), repeat=m + g):
                w = pattern[:m]
                candidates = {
                    d: pattern[m - d:] for d in range(m) if w[d:] == pattern[:m - d]
                }
                for next_a in (False, True):
                    for avoid in (False, True):
                        if avoid and m == 1:
                            continue
                        if avoid and any(
                            w[i] == w[i - 1] and ((m - i) % 2 == 0) == next_a
                            for i in range(1, m)
                        ):
                            continue
                        base = q - int(avoid)
                        for d in candidates:
                            numerator, turns = tree_probability(
                                w, [candidates[d]], next_a, q, avoid,
                            )
                            if avoid and d == 1:
                                assert numerator == 0, (q, pattern, next_a)
                            assert numerator * base**((g + d) // 2) <= base**turns
                            events += 1
                        numerator, turns = tree_probability(
                            w, list(candidates.values()), next_a, q, avoid,
                        )
                        bound = sum(
                            base**(turns - (g + d) // 2) for d in candidates
                            if not (avoid and d == 1)
                        )
                        assert numerator <= bound, (q, m, g, pattern, next_a, avoid)
                        events += 1
    return events


def check_even_allk_algebra():
    """Suite 2: Theorem 2.3 parameter and nonconstant-prefix exact rational inequalities."""
    checks = 0
    for m in range(2, 21):
        r = m // 2
        q_min = 256 * (m + 2) ** 2
        for mult in (1, 2, 5):
            q = q_min * mult
            # Exact integer floor(q^(1/8))
            s_bud = 1
            while (s_bud + 1) ** 8 <= q:
                s_bud += 1
            M = s_bud ** 2
            B_cap = s_bud ** 4
            assert s_bud >= 2 and B_cap >= 2 * (r + 1), (m, q, s_bud)
            assert Fraction(M, q) <= Fraction(1, s_bud ** 6) <= Fraction(1, 64)
            # Verify (1 - M/q)^(-B_cap) <= 1 + 4 / s_bud^2 via exact integer powers
            u_boost = Fraction(q, q - M) ** B_cap
            assert u_boost <= 1 + Fraction(4, s_bud ** 2), (m, q, u_boost)
            # Verify nonconstant-w factor fits inside eq:even-allk
            lhs = Fraction(1, 1 - Fraction(2, q - M - 1)) * u_boost
            rhs = Fraction(1, 1 - Fraction(1, q - M)) * (
                (1 + Fraction(2, s_bud)) * u_boost + Fraction(4, s_bud ** 3) * (u_boost ** 2)
            )
            assert lhs < rhs, (m, q, lhs, rhs)
            checks += 1
    return checks


def check_doubling():
    """Suite 3: Proposition 3.2 copying-reply prefix inequalities."""
    cases = 0
    for q, n in ((2, 8), (3, 4)):
        reply = tuple(range(q))
        for inputs in sample_words(q, n):
            for word in plays(inputs, reply, q):
                scores = {i: all_prefix_scores(word, i) for i in range(2, 11)}
                for m in range(2, 6):
                    for g in range(1, 6):
                        if m % 2 == 0 and g % 2 == 1:
                            continue
                        k = g // 2
                        limit = q**k + 1 + sum(q**j for j in range(k))
                        for i, (short, long) in enumerate(zip(scores[m], scores[m + g])):
                            assert short <= limit * long + k + 2, (q, m, g, word, i)
                            cases += 1
    return cases


def check_constant_reply():
    """Suite 4: Proposition 3.3 constant-reply prefix inequalities."""
    cases = 0
    for q, n in ((2, 8), (3, 4), (4, 3)):
        for inputs in sample_words(q, n):
            for word in plays(inputs, (0,) * q, q):
                scores = {i: all_prefix_scores(word, i) for i in range(2, 12)}
                for m in (2, 4, 6):
                    for k in range(3):
                        length = m + 2 * k + 1
                        limit = 2 * q**k + sum(q**j for j in range(k))
                        for i, (short, long) in enumerate(zip(scores[m], scores[length])):
                            assert short <= limit * long + k + 2, (q, m, k, word, i)
                            cases += 1
    return cases


def check_symbol():
    """Suite 5: Proposition 4.1 reactive symbol-map prefix inequalities."""
    cases = 0
    for q, n in ((2, 7), (3, 4), (4, 3)):
        maps = list(product(range(q), repeat=q)) if q < 4 else [
            (0, 0, 0, 0), (0, 1, 1, 1), (1, 0, 0, 1),
            (0, 2, 2, 1), (3, 0, 1, 2),
        ]
        for reply in maps:
            sizes = Counter(reply)
            p, h = len(sizes), max(sizes.values())
            for inputs in sample_words(q, n):
                for word in plays(inputs, reply, q):
                    symbols = all_prefix_scores(word, 1)
                    for k in range(1, 4):
                        long_scores = all_prefix_scores(word, 2 * k + 1)
                        limit = q**k + p * q**(k - 1) + (h + 1) * sum(q**j for j in range(k))
                        for i, (short, long) in enumerate(zip(symbols, long_scores)):
                            assert short <= limit * long + 2 * k + 1, (q, k, reply, word, i)
                            cases += 1
    return cases


def check_palette():
    """Suite 6: Theorem 5.1 exhaustive adaptive (q - 1)-symbol budget defeat."""
    terminal_histories = 0
    for q, b in ((2, 2), (2, 3), (2, 6), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2)):
        alphabet = set(range(q))

        def terminal(word):
            assert max(Counter(word).values()) < 2 * b, (q, b, word)
            return all_prefix_scores(word, 2)[-1] >= b

        def visit(word, replies):
            nonlocal terminal_histories
            unused = alphabet.difference(replies)
            for x in range(q):
                if x in unused and len(unused) == 1:
                    continue  # A may use at most q - 1 distinct symbols.
                following = dict(replies)
                if x not in following:
                    if len(unused) == 2:
                        following[x] = min(unused - {x})
                    else:
                        following[x] = min(alphabet - {0, x} - set(replies.values()))
                after_a = word + (x,)
                after_b = after_a + (following[x],)
                if terminal(after_a) or terminal(after_b):
                    terminal_histories += 1
                else:
                    visit(after_b, following)

        visit((0,), {})
    return terminal_histories


def check_clean_pool_and_synergy():
    """Suite 7: Lemma 6.1 renewal/phase bounds and Theorem 6.6 target-set synergy."""
    checks = 0
    # 1. Exact even-M renewal inequalities over Q (even and odd phases).
    for M in (2, 4, 6, 8, 10):
        for num in range(0, 11):
            beta = Fraction(num, 10)
            g = beta
            total = g
            for _ in range(1, M - 1):
                g = beta * (1 - g)
                total += g
            closed = M * beta / (1 + beta) - beta * (1 - beta**M) / (1 + beta)**2
            assert total == closed and total <= M * beta / (1 + beta), (M, beta)
            checks += 1
            for qnum in range(0, 6):
                qb = Fraction(qnum, 5)
                alpha = beta
                rho = alpha * qb
                u = qb
                otot = Fraction(0)
                for _ in range(M - 1):
                    otot += rho * u
                    u = qb * (1 - alpha * u)
                oclosed = (rho * qb / (1 + rho)) * (M - (1 - rho**M) / (1 + rho))
                assert otot == oclosed and otot <= M * rho * qb / (1 + rho), (M, alpha, qb)
                checks += 1

    # 2. Opposite-parity phase-collision elimination for all (r, k) in [1..8]^2.
    for r in range(1, 9):
        for k in range(1, 9):
            per = 2 * (r + k)
            A_c0 = {2 * i for i in range(r)}
            B_y = {2 * r + 2 * i + 1 for i in range(k)}
            for delta in range(1, per, 2):
                if delta != per - 1:
                    shifted = {(s - delta) % per for s in A_c0}
                    assert shifted & B_y, (r, k, delta)
                else:
                    assert (0 + delta) % per in B_y, (r, k, delta)
                checks += 1

    # 3. Exact integer check of N_cl = ceil(q - 2*q^(3/4) - 2) >= 1 for q in [25..200].
    for q in range(25, 201):
        assert (q - 2)**4 > 16 * q**3, q
        checks += 1

    # 4. Target-set synergy upper bounds on A_nd (copy-A) and A_dbl (shift +1 mod q).
    for q, r, g, n in ((2, 1, 2, 6), (2, 1, 3, 6), (2, 2, 2, 7), (3, 1, 2, 4), (3, 1, 3, 4)):
        m = 2 * r
        L = m + g
        kp = (g // 2) - 1 if g % 2 == 0 else g // 2
        limit = q**kp + sum(q**j for j in range(kp)) + 1
        k_half = g // 2
        copy_reply = tuple(range(q))
        shift_reply = tuple((x + 1) % q for x in range(q))
        for inputs in product(range(q), repeat=n):
            for word in plays(inputs, copy_reply, q):
                last_end = {}
                counts = Counter()
                for end in range(m, len(word) + 1):
                    pat = word[end - m:end]
                    if any(pat[2 * i] != pat[2 * i + 1] for i in range(r)):
                        if last_end.get(pat, 0) <= end - m:
                            last_end[pat] = end
                            counts[pat] += 1
                f_nd = max(counts.values(), default=0)
                f_l = all_prefix_scores(word, L)[-1]
                assert f_nd <= limit * f_l + k_half + 2, (q, r, g, word, f_nd, f_l)
                checks += 1
            for word in plays(inputs, shift_reply, q):
                last_end = {}
                counts = Counter()
                for end in range(m, len(word) + 1):
                    pat = word[end - m:end]
                    if all(pat[2 * i] == pat[2 * i + 1] for i in range(r)):
                        if last_end.get(pat, 0) <= end - m:
                            last_end[pat] = end
                            counts[pat] += 1
                f_dbl = max(counts.values(), default=0)
                f_l = all_prefix_scores(word, L)[-1]
                assert f_dbl <= limit * f_l + k_half + 2, (q, r, g, word, f_dbl, f_l)
                checks += 1
    return checks


def check_fourth_quadrant_memoryless():
    """Suite 8: Theorem 6.2(1)-(3) i.i.d., memoryless, and oblivious Case 4 bounds."""
    checks = 0
    one = Fraction(1)
    two = Fraction(2)
    three = Fraction(3)
    p_grid = [Fraction(i, 20) for i in range(1, 20)] + [Fraction(99, 100), Fraction(999, 1000)]

    # 1. All-(r, k) i.i.d. Bernoulli inequality, exact Phi_{r,k}(p) > 2, and 2 -> 3 jump.
    for r in range(1, 9):
        for k in range(1, 9):
            for p in p_grid:
                x = one - p
                assert (one + k * x) * (p**k) <= one
                pr, pk, prk = p**r, p**k, p**(r + k)
                w1 = min((one + prk) / prk, one / (x * p**(r + k - 1)))
                w2 = (one - w1 * x * prk) / ((one + k * x) * prk)
                assert w1 > 0 and w2 > 0
                assert w1 * prk / (one + prk) <= one
                assert w1 * x * p**(r + k - 1) <= one
                assert w1 * x * prk + w2 * (one + k * x) * prk == one
                phi_A = (two + k * x + k * x * x) / ((one + k * x) * pk) + pr * (one + (k * x * x) / (one + k * x))
                phi_B = (two - p) / (x * p**(k - 1)) + x / ((one + k * x) * pk)
                assert w1 * pr * (two - p) + w2 * pr == min(phi_A, phi_B) > two
                checks += 1
            p_hi = Fraction(9999, 10000)
            x_hi = one - p_hi
            phi_hi = min(
                (two + k * x_hi + k * x_hi * x_hi) / ((one + k * x_hi) * p_hi**k)
                + p_hi**r * (one + (k * x_hi * x_hi) / (one + k * x_hi)),
                (two - p_hi) / (x_hi * p_hi**(k - 1)) + x_hi / ((one + k * x_hi) * p_hi**k),
            )
            assert phi_hi > three - Fraction(1, 50)
            checks += 1

    # 2. All-(r, k) memoryless uniform-stop split wait-and-burst telescoping identity.
    for k in range(1, 9):
        for r in range(1, 9):
            for p in [Fraction(i, 20) for i in range(10, 21)]:
                for t in range(1, k + 2):
                    st_sum = Fraction(1, 2) * (2 * p - 1) ** (t - 1) + (1 - p) * sum(
                        ((2 * p - 1) ** (s - 1)) * (p ** (t - s)) for s in range(1, t)
                    )
                    st_closed = p ** t - Fraction(1, 2) * (2 * p - 1) ** t
                    assert st_sum == st_closed, (r, k, p, t, st_sum, st_closed)
                    assert st_closed * (p ** (r + k + 1 - t)) <= (p ** r) * (
                        p ** (k + 1) - Fraction(1, 2) * (2 * p - 1) ** (k + 1)
                    ) <= Fraction(1, 2) * (p ** r)
                    checks += 1

    # 3. Exact row-splitting inequalities for uniform-stop split wait-and-burst.
    mem_rows = [
        (Fraction(3, 4), [Fraction(3, 4), Fraction(1, 4), Fraction(0)]),
        (Fraction(3, 4), [Fraction(2, 5), Fraction(2, 5), Fraction(1, 5)]),
        (Fraction(3, 4), [Fraction(1, 6), Fraction(1, 6), Fraction(2, 3)]),
        (Fraction(7, 10), [Fraction(7, 10), Fraction(1, 5), Fraction(1, 10)]),
        (Fraction(3, 5), [Fraction(3, 5), Fraction(2, 5), Fraction(0)]),
        (Fraction(1, 2), [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]),
    ]
    for p_L, row in mem_rows:
        eta = one - p_L
        S_z = sum(min(pv, eta) for pv in row)
        assert S_z >= 2 * eta
        stop_probs = [((2 * eta * min(pv, eta)) / (pv * S_z)) if pv > 0 else Fraction(0) for pv in row]
        assert all(Fraction(0) <= th <= one for th in stop_probs)
        assert sum(pv * th for pv, th in zip(row, stop_probs)) == 2 * eta
        assert all(pv * th <= eta for pv, th in zip(row, stop_probs))
        assert all(pv * (one - th) <= 2 * p_L - one for pv, th in zip(row, stop_probs))
        checks += 1

    # 4. Theorem 6.2(3) Case 4 symbolic/enumerative window-counting and disjoint packing check.
    def max_disjoint_starts(starts, win_len):
        count = 0
        last_end = -1
        for st in sorted(starts):
            if st >= last_end:
                count += 1
                last_end = st + win_len
        return count

    saw_r3_k1_split = False
    for r, k in ((1, 1), (2, 1), (3, 1), (1, 2), (2, 2)):
        L = 2 * (r + k) + 1
        ext_rounds = 2 * (r + k)
        for starter in ("A", "B"):
            for m_list in ((4,), (6,), (4, 4), (4, 6)):
                for ext_b in ("b", "c"):
                    stream = []
                    if starter == "B":
                        stream.append(ext_b)
                    ext_id = 0
                    for _ in range(ext_rounds):
                        stream.append(("ext", ext_id))
                        stream.append(ext_b)
                        ext_id += 1
                    for blk_idx, M_i in enumerate(m_list):
                        for _ in range(M_i):
                            for _ in range(r):
                                stream.append("d")
                                stream.append("c")
                            for j in range(k):
                                stream.append(("blk", blk_idx, j))
                                stream.append("c")
                    for _ in range(ext_rounds):
                        stream.append(("ext", ext_id))
                        stream.append(ext_b)
                        ext_id += 1

                    # Map template -> var_set -> list of start positions for k-random-draw windows.
                    by_template = defaultdict(lambda: defaultdict(list))
                    for st in range(len(stream) - L + 1):
                        win = stream[st:st + L]
                        rvars = frozenset(tok for tok in win if isinstance(tok, tuple))
                        assert len(rvars) >= k, (r, k, starter, m_list, ext_b, st, win)
                        if len(rvars) == k:
                            # Encode template: deterministic letters as themselves, random slots by 'y',
                            # plus equality flag if the same random variable appears at both endpoints.
                            tpl = "".join(tok if isinstance(tok, str) else "y" for tok in win)
                            if (r, k) == (3, 1) and tpl == "dcdcycdcd":
                                saw_r3_k1_split = True
                            by_template[tpl][rvars].append(st)

                    total_signal = sum(m_list)
                    # Verify both unsplit (d^r) and split (d^a ... d^b) templates appear and obey <= 3/4.
                    saw_unsplit = False
                    saw_split = False
                    for tpl, groups in by_template.items():
                        disjoint_exp = sum(
                            max_disjoint_starts(starts, L) for starts in groups.values()
                        )
                        assert Fraction(disjoint_exp, total_signal) <= Fraction(3, 4), (
                            r, k, starter, m_list, ext_b, tpl, disjoint_exp, total_signal
                        )
                        # Check A-projection of template (even positions if tpl[0] != 'c'/'b', else odd).
                        a_proj = tpl[0::2] if tpl[0] not in ("b", "c") else tpl[1::2]
                        if a_proj.startswith("d") and a_proj.endswith("d"):
                            saw_split = True
                        elif "d" * r in a_proj:
                            saw_unsplit = True
                        checks += 1
                    assert saw_unsplit and saw_split, (r, k, starter, m_list, ext_b)
    assert saw_r3_k1_split
    return checks


def check_four_state_k1_and_floor():
    """Suite 9: Theorem 6.4 exact 4-state 11/6 and 7/4 audits and universal 1-step floor."""
    checks = 0

    def audit_4state(cols_mult, total_blocks, target_bound, all_r):
        nonlocal checks
        P = [[Fraction(0) for _ in range(4)] for _ in range(4)]
        for col, mult in cols_mult:
            for e in range(4):
                P[e][col[e]] += Fraction(mult, total_blocks)
        c = [sum(P[e][u] for e in range(4)) for u in range(4)]
        W = [[min(Fraction(1), c[u]) + P[e][u] for e in range(4)] for u in range(4)]
        assert max(W[u][e] for u in range(4) for e in range(4)) == target_bound
        for col, _ in cols_mult:
            for u in range(4):
                pre = [v for v in range(4) if col[v] == u]
                if not pre:
                    continue
                exits = range(4) if all_r else (u,)
                for e in exits:
                    assert sum(W[v][e] for v in pre) <= target_bound
                    checks += 1
        for s in range(4):
            assert W[s][s] <= Fraction(1)
            for t in range(s + 1, 4):
                assert W[s][s] + W[t][t] <= target_bound
                checks += 1
        return c, W

    c_all, _ = audit_4state(
        [((2, 0, 1, 0), 2), ((2, 0, 3, 0), 3), ((2, 3, 0, 1), 1),
         ((3, 0, 0, 1), 2), ((3, 0, 0, 2), 3), ((3, 2, 1, 0), 1)],
        12, Fraction(11, 6), all_r=True,
    )
    assert c_all == [Fraction(11, 6), Fraction(1, 2), Fraction(5, 6), Fraction(5, 6)]
    c_r1, _ = audit_4state(
        [((2, 0, 0, 1), 1), ((3, 0, 0, 1), 1), ((3, 0, 0, 2), 1), ((3, 2, 1, 0), 1)],
        4, Fraction(7, 4), all_r=False,
    )
    assert c_r1 == [Fraction(7, 4), Fraction(3, 4), Fraction(3, 4), Fraction(3, 4)]

    # Universal 1-step W_{u,e} floor across K = 2..30.
    for K in range(2, 31):
        k0 = K - 1
        if k0 <= 3:
            assert Fraction(k0 + 1, 2 * k0 + 1) >= Fraction(4, 7)
        elif k0 == 4:
            d_cut = Fraction(4, 7)
            assert 4 * d_cut * d_cut - 9 * d_cut + 4 > 0
            assert 4 * Fraction(5, 8) * Fraction(5, 8) - 9 * Fraction(5, 8) + 4 < 0
        else:
            assert k0 * Fraction(4, 7) * Fraction(3, 7) > 1
            if K >= 7:
                assert k0 * Fraction(3, 4) * Fraction(1, 4) > 1
            if K >= 9:
                assert k0 * Fraction(5, 6) * Fraction(1, 6) > 1
        checks += 1
    return checks


def check_reactive_dag_moore_mealy():
    """Suite 10: Theorem 6.5 61-state DAG, Moore chain collapse, and Moore/Mealy lower bounds."""
    checks = 0

    # 1. Exact rational verification of 61-state Mealy DAG (rho = 99/100, c1 = 10, ell = 20).
    rho = Fraction(99, 100)
    c1, ell = 10, 20
    p1 = Fraction(c1, ell) * rho
    assert ell * (1 - p1) * (1 - rho) <= rho
    P = [
        [1 - rho, rho, Fraction(0), Fraction(0)],
        [p1, Fraction(0), 1 - p1, Fraction(0)],
        [rho, Fraction(0), Fraction(0), 1 - rho],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
    ]

    def matmul(A, B):
        return [[sum(A[i][j] * B[j][t] for j in range(4)) for t in range(4)] for i in range(4)]

    Ppow = [[[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]]
    for _ in range(10):
        Ppow.append(matmul(Ppow[-1], P))

    def dag_max(k):
        mx = Fraction(0)
        for s in range(4):
            if k == 2:
                ca = 1 + Ppow[2][s][0] + (ell + (1 if s == 1 else 0)) * (1 - p1) * (1 - rho)
                cb = (p1 * (1 + Ppow[1][s][0]) + rho * (1 - p1) * (1 + Ppow[0][s][0])
                      + (ell + (1 if s == 1 else 0)) * (1 - p1) * (1 - rho) + 2 * rho / ell)
                cc = 1 + Ppow[2][s][0] + 2 * rho / ell
            else:
                ca = 1 + Ppow[k][s][0] + rho * (1 - p1) * (1 - rho) * (1 + Ppow[k - 3][s][0])
                cb = (p1 * (1 + Ppow[k - 1][s][0]) + rho * (1 - p1) * (1 + Ppow[k - 2][s][0])
                      + rho * (1 - p1) * (1 - rho) * (1 + Ppow[k - 3][s][0]) + 2 * rho / ell)
                cc = 1 + Ppow[k][s][0] + 2 * rho / ell
            mx = max(mx, ca, cb, cc)
        return mx

    assert dag_max(2) == Fraction(33997, 20000)
    assert dag_max(3) == Fraction(3207699, 2000000)
    for k in range(4, 8):
        assert dag_max(k) <= Fraction(641501, 400000)
        checks += 1
    M5 = max(Ppow[5][s][0] for s in range(4))
    assert M5 == Fraction(19702235623, 40000000000)
    assert p1 + rho * (1 - p1) + rho * (1 - p1) * (1 - rho) == 1 - (1 - rho)**2 * (1 - p1) < 1
    k8_bound = 1 + M5 + Fraction(99, 1000)
    assert k8_bound == Fraction(63662235623, 40000000000) < Fraction(15916, 10000)
    assert 1 + M5 + rho * (1 - p1) * (1 - rho) * (1 + M5) <= k8_bound
    checks += 4

    # 2. Verify k = 2 limit -> 3/2 as ell -> infinity with c1 = floor(ell / 2), rho = 1 - 1 / ell^2.
    for ell_t in (20, 100, 500):
        rho_t = 1 - Fraction(1, ell_t * ell_t)
        p1_t = Fraction(ell_t // 2, ell_t) * rho_t
        Pt = [
            [1 - rho_t, rho_t, Fraction(0), Fraction(0)],
            [p1_t, Fraction(0), 1 - p1_t, Fraction(0)],
            [rho_t, Fraction(0), Fraction(0), 1 - rho_t],
            [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        ]
        Pt2 = matmul(Pt, Pt)
        mx2 = max(
            max(
                1 + Pt2[s][0] + (ell_t + (1 if s == 1 else 0)) * (1 - p1_t) * (1 - rho_t),
                (p1_t * (1 + Pt[s][0]) + rho_t * (1 - p1_t) * (1 + (1 if s == 0 else 0))
                 + (ell_t + (1 if s == 1 else 0)) * (1 - p1_t) * (1 - rho_t) + 2 * rho_t / ell_t),
                1 + Pt2[s][0] + 2 * rho_t / ell_t,
            )
            for s in range(4)
        )
        assert mx2 > Fraction(3, 2) and mx2 - Fraction(3, 2) <= Fraction(4, ell_t)
        checks += 1

    # 3. Moore chain M_chain(K, 1 - rho): exact recurrence, Doeblin bound, and epsilon-threshold.
    for K, rho_c in ((3, Fraction(1, 5)), (4, Fraction(1, 6)), (5, Fraction(1, 10))):
        u = [Fraction(1)]
        pi0 = Fraction(1, 1 + (K - 1) * rho_c)
        theta = (1 - rho_c) ** (K - 1)
        for n in range(1, 4 * K + 1):
            val = (1 - rho_c) * u[n - 1] + (rho_c * u[n - K] if n >= K else Fraction(0))
            u.append(val)
            assert abs(val - pi0) <= (1 - theta) ** (n // K), (K, rho_c, n)
        # W(n) nonincreasing for n >= K - 1
        W = [max(u[n - K + 1:n + 1]) for n in range(K - 1, 4 * K + 1)]
        assert all(W[i] >= W[i + 1] for i in range(len(W) - 1))
        checks += 1

    # Check exact epsilon-choice algebra from Theorem 6.5(3) proof.
    for eps in (Fraction(1, 2), Fraction(1, 3), Fraction(1, 5)):
        rho_e = eps / 18
        K_e = (54 * eps.denominator**2 + eps.numerator**2 - 1) // (eps.numerator**2) + 1
        pi0_e = Fraction(1, 1 + (K_e - 1) * rho_e)
        assert pi0_e < eps / 3
        checks += 1

    # 4. 1-state Moore const(0) finite-block lower bound >= 2(q - 2) - O(1/N).
    q_moore, N_rep = 6, 10
    stream = []
    for xj in range(2, q_moore):
        for _ in range(2 * N_rep):
            stream.extend((1, 0, xj, 0))
    wt = tuple(stream)
    f2 = all_prefix_scores(wt, 2)[-1]
    f5 = all_prefix_scores(wt, 5)[-1]
    assert f2 == 2 * N_rep * (q_moore - 2) and f5 <= N_rep + 1
    assert Fraction(f2, f5) >= Fraction(2 * N_rep * (q_moore - 2), N_rep + 1)
    checks += 1

    # 5. Bijective-output K-state Mealy cycle unwinding length & random-round count for r = 1..5, K = 1..8.
    for r in range(1, 6):
        for K in range(1, 9):
            for c in range(1, K + 1):
                p = ((r + 2 + c - 1) // c) * c
                assert r + 2 <= p <= r + K + 1, (r, K, c, p)
                # Every contiguous block of r + 2 rounds mod p hits >= 2 random indices in {r, ..., p - 1}.
                rand_set = set(range(r, p))
                for start in range(p):
                    covered = {(start + j) % p for j in range(r + 2)}
                    assert len(covered) == r + 2 and len(covered & rand_set) >= 2
                checks += 1

    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with Python assertions enabled.")
    print("Suite 1  (Lemma 2.1 / Prop 2.2 cluster probabilities):", check_cluster())
    print("Suite 2  (Theorem 2.3 budgeted-avoidance algebra):", check_even_allk_algebra())
    print("Suite 3  (Proposition 3.2 copying prefix bounds):", check_doubling())
    print("Suite 4  (Proposition 3.3 constant-reply bounds):", check_constant_reply())
    print("Suite 5  (Proposition 4.1 reactive symbol bounds):", check_symbol())
    print("Suite 6  (Theorem 5.1 adaptive-palette game trees):", check_palette())
    print("Suite 7  (Lemma 6.1 & Theorem 6.6 clean-pool / synergy):", check_clean_pool_and_synergy())
    print("Suite 8  (Theorem 6.2 memoryless / oblivious 4th-quadrant):", check_fourth_quadrant_memoryless())
    print("Suite 9  (Theorem 6.4 4-state 11/6, 7/4 & 1-step floor):", check_four_state_k1_and_floor())
    print("Suite 10 (Theorem 6.5 DAG, Moore chain & Mealy bounds):", check_reactive_dag_moore_mealy())
    print("ALL 10 VERIFICATION SUITES PASSED.")
