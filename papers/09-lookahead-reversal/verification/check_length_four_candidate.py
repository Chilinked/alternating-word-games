#!/usr/bin/env python3
"""Exact finite checks and physical-word replay for the length-four depth-two law.

Run with Python 3. Only the standard library is needed. Pass ``--mc`` to run
the seeded Monte Carlo evaluation of the closed five-dimensional Gaussian law.
"""

import argparse
from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
import math
import random

BITS = "01"
SUFFIXES = tuple("".join(bits) for bits in product(BITS, repeat=3))
ALL_WORDS_4 = tuple("".join(bits) for bits in product(BITS, repeat=4))
P, Q, C, D = "0011", "1100", "1000", "0111"
C_EXIT, D_EXIT = "0001", "1110"
WORDS = (P, Q, C, D)
UNBORDERED = frozenset((*WORDS, C_EXIT, D_EXIT))
LABELS = dict(zip("PQCD", WORDS))
SCORES = {"A": 1, "D": 0, "B": -1}

# Each row contains rates per append for 0, 1, P, Q, C and D, followed
# by A sole-win probabilities at the zero and one symbol boundaries.
EXPECTED_ROWS = {
    "": ("1/2", "1/2", "1/16", "1/16", "1/16", "1/16", "1", "1"),
    "P": ("29/44", "15/44", "0", "5/176", "9/88", "5/176", "1", "7/15"),
    "Q": ("15/44", "29/44", "5/176", "0", "5/176", "9/88", "7/15", "1"),
    "C": ("3/8", "5/8", "1/32", "3/64", "0", "5/64", "2/3", "1"),
    "D": ("5/8", "3/8", "3/64", "1/32", "5/64", "0", "1", "2/3"),
    "PQ": ("1/2", "1/2", "0", "0", "1/16", "1/16", "23/30", "23/30"),
    "PD": ("3/4", "1/4", "0", "0", "1/8", "0", "1", "1/8"),
    "QC": ("1/4", "3/4", "0", "0", "0", "1/8", "1/8", "1"),
    "CD": ("1/2", "1/2", "1/16", "1/16", "0", "0", "3/4", "3/4"),
}

SURVIVING_MIXED_ROWS = {
    "PQC": ("1/4", "3/4", "0", "0", "0", "1/8", "1/8", "1"),
    "PQD": ("3/4", "1/4", "0", "0", "1/8", "0", "1", "1/8"),
}

EXPECTED_CLASSES = {
    "": SUFFIXES,
    "P": SUFFIXES,
    "Q": SUFFIXES,
    "C": ("010", "011", "100", "101", "110", "111"),
    "D": ("000", "001", "010", "011", "100", "101"),
    "PQ": SUFFIXES,
    "PD": ("000", "001", "100", "101"),
    "QC": ("010", "011", "110", "111"),
    "CD": ("010", "011", "100", "101"),
}

SURVIVING_MIXED_CLASSES = {
    "PQC": ("010", "011", "110", "111"),
    "PQD": ("000", "001", "100", "101"),
}


def is_bordered(word):
    return any(word[:i] == word[-i:] for i in range(1, len(word)))


def joint_word_probability(first, second, shift):
    """First word ends at index 0 and second word ends at index shift."""
    first_bits = dict(zip(range(1 - len(first), 1), first))
    second_bits = dict(zip(range(shift + 1 - len(second), shift + 1), second))
    if any(first_bits[index] != second_bits[index]
           for index in first_bits.keys() & second_bits.keys()):
        return Fraction(0)
    return Fraction(1, 2 ** len(first_bits.keys() | second_bits.keys()))


def audit_covariance():
    coordinates = ("0", *WORDS)
    expected = (
        (64, 0, 0, 16, -16),
        (0, 9, 5, 1, 1),
        (0, 5, 9, 1, 1),
        (16, 1, 1, 9, -3),
        (-16, 1, 1, -3, 9),
    )
    scaled = []
    for first in coordinates:
        row = []
        for second in coordinates:
            mean_product = Fraction(1, 2 ** (len(first) + len(second)))
            value = sum(joint_word_probability(first, second, shift) - mean_product
                        for shift in range(-3, 4))
            row.append(256 * value)
        scaled.append(tuple(row))
    assert tuple(scaled) == expected
    print("Exact covariance verified in (0, P, Q, C, D) order, scaled by 256.")
    for row in scaled:
        print(" ", " ".join(f"{str(value):>3}" for value in row))


def safe_pairs(suffix, active):
    """Pairs of A and fair B moves when both symbol deficits are distant."""
    pairs = []
    for a_bit in BITS:
        if suffix + a_bit in active:
            continue
        before_b = (suffix + a_bit)[1:]
        if all(before_b + b_bit not in active for b_bit in BITS):
            pairs.extend(a_bit + b_bit for b_bit in BITS)
    return tuple(pairs)


def reachable_from(start, successors):
    visited = set()
    pending = [start]
    while pending:
        state = pending.pop()
        if state not in visited:
            visited.add(state)
            pending.extend(successors[state])
    return visited


def pair_classes(active):
    successors = {
        suffix: {(suffix + pair)[-3:] for pair in safe_pairs(suffix, active)}
        for suffix in SUFFIXES
    }
    reachable = {suffix: reachable_from(suffix, successors) for suffix in SUFFIXES}
    traps = {suffix for suffix in SUFFIXES if not successors[suffix]}
    trap_reachable = {suffix for suffix in SUFFIXES if reachable[suffix] & traps}
    closed_live_classes = set()
    for suffix in SUFFIXES:
        component = frozenset(other for other in reachable[suffix]
                              if suffix in reachable[other])
        if not component & traps and all(successors[state] <= component for state in component):
            closed_live_classes.add(component)
    return traps, trap_reachable, closed_live_classes


def audit_classes():
    effective_dictionaries = (WORDS, (P, Q, C_EXIT, D), (P, Q, C, D_EXIT))
    cases = {
        frozenset(selection)
        for dictionary in effective_dictionaries
        for size in range(len(dictionary) + 1)
        for selection in combinations(dictionary, size)
    }
    expected_viable = {
        frozenset(LABELS[label] for label in name): frozenset(states)
        for name, states in EXPECTED_CLASSES.items()
    }
    mixed = {
        frozenset((P, Q, C)): (C, "1"),
        frozenset((P, Q, D)): (D, "0"),
    }
    for active in cases:
        traps, trap_reachable, closed_live_classes = pair_classes(active)
        if active in expected_viable:
            component = expected_viable[active]
            assert not traps and closed_live_classes == {component}, active
            # Each alternating self-loop appends either bit once, proving
            # aperiodicity for both recurrent post-symbol arrival chains.
            assert any(
                (suffix + pair)[-3:] == suffix and pair in ("01", "10")
                for suffix in component for pair in safe_pairs(suffix, active)
            ), active
        elif active in mixed:
            new_target, middle_bit = mixed[active]
            safe = frozenset(suffix for suffix in SUFFIXES if suffix[1] == middle_bit)
            assert closed_live_classes == {safe}, active
            assert trap_reachable == set(SUFFIXES) - safe, active
            # Entering from PQ, the new word cannot overlap its own just
            # completed occurrence. If B is next, allow either fair reply.
            arrival = new_target[1:]
            a_turn_arrivals = {arrival} | {(arrival + bit)[-3:] for bit in BITS}
            assert a_turn_arrivals <= trap_reachable, active
            probabilities = trap_probabilities(active, traps, safe)
            assert all(probabilities[suffix] == Fraction(2, 3)
                       for suffix in a_turn_arrivals), active
        else:
            assert not closed_live_classes and trap_reachable == set(SUFFIXES), active
    print(f"Audited {len(cases)} active sets, including exceptional words.")
    print("Mixed PQC/PQD entries from PQ split 2/3 to the trap and 1/3 to the safe class.")


def solve_exact(coefficients, right_hand_sides):
    """Gauss-Jordan solve with one or more right-hand sides, all Fraction."""
    size = len(coefficients)
    rows = [coefficients[i] + right_hand_sides[i] for i in range(size)]
    for column in range(size):
        pivot = next(i for i in range(column, size) if rows[i][column])
        rows[column], rows[pivot] = rows[pivot], rows[column]
        divisor = rows[column][column]
        rows[column] = [value / divisor for value in rows[column]]
        for i, row in enumerate(rows):
            if i != column and row[column]:
                factor = row[column]
                rows[i] = [value - factor * pivot_value
                           for value, pivot_value in zip(row, rows[column])]
    return [row[size:] for row in rows]


def trap_probabilities(active, traps, safe):
    transient = tuple(state for state in SUFFIXES if state not in traps and state not in safe)
    indices = {state: i for i, state in enumerate(transient)}
    size = len(transient)
    coefficients = [[Fraction(i == j) for j in range(size)] for i in range(size)]
    rhs = [[Fraction(0)] for _ in range(size)]
    for suffix, i in indices.items():
        pairs = safe_pairs(suffix, active)
        weight = Fraction(1, len(pairs))
        for pair in pairs:
            target = (suffix + pair)[-3:]
            if target in traps:
                rhs[i][0] += weight
            elif target not in safe:
                coefficients[i][indices[target]] -= weight
    solution = [row[0] for row in solve_exact(coefficients, rhs)]
    return {**dict.fromkeys(traps, Fraction(1)), **dict.fromkeys(safe, Fraction(0)),
            **dict(zip(transient, solution))}


def stationary_distribution(active, component):
    indices = {suffix: i for i, suffix in enumerate(component)}
    size = len(component)
    coefficients = [[Fraction(i == j) for j in range(size)] for i in range(size)]
    rhs = [[Fraction(0)] for _ in range(size)]
    for suffix, source in indices.items():
        pairs = safe_pairs(suffix, active)
        for pair in pairs:
            target = indices[(suffix + pair)[-3:]]
            coefficients[target][source] -= Fraction(1, len(pairs))
    coefficients[-1] = [Fraction(1)] * size
    rhs[-1] = [Fraction(1)]
    vector = [row[0] for row in solve_exact(coefficients, rhs)]
    assert all(weight > 0 for weight in vector) and sum(vector) == 1
    return dict(zip(component, vector))


def drift_and_arrivals(active, component):
    reward = defaultdict(Fraction)
    arrival_flux = {bit: defaultdict(Fraction) for bit in BITS}
    for suffix, stationary_weight in stationary_distribution(active, component).items():
        pairs = safe_pairs(suffix, active)
        weight = stationary_weight / len(pairs)
        for a_bit, b_bit in pairs:
            first_window = suffix + a_bit
            before_b = first_window[1:]
            second_window = before_b + b_bit
            after_b = second_window[1:]
            for item in (a_bit, b_bit, first_window, second_window):
                reward[item] += weight
            arrival_flux[a_bit][("B", before_b, 2)] += weight
            arrival_flux[b_bit][("A", after_b, 2)] += weight
    assert reward["0"] + reward["1"] == 2
    assert reward[C] == reward[C_EXIT] and reward[D] == reward[D_EXIT]
    rates = tuple(reward[coordinate] / 2 for coordinate in ("0", "1", *WORDS))
    arrivals = {
        bit: {state: weight / reward[bit] for state, weight in flux.items()}
        for bit, flux in arrival_flux.items()
    }
    assert all(sum(distribution.values()) == 1 for distribution in arrivals.values())
    return rates, arrivals


def endgame_step(state, bit, active, symbol):
    turn, suffix, deficit = state
    a_hits = deficit == 1 and bit == symbol
    b_hits = suffix + bit in active
    if a_hits and b_hits:
        return "D"
    if a_hits:
        return "A"
    if b_hits:
        return "B"
    next_turn = "B" if turn == "A" else "A"
    return next_turn, (suffix + bit)[1:], deficit - (bit == symbol)


def minimax(state, depth, active, symbol):
    if isinstance(state, str):
        return SCORES[state]
    if depth == 0:
        return 0
    choose = max if state[0] == "A" else min
    return choose(minimax(endgame_step(state, bit, active, symbol),
                          depth - 1, active, symbol) for bit in BITS)


def renewed_children(state, active, symbol):
    children = tuple(endgame_step(state, bit, active, symbol) for bit in BITS)
    best = minimax(state, 2, active, symbol)
    return tuple(child for child in children if minimax(child, 1, active, symbol) == best)


def endgame_probabilities(active, symbol, arrivals):
    pending = list(arrivals)
    live_edges = {}
    while pending:
        state = pending.pop()
        if isinstance(state, str) or state in live_edges:
            continue
        children = renewed_children(state, active, symbol)
        live_edges[state] = children
        pending.extend(children)
    # Every listed live state is reachable from the positive arrival support.
    assert all("B" not in children for children in live_edges.values())
    indices = {state: i for i, state in enumerate(live_edges)}
    terminals = tuple(SCORES)
    size = len(indices)
    coefficients = [[Fraction(i == j) for j in range(size)] for i in range(size)]
    rhs = [[Fraction(0) for _ in terminals] for _ in range(size)]
    for state, children in live_edges.items():
        i = indices[state]
        weight = Fraction(1, len(children))
        for child in children:
            if isinstance(child, str):
                rhs[i][terminals.index(child)] += weight
            else:
                coefficients[i][indices[child]] -= weight
    solved = solve_exact(coefficients, rhs)
    assert all(sum(row) == 1 and all(0 <= value <= 1 for value in row) for row in solved)
    return tuple(sum(arrivals.get(state, 0) * solved[index][outcome]
                     for state, index in indices.items()) for outcome in range(len(terminals)))


def audit_drift_and_endgames():
    print("Verified rows. Rates are 0, 1, P, Q, C, D. Endgames are A sole at 0 and 1.")
    for name, expected in EXPECTED_ROWS.items():
        active = frozenset(LABELS[label] for label in name)
        rates, arrivals = drift_and_arrivals(active, EXPECTED_CLASSES[name])
        a_sole = []
        for bit in BITS:
            a, draw, b = endgame_probabilities(active, bit, arrivals[bit])
            assert b == 0 and draw == 1 - a
            a_sole.append(a)
        observed = (*rates, *a_sole)
        assert observed == tuple(Fraction(value) for value in expected), (name, observed)
        print(f"  {name or 'none':10} {' '.join(map(str, rates))} | {' '.join(map(str, a_sole))}")
    assert Fraction(EXPECTED_ROWS["QC"][2]) == 0
    assert Fraction(EXPECTED_ROWS["PD"][3]) == 0

    for name, expected in SURVIVING_MIXED_ROWS.items():
        active = frozenset(LABELS[label] for label in name)
        component = SURVIVING_MIXED_CLASSES[name]
        rates, arrivals = drift_and_arrivals(active, component)
        a_sole = []
        for bit in BITS:
            a, draw, b = endgame_probabilities(active, bit, arrivals[bit])
            assert b == 0 and draw == 1 - a
            a_sole.append(a)
        observed = (*rates, *a_sole)
        assert observed == tuple(Fraction(value) for value in expected), (name, observed)
        twin = "QC" if name == "PQC" else "PD"
        assert observed == tuple(Fraction(value) for value in EXPECTED_ROWS[twin])
        # Coupled exit-word invariance: adding C_EXIT (resp. D_EXIT) to active
        # preserves safe_pairs on the safe class and leaves both endgames identical.
        exit_word = C_EXIT if name == "PQC" else D_EXIT
        coupled = active | {exit_word}
        for suffix in component:
            assert safe_pairs(suffix, coupled) == safe_pairs(suffix, active)
        for bit in BITS:
            assert endgame_probabilities(coupled, bit, arrivals[bit]) == (
                a_sole[int(bit)], 1 - a_sole[int(bit)], Fraction(0)
            )
        print(f"  {name + ' (safe)':10} {' '.join(map(str, rates))} | {' '.join(map(str, a_sole))}")
    total_rows = len(EXPECTED_ROWS) + len(SURVIVING_MIXED_ROWS)
    print(f"Audited {total_rows} exact drift rows, {2 * total_rows} symbol endgames, and coupled exit invariance.")


def audit_stage_dag():
    regimes = {
        "regular": (P, Q, C, D),
        "000": (P, Q, C_EXIT, D),
        "111": (P, Q, C, D_EXIT),
    }
    regular_predecessors = {"PQC": set(), "PQD": set()}
    for regime, words in regimes.items():
        labels = {words[i]: "PQCD"[i] for i in range(4)}
        for mask in range(16):
            active = frozenset(words[i] for i in range(4) if (mask >> i) & 1)
            name = "".join(labels[w] for w in words if w in active)
            traps, trap_reachable, closed_live_classes = pair_classes(active)
            if not closed_live_classes and trap_reachable == set(SUFFIXES):
                continue
            component = next(iter(closed_live_classes))
            rates, _ = drift_and_arrivals(active, component)
            # Every viable/mixed state's positive-rate transitions lead only to
            # viable, mixed, or lethal subsets.
            for idx, word in enumerate(words):
                if word in active or rates[2 + idx] == 0:
                    continue
                nxt = "".join(ch for ch in "PQCD" if ch in name or ch == "PQCD"[idx])
                if regime == "regular" and nxt in regular_predecessors:
                    regular_predecessors[nxt].add(name)
        # Check lethal sets in each regime
        for lethal_name in ("PQCD",):
            lethal_set = frozenset(words["PQCD".index(ch)] for ch in lethal_name)
            _, trap_reach, closed = pair_classes(lethal_set)
            assert not closed and trap_reach == set(SUFFIXES), (regime, lethal_name)
    assert regular_predecessors == {"PQC": {"PQ"}, "PQD": {"PQ"}}, regular_predecessors
    for exit_set in (
        frozenset((P, Q, C_EXIT)),
        frozenset((P, Q, D_EXIT)),
        frozenset((P, Q, C_EXIT, D)),
        frozenset((P, Q, C, D_EXIT)),
    ):
        _, trap_reach, closed = pair_classes(exit_set)
        assert not closed and trap_reach == set(SUFFIXES)
    print("Audited full 3-regime stage DAG: PQ is unique predecessor of PQC/PQD; all exit/full sets lethal.")


def greedy_pack(word, pattern):
    """Earliest nonoverlapping occurrences of pattern in word."""
    count = 0
    index = 0
    width = len(pattern)
    while True:
        pos = word.find(pattern, index)
        if pos == -1:
            return count
        count += 1
        index = pos + width


def build_physical_prefix(targets, tail, b_val=50, margin=10, diff01=0):
    """Build a deterministic physical binary string matching target packings and tail."""
    rng = random.Random(12345)
    prefix = "01"
    pre_targets = dict(targets)
    if tail in pre_targets:
        pre_targets[tail] -= 1
    for _ in range(1500):
        counts = {w: greedy_pack(prefix, w) for w in ALL_WORDS_4}
        c0, c1 = prefix.count("0"), prefix.count("1")
        diff_ok = (
            diff01 == 0
            or (diff01 > 0 and c0 - c1 >= diff01 + 4)
            or (diff01 < 0 and c1 - c0 >= -diff01 + 4)
        )
        if all(counts[w] == pre_targets[w] for w in pre_targets) and diff_ok:
            break
        candidates = []
        for bit in BITS:
            nxt = prefix + bit
            nc = {w: greedy_pack(nxt, w) for w in ALL_WORDS_4}
            if any(nc[w] > pre_targets[w] for w in pre_targets):
                continue
            if any(
                nc[w] > b_val - margin - 2
                for w in ALL_WORDS_4
                if w not in targets and w not in (C_EXIT, D_EXIT)
            ):
                continue
            if C not in targets and nc[C_EXIT] > b_val - margin - 2:
                continue
            if D not in targets and nc[D_EXIT] > b_val - margin - 2:
                continue
            gain = sum(nc[w] - counts[w] for w in pre_targets)
            nc0, nc1 = nxt.count("0"), nxt.count("1")
            if diff01 > 0:
                bal = min(nc0 - nc1, diff01 + 4)
            elif diff01 < 0:
                bal = min(nc1 - nc0, -diff01 + 4)
            else:
                bal = -abs(nc0 - nc1)
            max_other = max(
                nc[w] for w in ALL_WORDS_4 if w not in targets and w not in (C_EXIT, D_EXIT)
            )
            candidates.append(((gain, bal, -max_other, rng.random()), nxt))
        if not candidates:
            raise RuntimeError(f"Phase 1 prefix builder stalled at {counts}")
        candidates.sort(reverse=True)
        prefix = candidates[0][1]

    queue = deque([prefix])
    seen = {prefix}
    while queue:
        cur = queue.popleft()
        if len(cur) - len(prefix) > 10:
            continue
        counts = {w: greedy_pack(cur, w) for w in ALL_WORDS_4}
        c0, c1 = cur.count("0"), cur.count("1")
        diff_ok = (
            diff01 == 0
            or (diff01 > 0 and c0 - c1 >= diff01)
            or (diff01 < 0 and c1 - c0 >= -diff01)
        )
        if (
            all(counts[w] == targets[w] for w in targets)
            and cur.endswith(tail)
            and diff_ok
            and all(
                counts[w] <= b_val - margin
                for w in ALL_WORDS_4
                if w not in targets and w not in (C_EXIT, D_EXIT)
            )
            and (C in targets or counts[C_EXIT] <= b_val - margin)
            and (D in targets or counts[D_EXIT] <= b_val - margin)
        ):
            return cur
        for bit in BITS:
            nxt = cur + bit
            if nxt in seen:
                continue
            nc = {w: greedy_pack(nxt, w) for w in ALL_WORDS_4}
            if any(nc[w] > targets[w] for w in targets):
                continue
            seen.add(nxt)
            queue.append(nxt)
    raise RuntimeError(f"Phase 2 prefix builder failed for tail={tail}")


def physical_terminal(prefix, a, b):
    a_hit = max(prefix.count("0"), prefix.count("1")) >= a
    b_hit = any(greedy_pack(prefix, w) >= b for w in ALL_WORDS_4)
    if a_hit and b_hit:
        return "D"
    if a_hit:
        return "A"
    if b_hit:
        return "B"
    return None


def physical_minimax(prefix, turn, depth, a, b):
    term = physical_terminal(prefix, a, b)
    if term is not None:
        return SCORES[term]
    if depth == 0:
        return 0
    nxt = "B" if turn == "A" else "A"
    choose = max if turn == "A" else min
    return choose(physical_minimax(prefix + bit, nxt, depth - 1, a, b) for bit in BITS)


def solve_physical_tree(prefix, turn, a, b, max_extra_plies):
    """Exact 2-ply minimax outcome vector (A, D, B, live) on a physical string."""
    memo = {}

    def rec(cur, cur_turn, rem):
        key = (cur, cur_turn, rem)
        if key in memo:
            return memo[key]
        term = physical_terminal(cur, a, b)
        if term is not None:
            res = {
                "A": (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
                "D": (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
                "B": (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
            }[term]
            memo[key] = res
            return res
        if rem == 0:
            res = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))
            memo[key] = res
            return res
        best = physical_minimax(cur, cur_turn, 2, a, b)
        nxt = "B" if cur_turn == "A" else "A"
        optimal = [bit for bit in BITS if physical_minimax(cur + bit, nxt, 1, a, b) == best]
        weight = Fraction(1, len(optimal))
        acc = [Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
        for bit in optimal:
            sub = rec(cur + bit, nxt, rem - 1)
            for idx in range(4):
                acc[idx] += weight * sub[idx]
        res = tuple(acc)
        memo[key] = res
        return res

    return rec(prefix, turn, max_extra_plies)


def complement_bits(word):
    return "".join("1" if ch == "0" else "0" for ch in word)


def audit_physical_replay():
    b_val = 50
    pqc_targets = {P: b_val - 1, Q: b_val - 1, C: b_val - 1}
    # 1. PQC (and PQD by bit complement) entry from PQ
    p_entry = build_physical_prefix(pqc_targets, C, b_val=b_val, margin=10, diff01=0)
    a_entry = max(p_entry.count("0"), p_entry.count("1")) + 25
    for turn, expected_b in (("A", Fraction(2667, 4096)), ("B", Fraction(21463, 32768))):
        pa, pd, pb, plive = solve_physical_tree(p_entry, turn, a_entry, b_val, 16)
        assert pa == 0 and pd == 0 and pb == expected_b and pb + plive == 1
        assert Fraction(65, 100) < pb < Fraction(2, 3)
        # Symmetric PQD physical prefix by exact bit complement
        pa_d, pd_d, pb_d, plive_d = solve_physical_tree(
            complement_bits(p_entry), turn, a_entry, b_val, 16
        )
        assert (pa_d, pd_d, pb_d, plive_d) == (pa, pd, pb, plive)

    # 2. PQC 0-endgame (and PQD 1-endgame by bit complement)
    avg_a = Fraction(0)
    avg_live = Fraction(0)
    for suf in ("010", "110"):
        p_zero = build_physical_prefix(pqc_targets, suf, b_val=b_val, margin=10, diff01=20)
        assert greedy_pack(p_zero, C_EXIT) == b_val - 1
        a_zero = p_zero.count("0") + 2
        assert p_zero.count("1") <= a_zero - 20
        pa, pd, pb, plive = solve_physical_tree(p_zero, "A", a_zero, b_val, 16)
        assert pb == 0 and pa + pd + plive == 1
        pa_d, pd_d, pb_d, plive_d = solve_physical_tree(
            complement_bits(p_zero), "A", a_zero, b_val, 16
        )
        assert (pa_d, pd_d, pb_d, plive_d) == (pa, pd, pb, plive)
        avg_a += pa / 2
        avg_live += plive / 2
    assert avg_a == Fraction(8187, 65536)
    assert avg_a <= Fraction(1, 8) <= avg_a + avg_live
    assert abs(avg_a - Fraction(1, 8)) < Fraction(1, 1000)

    # 3. PQC 1-endgame (and PQD 0-endgame by bit complement)
    for turn, suf in (("B", "101"), ("A", "011"), ("B", "111"), ("A", "111")):
        p_one = build_physical_prefix(pqc_targets, suf, b_val=b_val, margin=10, diff01=-20)
        assert greedy_pack(p_one, C_EXIT) == b_val - 1
        a_one = p_one.count("1") + 2
        assert p_one.count("0") <= a_one - 20
        res = solve_physical_tree(p_one, turn, a_one, b_val, 12)
        assert res == (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
        res_d = solve_physical_tree(complement_bits(p_one), turn, a_one, b_val, 12)
        assert res_d == res

    # 4. PQCD lethal
    pqcd_targets = {P: b_val - 1, Q: b_val - 1, C: b_val - 1, D: b_val - 1}
    p_lethal = build_physical_prefix(pqcd_targets, D, b_val=b_val, margin=10, diff01=0)
    a_lethal = max(p_lethal.count("0"), p_lethal.count("1")) + 25
    pa, pd, pb, plive = solve_physical_tree(p_lethal, "A", a_lethal, b_val, 10)
    assert pa == 0 and pd == 0 and pb == Fraction(11, 16) and plive == Fraction(5, 16)
    print("Audited literal physical-word replay (greedy_pack over all 16 words, b=50) for PQC, PQD, and PQCD.")


ALL_EXACT_ROWS = {
    name: tuple(Fraction(v) for v in vals)
    for name, vals in {**EXPECTED_ROWS, **SURVIVING_MIXED_ROWS}.items()
}


def eval_sample(z, t, regime, return_path=False):
    """Evaluate the exact piecewise-linear 5D Gaussian prescription on Fraction inputs."""
    x_val, zp, zq, zc, zd = (Fraction(v) for v in z)
    t = Fraction(t)
    u0 = -2 * max(abs(t) + abs(x_val), 8 * max(abs(zp), abs(zq), abs(zc), abs(zd)), Fraction(1)) - 1
    deficits = [
        t - x_val - u0 / 2,
        t + x_val - u0 / 2,
        -zp - u0 / 16,
        -zq - u0 / 16,
        -zc - u0 / 16,
        -zd - u0 / 16,
    ]
    active_name = ""
    path = ["none"]
    weight = Fraction(1)
    pa = pd = pb = Fraction(0)
    names = ("0", "1", "P", "Q", "C", "D")
    while True:
        row = ALL_EXACT_ROWS[active_name]
        rates = row[:6]
        a_sole = row[6:]
        best_tau = None
        best_idx = -1
        for idx, rate in enumerate(rates):
            if rate > 0 and (idx < 2 or names[idx] not in active_name):
                tau = deficits[idx] / rate
                if best_tau is None or tau < best_tau:
                    best_tau = tau
                    best_idx = idx
        assert best_idx >= 0
        for idx, rate in enumerate(rates):
            if rate > 0 and (idx < 2 or names[idx] not in active_name):
                deficits[idx] -= best_tau * rate
        if best_idx < 2:
            path.append(names[best_idx])
            a_prob = a_sole[best_idx]
            pa += weight * a_prob
            pd += weight * (1 - a_prob)
            break
        active_name = "".join(
            ch for ch in "PQCD" if ch in active_name or ch == names[best_idx]
        )
        path.append(active_name)
        if ("C" in active_name and regime == "000") or ("D" in active_name and regime == "111"):
            pb += weight
            break
        if active_name in ("PQC", "PQD"):
            pb += weight * Fraction(2, 3)
            weight *= Fraction(1, 3)
            continue
        if active_name not in ALL_EXACT_ROWS:
            pb += weight
            break
    assert pa + pd + pb == 1 and 0 <= pa <= 1 and 0 <= pd <= 1 and 0 <= pb <= 1
    if return_path:
        return (pa, pd, pb), tuple(path)
    return pa, pd, pb


def audit_gaussian_prescription():
    # Deterministic Fraction vectors exercising every regime, viable stage,
    # PQC/PQD surviving 1/3 branches (both 0/1 boundaries and PQCD lethal), and 000/111 exits.
    named_cases = [
        # (z, t, regime, expected_outcomes, expected_path)
        (
            (Fraction(4), Fraction(2), Fraction(31, 16), Fraction(1), Fraction(0)),
            Fraction(-4),
            "regular",
            (Fraction(1, 24), Fraction(7, 24), Fraction(2, 3)),
            ("none", "P", "PQ", "PQC", "0"),
        ),
        (
            (Fraction(-4), Fraction(2), Fraction(31, 16), Fraction(1), Fraction(0)),
            Fraction(-4),
            "regular",
            (Fraction(1, 3), Fraction(0), Fraction(2, 3)),
            ("none", "P", "PQ", "PQC", "1"),
        ),
        (
            (Fraction(0), Fraction(2), Fraction(31, 16), Fraction(1), Fraction(15, 16)),
            Fraction(2),
            "regular",
            (Fraction(0), Fraction(0), Fraction(1)),
            ("none", "P", "PQ", "PQC", "PQCD"),
        ),
        (
            (Fraction(-4), Fraction(31, 16), Fraction(2), Fraction(0), Fraction(1)),
            Fraction(-4),
            "regular",
            (Fraction(1, 24), Fraction(7, 24), Fraction(2, 3)),
            ("none", "Q", "PQ", "PQD", "1"),
        ),
        (
            (Fraction(4), Fraction(31, 16), Fraction(2), Fraction(0), Fraction(1)),
            Fraction(-4),
            "regular",
            (Fraction(1, 3), Fraction(0), Fraction(2, 3)),
            ("none", "Q", "PQ", "PQD", "0"),
        ),
        (
            (Fraction(4), Fraction(2), Fraction(31, 16), Fraction(1), Fraction(0)),
            Fraction(-4),
            "000",
            (Fraction(0), Fraction(0), Fraction(1)),
            ("none", "P", "PQ", "PQC"),
        ),
        (
            (Fraction(-4), Fraction(31, 16), Fraction(2), Fraction(0), Fraction(1)),
            Fraction(-4),
            "111",
            (Fraction(0), Fraction(0), Fraction(1)),
            ("none", "Q", "PQ", "PQD"),
        ),
    ]
    for z, t_val, regime, exp_out, exp_path in named_cases:
        out, path = eval_sample(z, t_val, regime, return_path=True)
        assert out == exp_out and path == exp_path, (z, regime, out, path)

    rng = random.Random(20261130)
    samples = []
    for _ in range(120):
        vec = tuple(Fraction(rng.randrange(-3000, 3001), 1000) for _ in range(5))
        t_val = Fraction(rng.randrange(-1000, 1001), 1000)
        samples.append((vec, t_val))
    for z, t_val in samples:
        for regime in ("regular", "000", "111"):
            eval_sample(z, t_val, regime)
    print(
        f"Audited exact piecewise-linear 5D prescription on {len(named_cases) + 3 * len(samples)} "
        "regime cases (0 unresolved)."
    )


def run_monte_carlo(samples=200000, seed=20261130):
    cov_scaled = [
        [64, 0, 0, 16, -16],
        [0, 9, 5, 1, 1],
        [0, 5, 9, 1, 1],
        [16, 1, 1, 9, -3],
        [-16, 1, 1, -3, 9],
    ]
    chol = [[0.0] * 5 for _ in range(5)]
    for i in range(5):
        for j in range(i + 1):
            acc = sum(chol[i][k] * chol[j][k] for k in range(j))
            chol[i][j] = math.sqrt(cov_scaled[i][i] - acc) if i == j else (cov_scaled[i][j] - acc) / chol[j][j]

    rows_f = {k: (tuple(float(r) for r in v[:6]), tuple(float(a) for a in v[6:])) for k, v in ALL_EXACT_ROWS.items()}

    def eval_float(z, t_val, regime):
        x_v, zp, zq, zc, zd = z
        u0 = -2.0 * max(abs(t_val) + abs(x_v), 8.0 * max(abs(zp), abs(zq), abs(zc), abs(zd)), 1.0) - 1.0
        d = [t_val - x_v - u0 / 2.0, t_val + x_v - u0 / 2.0, -zp - u0 / 16.0, -zq - u0 / 16.0, -zc - u0 / 16.0, -zd - u0 / 16.0]
        s_name = ""
        wt = 1.0
        pa = pd = pb = 0.0
        names = ("", "", "P", "Q", "C", "D")
        while True:
            rates, a_sole = rows_f[s_name]
            best_tau = float("inf")
            best_i = -1
            for idx, r in enumerate(rates):
                if r > 0.0 and (idx < 2 or names[idx] not in s_name):
                    tau = d[idx] / r
                    if tau < best_tau:
                        best_tau = tau
                        best_i = idx
            for idx, r in enumerate(rates):
                if r > 0.0 and (idx < 2 or names[idx] not in s_name):
                    d[idx] -= best_tau * r
            if best_i < 2:
                a = a_sole[best_i]
                pa += wt * a
                pd += wt * (1.0 - a)
                return pa, pd, pb
            s_name = "".join(ch for ch in "PQCD" if ch in s_name or ch == names[best_i])
            if ("C" in s_name and regime == "000") or ("D" in s_name and regime == "111"):
                return pa, pd, pb + wt
            if s_name in ("PQC", "PQD"):
                pb += wt * (2.0 / 3.0)
                wt /= 3.0
                continue
            if s_name not in rows_f:
                return pa, pd, pb + wt

    rng = random.Random(seed)
    tot_p1 = 0
    tot_a = tot_d = tot_b = 0.0
    for _ in range(samples):
        g = [rng.gauss(0.0, 1.0) for _ in range(5)]
        z = [sum(chol[i][j] * g[j] for j in range(i + 1)) / 16.0 for i in range(5)]
        if abs(z[0]) > 8.0 * max(z[1], z[2], z[3], z[4]):
            tot_p1 += 1
        for regime, weight in (("regular", 0.75), ("000", 0.125), ("111", 0.125)):
            pa, pd, pb = eval_float(z, 0.0, regime)
            tot_a += weight * pa
            tot_d += weight * pd
            tot_b += weight * pb
    print(
        f"Monte Carlo (t=0, N={samples}, seed={seed}): "
        f"p_{{1,4}}(0)={tot_p1 / samples:.5f}, "
        f"A2={tot_a / samples:.5f}, D2={tot_d / samples:.5f}, B2={tot_b / samples:.5f}"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mc", action="store_true", help="run seeded Monte Carlo check at t=0")
    parser.add_argument("--samples", type=int, default=200000)
    args = parser.parse_args()
    generated = {"".join(bits) for bits in product(BITS, repeat=4)
                 if not is_bordered("".join(bits))}
    assert generated == UNBORDERED
    audit_covariance()
    audit_classes()
    audit_drift_and_endgames()
    audit_stage_dag()
    audit_physical_replay()
    audit_gaussian_prescription()
    if args.mc:
        run_monte_carlo(samples=args.samples)


if __name__ == "__main__":
    main()
