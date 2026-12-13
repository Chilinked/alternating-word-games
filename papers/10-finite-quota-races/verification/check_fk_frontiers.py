#!/usr/bin/env python3
"""Solve both strict F_k races by exact reachability on the disjoint-count automaton.

The reported pairs give first and last strict wins from A-start and B-start. A
zero in the last-B pair means B never wins at a positive quota. The counter
space has a**(2**k) bits per native state and is practical only for small cases.
"""
import argparse
import json
from itertools import count, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def residual_automaton(patterns):
    transitions = {}
    for w in patterns:
        for length in range(len(w)):
            for bit in '01':
                tail = w[:length] + bit
                if tail == w:
                    transitions[w, length, bit] = (0, True)
                else:
                    remaining = max(k for k in range(len(w)) if tail.endswith(w[:k]))
                    transitions[w, length, bit] = (remaining, False)

    states = [((0,) * len(patterns), owner) for owner in 'AB']
    indices = {x: i for i, x in enumerate(states)}
    actions = []
    for memory, owner in states:
        pair = []
        for bit in '01':
            events = [transitions[w, n, bit] for w, n in zip(patterns, memory)]
            successor = (tuple(n for n, _ in events), 'A' if owner == 'B' else 'B')
            if successor not in indices:
                indices[successor] = len(states)
                states.append(successor)
            hits = [i for i, (_, hit) in enumerate(events) if hit]
            require(len(hits) <= 1 and (not hits or bit == '1'), 'F_k scoring events')
            pair.append((indices[successor], hits[0] if hits else None))
        actions.append(pair)
    return states, actions


def raw_check(patterns, actions):
    # Direct string counts repeat the leftmost nonoverlapping search. All short
    # words are covered; repeating each target checks scores at larger k as well.
    def verify_word(word):
        u = 0
        score = [0] * len(patterns)
        for bit in word:
            u, hit = actions[u][int(bit)]
            if hit is not None:
                score[hit] += 1
        require(score == [word.count(w) for w in patterns], 'literal counts at ' + word)

    short_length = 14 if len(patterns) <= 16 else 10
    for length in range(short_length + 1):
        for bits in product('01', repeat=length):
            verify_word(''.join(bits))
    for p in patterns:
        for word in (p * 3, '1' + p + '000' + p, p[1:] + p * 2):
            verify_word(word)
    return (1 << (short_length + 1)) - 1 + 3 * len(patterns)


def counter_masks(a, dimensions):
    # Bit sum(c_i * a**i) represents one nonterminal count tuple.
    count = a ** dimensions
    full = (1 << count) - 1
    stride = [a ** i for i in range(dimensions)]
    final = []
    for size in stride:
        high_run = ((1 << size) - 1) << ((a - 1) * size)
        block = (1 << (a * size)) - 1
        final.append(high_run * (full // block))
    return full, stride, final


def solve(a, dimensions, states, actions):
    full, stride, final = counter_masks(a, dimensions)
    old_a = old_b = [0] * len(states)
    first_a, last_b = [None, None], [0, 0]
    max_zero_rounds = 0
    for quota in count(1):
        one_a, one_b = [], []
        for _, (v, hit) in actions:
            terminal = final[hit] if hit is not None else 0
            surviving = full ^ terminal
            if quota == 1:
                # An A hit on the final one is a tie.
                x, y = 0, surviving
            elif hit is None:
                x, y = old_a[v], old_b[v]
            else:
                # Shift successor bits back by one coordinate increment. The
                # nonterminal mask removes wraparound across neighboring tuples.
                x = terminal | ((old_a[v] >> stride[hit]) & surviving)
                y = (old_b[v] >> stride[hit]) & surviving
            one_a.append(x)
            one_b.append(y)
        # Zero scores no target and consumes no B budget. The least fixed point
        # requires finite arrival, so an indefinitely repeated zero is outside
        # each claimant's strict-winning set.
        wa = wb = [0] * len(states)
        rounds = 0
        while True:
            next_a, next_b = [], []
            for i, ((zero, _), _) in enumerate(actions):
                if states[i][1] == 'A':
                    next_a.append(wa[zero] | one_a[i])
                    next_b.append(wb[zero] & one_b[i])
                else:
                    next_a.append(wa[zero] & one_a[i])
                    next_b.append(wb[zero] | one_b[i])
            if next_a == wa and next_b == wb:
                break
            wa, wb = next_a, next_b
            rounds += 1
            require(rounds <= len(states), 'zero closure exceeded native graph size')
        max_zero_rounds = max(max_zero_rounds, rounds)
        require(not any(x & y for x, y in zip(wa, wb)), 'opposed sole victories')
        if quota > 1:
            require(all((old & new) == old for old, new in zip(old_a, wa)), 'A frontier monotonicity')
            require(all((old & new) == new for old, new in zip(old_b, wb)), 'B frontier monotonicity')
        for root in (0, 1):
            if first_a[root] is None and wa[root] & 1:
                first_a[root] = quota
            if wb[root] & 1:
                last_b[root] = quota
        # With both A wins observed, monotonicity rules out every later strict B win.
        if all(x is not None for x in first_a):
            break
        if quota > 1 and (wa, wb) == (old_a, old_b):
            raise ValueError('quota layers stabilized before A could force both roots')
        old_a, old_b = wa, wb
    return dict(a=a, states=len(states) * a ** dimensions, smallest_b_for_A_sole=first_a,
                largest_b_for_B_sole=last_b, max_zero_closure_rounds=max_zero_rounds)


def case_spec(value):
    try:
        k, limit = (int(x) for x in value.split(':'))
    except ValueError as error:
        raise argparse.ArgumentTypeError('use k:max-a, for example 3:5') from error
    if k < 1 or limit < 1:
        raise argparse.ArgumentTypeError('k and max-a must be positive')
    return k, limit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cases', metavar='k:max-a', type=case_spec, nargs='*',
                        help='default coverage is 1:1 2:24 3:5 4:2 5:1 6:1 7:1 8:1')
    cases = parser.parse_args().cases or [(1, 1), (2, 24), (3, 5), (4, 2), (5, 1), (6, 1), (7, 1), (8, 1)]
    families = []
    for k, limit in cases:
        patterns = tuple(''.join(bit + '1' for bit in free) for free in product('01', repeat=k))
        states, actions = residual_automaton(patterns)
        literal = raw_check(patterns, actions)
        rows = [solve(a, len(patterns), states, actions) for a in range(1, limit + 1)]
        families.append(dict(k=k, residual_states=len(states), checked_literal_words=literal, rows=rows))
    print(json.dumps(dict(status='complete', starter_order=['A', 'B'], families=families), indent=2))


if __name__ == '__main__':
    main()
