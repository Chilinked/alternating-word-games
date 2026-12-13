"""Compare renewed two-move choices with literal disjoint-packing games."""
from collections import Counter, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

BITS = '01'
SUFFIXES = ('00', '01', '10', '11')
TRIPLES = tuple(''.join(chars) for chars in product(BITS, repeat=3))
BORDERED = ('000', '010', '101', '111')
EVENT = {'E0': ('10', '0'), 'X0': ('00', '1'), 'E1': ('01', '1'), 'X1': ('11', '0')}
SCORE = {'A': 1, 'D': 0, 'B': -1}


def other(turn):
    return 'B' if turn == 'A' else 'A'


def pick(turn, scores):
    optimum = (max if turn == 'A' else min)(scores.values())
    return tuple(bit for bit in BITS if scores[bit] == optimum)


def reduced_step(active, target, state, bit):
    turn, suffix, gap = state
    a_hits = gap == 1 and target == bit
    b_hits = any(EVENT[event] == (suffix, bit) for event in active)
    if a_hits and b_hits:
        return 'D'
    if a_hits:
        return 'A'
    if b_hits:
        return 'B'
    return other(turn), suffix[1] + bit, gap - (target == bit)


def allowed(step, state):
    scores = {}
    for bit in BITS:
        child = step(state, bit)
        if isinstance(child, str):
            scores[bit] = SCORE[child]
        else:
            replies = (SCORE.get(step(child, reply), 0) for reply in BITS)
            scores[bit] = (max if child[0] == 'A' else min)(replies)
    return pick(state[0], scores)


def combinations(active, target, gap):
    step = lambda state, bit: reduced_step(active, target, state, bit)
    for turn in 'AB':
        yield turn, (' '.join(''.join(allowed(step, (turn, suffix, gap))) for suffix in SUFFIXES))


def block_bound(active, moves):
    step = lambda state, bit: reduced_step(active, None, state, bit)

    @lru_cache(None)
    def probability(state, duration):
        if isinstance(state, str):
            return F(state == 'B')
        if not duration:
            return F(0)
        bits = allowed(step, state)
        return sum(probability(step(state, bit), duration - 1) for bit in bits) / len(bits)

    values = {turn + suffix: probability((turn, suffix, 0), moves) for turn, suffix in product('AB', SUFFIXES)}
    return min(values.values()), values


def eventual(active, target, start):
    step = lambda state, bit: reduced_step(active, target, state, bit)
    edges = {}
    todo = deque([start])
    while todo:
        state = todo.popleft()
        if state in edges or isinstance(state, str):
            continue
        edges[state] = tuple(step(state, bit) for bit in allowed(step, state))
        todo.extend(edges[state])
    states = tuple(edges)
    indices = {state: i for i, state in enumerate(states)}
    row_size = len(states) + len(SCORE)
    matrix = [[F(0)] * row_size for state in states]
    for index, state in enumerate(states):
        matrix[index][index] = F(1)
        for child in edges[state]:
            weight = F(1, len(edges[state]))
            if isinstance(child, str):
                matrix[index][len(states) + tuple(SCORE).index(child)] += weight
            else:
                matrix[index][indices[child]] -= weight
    for index in range(len(states)):
        pivot = next(j for j in range(index, len(states)) if matrix[j][index])
        matrix[index], matrix[pivot] = matrix[pivot], matrix[index]
        scale = matrix[index][index]
        matrix[index] = [val / scale for val in matrix[index]]
        for j, row in enumerate(matrix):
            if j == index:
                continue
            ratio = row[index]
            matrix[j] = [val - ratio * pivot_val for val, pivot_val in zip(row, matrix[index])]
    answer = tuple(matrix[indices[start]][len(states):])
    assert sum(answer) == 1
    return answer


def pack(word, pattern):
    copies = 0
    offset = word.find(pattern)
    while offset != -1:
        copies += 1
        offset = word.find(pattern, offset + len(pattern))
    return copies


def literal_terminal(word, a, b):
    a_hits = max(word.count('0'), word.count('1')) >= a
    b_hits = any(pack(word, pattern) >= b for pattern in TRIPLES)
    if a_hits and b_hits:
        return 'D'
    if a_hits:
        return 'A'
    if b_hits:
        return 'B'
    return None


def literal_step(a, b, state, bit):
    turn, word = state
    word += bit
    return literal_terminal(word, a, b) or (other(turn), word)


def literal_allowed(state, a, b):
    return allowed(lambda state, bit: literal_step(a, b, state, bit), state)


def literal_eventual(word, turn, a, b):
    @lru_cache(None)
    def solve(state):
        if isinstance(state, str):
            return tuple(F(state == outcome) for outcome in SCORE)
        actions = literal_allowed(state, a, b)
        choices = [solve(literal_step(a, b, state, bit)) for bit in actions]
        return tuple(sum(column) / len(choices) for column in zip(*choices))
    return solve((turn, word))


def literal_reachable(word, final_turn, a, b):
    first = other(final_turn) if len(word) % 2 else final_turn
    for i, bit in enumerate(word):
        turn = other(first) if i % 2 else first
        prefix = word[:i]
        assert not literal_terminal(prefix, a, b), (prefix, a, b)
        assert bit in literal_allowed((turn, prefix), a, b), (prefix, turn, bit, a, b)
    assert not literal_terminal(word, a, b), (word, a, b)


def literal_strata(max_length=17):
    coverage = Counter()
    tests = 0
    lead_words = {'E0': '100', 'X0': '001', 'E1': '011', 'X1': '110'}
    for length in range(2, max_length + 1):
        for bits in product(BITS, repeat=length):
            word = ''.join(bits)
            ranks = {event: pack(word, pattern) for event, pattern in lead_words.items()}
            kinds = ('X0' if word[:2] == '00' else 'E0', 'X1' if word[:2] == '11' else 'E1')
            for bit, kind in zip(BITS, kinds):
                assert ranks[kind] >= ranks['E' + bit] and ranks[kind] >= ranks['X' + bit]
            border = max(pack(word, pattern) for pattern in BORDERED)
            suffix = word[-2:]
            symbols = {bit: word.count(bit) for bit in BITS}
            for b in range(3, 6):
                if border > b - 3 or any(ranks[kind] not in range(b) for kind in kinds):
                    continue
                active = tuple(kind for kind in kinds if ranks[kind] == b - 1)
                if not active or any(ranks[kind] == b - 2 for kind in kinds if kind not in active):
                    continue
                candidates = [(None, 0, max(symbols.values()) + 3)]
                for target, gap in product(BITS, (1, 2)):
                    a = symbols[target] + gap
                    if a - symbols['1' if target == '0' else '0'] >= 3:
                        candidates.append((target, gap, a))
                for (target, gap, a), turn in product(candidates, 'AB'):
                    step = lambda state, bit: reduced_step(active, target, state, bit)
                    reduced = allowed(step, (turn, suffix, gap))
                    literal = literal_allowed((turn, word), a, b)
                    assert literal == reduced, (word, turn, a, b, active, target, gap, literal, reduced)
                    coverage[(active, target, gap, turn, suffix)] += 1
                    tests += 1
    return tests, coverage


def report_strata(tests, coverage):
    print('Literal verification:', tests, 'policy states,', len(coverage), 'distinct reduced strata')
    for active in sorted({key[0] for key in coverage}):
        print('  ', active, ', '.join(f'{"far" if target is None else target + "/" + str(gap)}={sum((active,target,gap,t,s) in coverage for t,s in product("AB", SUFFIXES))}/8' for target, gap in [(None,0), ('0',1), ('0',2), ('1',1), ('1',2)]))


def literal_endpoints():
    previous_error = F(1)
    for b in (8, 12, 20, 40, 80):
        suppressed = '1' + ''.join('00' + ('11' if i % 2 == 0 and i != b - 2 else '1') for i in range(b - 1)) + '0'
        a = suppressed.count('0') + 2
        literal_reachable(suppressed, 'A', a, b)
        probabilities = literal_eventual(suppressed, 'A', a, b)
        error = abs(probabilities[0] - F(1, 3))
        assert sum(probabilities) == 1 and probabilities[2] == 0 and error < previous_error
        previous_error = error
        print(f'Literal suppressed endpoint (a={a}, b={b}):', probabilities, tuple(map(float, probabilities)))
        favored = '1' + ''.join('00' + ('111' if i % 2 == 0 else '1') for i in range(b - 1)) + '1' * (b // 3)
        a = favored.count('1') + 2
        literal_reachable(favored, 'A', a, b)
        probabilities = literal_eventual(favored, 'A', a, b)
        assert probabilities == (1, 0, 0), (favored, a, b, probabilities)
        print(f'Literal favored endpoint (a={a}, b={b}):', probabilities)
    assert previous_error < F(1, 10**10)


def main():
    for active, moves, bound in [(('X0',), 6, F(1,8)), (('E0','E1'), 4, F(1,2)), (('E0','X1'), 4, F(1,2))]:
        print('Active', active, 'symbol gaps far:', dict(combinations(active, None, 0)))
        observed, values = block_bound(active, moves)
        assert observed >= bound
        print(f'  B within {moves}:', observed, values)
    print('E0 alone with symbols far:', dict(combinations(('E0',), None, 0)))
    for target, gap in product(BITS, (1, 2)):
        print('E0 alone, target/gap', target, gap, 'choices:', dict(combinations(('E0',), target, gap)))
        print('  A/draw/B probabilities:', {turn+s: eventual(('E0',),target,(turn,s,gap)) for turn,s in product('AB', SUFFIXES)})
    assert eventual(('E0',), '0', ('A', '10', 2)) == (F(1,3), F(2,3), F(0))
    assert eventual(('E0',), '0', ('A', '10', 1)) == (F(1,2), F(1,2), F(0))
    assert eventual(('E0',), '0', ('B', '10', 1)) == (F(0), F(1), F(0))
    for phase, suffix in [('A', '11'), ('B', '01'), ('B', '11')]:
        assert eventual(('E0',), '1', (phase, suffix, 2)) == (F(1), F(0), F(0))
    tests, coverage = literal_strata()
    assert tests == 57292 and len(coverage) == 236
    report_strata(tests, coverage)
    literal_endpoints()


if __name__ == '__main__':
    main()
