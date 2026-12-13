"""Exact witness for eight disjoint periodic-tape pairs for every k = 21m-1."""

from collections import Counter
from itertools import combinations


TRANSITION = ((1, 1, 1), (0, 2, 2), (2, 0, 0))
OUTPUT = ((1, 2, 0), (0, 0, 1), (2, 1, 2))
SEEDS = ((2, 0, 1), (2, 1, 2), (0, 0, 1), (0, 2, 2),
         (0, 2, 0), (1, 0, 1), (1, 1, 0), (2, 1, 0))


def advance(seed):
    letter, first, second = seed
    return OUTPUT[first][letter], second, TRANSITION[first][letter]


def factor_profile(word):
    return Counter(tuple(word[(i+j) % len(word)] for j in range(4)) for i in range(len(word)))


def physical_windows(tape, phase):
    """Generate one full state orbit for each starting state and input phase."""
    k = len(tape)
    windows = set()
    for state in range(3):
        play = []
        for i in range(4*k + 1):
            letter = tape[i % k]
            play.extend((letter, OUTPUT[state][letter]))
            state = TRANSITION[state][letter]
        for i in range(3*k):
            start = 2*i + phase
            windows.add(tuple(play[start:start + 2*k]))
    return windows


def verify():
    assert all(sorted(row[a] for row in TRANSITION) == [0, 1, 2] for a in range(3))
    counts = []
    for seed in SEEDS:
        current = seed
        letters = []
        for _ in range(42):
            letters.append(current[0])
            current = advance(current)
        assert current == seed
        first, second = letters[::2], letters[1::2]
        x, _, state = seed
        final_input = second[-2]
        predecessor, = (i for i in range(3) if TRANSITION[i][final_input] == state)
        assert OUTPUT[predecessor][final_input] == x
        common = physical_windows(first[:-1], 0) & physical_windows(second[:-1], 1)
        assert tuple(letters[:40]) in common
        for word in (first, second):
            assert len(set(word[:-1])) > 1
            counts.append((factor_profile(word[:-1]), factor_profile(word)))

    for (a, slope_a), (b, slope_b) in combinations(counts, 2):
        factors = set(a) | set(b) | set(slope_a) | set(slope_b)
        assert any(a[w] != b[w] and (a[w]-b[w])*(slope_a[w]-slope_b[w]) >= 0 for w in factors)
    print("Eight shared targets and all 120 distinctions verified for k = 21m-1, m >= 1.")


if __name__ == "__main__":
    verify()
