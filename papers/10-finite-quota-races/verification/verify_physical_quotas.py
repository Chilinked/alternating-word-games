#!/usr/bin/env python3
"""Compute both strict-sole frontiers of F_2/F_3/F_4 from raw scores, without certificate inputs."""

import argparse
import itertools
import json
from functools import lru_cache


@lru_cache(maxsize=None)
def physical_scorer(k):
    words = tuple("1".join(bits) + "1" for bits in itertools.product("01", repeat=k))
    word_index = {word: index for index, word in enumerate(words)}
    length = 2 * k
    states = [("", (0,) * len(words))]
    indices = {states[0]: 0}
    edges = []

    for suffix, blocked in states:
        outgoing = []
        for letter in "01":
            text = suffix + letter
            hit = word_index.get(text, -1)
            if hit >= 0 and blocked[hit]:
                hit = -1
            # A greedy hit forbids the next length - 1 completion positions
            # for this word. Each other word has its own independent cooldown.
            remaining = tuple(
                length - 1 if index == hit else max(0, count - 1)
                for index, count in enumerate(blocked)
            )
            successor = (text[-(length - 1):], remaining)
            if successor not in indices:
                indices[successor] = len(states)
                states.append(successor)
            outgoing.append((indices[successor], hit))
        edges.append(tuple(outgoing))

    stable = indices[("0" * (length - 1), (0,) * len(words))]
    assert edges[stable][0] == (stable, -1)
    zero_distances = []
    for start in range(len(states)):
        visited = set()
        state = start
        while state != stable:
            assert state not in visited
            visited.add(state)
            state, hit = edges[state][0]
            assert hit == -1
        zero_distances.append(len(visited))
    order = sorted(range(len(states)), key=zero_distances.__getitem__)
    return words, edges, stable, order


@lru_cache(maxsize=None)
def check_raw_words(k, max_length):
    """Check each greedy count against a separate last-interval decomposition."""
    words, edges, _, _ = physical_scorer(k)
    checked = 0
    for length in range(max_length + 1):
        for bits in itertools.product("01", repeat=length):
            text = "".join(bits)
            state = 0
            counts = [0] * len(words)
            for letter in bits:
                state, hit = edges[state][int(letter)]
                if hit >= 0:
                    counts[hit] += 1
            for index, word in enumerate(words):
                width = len(word)
                dp = [0] * (length + 1)
                for end in range(1, length + 1):
                    value = dp[end - 1]
                    if end >= width and text[end-width:end] == word:
                        value = max(value, dp[end-width] + 1)
                    dp[end] = value
                assert counts[index] == dp[-1]
            checked += 1
    return checked


def repeat_field(field, width, repeats):
    """Duplicate an integer bit field without converting through strings."""
    answer = 0
    offset = 0
    while repeats:
        if repeats % 2:
            answer |= field << offset
            offset += width
        repeats //= 2
        if repeats:
            field |= field << width
            width *= 2
    return answer


def score_masks(quota, dimensions):
    # Bit position i represents the base-quota integer whose digits are the
    # scores. A word hit shifts the pertinent digit by a known place value.
    size = quota ** dimensions
    full = (1 << size) - 1
    terminal = []
    safe = []
    place_values = []
    for coordinate in range(dimensions):
        place = quota ** coordinate
        period = quota * place
        final_digit = ((1 << place) - 1) << ((quota - 1) * place)
        mask = repeat_field(final_digit, period, size // period)
        assert mask & full == mask
        if size <= 256:
            expected = sum(
                1 << index for index in range(size) if (index // place) % quota == quota - 1
            )
            assert mask == expected
        terminal.append(mask)
        safe.append(full ^ mask)
        place_values.append(place)
    return full, terminal, safe, place_values


def frontier(k, quota, max_budget):
    words, edges, stable, zero_order = physical_scorer(k)
    full, terminal, safe, places = score_masks(quota, len(words))
    nstates = len(edges)
    frontiers = []

    for winner in (0, 1):
        opponent = 1 - winner
        previous = [[0] * nstates for _ in (0, 1)]
        first_win = [None, None]
        last_win = [0, 0]
        for budget in range(1, max_budget + 1):
            layer = [[0] * nstates for _ in (0, 1)]
            for state in zero_order:
                zero_successor = edges[state][0][0]
                one_successor, hit = edges[state][1]
                one = []
                for turn in (0, 1):
                    if budget == 1:
                        # A one reaches B's quota now. A simultaneous A hit is a tie.
                        safe_at_crossing = full if hit < 0 else safe[hit]
                        value = safe_at_crossing if winner == 1 else 0
                    elif hit < 0:
                        value = previous[1 - turn][one_successor]
                    else:
                        after_hit = previous[1 - turn][one_successor] >> places[hit]
                        value = after_hit & safe[hit]
                        if winner == 0:
                            value |= terminal[hit]
                    one.append(value)

                if state == stable:
                    # At stable the two phase equations are X=O_w OR Y
                    # and Y=O_o AND X. The finite-win least solution is
                    # X=O_w, Y=O_o AND O_w.
                    layer[winner][state] = one[winner]
                else:
                    layer[winner][state] = one[winner] | layer[opponent][zero_successor]
                layer[opponent][state] = one[opponent] & layer[winner][zero_successor]

            previous = layer
            root_wins = [bool(layer[turn][0] & 1) for turn in (0, 1)]
            for turn, wins in enumerate(root_wins):
                if wins:
                    if first_win[turn] is None:
                        first_win[turn] = budget
                    last_win[turn] = budget
            if winner == 0 and all(value is not None for value in first_win):
                frontiers.append(first_win)
                break
            if winner == 1 and not any(root_wins):
                frontiers.append(last_win)
                break
        else:
            raise ValueError(f"F_{k}, a={quota} needs a larger budget scan than {max_budget}")

    return {
        "k": k,
        "a": quota,
        "native_states_before_turn": nstates,
        "score_vectors": quota ** len(words),
        "A_minimum_b_by_starter": frontiers[0],
        "B_maximum_b_by_starter": frontiers[1],
    }


def parse_case(text):
    try:
        k, quota, max_budget = map(int, text.split(","))
    except ValueError as exc:
        raise argparse.ArgumentTypeError("supply k,a,max_budget") from exc
    if k not in (2, 3, 4) or quota < 1 or max_budget < 1:
        raise argparse.ArgumentTypeError("use k=2, 3 or 4 and positive quotas")
    return k, quota, max_budget


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", type=parse_case, metavar="k,a,max_budget")
    parser.add_argument("--raw-through", type=int, default=12, metavar="N")
    args = parser.parse_args()
    if args.raw_through < 0:
        parser.error("raw through length must be nonnegative")
    cases = args.cases or (
        [(2, quota, 8 * quota) for quota in range(1, 9)]
        + [(3, quota, 18 * quota) for quota in range(1, 7)]
        + [(4, 1, 12), (4, 2, 55)]
    )
    raw_checks = {str(k): check_raw_words(k, args.raw_through) for k in sorted({c[0] for c in cases})}
    rows = [frontier(*case) for case in cases]
    print(json.dumps({"raw_words_per_family": raw_checks, "frontiers": rows}, indent=2))


if __name__ == "__main__":
    main()

