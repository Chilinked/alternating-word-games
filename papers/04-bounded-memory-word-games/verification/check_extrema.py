"""Reproduce the extremal table using only Python 3. Optional length 9 search: --nine."""
import argparse
from collections import deque
from itertools import combinations, product
from math import comb

_bit_count = int.bit_count if hasattr(int, "bit_count") else (lambda x: bin(x).count("1"))


def words(q, length):
    return ["".join(p) for p in product("0123456789"[:q], repeat=length)]


def necklace(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def root_ranks(q, family):
    """Simultaneous least reachability attractor on proper target prefixes."""
    n = len(family[0])
    hits = set(family)
    prefixes = sorted({w[:i] for w in family for i in range(n)}, key=lambda w: (len(w), w))
    index = {w: i for i, w in enumerate(prefixes)}
    goal = len(prefixes)
    edges = []
    for prefix in prefixes:
        row = []
        for symbol in "0123456789"[:q]:
            word = prefix + symbol
            if word in hits:
                row.append(goal)
            else:
                while word not in index:
                    word = word[1:]
                row.append(index[word])
        edges.append(row)
    a_win, b_win = {goal}, {goal}
    distance = 0
    first = [None, None]
    while True:
        after_a = a_win | {i for i, row in enumerate(edges) if any(v in b_win for v in row)}
        after_b = b_win | {i for i, row in enumerate(edges) if all(v in a_win for v in row)}
        distance += 1
        for turn, region in enumerate((after_a, after_b)):
            if first[turn] is None and 0 in region:
                first[turn] = distance
        if all(v is not None for v in first) or (after_a == a_win and after_b == b_win):
            return tuple(first)
        a_win, b_win = after_a, after_b


def binary_suffix_solver(n):
    """Packed attractor on all n-1-bit histories. A fresh winner wins from any history.
    Conversely, wait n-1 plies to reduce a fresh game to the full-history arena.
    """
    states = 1 << (n - 1)
    all_states = (1 << states) - 1
    masks = [((1 << (2 * states)) - 1) // ((1 << (1 << i)) + 1) for i in range(n)]

    def even_bits(value):
        value &= masks[0]
        for i in range(1, n):
            value = (value | (value >> (1 << (i - 1)))) & masks[i]
        return value

    def wins(hits):
        a = b = 0
        while True:
            # For each parent i, the two word edges are numbered 2i and 2i+1.
            # Duplicating the child mask accounts for loss of the oldest bit.
            good = (b << states) | b | hits
            next_a = even_bits(good | (good >> 1))
            good = (a << states) | a | hits
            next_b = even_bits(good & (good >> 1))
            if next_a == a and next_b == b:
                return a == all_states and b == all_states
            a, b = next_a, next_b
    return wins


def reply_constraints(q, n, max_period):
    """Reachable n-factors against periodic unary response maps. Every
    forceable dictionary intersects each such language from the A-start root.
    """
    maps = list(product(range(q), repeat=q))
    rounds = n // 2 + 1
    free_moves = list(product(range(q), repeat=rounds))
    rows = set()
    for p in range(1, max_period + 1):
        for schedule in product(range(len(maps)), repeat=p):
            if schedule != necklace(schedule):
                continue
            row = 0
            for phase in range(p):
                rules = [maps[schedule[(phase + i) % p]] for i in range(rounds)]
                for moves in free_moves:
                    trace = 0
                    for a, rule in zip(moves, rules):
                        trace = (trace * q + a) * q + rule[a]
                    # Include every alignment in this block of complete rounds.
                    for _ in range(2 * rounds - n + 1):
                        row |= 1 << (trace % (q ** n))
                        trace //= q
            rows.add(row)
    minimal = []
    for row in sorted(rows, key=lambda r: (_bit_count(r), r)):
        if all(prev & row != prev for prev in minimal):
            minimal.append(row)
    return minimal


def exclusion(q, n, size, period):
    """Enumerate every size-r hitting set of the necessary rows exactly once."""
    vocab = words(q, n)
    rows = reply_constraints(q, n, period)
    binary = binary_suffix_solver(n) if q == 2 else None
    tested = 0

    def check(chosen):
        nonlocal tested
        tested += 1
        if binary is not None:
            good = binary(chosen)
        else:
            family = [vocab[i] for i in range(len(vocab)) if chosen & (1 << i)]
            good = None not in root_ranks(q, family)
        if good:
            raise ValueError(("Counterexample", [w for i, w in enumerate(vocab) if chosen >> i & 1]))

    def visit(chosen, left, pool, unmet):
        if not unmet:
            if left == 0:
                check(chosen)
            else:
                free = [i for i in range(len(vocab)) if pool >> i & 1]
                for extra in combinations(free, left):
                    check(chosen | sum(1 << i for i in extra))
            return
        if left == 0:
            return
        if left == 1:
            # The last word must hit all still-uncovered languages at once.
            for row in unmet:
                pool &= row
                if not pool:
                    return
            while pool:
                bit = pool & -pool
                check(chosen | bit)
                pool ^= bit
            return
        # Partition by the first selected bit of a currently uncovered row.
        candidates = min((r & pool for r in unmet), key=_bit_count)
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            pool ^= bit
            remaining = [r for r in unmet if not (r & bit)]
            visit(chosen | bit, left - 1, pool, remaining)

    visit(0, size, (1 << len(vocab)) - 1, rows)
    return comb(len(vocab), size), len(rows), tested


def passive_minimum(q, k):
    """Small positive witnesses: choose one representative per necklace and test acyclicity."""
    classes = {}
    for word in words(q, k):
        classes.setdefault(necklace(word), []).append(word)
    vertices = words(q, k - 1)
    for choice in product(*classes.values()):
        removed = set(choice)
        edges = {v: {(v + c)[1:] for c in "0123456789"[:q] if v + c not in removed}
                 for v in vertices}
        sinks = set()
        while True:
            extended = {v for v, successors in edges.items() if successors <= sinks}
            if extended == sinks:
                break
            sinks = extended
        if len(sinks) == len(vertices):
            return choice
    raise ValueError("No classical witness found")


def upper_witness(q, n):
    k = n // 2
    base = passive_minimum(q, k)
    if n % 2:
        return ["0" + "".join(c + "0" for c in word) for word in base]
    if k == 1:
        return ["0" + c for c in "123456789"[:q - 1]]
    # Pair symbols 0<->1, 2<->3, ... and restore the even symbol's loop.
    partner = {str(i): str(i ^ 1) if (i ^ 1) < q else str(i) for i in range(q)}
    restored = {str(i) * k for i in range(0, q - 1, 2)}
    return ["".join(c + partner[c] for c in u) for u in base if u not in restored]


def square_ranks(q, period):
    """Compute reachability ranks of the bounded-period square game."""
    children = [{}]
    terminal = [False]
    for size in range(2, period + 1):
        for half in product(range(q), repeat=size):
            node = 0
            for symbol in half + half:
                if symbol not in children[node]:
                    children[node][symbol] = len(children)
                    children.append({})
                    terminal.append(False)
                node = children[node][symbol]
            terminal[node] = True
    fail = [0]*len(children)
    queue = deque(children[0].values())
    for symbol in range(q):
        children[0].setdefault(symbol, 0)
    while queue:
        u = queue.popleft()
        # Every proper suffix destination has been completed earlier in breadth-first order.
        for symbol in range(q):
            fallback = children[fail[u]][symbol]
            if symbol in children[u]:
                v = children[u][symbol]
                fail[v] = fallback
                terminal[v] |= terminal[fallback]
                queue.append(v)
            else:
                children[u][symbol] = fallback
    a = terminal[:]
    b = terminal[:]
    ranks = [None, None]
    depth = 0
    while True:
        depth += 1
        aa = [hit or any(b[v] for v in row.values()) for hit, row in zip(terminal, children)]
        bb = [hit or all(a[v] for v in row.values()) for hit, row in zip(terminal, children)]
        for i,val in enumerate((aa[0],bb[0])):
            if val and ranks[i] is None:
                ranks[i] = depth
        if (aa == a and bb == b) or all(x is not None for x in ranks):
            return tuple(ranks)
        a,b=aa,bb

def check_tight_deadline():
    # Each dictionary must work at both roots by the same physical move.
    for q, k, expected in [(2, 1, (2, 0, 0)), (3, 1, (18, 0, 0)), (2, 2, (92, 4, 0))]:
        counts = [0, 0, 0]
        deadline = 2 * k + 1
        for family in combinations(words(q, 2 * k), q ** k - 1):
            a, b = (r is not None and r <= deadline for r in root_ranks(q, family))
            counts[0] += a
            counts[1] += b
            counts[2] += a and b
        if tuple(counts) != expected:
            raise ValueError(("tight deadline", q, k, counts))
    for q, k in [(2, 4), (3, 2), (3, 3), (4, 2)]:
        family = ["".join("0" + c for c in tape) for tape in words(q, k)]
        ranks = root_ranks(q, family)
        if any(r is None or r > 2 * k + 1 for r in ranks):
            raise ValueError(("deadline construction", q, k, ranks))
    print("Two-window deadline: 560 binary three-target dictionaries, 92 A-start, 4 B-start, 0 both.")


def check_longer_deadlines():
    cases = [(1, 2, ("01",)), (2, 3, ("0001", "0101")),
             (3, 4, ("000000", "000001", "010001", "010101"))]
    for k, expected_passive, witness in cases:
        tapes = words(2, 2 * k)
        windows = [{tape[i:i + k] for i in range(k + 1)} for tape in tapes]
        passive = next(size for size in range(1, 2 ** k + 1)
                       if any(all(row.intersection(family) for row in windows)
                              for family in combinations(words(2, k), size)))
        if passive != expected_passive:
            raise ValueError(("passive deadline", k, passive))

        def wins(family):
            return all(rank is not None and rank <= 4 * k + 1 for rank in root_ranks(2, family))

        if not wins(witness):
            raise ValueError(("strategic deadline witness", k, witness))
        if len(witness) > 1:
            for family in combinations(tapes, len(witness) - 1):
                if wins(family):
                    raise ValueError(("smaller strategic dictionary", k, family))
    print("Binary t=2k for k=1,2,3: strategic minima 1,2,4 and passive minima 2,3,4.")


def check_alignment_counts():
    # All A-start binary strategies through three opponent moves. A node in
    # the full binary tree chooses the next A letter from the opponent history.
    tapes = tuple(product(range(2), repeat=3))
    for strategy in range(1 << 15):
        windows = {2: (set(), set()), 3: (set(), set())}
        for tape in tapes:
            node = 1
            trace = [strategy & 1]
            for x in tape:
                node = 2 * node + x
                trace.extend((x, (strategy >> (node - 1)) & 1))
            for k, phases in windows.items():
                for start in range(len(trace) - 2 * k + 1):
                    phases[start % 2].add(tuple(trace[start:start + 2 * k]))
        for k, (a_first, b_first) in windows.items():
            histories = sum(2 ** depth for depth in range(3 - k + 1))
            if len(a_first & b_first) > histories ** 2:
                raise ValueError(("history-pair count", k, strategy))

    # Enumerate literal words at both alignments without using the pair map T.
    # Arbitrary entering states and opening letters include every reachable case.
    for q, states in ((2, 1), (2, 2), (3, 1)):
        moves = tuple(product(range(q), range(states)))
        tapes = tuple(product(range(q), repeat=4))
        for table in product(moves, repeat=q * states):
            a_first, b_first = set(), set()
            for initial in range(states):
                for tape in tapes:
                    state = initial
                    trace = []
                    for x in tape:
                        reply, state = table[q * state + x]
                        trace.extend((x, reply))
                    b_first.add(tuple(trace))
                    for opening in range(q):
                        a_first.add((opening, *trace[:-1]))
            common = a_first & b_first
            projections = {word[phase::2] for word in common for phase in (0, 1)}
            if len(projections) > q * states ** 2:
                raise ValueError(("state-pair projection count", q, states, table))
    print("Alignment bounds checked on 32,768 strategy trees and 287 response tables.")


def run(nine):
    check_tight_deadline()
    check_longer_deadlines()
    check_alignment_counts()
    for q, period, expected in ((2, 2, (None, None)), (2, 3, (7, 6)),
                                (3, 5, (None, None)), (3, 6, (17, 16))):
        ranks = square_ranks(q, period)
        if ranks != expected:
            raise ValueError((q, period, ranks))
        print(f'squares q={q} max_period={period} root_ranks={ranks}', flush=True)
    # Cross-check the packed solver against cold-start prefix minimax on all
    # binary dictionaries of these sizes, including winners and losing traps.
    for n, size in ((2, 1), (3, 2), (4, 2), (5, 3)):
        packed = binary_suffix_solver(n)
        for family in combinations(words(2, n), size):
            mask = sum(1 << int(w, 2) for w in family)
            if packed(mask) != (None not in root_ranks(2, family)):
                raise ValueError(("Oracle disagreement", family))
    cases = [(2, n, max(1, n // 2)) for n in range(2, 9)]
    cases += [(3, 2, 1), (3, 3, 1), (3, 4, 2)]
    if nine:
        cases.append((2, 9, 4))
    for q, n, period in cases:
        family = upper_witness(q, n)
        ranks = root_ranks(q, family)
        if None in ranks:
            raise ValueError(("Unforceable witness", family))
        total, rows, tested = exclusion(q, n, len(family) - 1, period)
        print(f"q={q} n={n} minimum={len(family)} ranks={ranks} "
              f"smaller={total} constraints={rows} survivors={tested} witness={family}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nine", action="store_true", help="also run the longer binary n=9 search")
    run(parser.parse_args().nine)
