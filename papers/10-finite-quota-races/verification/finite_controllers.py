#!/usr/bin/env python3
"""Construct finite strategies for the two endpoint rates of F2 and F3."""
import argparse
from collections import deque
from itertools import product
import json
from pathlib import Path


# Weights are in lexicographic target order. Each row sums to its denominator.
PARAMETERS = {
    2: ((7, (2, 2, 1, 2)), (6, (0, 3, 3, 0))),
    3: ((18, (3, 2, 1, 3, 1, 5, 0, 3)), (16, (0, 0, 0, 5, 4, 5, 2, 0))),
}


def require(test, message):
    if not test:
        raise ValueError(message)


class Scorer:
    """One proper-prefix matcher per target, reset on its own greedy hit."""

    def __init__(self, k):
        self.words = tuple(''.join(c + '1' for c in s) for s in product('01', repeat=k))
        empty = (0,) * len(self.words)
        states = [empty]
        ids = {empty: 0}
        self.edges = []
        for state in states:
            row = []
            for bit in (0, 1):
                dest = []
                hit = -1
                for i, (word, matched) in enumerate(zip(self.words, state)):
                    text = word[:matched] + str(bit)
                    if text == word:
                        require(hit == -1 and bit == 1, 'Two simultaneous or zero-bit hits')
                        hit = i
                        dest.append(0)
                    else:
                        dest.append(max(j for j in range(len(word)) if text.endswith(word[:j])))
                key = tuple(dest)
                if key not in ids:
                    ids[key] = len(states)
                    states.append(key)
                row.append((ids[key], hit))
            self.edges.append(row)
        first = self.edges[0][0][0]
        self.zero = self.edges[first][0][0]
        require(all(self.edges[self.edges[s][0][0]][0][0] == self.zero
                    for s in range(len(states))), 'Two zeros must synchronize the residual scorers')

    def replay(self, text):
        s = 0
        counts = [0] * len(self.words)
        for ch in text:
            s, hit = self.edges[s][int(ch)]
            if hit >= 0:
                counts[hit] += 1
        require(counts == [text.count(w) for w in self.words], 'Greedy versus literal disjoint count')
        return s, counts


class Arena:
    """Nodes contain (mask, scorer, turn) in that order; each edge reads one bit."""

    def __init__(self, scorer, player, weights, progress):
        self.scorer = scorer
        self.player = player  # controller owner, also the player minimizing the prefix cost
        self.denominator = sum(weights)
        self.all_flags = (1 << len(weights)) - 1
        self.edges = []
        self.force_one = set()
        for mask in range(1 if player == 0 else self.all_flags):
            for s, pair in enumerate(scorer.edges):
                for turn in (0, 1):
                    if progress and s == scorer.zero and turn == player:
                        self.force_one.add(len(self.edges))
                    row = []
                    for bit, (dest, hit) in enumerate(pair):
                        flags = mask
                        if player == 0:
                            cost = bit - (weights[hit] if hit >= 0 else 0)
                        else:
                            rises = hit >= 0 and not (mask & (1 << hit))
                            if rises:
                                flags = self.all_flags ^ (1 << hit)
                            elif hit >= 0:
                                flags = mask & ~(1 << hit)
                            cost = self.denominator * int(rises) - bit
                        row.append((self.number(flags, dest, 1 - turn), cost))
                    self.edges.append(row)

    def number(self, mask, state, turn):
        return 2 * (mask * len(self.scorer.edges) + state) + turn

    def solve(self):
        """Least stationary prefix credit, with stopping allowed at every vertex."""
        h = [0] * len(self.edges)
        for sweep in range(1, 200):
            updated = []
            policy = []
            for u, ((v0, c0), (v1, c1)) in enumerate(self.edges):
                options = (c0 + h[v0], c1 + h[v1])
                if u % 2 != self.player:
                    move, value = None, max(options)
                elif u in self.force_one or options[1] <= options[0]:
                    move, value = 1, options[1]
                else:
                    move, value = 0, options[0]
                updated.append(max(0, value))
                policy.append(move)
            if updated == h:
                return h, policy, sweep - 1
            h = updated
        raise ValueError('The displayed instance did not reach an integer fixed point')

    def verify(self, h, policy, roots=(0, 1)):
        """Verify all permitted inequalities and compute the reachable zero-run bound."""
        checked = raw_checked = 0
        reached = set(roots)
        queue = deque(roots)
        zero = {}
        while queue:
            u = queue.popleft()
            turn = u % 2
            mask = u // (2 * len(self.scorer.edges))
            s = (u // 2) % len(self.scorer.edges)
            choices = (policy[u],) if turn == self.player else (0, 1)
            for bit in choices:
                v, cost = self.edges[u][bit]
                require(cost <= h[u] - h[v], 'Scalar edge bound')
                if self.player == 1:
                    next_mask = v // (2 * len(self.scorer.edges))
                    hit = self.scorer.edges[s][bit][1]
                    for i in range(len(self.scorer.words)):
                        # h + D*x is a physical upper-credit potential for coordinate i.
                        left = self.denominator * (i == hit) - bit
                        right = h[u] - h[v] + self.denominator * (((mask >> i) & 1) - ((next_mask >> i) & 1))
                        require(left <= right, 'Physical coordinate edge bound')
                        raw_checked += 1
                if bit == 0:
                    zero[u] = v
                if v not in reached:
                    queue.append(v)
                    reached.add(v)
                checked += 1
        # At most one zero edge leaves any vertex. A cycle yields no uniform bound.
        indegree = dict.fromkeys(reached, 0)
        distance = dict.fromkeys(reached, 0)
        for v in zero.values():
            indegree[v] += 1
        queue = deque(u for u in reached if indegree[u] == 0)
        removed = 0
        while queue:
            u = queue.popleft()
            removed += 1
            if u in zero:
                v = zero[u]
                distance[v] = max(distance[v], distance[u] + 1)
                indegree[v] -= 1
                if indegree[v] == 0:
                    queue.append(v)
        return dict(reachable_states=len(reached), retained_edges=checked,
                    physical_coordinate_checks=raw_checked,
                    max_zero_run=max(distance.values()) if removed == len(reached) else None)


def opening(arena, h, starter, limit, depth=9):
    """At the switch initialize the cap from the exact counts of this short prefix."""
    def visit(text):
        state, counts = arena.scorer.replay(text)
        largest = max(counts)
        flags = sum(1 << i for i, count in enumerate(counts) if count < largest)
        turn = (starter + len(text)) % 2
        u = arena.number(flags, state, turn)
        bound = arena.denominator * largest - text.count('1') + h[u]
        if bound <= limit:
            return [(text, u, bound)]
        if largest >= 2 or len(text) >= depth:
            return None
        branches = [visit(text + b) for b in '01']
        if turn == 0:
            return branches[0] + branches[1] if all(b is not None for b in branches) else None
        valid = [b for b in branches if b is not None]
        return min(valid, key=lambda b: (len(b), max(len(row[0]) for row in b))) if valid else None

    tree = visit('')
    require(tree is not None, 'No safe opening to the claimed credit')
    # Independent verification of the prefix code, turn quantifiers and switch initialization.
    leaves = dict((text, (node, b)) for text, node, b in tree)
    proper = {text[:j] for text in leaves for j in range(len(text))}
    require(not proper.intersection(leaves), 'One switch word extends another')
    for text in proper:
        require(all(text.count(w) < 2 for w in arena.scorer.words), 'Premature second hit')
        branches = sum(text + bit in proper or text + bit in leaves for bit in '01')
        require(branches == (2 if (len(text) + starter) % 2 == 0 else 1), 'Invalid opening choices')
    return tree


def solve_instance(k, name, denominator, weights, output):
    scorer = Scorer(k)
    summaries = {}
    for who in (0, 1):
        progress = (name == 'A-sole') == (who == 0)
        arena = Arena(scorer, who, weights, progress)
        require(arena.denominator == denominator, 'Weight sum')
        h, policy, sweeps = arena.solve()
        report = arena.verify(h, policy)
        require(not progress or report['max_zero_run'] is not None, 'Progress policy can stall')
        report.update(root_credits=h[:2], changing_sweeps=sweeps,
                      full_states=len(arena.edges))
        if name == 'A-sole' and who == 1:
            # Match the progressing A credits by excluding a strict win at the preceding quota.
            credits = [denominator - c - 1 for c in summaries['A']['root_credits']]
            trees = [opening(arena, h, t, credits[t]) for t in (0, 1)]
            switches = {u for tree in trees for _, u, _ in tree}
            report['post_opening'] = arena.verify(h, policy, tuple(sorted(switches)))
            report['credit_from_second_hit'] = credits
            report['switches'] = [[[word, bound] for word, _, bound in tree] for tree in trees]
        if output is not None:
            # Complete machine: roots 0,1, one row per node; a null action accepts either input.
            machine = {'initial': [0, 1], 'rows': [[policy[u], row[0][0], row[1][0], h[u]]
                                                   for u, row in enumerate(arena.edges)]}
            if 'switches' in report:
                machine['prefix_switch_to_node'] = [[[word, node] for word, node, _ in tree] for tree in trees]
            path = output / f'F{k}-{name}-{"AB"[who]}.json'
            path.write_text(json.dumps(machine, separators=(',', ':')) + '\n', encoding='utf-8')
        summaries['AB'[who]] = report
    a = summaries['A']['root_credits']
    b = summaries['B'].get('credit_from_second_hit', summaries['B']['root_credits'])
    require(all(s + t == denominator - 1 for s, t in zip(a, b)), 'Complementary integer credits')
    return dict(targets=scorer.words, denominator=denominator, weights=weights,
                scorer_states=len(scorer.edges), policies=summaries)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export', type=Path, help='write the eight optional action tables into a new directory')
    args = parser.parse_args()
    if args.export is not None:
        args.export.mkdir(parents=True, exist_ok=False)
    result = {f'F{k}': {name: solve_instance(k, name, *params, args.export)
                        for name, params in zip(('A-sole', 'B-sole'), cases)}
              for k, cases in PARAMETERS.items()}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
