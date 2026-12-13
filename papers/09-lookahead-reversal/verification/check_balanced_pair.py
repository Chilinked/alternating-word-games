#!/usr/bin/env python3
"""Solve the complete physical game tree for (2,4) versus (4,2)."""
import argparse
from fractions import Fraction
import json


def solve():
    # Thirteen disjoint pairs contain four equal pairs. This bound makes
    # all tie-choice probabilities dyadic with a common denominator per ply.
    horizon = 26
    depths = range(horizon + 1)
    counts = {"live": 0, "terminal": 0, "last_ply": 0}

    def visit(word):
        n = len(word)
        # Only a copy ending at this move can first attain its quota.
        hit_a = n >= 2 and word.count(word[-2:]) >= 4
        hit_b = n >= 4 and word.count(word[-4:]) >= 2
        if hit_a or hit_b:
            counts["terminal"] += 1
            counts["last_ply"] = max(counts["last_ply"], n)
            value = int(hit_a) - int(hit_b)
            scale = 1 << (horizon - n)
            terminal = [(value, scale * (value == 1), scale * (value == -1))] * len(depths)
            return (terminal, terminal)
        if n >= horizon:
            raise ValueError("A live word exceeded the disjoint-pair bound.")
        counts["live"] += 1
        left, right = (visit(word + bit) for bit in "01")
        by_mover = []
        for mover in (0, 1):
            child_left, child_right = left[1 - mover], right[1 - mover]
            rows = []
            for d in depths:
                left_value = child_left[d - 1][0] if d else 0
                right_value = child_right[d - 1][0] if d else 0
                best = (max if mover == 0 else min)(left_value, right_value)
                choices = [child[d] for child, value in
                           ((child_left, left_value), (child_right, right_value)) if value == best]
                weight = 2 // len(choices)
                rows.append((best, weight * sum(c[1] for c in choices),
                             weight * sum(c[2] for c in choices)))
            by_mover.append(rows)
        return by_mover

    root = visit("")
    denominator = 1 << horizon
    table = []
    for d in depths:
        row = []
        for starter in range(2):
            value, a, b = root[starter][d]
            row.append({"search_value": value, "A": str(Fraction(a, denominator)),
                        "B": str(Fraction(b, denominator)),
                        "draw": str(Fraction(denominator - a - b, denominator))})
        table.append(row)
    practical = min(Fraction(row[role]) for d in range(1, 5)
                    for row in table[d] for role in ("A", "B"))
    practical_7 = min(Fraction(row[role]) for d in range(1, 8)
                      for row in table[d] for role in ("A", "B"))
    last_decisive = max(d for d in depths if any(row["draw"] != "1" for row in table[d]))
    return {"goals": [[2, 4], [4, 2]], "nodes": counts, "Q_1_to_4": str(practical),
            "Q_1_to_7": str(practical_7),
            "permanent_draw_from_depth": last_decisive + 1, "depths": table}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="include exact probabilities at each depth")
    result = solve()
    if not parser.parse_args().all:
        result.pop("depths")
    print(json.dumps(result, indent=2))
