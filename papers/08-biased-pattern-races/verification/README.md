# Verification Suite — Biased-Turn Alternating Pattern Races

This directory contains the self-contained, pure-standard-library Python 3 verification script accompanying *Rational power laws in biased-turn alternating pattern races* by Lin Kevin Qi.

## Running the verifier

Run directly from this directory with assertions enabled (do not pass `-O`):

```bash
python3 verify_biased.py
```

The script requires only the Python 3 standard library (`ast`, `collections`, `fractions`, `itertools`, `random`), uses exact `int` and `Fraction` arithmetic throughout (self-audited for zero floating-point literals, calls, or `/` divisions across `12,001` AST nodes), executes `65,360` exact checks, and completes in a few seconds with exit code `0`.

## Scope of checks

| Check | Paper reference | What is verified |
| --- | --- | --- |
| Check 0 | Self-audit | Parses `verify_biased.py` via `ast` and confirms 0 `float` literals/references, 0 `ast.Div` nodes, and 0 `math` imports (`12,001` AST nodes). |
| Check 1 | Theorem 2.1, Proposition 2.2 | Exact integer verification of $M + \lceil q/M \rceil + 1 \le 2\sqrt{q}+2$ for $2 \le q \le 1000$, $(2:1,1,2)$ prefix replays, exact equality $E^*(r_A,r_B,1,1+g) = E_{\mathrm{prod}}(A^{r_A}B^{r_B}, g)$ and half-integrality across $r_A,r_B,g \in [1,6]$, non-block periodic schedules $\tau\in\{\mathrm{ABAB},\mathrm{AABAB},\mathrm{ABAAB},\mathrm{ABBAB}\}$ (full-grid LP optimality, half-integrality, and $L>T$ integer collapse), and base-$\Delta$ radix-hash fiber counts and finite-horizon prefix inequalities (`1,558` exact checks). |
| Check 2 | Theorems 3.2 and 3.3 | All 314 parameter triples $(d,g,r_B)$ ($1\le d\le 5, 1\le g\le 6, dg\ge 2, 1\le r_B\le dg$) for branching identities (I1)--(I4), right/cross-window dominance, plateau coverage, complementary base-$Q_0$ northwest-corner digit packing ($W\le\theta$ across all $T$ offsets), literal zero-overflow packing/decoding maps, sub-threshold packed-hash fibers at $q=17$, diagonal $m=r_A$ drift bounds, and the finite-state bad-coordinate audit plus a concrete non-ergodic 3-state $(2:1,3,4)$ automaton (`11,265` exact checks). |
| Check 3 | Theorem 4.2(1) | Exhaustive exact rational verification of Echo-Harvest branching, negative exponents, and even/odd-split total drift ($\le 229/480 < 1/2$) across $(\kappa, d, r_B) \in \{0..4\}\times\{2..9\}\times\{1..d\}$, stride-packed hashing prefix replays (including integer-exponent cases $r_B=d$ at $\kappa\in\{1,2\}, d=2$), and live replays on $(3:2,4,5)$ and $(4:3,6,7)$ (`44,880` exact checks). |
| Check 4 | Theorem 4.2(2) | Exhaustive exact rational verification of Escape-Anchor branching, stay-heavy margin, $u_R + u_V \ge k+1$, exact and conservative even/odd-split total drift ($< 3/4$), and $1 \le s \le q-1$ with $(2s)^{r_A} > q^{r_A-1}$ across $r_A \in [2,25]$ and $q \in [2,100]$, plus live replays on $(2:1,3,4)$ and $(3:1,4,5)$ (`7,653` exact checks). |
| Check 5 | Stress trials | High-range exact rational checks at $d=50, \kappa=7, r_B \in \{23,50\}$ and $r_A=50, q=10^{12}$ (`4` exact checks). |

All analytical proofs in the manuscript are self-contained and do not depend on computational verification.
