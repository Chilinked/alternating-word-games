# Verification Archive

This directory contains five self-contained Python 3 scripts verifying all numerical quadratures, rational bounds, finite-state Markov chains, endgame absorptions, and exact game-tree enumerations in *A second move of lookahead reverses a binary pattern race* by Lin Kevin Qi. Every script uses only the Python 3 standard library and expects to be run from this directory.

## Scripts

1. **`check_depth_two.py`** (Theorems 1, 2, 3, and 4)
   - Verifies the exact analytical values $(p_0(0), c(0), f(0)) = (p, 1/6, 1/3)$ against composite Simpson quadrature on the angular Rayleigh integral with $256$ and $1024$ panels per arc (agreement $< 10^{-10}$).
   - Computes the three optimal quota roots and limiting objective values in Theorem 3, together with the depth-one equal-score root ($k \approx -0.441786$), via bisection (tolerance $10^{-13}$, panel discrepancy $< 10^{-9}$).
   - Verifies the single-unbordered-edge closed walks of Theorem 4 for all lengths $L = 4, \dots, 64$.

2. **`check_endgames.py`** (Lemma 2.2 / Theorem 2)
   - Verifies the exact finite-state depth-two optimal move tables and finite-block lower bounds $\min \beta_n$ for lethal active sets (`X0`, `E0/E1`, `E0/X1`) at $L=3$, where the script identifiers `E0`/`E1` and `X0`/`X1` correspond to the entry representatives $\mathsf{E}_0, \mathsf{E}_1$ and exit representatives $\mathsf{H}_0, \mathsf{H}_1$ in `paper.tex`.
   - Solves the exact rational endgame absorption linear systems for `E0` at both symbol boundaries (`1/3` A sole and `2/3` draw at the suppressed $0$-boundary; `1` A sole at the favored $1$-boundary).
   - Checks agreement between the reduced state model and literal greedy disjoint-packing depth-two search across all $57{,}292$ policy states ($236$ distinct reduced strata) up to word length $17$, plus exact literal endpoint convergence up to $b = 80$.

3. **`certify_rule_comparison.py`** (Lemma 5.2 / Theorem 5)
   - Certifies $B_2(-\sqrt{3/52}) \le \frac{60308075981}{409600000000} < \frac{1473}{10000} < \frac{19}{128}$ using exact `fractions.Fraction` arithmetic, Machin's identity for $\pi$, truncated Taylor polynomials with verified remainder bounds, and $M_{\mathrm{pan}} = 512$ midpoint quadrature panels per angular sector.

4. **`check_balanced_pair.py`** (Theorem 5)
   - Exhaustively enumerates the complete $(2,4)$ versus $(4,2)$ game tree ($10{,}669$ live nodes, $10{,}670$ terminal nodes, maximum ply $20$).
   - Computes exact dyadic rational renewed-search outcome probabilities for both starters at all depths $0, \dots, 26$, confirming the perfect-play draw and the exact depth-$1$ through depth-$7$ minimum sole-win table (reporting both `Q_1_to_4` and `Q_1_to_7` equal to `19/128`, attained at depth $4$).
   - Pass `--all` to print the full per-depth JSON table.

5. **`check_length_four_candidate.py`** (Theorem 6 and Appendix A)
   - Verifies the exact $5\times 5$ overlap covariance matrix scaled by $256$.
   - Classifies all $32$ active subsets across all three initial-triple regimes (`regular`, `000`, `111`) and certifies the exact $2/3$ trap versus $1/3$ safe-class split for $\mathsf{PQC}$ and $\mathsf{PQD}$.
   - Verifies all $11$ exact rational drift rows, all $22$ exact symbol-boundary absorption vectors, coupled exit-word ($\mathsf{C}', \mathsf{D}'$) invariance, the full three-regime stage DAG, literal greedy-packing physical-word replay over all $16$ length-$4$ words at $b = 50$, and $367$ exact rational test cases of the piecewise-linear prescription.
   - Pass `--mc` to additionally run the seeded Monte Carlo evaluation at $t = 0$ ($N_{\mathrm{MC}} = 200{,}000$, seed `20261130`; runtime ~2.5 s).

## Running all checks

```bash
python3 check_depth_two.py
python3 check_endgames.py
python3 certify_rule_comparison.py
python3 check_balanced_pair.py --all
python3 check_length_four_candidate.py --mc
```
