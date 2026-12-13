# Verification Suite

This directory contains the self-contained pure-Python 3 verification script accompanying *Uniform length-gap bounds and fourth-quadrant thresholds for alternating pattern races* by Lin Kevin Qi.

## Requirements

- Python 3.8+ (standard library only; no third-party dependencies).
- Assertions must remain enabled (do not pass `-O`).

## Running

```bash
python3 verify.py
```

Running with assertions enabled executes `3,935,045` deterministic exact checks across all 10 suites and exits with code `0`.

## Suites Covered

1. **Suite 1 (`check_cluster`)** — Exact finite game-tree conditional extension probabilities for Lemma 2.1 and Proposition 2.2.
2. **Suite 2 (`check_even_allk_algebra`)** — Exact rational parameter and nonconstant-prefix inequalities for Theorem 2.3.
3. **Suite 3 (`check_doubling`)** — Exact finite prefix inequalities for copying replies (Proposition 3.2).
4. **Suite 4 (`check_constant_reply`)** — Exact finite prefix inequalities for constant-$0$ replies (Proposition 3.3).
5. **Suite 5 (`check_symbol`)** — Exact finite prefix inequalities for reactive symbol maps $f\colon\Sigma\to C$ (Proposition 4.1).
6. **Suite 6 (`check_palette`)** — Exhaustive game-tree verification of adaptive $(q-1)$-symbol budget defeat at quota $(2b,b)$ (Theorem 5.1).
7. **Suite 7 (`check_clean_pool_and_synergy`)** — Exact even-$M$ renewal identities over $\mathbb{Q}$, opposite-parity phase-collision elimination, $N_{\mathrm{cl}}\ge 1$ for $q\ge 25$, and target-set synergy prefix inequalities on $\mathcal{A}_{\mathrm{nd}}$ and $\mathcal{A}_{\mathrm{dbl}}$ (Lemma 6.1 and Theorem 6.6).
8. **Suite 8 (`check_fourth_quadrant_memoryless`)** — Exact all-$(r,k)$ i.i.d.\ inequalities ($\Phi_{r,k}(p)>2$ and $2\to 3$ jump), telescoping identity $S_t(p)=p^t-\frac{1}{2}(2p-1)^t$, row-splitting inequalities for memoryless channels, and symbolic/enumerative window-counting and disjoint packing checks ($\le 3/4$) for oblivious Case~4 across $(r,k)\in\{(1,1),(2,1),(3,1),(1,2),(2,2)\}$, both starters, and split/unsplit runs including the $r=3,k=1,L=9$ split window $d\,c\,d\,c\,y\,c\,d\,c\,d$ (Theorem 6.2).
9. **Suite 9 (`check_four_state_k1_and_floor`)** — Exact rational matrix and preimage audits for the $4$-state $12$-block ($11/6$, all $r\ge 1$) and $4$-state $4$-block ($7/4$, $r=1$) state-revealing Mealy machines and the universal $1$-step $W_{u,e}$ charging floor across $K=2,\dots,30$ (Theorem 6.4).
10. **Suite 10 (`check_reactive_dag_moore_mealy`)** — Exact rational audit of the $61$-state Mealy DAG ($33{,}997/20{,}000$ at $k=2$, $3{,}207{,}699/2{,}000{,}000$ at $k=3$, $63{,}662{,}235{,}623/40{,}000{,}000{,}000<1.5916$ for $k\ge 8$, and $3/2$ limit as $\ell\to\infty$ at $k=2$), exact $K$-state Moore-chain recurrence and Doeblin convergence bounds, $1$-state Moore lower bound, and bijective-output Mealy cycle-unwinding random-round coverage across $r=1,\dots,5$ (Theorem 6.5).
