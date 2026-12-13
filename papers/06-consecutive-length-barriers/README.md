# Consecutive-length separations and finite-state strategy barriers in alternating pattern races

**Author:** Lin Kevin Qi  
**Date:** December 2026  
**MSC 2020:** Primary 05A05, 68R15; Secondary 91A46, 60G42  

## Overview

In the consecutive-length alternating pattern race $(q,m,m+1)$, two players alternately append symbols from a $q$-letter alphabet $\Sigma_q = \{0,\dots,q-1\}$ to a shared word, competing to reach a quota of pairwise disjoint copies of any word of length $m$ against any word of length $m+1$. Every consecutive-length asymptotic quota ratio lies in $[1, 2]$.

This paper establishes three families of results:

1. **Constructive separations and alphabet-general classifications (Section 3):**
   - Strict binary consecutive-length lower bounds for $m \le 6$: $\underline{\gamma}(2,3,4) \ge \frac{31}{25}$, $\underline{\gamma}(2,4,5) \ge \frac{7}{6}$, $\underline{\gamma}(2,5,6) \ge \frac{22}{21}$, and $\underline{\gamma}(2,6,7) \ge \frac{251}{250}$ (Theorem 3.1).
   - Complete exact second-player-start classification $V_{\mathrm{B}}(q,1,2;b)$ across every alphabet size $q \ge 2$ and every quota $b \ge 1$ via exact dynamic programming, delayed-priming induction, and forced-pair compression, together with an infinite-alphabet fresh-partner no-go theorem (Theorem 3.9).
   - Closed-form uniform-play separation for $(q,2,3)$, an $S_q$-symmetry obstruction versus chiral $C_3$ separation, and an $\mathrm{A}$-side Softmax--Hedge lift establishing $\lim_{q\to\infty}\gamma(q,2,3) = 2$ (Theorems 3.10--3.12).
   - Universal separation for $(q,3,4)$ across all $q \ge 3$ (combining finite $q \in \{3,4\}$ with a $15$-orbit symbolic $\mathbb{Q}(q)$ proof for $q \ge 5$) and a $41$-class exact rational closure of $(3,4,5)$ (Theorems 3.13--3.14).
2. **Upper bounds strictly below $2$ (Section 3.2):**
   - Deterministic binary odd-$m$ upper bounds $\overline{\gamma}(2,m,m+1) \le \frac{3}{2}$ for all odd $m \ge 5$ and $\overline{\gamma}(2,3,4) \le \frac{5-\sqrt{3}}{2}$ (Theorem 3.3).
   - Unified all-alphabet odd-$m$ deterministic bound $\overline{\gamma}(q,m,m+1) \le \frac{5}{3}$ for every $q \ge 2$ and odd $m \ge 3$ via $1$-bit pair-bounce capped copy-last (Theorem 3.5).
   - Even-$m \ge 4$ linear-coupling obstructions and Perron--Frobenius no-go (Theorem 3.6), together with sub-$2$ ceilings $\overline{\gamma}(2,4,5) \le \frac{200}{103}$ (Theorem 3.7) and $\overline{\gamma}(2,2,3) \le \frac{250}{141}$ (Proposition 3.8).
3. **Finite-state strategy barriers and prefix-safety duality (Section 4):**
   - Universal prefix-parity lock (Theorem 4.1), universal exact uniform-play collapse to $1$ for all $q \ge 2$ and $m \ge 3$ (Theorem 4.2), and the universal $1 + 1/m$ ceiling for i.i.d. strategies (Theorem 4.3).
   - Sharp $O(M/m)$ barrier collapsing every $M(m) = o(m)$ probabilistic finite-state strategy at both parities (Theorem 4.10) and its $k$-symbol Markov corollary (Corollary 4.11).
   - Prefix-wise union of halfspaces ($\mathsf{PUH}$) duality and $\mathsf{PUH}$--$\mathsf{BMP}$ incomparability, all-$(q,m) \neq (2,4)$ rank-$1$ global-$\lambda$ classification, and two-sided exponential necklace-rank lower bounds (Theorems 4.13--4.15).
   - Beyond-$o(m)$ collapse for run-bottlenecks, $k \le 2m - \omega(1)$ suffix-Markov rules, Aho--Corasick automata, and KMP automata (Theorem 4.16), alongside exact dichotomies for infinite-state monochromatic run-length strategies (Theorem 4.17).

## Directory Layout

- `consecutive-length-barriers.pdf` — Compiled manuscript (66 pages).
- `paper.tex` — Complete LaTeX source (including TikZ figures and Appendix tables).
- `paper.bbl` — Compiled bibliography output for reproducible builds.
- `references.bib` — BibTeX database (38 cited references).
- `verification/` — Pure Python 3 standard library verification suite (`run_all.py`, 15 verification modules, `certs/` with all 18 zero-float JSON certificates, and `verification/README.md`).

## Building the PDF

The manuscript builds cleanly with [Tectonic](https://tectonic-typesetting.github.io/) (or any standard `pdflatex` + `bibtex` TeX Live installation):

```bash
tectonic paper.tex && mv paper.pdf consecutive-length-barriers.pdf
```

For a deterministic timestamped build matching the released PDF:

```bash
SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 tectonic paper.tex && mv paper.pdf consecutive-length-barriers.pdf
```

## Running the Verification Suite

All computer-assisted certificates, exact dynamic programs, and symbolic $\mathbb{Q}(q)$ checks use **Python 3 standard library modules only** (no `numpy`, `scipy`, or external dependencies):

```bash
# List all 15 verification modules
python3 -B verification/run_all.py --list

# Fast verification pass (runs all 15 modules; passes --fast to the two heaviest modules)
python3 -B verification/run_all.py --fast

# Complete unpruned verification pass
python3 -B verification/run_all.py
```

See [`verification/README.md`](verification/README.md) for the exact 1-to-1 theorem-to-script and certificate inventory.
