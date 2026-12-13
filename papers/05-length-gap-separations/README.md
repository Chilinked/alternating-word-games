# Length-gap separations and the stopped supermartingale lift in alternating pattern races

**Author:** Lin Kevin Qi  
**Date:** December 2026  
**MSC 2020:** Primary 05A05, 68R15; Secondary 91A46, 60G42

## Overview

This directory contains the LaTeX source, bibliography, compiled PDF, exact-arithmetic verification suite, JSON rational certificates, and Lean 4.36.0 formalization for *Length-gap separations and the stopped supermartingale lift in alternating pattern races*.

Two players alternately append letters from a $q$-letter alphabet to a shared word, each racing to collect a quota of pairwise disjoint copies of any single word of their assigned length, $m$ or $m+g$. Main results proved in this manuscript include:

- **Foundations and symmetries (Section 2):** earliest-ending greedy transducer $S(q,m,L)$, universal termination, single-integer scalar reduction ($W_b^t - A_b^t \in \{1,2\}$), starter stability ($|A_b^{\mathrm{A}} - A_b^{\mathrm{B}}| \le 1$), and exact role-exchange reciprocity $\underline{\gamma}(q,L,m) = 1/\overline{\gamma}(q,m,L)$.
- **Proof methodology (Section 3):** Fine--Wilf period-splitting checkpoint injection (Lemma 3.1), the two-sided stopped support-restricted Mixed-Markov lift with $O(\sqrt{b})$ finite-quota error (Theorem 3.3), the Hoeffding-secant $O(1)$ Block-Minimax and positive-slack stationary upgrade (Theorem 3.4), and the universal $(1-\varepsilon)\alpha_0$ zero-slack upgrade (Proposition 3.5).
- **Universal length-gap $g \ge 2$ separation (Sections 4.1--4.2):** strict separation $\underline{\gamma}(q,m,m+g) > 1$ for every $q \ge 2$, $m \ge 1$, and $g \ge 2$ (Corollary 4.11), with universal lower bounds $\frac{8}{7}$ for binary gap $2$ via a $4$-word age-gated policy $\mathcal{G}_m$ (Theorem 4.10), $\frac{48}{41}$ for binary gap $\ge 3$ (Theorem 4.5), and $\frac{q}{2}$ for $q \ge 3$ (Theorem 4.7).
- **Sharp $q^{\lfloor g/2 \rfloor}$ scaling and $(q,1,L)$ exactness (Section 4.3):** universal parity-matched upper bound $\overline{\gamma}(q,m,m+g) \le 7\,q^{\lfloor g/2 \rfloor}$ matching the lower exponent $\lfloor g/2 \rfloor$ across all $(q,m,g)$ (Theorem 4.14), universal consecutive-length ceiling $\overline{\gamma}(q,m,m+1) \le 2$ and exact $\gamma(q,1,2) = 2$ (Corollary 4.15), exact $\gamma(2,1,4) = 4$ (Theorem 4.12), exact large-$q$ leading constant $2$ for $(q,1,2k)$ (Theorem 4.16), and sharper zero-float rational bounds on $(2,1,3)$, $(3,1,3)$, $(3,1,4)$, and $(4,1,4)$ (Proposition 4.17).

## Contents

| Path | Description |
| --- | --- |
| `length-gap-separations.pdf` | Compiled manuscript PDF (43 pages) |
| `paper.tex` | Self-contained LaTeX source (with TikZ figures) |
| `references.bib` | BibTeX database (38 cited references) |
| `paper.bbl` | Pre-generated BibTeX bibliography |
| `verification/` | C++17 and Python exact-arithmetic verifiers, 4 JSON certificates (`certs/`), and Lean 4.36.0 package (`frontier-lean/`) |

## Building the PDF

Using [Tectonic](https://tectonic-typesetting.github.io/):

```bash
SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 tectonic paper.tex && mv paper.pdf length-gap-separations.pdf
```

Or using standard `pdflatex` + `bibtex`:

```bash
pdflatex paper.tex
bibtex paper
pdflatex paper.tex
pdflatex paper.tex
mv paper.pdf length-gap-separations.pdf
```

## Running Verification and Lean 4 Formalization

See [`verification/README.md`](verification/README.md) for the exact theorem-to-script mapping, runtime dependencies, and commands, and [`verification/frontier-lean/README.md`](verification/frontier-lean/README.md) for the Lean 4.36.0 (`FrontierLean`) package.

Quick verification (pure standard library + C++17 compiler):

```bash
cd verification
c++ -O2 -std=c++17 check_literal_race.cpp -o check_literal_race
./check_literal_race 3 4
rm -f check_literal_race
python3 -B verify_new_theorems.py
python3 -B verify_allq_and_parity.py
```

Additional checks requiring `numpy` and `scipy`:

```bash
cd verification
python3 -B verify_generalized_theorems.py
python3 -B verify_original_frontiers.py
```

Building the Lean 4.36.0 formalization (requires `elan` / Lean `v4.36.0`):

```bash
cd verification/frontier-lean
lake build
```
