# Uniform length-gap bounds and fourth-quadrant thresholds for alternating pattern races

**Author:** Lin Kevin Qi  
**Date:** December 2026  
**MSC 2020:** Primary 05A05, 68R15; Secondary 91A46, 60G42

## Overview

Two players alternately append letters from a $q$-letter alphabet ($q\ge 2$) to a shared word, racing to complete quotas of pairwise disjoint occurrences of any word of length $m$ versus length $m+g$ ($g\ge 1$). This paper establishes:

- Uniform asymptotic bounds $\frac{1}{4}q^{\lfloor g/2\rfloor}\le\underline{\gamma}\le\overline{\gamma}\le 4q^{\lfloor g/2\rfloor}$ for all $q,m,g$, with exact large-$q$ leading constant~$1$ across three parity regimes (for each fixed $m\ge 2$ uniformly over all even gaps $g=2k\ge 2$ via sliding-window budgeted empirical avoidance; uniformly in odd $m\ge 3$ and odd $g\ge 3$; and for $m=1$ at odd $m+g$, versus constant~$2$ at even $m+g$).
- Adaptive $s$-symbol budget scaling replacing $q$ by $s$ (with exact necessity of all $q$ symbols at $m=1, L=2$, quota $2b$ vs.\ $b$ for $b\ge 2$).
- Fourth-quadrant ($m=2r$, $g=2k+1$) thresholds: constant-$2$ optimality among all memoryless reply channels (so breaking $2q^k$ among reactive strategies requires memory, with a discontinuous $2\to 3$ jump for i.i.d.\ channels); a uniform $>1$ floor on the $\limsup$ threshold $\overline{\alpha}/q^k$ (and on the $\liminf$ threshold $\alpha/q^k$ under factor- and short-run-density convergence) against deterministic oblivious sequences (so lowering the constant to~$1$ at fixed $r,k$ requires reactivity); reactive $4$-state Mealy bounds $11/6$ (all $r\ge 1$) and $7/4$ ($r=1$) at $k=1$ against a universal $1$-step charging floor of $11/7$; a $k=1$ separation between injective Moore or bijective-output Mealy replies and non-bijective Mealy replies; a single $61$-state Mealy DAG achieving $33{,}997/20{,}000$ uniformly for all $k\ge 2$ (with the same DAG family approaching $3/2$ at $k=2$ as the branch count $\ell\to\infty$); exact collapse to~$1$ as $k\to\infty$ via Moore chains; and an $\Omega(q)$ synergy jump under target-set union.

## Contents

- `paper.tex` — LaTeX manuscript source
- `paper.bbl` — Compiled BibTeX bibliography
- `references.bib` — BibTeX reference database
- `uniform-length-gap-bounds.pdf` — Compiled PDF manuscript (30 pages)
- `verification/verify.py` — Deterministic pure-Python 3 verification script (10 suites, 3,935,045 checks)
- `verification/README.md` — Verification suite documentation

## Building the PDF

With [Tectonic](https://tectonic-typesetting.github.io/):

```bash
SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 tectonic paper.tex && mv paper.pdf uniform-length-gap-bounds.pdf
```

Or with standard `pdflatex` and `bibtex`:

```bash
pdflatex paper.tex
bibtex paper
pdflatex paper.tex
pdflatex paper.tex
mv paper.pdf uniform-length-gap-bounds.pdf
```

## Running Verification

```bash
cd verification
python3 verify.py
```
