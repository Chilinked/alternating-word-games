# Winning and avoiding defeat in alternating binary pattern races

**Author:** Lin Kevin Qi  
**Date:** December 2026  
**MSC 2020:** Primary 91A46, 68R15; Secondary 91A05, 68Q45  
**Keywords:** alternating word game, disjoint pattern occurrences, multi-energy game, finite-state controller, sole-win boundary

## Overview

Two players alternately append bits to an empty binary word: player A seeks $a$ pairwise disjoint occurrences of some target word in $F_k = \{x_1\texttt{1}x_2\texttt{1}\cdots x_k\texttt{1} : x_i \in \{\texttt{0},\texttt{1}\}\}$, while player B seeks $b$ ones in total, with simultaneous completion a tie and endless play without completion a draw. This paper determines the exact sole-win boundaries $(L_{\mathrm{A}}(a), L_{\mathrm{B}}(a))$ and $(U_{\mathrm{A}}(a), U_{\mathrm{B}}(a))$ for all positive integer quotas $a, b \ge 1$ in $F_2$ and $F_3$ (and explicitly resolves $a=1$ for every $k \ge 1$ as well as $F_1$ for every $a \ge 1$):

| Family | Largest $b$ for a B sole win ($a \ge 1$) | Least $b$ for an A sole win ($a = 1$) | Least $b$ for an A sole win ($a \ge 2$) |
| :--- | :---: | :---: | :---: |
| $F_1$ | $(a-1,\; a)$ | $(2, 3)$ | $(2a,\; 2a+1)$ |
| $F_2$ | $(6a-4,\; 6a-3)$ | $(4, 5)$ | $(7a-2,\; 7a-1)$ |
| $F_3$ | $(16a-12,\; 16a-11)$ | $(6, 7)$ | $(18a-11,\; 18a-10)$ |

All four boundaries for $F_2$ and $F_3$ are certified by explicit finite-memory controllers with nonnegative integer potentials, supplemented by short opening trees for B at $a \ge 2$. Appendix A tabulates both complete $14$-state A-controllers for $F_2$ directly in the manuscript.

## Files in this directory

- `finite-quota-races.pdf` — compiled manuscript (11 pages).
- `paper.tex` — standalone LaTeX source.
- `references.bib` — BibTeX bibliography (9 references).
- `paper.bbl` — compiled BibTeX bibliography.
- `verification/` — self-contained Python verification suite and all eight exported finite-controller JSON certificates (`verification/certs/`).

## Building the PDF

Using Tectonic:

```bash
SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 tectonic paper.tex && mv paper.pdf finite-quota-races.pdf
```

Or using a standard `pdflatex` + `bibtex` toolchain:

```bash
pdflatex paper.tex
bibtex paper
pdflatex paper.tex
pdflatex paper.tex
mv paper.pdf finite-quota-races.pdf
```

## Running the verification suite

All verification scripts use only the Python 3 standard library and run directly from `verification/`:

```bash
cd verification
python3 finite_controllers.py
python3 check_fk_frontiers.py
python3 verify_physical_quotas.py
```

See `verification/README.md` for details of each script and the JSON certificate schema in `verification/certs/`.
