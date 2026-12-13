# Finite-horizon, bounded-memory, and biased unavoidable sets in alternating word games

**Author:** Lin Kevin Qi  
**Date:** December 2026  
**MSC 2020:** Primary 05A05, 68R15; Secondary 91A46, 05C20

## Overview

In the alternating word game over a $q$-letter alphabet, a forcer $\mathrm{A}$ and an avoider $\mathrm{B}$ take turns appending letters until the shared word contains a factor from a target set $F$. This paper determines how the minimum forcing set size changes under three structural constraints—finite move deadlines, bounded-memory strategies ($s$-state Mealy response transducers and nonlinear delay-$d$ suffix rules), and biased $(r_{\mathrm{A}} : r_{\mathrm{B}})$ block turn ratios (including mixed-length target sets)—and establishes four unconditional structural and rational linear-programming obstructions in the unrestricted $1 : 1$ game.

Main results include:
- **Finite deadlines (Section 2):** Exact two-window starter separation ($m_q(2k; 2k+1) = q^k$ vs.\ $q^k - 1$ from either starter alone for $k \ge 2$), uniform linear-horizon agreement with passive universal hitting sets $U_q(k, t)$, an even-deadline sharpening, exact $U_q(2, 3) = \lceil 3q^2/4 \rceil$, and strict improvements over passive optima at length~$4$ ($q \ge 3$).
- **Bounded memory (Section 3):** A quadratic state barrier $m_{q,s}(2k) \ge N_q(k) - \lfloor q s^2/2 \rfloor$, exact one-state optima for all $q$ and both parities, universal Fine--Wilf periodicity of active dual-alignment subgraphs with exhaustive all-$k$ steady-state closures at $(3, 2)$ and $(2, 3)$ and a $(3, 3)$ matching counterexample, exact two-state binary optima at all lengths ($m_{2,2}(2k) = N_2(k) - 1$, $m_{2,2}(2k+1) = N_2(k)$) with complete all-$k$ analytical closures, and delay-exponential rooted-game lower bounds for delay-$d$ suffix rules.
- **Biased turn ratios and mixed-length targets (Section 4):** Exact Aho--Corasick attractors, a sharp prefix-simplification dichotomy ($r_{\mathrm{B}} = 1$ vs.\ $r_{\mathrm{B}} \ge 2$), exact length-$(r_{\mathrm{A}} + 1)$ thresholds and single-target characterization $r_{\mathrm{A}} \ge 2^{q-1} - 1$ via Zimin words, an iterated cyclic-tensor lower bound yielding $\lim_{q \to \infty} m_q(kR + s;\; r_{\mathrm{A}}, 1)/N_q(k) = 1$, and a Kraft--Rosenfeld avoidance criterion for arbitrary mixed-length target sets.
- **Unrestricted $1 : 1$ barriers (Section 5):** Tree-alignment capacity, product-measure, exact rational LP dual/primal integrality gaps, and $k = 6$ unmixed periodic-schedule obstructions.

## Files

- `bounded-memory-word-games.pdf` — Compiled manuscript PDF (35 pages).
- `paper.tex` — LaTeX source of the manuscript.
- `references.bib` — BibTeX bibliography.
- `paper.bbl` — Compiled bibliography entries for standalone TeX builds.
- `verification/` — Self-contained Python 3.9+ (standard library only) and C++17 verification suite with exact rational LP certificates (`certs/cert_lp_*.json`) and standalone driver `run_all.py`.

## Building the PDF

With [Tectonic](https://tectonic-typesetting.github.io/):

```bash
SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 tectonic paper.tex && mv paper.pdf bounded-memory-word-games.pdf
```

Or with standard `pdflatex` and `bibtex`:

```bash
pdflatex paper.tex
bibtex paper
pdflatex paper.tex
pdflatex paper.tex
mv paper.pdf bounded-memory-word-games.pdf
```

## Running the Verification Suite

All computer-assisted verifications and rational LP certificates use exact integer arithmetic, exact `fractions.Fraction` arithmetic, or exact finite-state reachability with zero third-party Python dependencies and zero floating-point certificate acceptance.

```bash
cd verification
python3 -B run_all.py --fast      # Fast pass: all 5 Python checks + fast C++17 closures
python3 -B run_all.py --skip-cpp  # Python-only pass (zero compiler required)
python3 -B run_all.py             # Complete 10-stage suite (includes n=9 & m_2(10)=7)
python3 -B run_all.py --list      # List all 10 stages
```

See `verification/README.md` for details on each script and certificate.
