# Random target sets in alternating word games

**Author:** Lin Kevin Qi  
**Date:** December 2026  
**MSC 2020:** Primary 60C05, 05A05; Secondary 68R15, 91A46, 60K35

## Overview

Two players alternately append letters over a $q$-letter alphabet to hit or avoid a disclosed random target set $F \subseteq \Sigma^n$, in which each length-$n$ word is included independently with probability $p$. This paper determines the phase transition of the forcing event across all parameter regimes:

- **Fixed alphabet size ($q \ge 2$, $n \to \infty$):** Sharp threshold at the tree-recursion density $p_c(q)$ (with exact binary values $u_c(2)=2/3$, $r_c(2)=27/32$, $\theta_c(2)=64/81$, $p_c(2) = 1 - (27/32)^{1/3}$), exponential concentration of the surviving state fraction around $\theta^*(q,p)$ below $p_c(q)$, and a discontinuous drop from $\theta_c(q) > 0$ across $p_c(q)$.
- **Fixed target length ($n \ge 2$, $q \to \infty$):** Exact Poisson ($n=2$), Gumbel ($n=3$), and Gaussian ($n=4$, window scale $q^{-3/2}/\sqrt{\ln q}$) limiting laws, together with transfer to uniformly random fixed-size target sets.
- **Joint $(q,n)$ scaling ($q \ge 2$, $n \ge 4$, $q + n \to \infty$):** Unified sharp thresholds, uniform explicit supercritical shift $O(1/(n^2 q \ln(q+1)))$, uniform subcritical core density concentration, and uniform fixed-size transfer with no gap between growth regimes.
- **Window collapse at fixed $n \ge 5$ ($q \to \infty$):** Exact length-$5$ Gaussian window of scale $q^{-2}/\sqrt{\ln q}$ for the $E_{\mathrm{good}}$-projected survival core separating lengths $4$ and $5$, and confinement of the full-game critical window at every fixed $n \ge 5$ to $[p_c(q) - 4(\ln q)^2/q^2,\, p_{\Gamma_1}(q) + C\sqrt{n-4}/q^2]$.

## Files

- `paper.tex` — LaTeX manuscript source.
- `references.bib` — BibTeX bibliography.
- `paper.bbl` — Compiled bibliography output.
- `random-target-sets.pdf` — Compiled 30-page PDF manuscript.
- `verification/` — Optional pure-stdlib exact-rational arithmetic sanity-check script (`verify_joint_scaling_and_windows.py`).

## Computer-Free Proofs and Optional Verification

All mathematical proofs in this paper are 100% self-contained and computer-free. An optional pure-stdlib Python 3 script checking auxiliary algebraic identities and finite-$q$ rational parameter brackets is included in `verification/`:

```bash
cd verification
python3 -B verify_joint_scaling_and_windows.py
```

## Building the PDF

With `tectonic`:

```bash
SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 tectonic paper.tex && mv paper.pdf random-target-sets.pdf
```

Or with standard `pdflatex` and `bibtex`:

```bash
pdflatex paper.tex
bibtex paper
pdflatex paper.tex
pdflatex paper.tex
mv paper.pdf random-target-sets.pdf
```
