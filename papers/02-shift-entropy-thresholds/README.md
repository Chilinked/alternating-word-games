# Unavoidable sets and discontinuous entropy thresholds in finite-state shifts

**Author:** Lin Kevin Qi  
**Date:** December 2026  
**MSC 2020:** Primary 37B10, 68R15; Secondary 05C20, 37B40, 94A17  
**Keywords:** subshift of finite type, sofic shift, unavoidable set, topological entropy, Parry measure, open syncmer, de Bruijn graph

## Overview

This paper studies two collapse thresholds for forbidding a set $D$ of length-$k$ words from a finite-state shift space $X$: forcing zero topological entropy ($h(X_D) = 0$) and forcing emptiness ($X_D = \emptyset$, i.e., $D$ unavoidable in $X$). Main results include:

- **Stationary probability equivalence (Theorem 1.1):** Across positive-entropy strongly connected Markov presentations, both minimum stationary probabilities equal $1/k + O(\log k / k^2)$.
- **Discontinuous entropy threshold (Theorem 1.2):** Below any fixed probability $\alpha / k$ ($\alpha < 1$) under the measure of maximal entropy on an irreducible positive-entropy sofic shift, worst-case topological entropy drops by only $O(1/k)$, whereas nonempty zero-entropy subshifts already arise in the full $q$-shift at cardinality at most $\lfloor (q^k - q) / k \rfloor$ ($k \ge 2$).
- **Cardinality equivalence and exact formulas (Theorem 1.3, Corollaries 4.1–4.2, Proposition 4.3):** A lifted Cauchy–Schwarz splicing argument proves $Z_X(k) / U_X(k) \to 1$ for every irreducible positive-entropy sofic shift, yielding exact all-$k$ unavoidable counts for the strictly sofic even shift ($U_{X_{\mathrm{even}}}(k) = C_{X_{\mathrm{GM}}}(k+1)$) and exact leading constants for all constant-out-degree vertex shifts.
- **Endpoint linear program and $q \le 3$ classification (Lemma 5.1, Theorems 5.2–5.3, Proposition 5.4):** A multi-offset periodic-orbit linear program $\mathrm{LP}_*(M)$ with finitely supported strong dual classifies asymptotic sharpness $U_X(k) \sim C_X(k)$ on all primitive $0$–$1$ matrices of size $q \le 3$, resolves exact leading constants on $22$ of $24$ classes at $q = 3$, and isolates a four-state benchmark $M_{\mathrm{open}}$ attaining $\mathrm{LP}_*(M_{\mathrm{open}}) = \lambda$ with $U_X(k) = C_X(k)$ for $1 \le k \le 6$ yet $U_{\mathrm{frac}}(7) \ge 1189/12$ and $U_X(7) \ge 100 > 99 = C_X(7)$.
- **Adaptive two-ended Bellman hierarchy (Theorem 5.5, Proposition 5.6):** An adaptive depth-$s$ extension Bellman operator converges exponentially to a universal ceiling $\mathrm{UB}_\infty(M)$, yields a finite-depth criterion for attaining the exact Parry bound, and strictly separates every finite extension depth with exponential improvement over one-step two-ended bounds.

## Files

- `shift-entropy-thresholds.pdf` — Compiled manuscript (26 pages).
- `paper.tex` — LaTeX source.
- `references.bib` — BibTeX bibliography.
- `paper.bbl` — Compiled bibliography output.
- `verification/` — Self-contained pure-stdlib Python 3 verification scripts and exact integer certificates (see `verification/README.md`).

## Building the PDF

With [Tectonic](https://tectonic-typesetting.github.io/):

```bash
SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 tectonic paper.tex
mv paper.pdf shift-entropy-thresholds.pdf
```

Or with standard `pdflatex` and `bibtex`:

```bash
pdflatex paper.tex
bibtex paper
pdflatex paper.tex
pdflatex paper.tex
mv paper.pdf shift-entropy-thresholds.pdf
```

## Running Verification

```bash
cd verification
python3 -B verify_cycle_lp_and_obstructions.py
python3 -B verify_sofic_and_bellman_hierarchy.py
```
