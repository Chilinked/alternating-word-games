# Rational power laws in biased-turn alternating pattern races

**Author:** Lin Kevin Qi  
**Date:** December 2026  
**MSC 2020:** Primary 05A05, 68R15; Secondary 91A46, 60G42

## Overview

Whereas strictly alternating ($1:1$) pattern races on a $q$-letter alphabet always scale as integer powers $\Theta(q^{\lfloor g/2\rfloor})$, biased $(r_A:r_B)$ block schedules and general periodic turn schedules generate exact rational power laws. In particular, biased block schedules realize every positive rational exponent $a/d \in \mathbb{Q}_{>0}$ two-sided as $\Theta_{a,d}(q^{a/d})$ against unrestricted history-dependent opponents without polylogarithmic loss. This paper establishes:

1. **Complete unrestricted-memory $\mathbb{Q}_{>0}$ spectrum and first sub-threshold layer (Theorem 4.2):** Using a scale-free two-stage supermartingale bound (Lemma 4.1), multi-level echo-harvesting realizes every positive rational $a/d \in \mathbb{Q}_{>0}$ two-sided as $\Theta_{a,d}(q^{a/d})$ against arbitrary unrestricted history-dependent opponents with zero polylogarithmic loss, and escape-anchor probing establishes matching unrestricted-memory $\Theta_{r_A}(q^{1-1/r_A})$ bounds across $(r_A:1, r_A+1, r_A+2)$.
2. **Single-letter races ($m=1$) and periodic product-measure lower bounds (Theorem 2.1):** An exact four-regime growth exponent $E^*(r_A,r_B,1,1+g)$ for every $(r_A:r_B)$ block schedule (including explicit all-$q$ bounds for $(2:1,1,2)$ at $\Theta(\sqrt{q})$); for arbitrary periodic schedules $\tau \in \{A,B\}^T$, product-measure strategies yield a lower bound $\underline\gamma^{(\tau)}(q,1,1+g) = \Omega_{\tau,g}(q^{E_{\mathrm{prod}}(\tau,g)})$ whose linear-program exponent $E_{\mathrm{prod}}(\tau,g)$ is always half-integral.
3. **Balanced and $B$-favored radix power laws (Proposition 2.2):** Explicit base-$\Delta$ radix hashing and $c$-spaced subset play realizing $\Theta_{c,d}(q^{1/d})$ for every denominator $d \ge 2$ even under balanced ($r_A = r_B$) or $B$-favored ($r_B > r_A$) turn schedules.
4. **Complete three-parameter general-gap phase diagram (Theorem 3.2):** Two-sided unrestricted-memory pinning $\Theta_{d,g}(q^{\max(\lfloor g/2\rfloor,\,g-r_B/(d+1))})$ on $((d+1)g:r_B, dg, (d+1)g)$ for all $d,g \ge 1$ ($dg \ge 2$) and $1 \le r_B \le dg$, combining randomized round-pair branching with period-$g$ complementary base-$Q_0$ northwest-corner digit packing.
5. **Sub-threshold $(r_A:1, m, m+1)$ upper, diagonal, and finite-state bounds (Theorem 3.3):** Universal $1$-state packed-hash upper bounds $O_{r_A,m}(q^{1-1/r_A})$, matching unrestricted-memory $\Theta_{r_A}(q^{1-1/r_A})$ bounds along the diagonal $m = r_A$, and an $\Omega_{r_A,m,S_B}(q^{1-1/r_A})$ lower bound against every deterministic $S_B$-state responder for all $m \ge r_A$, pinning the worst-case infimum $\alpha^{(r_A:1)}_{\le S_B}(q,m,m+1)$ over responders with at most $S_B$ states at $\Theta_{r_A,m,S_B}(q^{1-1/r_A})$.

## Files

- `paper.tex` — Complete standalone LaTeX manuscript
- `references.bib` — BibTeX bibliography (all 18 cited references)
- `paper.bbl` — Pre-generated BibTeX output for reproducible compilation
- `biased-pattern-races.pdf` — Compiled manuscript PDF (22 pages)
- `verification/verify_biased.py` — Pure-stdlib, zero-float deterministic Python 3 verifier (65,360 exact checks; 12,001 AST nodes)
- `verification/README.md` — Verification suite overview and check index

## Building the PDF

With [Tectonic](https://tectonic-typesetting.github.io/):

```bash
SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 tectonic paper.tex && mv paper.pdf biased-pattern-races.pdf
```

Or with standard `pdflatex` and `bibtex`:

```bash
pdflatex paper.tex
bibtex paper
pdflatex paper.tex
pdflatex paper.tex
mv paper.pdf biased-pattern-races.pdf
```

## Running verification

```bash
cd verification
python3 verify_biased.py
```
