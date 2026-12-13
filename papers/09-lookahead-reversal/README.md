# A second move of lookahead reverses a binary pattern race

**Author:** Lin Kevin Qi  
**Date:** December 2026  
**MSC 2020:** Primary 91A46, 60F05; Secondary 68R15, 91A05  
**Keywords:** alternating word game, bounded lookahead, search pathology, disjoint pattern occurrences, central limit theorem, fair game design

## Overview

Two players alternately append bits to a shared binary word: player A wins by reaching $a$ occurrences of either single symbol, while player B wins by reaching $b$ disjoint occurrences of any binary pattern of length $L$. Under renewed depth-$d$ minimax lookahead with neutral cutoff value $0$ and uniform tie-breaking:

- **Theorem 1 (Lookahead reversal, $L=3$, $a=4b$):** As $b\to\infty$, A's limiting sole-win probability rises from $p = \frac{1}{4} + \frac{\arctan\sqrt{2}}{2\pi} \approx 0.40204$ at one-move lookahead to $p + 7/24 \approx 0.69371$ at two-move lookahead (with exact draw probability $1/12$), even though B forces a sole win under perfect play for every $b \ge 1$.
- **Theorem 2 (Diffusive outcome law):** Complete limiting outcome formulas $(A_2(t), B_2(t), D_2(t))$ across $a = 4b + t\sqrt{8b} + o(\sqrt{b})$.
- **Theorem 3 (Optimal quotas):** Unique optimal normalized offsets for equal depth-two half-point scores, worst-case sole-win maximization ($\approx 0.294116$), and worst-case score-gap minimization ($\approx 0.181557$).
- **Theorem 4 (Word-length threshold):** Depth-one and depth-two limits coincide at $L=2$, whereas every fixed $L \ge 3$ strictly increases A's win chance and yields positive draw probability.
- **Theorem 5 (Comparison for qualifying rules):** For any qualifying sequence of symbol-versus-triple quotas as $b\to\infty$ (meaning B lacks a forced perfect-play sole win from at least one starter, a weaker condition that strictly includes every perfect-play draw from both starters), B's upper limiting depth-two sole-win probability is at most $B_2(-\sqrt{3/52}) < 19/128$. By contrast, under uniform tie-breaking, the fixed $(2,4)$ versus $(4,2)$ rule draws under perfect play and gives both players sole-win probability at least $19/128$ across depths $1$ through $7$, eventually exceeding every qualifying symbol-versus-triple sequence as $b\to\infty$.
- **Theorem 6 (Length-four two-move law):** Full five-dimensional Gaussian piecewise-linear branching law across all eleven surviving active stages at $L=4$, with worked finite-state and endgame derivations in Appendix A.

## Contents

- `paper.tex` — standalone LaTeX manuscript source
- `references.bib` — BibTeX bibliography
- `paper.bbl` — compiled `plainnat` bibliography
- `lookahead-reversal.pdf` — compiled manuscript PDF (23 pages)
- `verification/` — self-contained Python 3 standard-library verification archive (see `verification/README.md`)

## Building the manuscript

Using [Tectonic](https://tectonic-typesetting.github.io/):

```bash
SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1 tectonic paper.tex && mv paper.pdf lookahead-reversal.pdf
```

Or with a standard TeX Live toolchain (`pdflatex` + `bibtex`):

```bash
pdflatex paper.tex
bibtex paper
pdflatex paper.tex
pdflatex paper.tex
mv paper.pdf lookahead-reversal.pdf
```

## Running the verification suite

All five scripts in `verification/` require only Python 3 and its standard library:

```bash
cd verification
python3 check_depth_two.py
python3 check_endgames.py
python3 certify_rule_comparison.py
python3 check_balanced_pair.py --all
python3 check_length_four_candidate.py --mc
```
