# Alternating Word Games, Unavoidable Sets, and Pattern Races

**Author:** Lin Kevin Qi  
**Date:** December 2026

This repository collects ten standalone, self-contained mathematical preprints (304 pages in total) together with deterministic verification suites, exact rational and integer certificates, and a Lean 4 formalization of the core foundations for alternating pattern races.

The portfolio is organized into two closely linked tracks (see [Reading Order, Shared Foundations, and Companion Map](#reading-order-shared-foundations-and-companion-map) below for recalled definitions and cross-paper dependencies):

1. **Unavoidable Sets, Symbolic Shifts, and Alternating Word-Avoidance Games (Papers 01–04):** extremal feedback arc and vertex bounds on de Bruijn digraphs, simultaneous optimal vertex orderings, discontinuous topological-entropy thresholds in finite-state shifts, sharp phase transitions for random target sets, and finite-horizon, bounded-memory, and biased-turn word-avoidance games.
2. **Alternating Pattern Races (Papers 05–10):** first-completion disjoint-occurrence races across arbitrary length gaps, consecutive-length barriers and finite-state strategy collapses, uniform large-alphabet and fourth-quadrant thresholds, rational power laws under biased turn schedules, bounded-lookahead reversal in diffusive scaling limits, and exact finite-quota sole-win boundaries certified by finite-memory controllers.

---

## Papers

### Part I — Unavoidable Sets, Symbolic Shifts, and Word-Avoidance Games

| # | Title | Pages | PDF | Source & Verification | Verification Model |
| :-: | :--- | :-: | :---: | :--- | :--- |
| 01 | **Feedback bounds, optimal vertex orders, and alternating word games on de Bruijn graphs** | 18 | [PDF](papers/01-de-bruijn-feedback-and-word-games/de-bruijn-feedback-and-word-games.pdf) | [Directory](papers/01-de-bruijn-feedback-and-word-games/) | 100% computer-free |
| 02 | **Unavoidable sets and discontinuous entropy thresholds in finite-state shifts** | 26 | [PDF](papers/02-shift-entropy-thresholds/shift-entropy-thresholds.pdf) | [Directory](papers/02-shift-entropy-thresholds/) · [Verification](papers/02-shift-entropy-thresholds/verification/) | Pure Python 3 stdlib (zero-float AST audit) + JSON certificate |
| 03 | **Random target sets in alternating word games** | 30 | [PDF](papers/03-random-target-sets/random-target-sets.pdf) | [Directory](papers/03-random-target-sets/) · [Optional check](papers/03-random-target-sets/verification/) | 100% computer-free (optional pure-stdlib sanity check) |
| 04 | **Finite-horizon, bounded-memory, and biased unavoidable sets in alternating word games** | 35 | [PDF](papers/04-bounded-memory-word-games/bounded-memory-word-games.pdf) | [Directory](papers/04-bounded-memory-word-games/) · [Verification](papers/04-bounded-memory-word-games/verification/) | Pure Python 3 stdlib + C++17 (`run_all.py`, SHA-256 verified) + 4 LP JSON certificates |

### Part II — Alternating Pattern Races

| # | Title | Pages | PDF | Source & Verification | Verification Model |
| :-: | :--- | :-: | :---: | :--- | :--- |
| 05 | **Length-gap separations and the stopped supermartingale lift in alternating pattern races** | 43 | [PDF](papers/05-length-gap-separations/length-gap-separations.pdf) | [Directory](papers/05-length-gap-separations/) · [Verification](papers/05-length-gap-separations/verification/) · [Lean 4](papers/05-length-gap-separations/verification/frontier-lean/) | Pure Python 3 stdlib, optional `numpy`/`scipy` & C++17, 4 JSON certs, Lean 4.36.0 (`5,453` LOC, `0` `sorry`) |
| 06 | **Consecutive-length separations and finite-state strategy barriers in alternating pattern races** | 66 | [PDF](papers/06-consecutive-length-barriers/consecutive-length-barriers.pdf) | [Directory](papers/06-consecutive-length-barriers/) · [Verification](papers/06-consecutive-length-barriers/verification/) | 100% pure Python 3 stdlib (`run_all.py`, 15 modules) + 18 zero-float JSON certificates |
| 07 | **Uniform length-gap bounds and fourth-quadrant thresholds for alternating pattern races** | 30 | [PDF](papers/07-uniform-length-gap-bounds/uniform-length-gap-bounds.pdf) | [Directory](papers/07-uniform-length-gap-bounds/) · [Verification](papers/07-uniform-length-gap-bounds/verification/) | 100% pure Python 3 stdlib (`verify.py`, 10 suites, 3,935,045 checks) |
| 08 | **Rational power laws in biased-turn alternating pattern races** | 22 | [PDF](papers/08-biased-pattern-races/biased-pattern-races.pdf) | [Directory](papers/08-biased-pattern-races/) · [Verification](papers/08-biased-pattern-races/verification/) | 100% pure Python 3 stdlib (`verify_biased.py`, zero-float AST audit, 65,360 checks) |
| 09 | **A second move of lookahead reverses a binary pattern race** | 23 | [PDF](papers/09-lookahead-reversal/lookahead-reversal.pdf) | [Directory](papers/09-lookahead-reversal/) · [Verification](papers/09-lookahead-reversal/verification/) | 100% pure Python 3 stdlib (5 exact & quadrature/MC scripts) |
| 10 | **Winning and avoiding defeat in alternating binary pattern races** | 11 | [PDF](papers/10-finite-quota-races/finite-quota-races.pdf) | [Directory](papers/10-finite-quota-races/) · [Verification](papers/10-finite-quota-races/verification/) | 100% pure Python 3 stdlib (3 scripts) + 8 finite-controller JSON certificates |

---

## Reading Order, Shared Foundations, and Companion Map

Each paper is written to be read and reproduced on its own; where a manuscript builds on definitions or machinery introduced in an earlier companion preprint, those recalled results are clearly identified and separated from new contributions:

- **Word-avoidance track (`01`–`04`):** Papers `01`, `02`, `03`, and `04` are mutually independent. Paper `01` establishes the cyclic-tensor feedback method, optimal Lyndon vertex ordering, and foundational alternating word-game bounds; Paper `02` studies general sofic and finite-state shifts; Paper `03` resolves the random target-set phase transition; and Paper `04` treats finite horizons, bounded-memory transducers, biased turn ratios, and LP obstructions.
- **Pattern-race track (`05`–`10`):**
  - **Paper `05`** (`Qi2026LengthGaps`, [papers/05-length-gap-separations/](papers/05-length-gap-separations/)) introduces the alternating disjoint-occurrence race, Fine–Wilf checkpoint injection, stopped supermartingale lift, Hoeffding–secant $O(1)$ upgrade, universal $g \ge 2$ length-gap separations, and the asymptotic parity-matched ceiling $\overline{\gamma}(q,m,m+1) \le 2$ with $\gamma(q,1,2) = 2$ (Corollary 4.15), paired with a Lean 4.36.0 formalization of the core foundations, Theorem 4.12(1), and the Table 3 `(2,1,4)` certificate.
  - **Paper `06`** (`Qi2026ConsecutiveBarriers`, [papers/06-consecutive-length-barriers/](papers/06-consecutive-length-barriers/)) explicitly recalls Paper `05`'s definitions, greedy-packing reductions, and stopped/Hoeffding–secant lifts in Section 2 for standalone readability, then establishes new consecutive-length ($g = 1$) results: complete finite-quota classifications of $(q,1,2)$ across all $(q,b)$, sub-$2$ upper bounds and the $\lim_{q\to\infty}\gamma(q,2,3)=2$ limit, universal $(q,3,4)$ separations, and finite-state / switching strategy barriers.
  - **Paper `07`** (`Qi2026UniformGaps`, [papers/07-uniform-length-gap-bounds/](papers/07-uniform-length-gap-bounds/)) supplies absolute constants independent of $(q,m,g)$ ($\frac{1}{4}q^{\lfloor g/2\rfloor} \le \underline{\gamma} \le \overline{\gamma} \le 4q^{\lfloor g/2\rfloor}$) complementing Paper `05`'s parameter-dependent bounds, adaptive symbol-palette scaling, and the fourth-quadrant ($m$ even, $g$ odd) classification across memoryless channels, oblivious sequences, and reactive automata.
  - **Paper `08`** (`Qi2026BiasedRaces`, [papers/08-biased-pattern-races/](papers/08-biased-pattern-races/)) develops biased $(r_A : r_B)$ and periodic turn schedules realizing every positive rational exponent $a/d \in \mathbb{Q}_{>0}$ as $\Theta_{a,d}(q^{a/d})$ against unrestricted play.
  - **Papers `09` and `10`** ([papers/09-lookahead-reversal/](papers/09-lookahead-reversal/), [papers/10-finite-quota-races/](papers/10-finite-quota-races/)) are independent self-contained studies of bounded-lookahead search reversal and exact finite-quota binary boundaries.

In isolated runs of Paper `05`, `verify_allq_and_parity.py` automatically skips two companion `B`-side `(2,2,3)` checks whose JSON certificates live in [papers/06-consecutive-length-barriers/verification/certs/](papers/06-consecutive-length-barriers/verification/certs/); see [papers/05-length-gap-separations/verification/README.md](papers/05-length-gap-separations/verification/README.md).

---

## Reproducing PDFs and Verification Suites

### Building any manuscript from LaTeX source

Every paper directory contains `paper.tex`, `references.bib`, pre-generated `paper.bbl`, and the compiled PDF. To rebuild any manuscript cleanly with [Tectonic](https://tectonic-typesetting.github.io/) (or standard `pdflatex` + `bibtex`):

```sh
cd papers/<paper-dir>
tectonic paper.tex
```

See each paper's local `README.md` for exact output PDF filenames and deterministic `SOURCE_DATE_EPOCH` build commands.

### Running verification suites

Each computer-assisted paper bundles a self-contained `verification/` directory with its own `verification/README.md` mapping scripts and exact rational/integer certificates to theorem numbers:

```sh
# Paper 02 (pure Python 3 stdlib, zero-float AST audit)
(cd papers/02-shift-entropy-thresholds/verification && python3 -B verify_cycle_lp_and_obstructions.py && python3 -B verify_sofic_and_bellman_hierarchy.py)

# Paper 03 (optional pure-stdlib sanity check; all proofs are computer-free)
(cd papers/03-random-target-sets/verification && python3 -B verify_joint_scaling_and_windows.py)

# Paper 04 (Python 3 stdlib + C++17; use --skip-cpp for Python-only)
(cd papers/04-bounded-memory-word-games/verification && python3 -B run_all.py --fast)

# Paper 05 (pure stdlib scripts; see verification/README.md for numpy/scipy, C++17, and Lean 4)
(cd papers/05-length-gap-separations/verification && python3 -B verify_new_theorems.py && python3 -B verify_allq_and_parity.py)

# Paper 06 (100% pure Python 3 stdlib, 15 modules + 18 JSON certificates)
(cd papers/06-consecutive-length-barriers/verification && python3 -B run_all.py --fast)

# Paper 07 (100% pure Python 3 stdlib, 10 suites)
(cd papers/07-uniform-length-gap-bounds/verification && python3 -B verify.py)

# Paper 08 (100% pure Python 3 stdlib, zero-float AST audit)
(cd papers/08-biased-pattern-races/verification && python3 -B verify_biased.py)

# Paper 09 (100% pure Python 3 stdlib, 5 scripts)
(cd papers/09-lookahead-reversal/verification && python3 -B certify_rule_comparison.py && python3 -B check_depth_two.py && python3 -B check_endgames.py && python3 -B check_balanced_pair.py --all && python3 -B check_length_four_candidate.py --mc)

# Paper 10 (100% pure Python 3 stdlib, 3 scripts + 8 JSON certificates)
(cd papers/10-finite-quota-races/verification && python3 -B finite_controllers.py && python3 -B check_fk_frontiers.py && python3 -B verify_physical_quotas.py)
```

---

## AI Transparency and Verification Scope

Generative AI systems, specifically **OpenAI Codex** (GPT-series models) and **Google Antigravity** (Gemini-series models), were used extensively across this body of work under the author's direction, including problem formulation, proof discovery and development, verification software, certificate generation, Lean 4 formalization, literature and citation checking, and manuscript drafting and revision. Computational claims are backed by directly executed deterministic Python/C++ verification scripts, exact rational and integer certificates, and the kernel-checked Lean 4.36.0 formalization in Paper 05; analytical proofs underwent author-directed review and multi-pass AI adversarial critique, and have not yet undergone external human peer refereeing. The author takes full responsibility for all mathematical arguments, certificates, citations, and claims across the repository.

---

## License

Dual-licensed under [LICENSE](LICENSE):

- **Manuscripts, PDFs, LaTeX sources, figures, and documentation:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
- **Verification scripts, C++ solvers, JSON certificates, and Lean 4 formalization code:** [MIT License](https://opensource.org/licenses/MIT).

Copyright © 2026 Lin Kevin Qi.
