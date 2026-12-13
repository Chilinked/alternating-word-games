# Verification Suite

**Paper:** *Consecutive-length separations and finite-state strategy barriers in alternating pattern races*  
**Author:** Lin Kevin Qi  
**Date:** December 2026

This directory contains the self-contained, deterministic verification suite accompanying the manuscript. Every script uses **only Python 3 standard library modules** (zero third-party packages such as `numpy` or `scipy`) and performs all certificate checks, symbolic $\mathbb{Q}(q)$ polynomial identities, and minimax dynamic programs in **exact integer or exact rational (`fractions.Fraction`) arithmetic** with zero floating-point certificate acceptance.

## Quick Start

Run from this directory (`verification/`) or from the parent paper directory:

```bash
# List all 15 verification modules and their theorem coverage
python3 -B verification/run_all.py --list

# Fast verification pass (runs all 15 modules; passes --fast to the two largest DP/JSON modules)
python3 -B verification/run_all.py --fast

# Complete unpruned verification pass (all 15 modules, full DP and full certificate sweeps)
python3 -B verification/run_all.py

# Run a single module by name substring
python3 -B verification/run_all.py --only verify_q12
```

(If running from inside `verification/`, omit the `verification/` prefix, e.g. `python3 -B run_all.py --fast`.)

## Exact Theorem-to-Script Mapping

Theorem numbers below match the compiled manuscript (`../consecutive-length-barriers.pdf`) 1-to-1:

| Manuscript result | Verification script | Deposited JSON certificates (`certs/`) / scope |
| --- | --- | --- |
| **Theorem 3.1** | `verify_234_lower.py` | `cert_234_8bit_31_25.json` — $(2,3,4) \ge 31/25$ (34,740 unpruned checks) |
| **Theorem 3.1** | `verify_245_lower.py` | `cert_245_8bit_7_6.json` — $(2,4,5) \ge 7/6$ (92,528 unpruned checks) |
| **Theorem 3.1** | `verify_256_lower.py` | `cert_256_7bit_22_21.json` — $(2,5,6) \ge 22/21$ (374,880 unpruned checks) |
| **Theorem 3.1** | `verify_267_lower.py` | `cert_267_8bit_251_250.json` — $(2,6,7) \ge 251/250$ (3,093,264 unpruned checks) |
| **Theorem 3.3, Remark 3.4** | `verify_odd_upper.py` | Deterministic binary odd-$m$ upper bounds $\le 3/2$ ($m \ge 5$) and $\le (5-\sqrt{3})/2$ ($m=3$); exhaustive replays ($m=3,5$), randomized/adversarial stress plays ($m=7,9$), and Remark 3.4 tightness replays |
| **Theorem 3.5** | `verify_pair_bounce.py` | All-$q$ odd-$m$ pair-bounce $\le 5/3$ and Case-A $\le 4/3$ (46,013 checks) |
| **Theorem 3.6** | `verify_even_obstructions.py` | Even-$m \ge 4$ linear-coupling obstructions, all $2{,}048$ $3$-bit rules on $(2,4,5)$, $K=3$ footprints, online probe ($m = 4..30$), and Perron--Frobenius no-go |
| **Theorem 3.7** | `verify_245_upper.py` | `cert_245_K3_linq_505.json`, `cert_245_K3_linq_510.json`, `cert_245_K3_linq_5125.json`, `cert_245_P8_515_tight.json` — $(2,4,5) \le 200/103$ |
| **Proposition 3.8** | `verify_223_upper.py` | `cert_223_B_141_250.json`, `cert_223_B_9_16.json` — $(2,2,3) \le 250/141$ and $\le 16/9$ (632 checks each) |
| **Theorem 3.9** | `verify_q12_complete.py` | Complete all-$(q,b)$ $(q,1,2)$ classification: $b \in \{1,2\}$ $3$-rule proof; exact integer DPs $V_\mathrm{B}(3,1,2;1..5) = (3,7,11,16,20)$, $P_{\mathrm{forbid}}(3,6) = \mathrm{True}$ (65,674 states), $P_{\mathrm{forbid}}(4,4) = \mathrm{True}$ (116,093 states), $G(4..7,3) = \mathrm{True}$, $P_{\mathrm{forbid}}(4..6,3) = \mathrm{False}$; delayed-priming induction invariants; forced-pair compression $K = 7, 5$; $G(\infty,b)$ fresh-partner no-go (supports `--fast`) |
| **Theorems 3.10--3.12** | `verify_q23_and_chiral.py` | Binary $(2,2,3) \ge 8/7$ (720 checks); $(q,2,3)$ rational ($q = 3..5$) and symbolic $\mathbb{Q}(q)$ ($q \ge 5$) separation; $S_q$-symmetry obstruction vs. $C_3$ chiral separation (2,304 checks); Softmax--Hedge limit across all $9{,}994$ integers $q \in \{7,\dots,10{,}000\}$ and uncollapsed transducers ($q \in \{3,4,5,12\}$) |
| **Theorems 3.13--3.14** | `verify_q34_and_345.py` | `cert_334_434.json`, `cert_q34_symbolic_all15.json` ($15$ symbolic $\mathbb{Q}(q)$ orbits + $6$ finite exceptions), `cert_345_41classes.json`, `cert_345_41classes_per_orbit.json` (all $41$ $S_3$-orbits of $(3,4,5)$; supports `--fast`) |
| **Theorems 4.1, 4.2, 4.10, 4.16(1,4)** | `verify_pfa_and_uniform_barriers.py` | Prefix-parity lock replays (70,606 checks), uniform-play copy-end rates, phase-type/HMM decay, $2{,}048$ $3$-bit rules on $(2,5,6)$, run-bottlenecks, and boundary-switch counterexample (97,270 checks total) |
| **Theorems 4.13--4.15, 4.16(2,3)** | `verify_puh_and_global_lambda.py` | `cert_223_global_lambda_21_19.json` (720 checks) and `cert_323_global_lambda_suf6_201_200.json` (266,706 checks); $\mathsf{PUH}$--$\mathsf{BMP}$ incomparability and duality; Category A/B Hoeffding-secant $C_{\mathrm{HS}}$ audit; exponential necklace rank (56,150 checks); spectral-gap trichotomy; dual minimum $\mathrm{B}$-footprint; $\mathrm{AC}(\mathcal{D})$; all-word $\mathrm{KMP}(u)$ |
| **Theorem 4.17** | `verify_runlen_theorems.py` | `cert_234_runlen_111_100.json` (5,248 checks) and `cert_245_runlen_103_100.json` (28,672 checks); all-$q$ monochromatic run-length renewal and cyclic-shift dichotomies |

## Deposited JSON Certificates (`certs/`)

All **18** JSON certificates in `certs/` correspond 1-to-1 with Appendix A, Table 3 of the manuscript:

1. `cert_234_8bit_31_25.json`
2. `cert_245_8bit_7_6.json`
3. `cert_256_7bit_22_21.json`
4. `cert_267_8bit_251_250.json`
5. `cert_245_K3_linq_505.json`
6. `cert_245_K3_linq_510.json`
7. `cert_245_K3_linq_5125.json`
8. `cert_245_P8_515_tight.json`
9. `cert_223_B_141_250.json`
10. `cert_223_B_9_16.json`
11. `cert_334_434.json`
12. `cert_q34_symbolic_all15.json`
13. `cert_345_41classes.json`
14. `cert_345_41classes_per_orbit.json`
15. `cert_223_global_lambda_21_19.json`
16. `cert_323_global_lambda_suf6_201_200.json`
17. `cert_234_runlen_111_100.json`
18. `cert_245_runlen_103_100.json`
