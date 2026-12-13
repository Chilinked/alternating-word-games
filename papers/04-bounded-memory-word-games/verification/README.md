# Verification Suite — Finite-horizon, bounded-memory, and biased unavoidable sets in alternating word games

This directory contains the self-contained deterministic verification suite accompanying *"Finite-horizon, bounded-memory, and biased unavoidable sets in alternating word games"* by Lin Kevin Qi.

Every script uses exact integer arithmetic, exact `fractions.Fraction` rational arithmetic, or exact finite-state reachability with **zero third-party Python dependencies** and **zero floating-point certificate acceptance**.

## Prerequisites

- **Python 3.9+** (standard library only).
- **C++17 compiler** (`c++`, `clang++`, or `g++` with `-pthread`) for the five C++17 verifiers (optional via `--skip-cpp`).

## Quick Start

Run from inside `verification/`:

```bash
python3 -B run_all.py --list      # List all 10 verification stages
python3 -B run_all.py --skip-cpp  # Run all 5 Python verifiers + SHA-256 checks
python3 -B run_all.py --fast      # Run all 5 Python verifiers + fast C++17 closures
python3 -B run_all.py             # Full 10-stage suite (includes n=9 and m_2(10)=7)
```

`run_all.py` checks SHA-256 digests of all 10 scripts and 4 LP certificate JSON files before execution, and compiles C++17 executables into a temporary directory so no binaries remain in `verification/`.

## Scripts and Certificates

| Stage | File(s) | Language | Certified manuscript results |
| ---: | --- | --- | --- |
| 1 | `verify_steady_state_matching.py` | Python | Remark 3.4: $(3, 3)$ transducer counterexample ($8$ shared trajectories and pairwise distinctness of all $16$ necklaces for $k = 21m - 1$) |
| 2 | `verify_biased_asymptotics_and_zimin.py` | Python | Lemma 4.4, Theorem 4.5, Theorem 4.7: Zimin border-capacity bound, exact $k = 1$ thresholds, symbolic track alignment ($B = r_{\mathrm{A}}^2$), and exact recurrence $A_q^{(r_{\mathrm{A}})}(k)$ |
| 3 | `verify_generalizations.py` | Python | Sections 2–4: finite deadlines (Theorem 2.1, Proposition 2.3), one-state and delay-$d$ bounds (Proposition 3.2, Theorem 3.7), active-subgraph transducer periodicity (Theorem 3.3), binary necklace growth (Lemma 3.5), and biased attractors, prefix-simplification, and block-necklace brackets (Proposition 4.1, Theorems 4.2–4.3) |
| 4 | `verify_barriers_and_duals.py`, `certs/cert_lp_n6_p3.json`, `certs/cert_lp_n6_p4.json`, `certs/cert_lp_n8_p4.json`, `certs/cert_lp_n10_all.json` | Python + JSON | Proposition 5.1(3)–(4) and Table 3: exact `Fraction` LP dual certificates with deterministic row-soundness verification, exact minimal row counts ($26, 53, 88$) and matching primal optima, $(4, 4)$ $S_4$-symmetric primal vector, and $k = 6$ unmixed witness |
| 5 | `check_extrema.py` | Python | Section 1: small unrestricted benchmark minima $m_2(3), \dots, m_2(8)$ (and $m_2(9) = 6$ with `--nine`); Section 2 finite deadline checks ($560$ three-word binary sets at deadline $5$; binary $t = 2k$ strategic vs.\ passive minima for $k = 1, 2, 3$) |
| 6 | `verify_s2_all_k.cpp` | C++17 | Theorem 3.6 (even lengths) & Table 2: base cases ($k \in \{2, 3\}$), modulo-$840$ sweep ($k \le 860$), $m_{2,2}(11) = 8$, all-$96$ mixed-transient checks ($k \le 60$), and even-exception sanity checks (clock $k \in \{5, 7\}$, delayed-flip $k \in \{6, 9\}$) across all $256$ binary two-state transducers |
| 7 | `verify_s2_odd_all_k.cpp` | C++17 | Theorem 3.6 (odd lengths) & Table 2: base cases ($k \le 5$), modulo-$840$ sweep ($k \le 860$), boundary checks ($k \in \{6, 7\}$), analytic integer bounds ($k \le 50$), and $k \in \{5, \dots, 60\}$ finite sanity checks across all $256$ binary two-state transducers |
| 8 | `verify_dfes_and_transducers.cpp` | C++17 | Theorem 3.3(2): active-subgraph Fine--Wilf periodicity and exhaustive all-$k \ge 2$ steady-state closures across all $46{,}656$ $(3, 2)$- and $(2, 3)$-transducers |
| 9 | `independent_check.cpp` | C++17 | Section 1: standalone C++17 binary exclusions for $m_2(8) = 5$ and $m_2(9) = 6$ |
| 10 | `verify_finite_closures.cpp` | C++17 | Section 1: exact cold-start Aho--Corasick witnesses, $m_4(4) = 8$, and $m_2(10) = 7$ (omitted under `--fast` via `--skip-n10`) |

*Note:* Theorem 4.8 (Kraft--Rosenfeld mixed-length avoidance) is proved purely analytically and requires no computational verification.

## Individual Commands

Each script can also be executed directly from `verification/`:

```bash
python3 -B verify_steady_state_matching.py
python3 -B verify_biased_asymptotics_and_zimin.py
python3 -B verify_generalizations.py
python3 -B verify_barriers_and_duals.py
python3 -B check_extrema.py

c++ -O3 -std=c++17 verify_s2_all_k.cpp -o /tmp/verify_s2_all_k && /tmp/verify_s2_all_k && rm -f /tmp/verify_s2_all_k
c++ -O3 -std=c++17 verify_s2_odd_all_k.cpp -o /tmp/verify_s2_odd_all_k && /tmp/verify_s2_odd_all_k && rm -f /tmp/verify_s2_odd_all_k
c++ -O3 -std=c++17 verify_dfes_and_transducers.cpp -o /tmp/verify_dfes_and_transducers && /tmp/verify_dfes_and_transducers && rm -f /tmp/verify_dfes_and_transducers
c++ -O3 -std=c++17 independent_check.cpp -o /tmp/independent_check && /tmp/independent_check && rm -f /tmp/independent_check
c++ -O3 -std=c++17 -pthread verify_finite_closures.cpp -o /tmp/verify_finite_closures && /tmp/verify_finite_closures --skip-n10 && rm -f /tmp/verify_finite_closures
```
