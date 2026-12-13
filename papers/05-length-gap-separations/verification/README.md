# Verification Suite

This directory provides deterministic, clean-room verification scripts, exact rational JSON certificates, and the Lean 4.36.0 formalization (`FrontierLean`) for *Length-gap separations and the stopped supermartingale lift in alternating pattern races* (`../paper.tex`).

All final certificate checks execute in exact integer or rational (`fractions.Fraction`) arithmetic with zero floating-point certificate acceptance.

## Levels of Evidence

1. **Machine-checked Lean 4.36.0 proofs (`frontier-lean/`):** Formally proves the core definitions and structural foundations (`Basic.lean`, `Greedy.lean`, `FineWilf.lean`, `Capacity.lean`, `Game.lean`, `CapacityBounds.lean`, `FineWilfSplit.lean`, `Race.lean`, `Certificate214.lean`): **Lemma 2.1**, **Lemma 2.2(1)--(3)**, **Proposition 2.3**, **Theorem 2.4**, **Theorem 2.5**, **Eq. (2.7)**, **Lemma 3.1(1)--(3)**, **Table 3** (`(2,1,4)` certificate across all `1,488` transitions), and **Theorem 4.12(1)** (complement-reply upper bounds and `(2,1,3)` corollaries).
2. **Exact rational and integer Python/C++ verification (this folder):** Deterministically checks finite-state certificates, exact minimax trees, and small-parameter combinatorial identities (Example 2.6, Table 3, Table 4, the four Proposition 4.17 JSON certificates in `certs/`, Lemma 4.1(2) on $S(2,2,5)$, finite-case transitions of Theorem 4.16, and small-parameter checks of Lemmas 4.8--4.9 and Theorem 4.14).
3. **Analytical proofs (in `../paper.tex`):** The general probabilistic martingale lifts (**Theorems 3.3 and 3.4** and **Proposition 3.5**) and all infinite-family asymptotic theorems in Section 4 are established by mathematical proof; finite scripts cannot establish general martingale or all-parameter asymptotic theorems and check only the finite-state certificates and finite witnesses invoked by those proofs.
4. **Shared multi-paper scripts and automatic companion skips:** `verify_allq_and_parity.py`, `verify_new_theorems.py`, `verify_generalized_theorems.py`, and `verify_original_frontiers.py` are shared with the companion consecutive-length preprint (*Consecutive-length separations and finite-state strategy barriers in alternating pattern races*). Specifically:
   - In `verify_allq_and_parity.py`, Suite 2 checks two $\mathrm{B}$-side $(2,2,3)$ JSON certificates belonging to the companion consecutive-length paper (`cert_223_B_141_250.json` and `cert_223_B_9_16.json`) and automatically prints `[SKIP]` for both when this directory is run in isolation (while Suites 3 and 4 verify Theorem 4.16 and all four Proposition 4.17 certificates in `certs/` in full).
   - In `verify_new_theorems.py`, besides verifying Theorem 4.12 and Theorem 4.14, two self-contained companion consecutive-length checks (`(2,2,3) >= 8/7` and copy-end stationary rates) also run without external files.
   - In `verify_generalized_theorems.py` and `verify_original_frontiers.py`, optional gap-1 JSON certificates belonging exclusively to the companion paper are likewise cleanly skipped when absent from `certs/`.

## Script Inventory and Theorem Mapping

| File | Runtime dependencies | Verified results in `../paper.tex` |
| --- | --- | --- |
| `check_literal_race.cpp` | C++17 compiler (`c++`) | **Example 2.6** (exact binary $(5,2)$ vs. $(3,4)$ deadlines $20$ for $\mathrm{A}$-starts and $19$ for $\mathrm{B}$-starts, and sharpness at $19$ / $18$) and $(2,1,3)$ $b=1$ scalar roots $V_{\mathrm{A}} = 3, V_{\mathrm{B}} = 4$. |
| `verify_new_theorems.py` | Python 3 stdlib only (zero floats) | **Theorem 4.12** (Table 3 closed-form potentials for $(2,1,4)=4$ across all $1{,}488$ transitions + small-$b$ complement-reply replay) and **Theorem 4.14** (exhaustive small-$(q,m,g)$ parity-matched upper bound checks), plus two self-contained companion gap-1 checks. |
| `verify_allq_and_parity.py` | Python 3 stdlib only (zero floats) | **Theorem 4.16** (Suite 3: age-free telescoping potential across $984{,}312$ unpruned transitions for $(q,2k) \in \{(2,4),(3,4),(4,4),(5,4),(2,6),(3,6)\}$) and **Proposition 4.17** (Suite 4: exact rational verification of all four JSON certificates in `certs/`, exact $b_0$ thresholds where Eq. (3.2) first holds at $a=1$, and Hoeffding-secant $O(1)$ constants $C_{\mathrm{HS}}^{\mathrm{A}}$); automatically skips two companion $\mathrm{B}$-side $(2,2,3)$ JSON certificates in Suite 2 when run in isolation. |
| `verify_generalized_theorems.py` | Python 3 + `numpy`, `scipy` | **Lemma 2.1** ($G(2,1..6)$ and closed-form capacity bounds), **Lemma 4.1(2)** ($(2,2,5)$ at $\alpha_0 = \frac{9}{4}$ on $1{,}299$-state $S(2,2,5)$: $166{,}272$ exact rational checks after HiGHS LP generation), **Lemma 4.3(3)--(4)** (binary $p=1$ and $p=2$ break-at-$j=2$ potentials), **Lemma 4.2 / Lemma 4.6** geometric sums, and **Lemma 4.4(2)** (dyadic Fine--Wilf border capacity $B(m,g)$). |
| `verify_original_frontiers.py` | Python 3 + `numpy`, `scipy` | **Theorem 4.7** ($(p=1,j=2)$ exact rational potential and symbolic $\mathbb{Q}(q)$ dominance), **Lemmas 4.8--4.9** (Prefix-Extension Non-Firing Lemma for $m=4..12$, BFS reachable ages, exact rational $q_1$ and $p=2$ minimax DPs, and $\mathcal{G}_m$ potentials for $m=4..10$), and **Theorem 4.14** ($K_0(q,g)$ border counting and small-tree checks). |
| `certs/` | Used by `verify_allq_and_parity.py` | Exact rational JSON certificates for **Proposition 4.17** (Table 5): `cert_213_A_3.json`, `cert_313_A_327_100.json`, `cert_314_A_5.json`, `cert_414_A_20_3.json`. |
| `frontier-lean/` | Lean `4.36.0` + Mathlib `v4.36.0` | Machine-checked formalization of **Lemma 2.1**, **Lemma 2.2(1)--(3)**, **Proposition 2.3**, **Theorem 2.4**, **Theorem 2.5**, **Eq. (2.7)**, **Lemma 3.1**, **Table 3**, and **Theorem 4.12(1)**. |

## Running the Verifiers

Run all commands from inside `verification/`:

### 1. Exact C++17 minimax check (Example 2.6)

```bash
c++ -O2 -std=c++17 check_literal_race.cpp -o check_literal_race
./check_literal_race 3 4
rm -f check_literal_race
```

Expected output:

```text
Verified 2 scalar roots and both standard-race deadlines.
```

### 2. Pure standard-library Python verifiers (zero external packages, zero floats)

```bash
python3 -B verify_new_theorems.py
python3 -B verify_allq_and_parity.py
```

Both scripts exit with code `0` and verify all four Proposition 4.17 certificates in `certs/`:

- `cert_213_A_3.json`: $(2,1,3)$, $\alpha_0 = 3$, $180$ transitions, $\delta_{\mathrm{A}} = 0$, $\operatorname{span}_{\mathrm{A}} = 2$, $W_{\mathrm{supp}}^{\mathrm{A}} = 5$, $b_0 = 37$.
- `cert_313_A_327_100.json`: $(3,1,3)$, $\alpha_0 = \frac{327}{100}$, $1{,}170$ transitions, $\delta_{\mathrm{A}} = \frac{667}{400{,}000}$, $b_0 = 130$, $C_{\mathrm{HS}}^{\mathrm{A}} = 5{,}056$.
- `cert_314_A_5.json`: $(3,1,4)$, $\alpha_0 = 5$, $10{,}080$ transitions, $\delta_{\mathrm{A}} = \frac{63{,}721}{10{,}000{,}000}$, $b_0 = 686$, $C_{\mathrm{HS}}^{\mathrm{A}} = 4{,}149$.
- `cert_414_A_20_3.json`: $(4,1,4)$, $\alpha_0 = \frac{20}{3}$, $40{,}800$ transitions, $\delta_{\mathrm{A}} = \frac{49}{62{,}500}$, $b_0 = 1{,}977$, $C_{\mathrm{HS}}^{\mathrm{A}} = 54{,}690$.

### 3. Extended Python verifiers (`numpy` and `scipy` required)

Install dependencies if needed (`pip install numpy scipy`), then run:

```bash
python3 -B verify_generalized_theorems.py
python3 -B verify_original_frontiers.py
```

### 4. Machine-checked Lean 4.36.0 formalization (`FrontierLean`)

See [`frontier-lean/README.md`](frontier-lean/README.md) for full details. With Lean `v4.36.0` (managed via `elan`) installed:

```bash
cd frontier-lean
lake build
```
