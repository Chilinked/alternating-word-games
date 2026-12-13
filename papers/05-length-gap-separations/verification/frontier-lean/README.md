# `FrontierLean` — Lean 4.36.0 Formalization

Lean `4.36.0` + Mathlib `v4.36.0` (`autoImplicit = false`) formalization of core structural, game-theoretic, Fine--Wilf, and exact certificate results from `../../paper.tex` (Sections 1--4 and Appendix A).

## Modules and Line Counts

| File | Lines | Scope (`paper.tex` reference) |
| --- | ---: | --- |
| `FrontierLean.lean` | 9 | Root import bundle (9 submodules) |
| `FrontierLean/Basic.lean` | 80 | Words, periods (`HasPeriod`), greedy packing (`Occ`, `IsPacking`, `greedyStarts`), `nu`, `F` |
| `FrontierLean/Greedy.lean` | 384 | Greedy optimality (`nu_eq_sSup`), cover, single-step recurrence (`nu_append_singleton`), `nu_defect` |
| `FrontierLean/FineWilf.lean` | 80 | Fine--Wilf GCD theorem (`HasPeriod.gcd`, `per_dvd_of_hasPeriod'`) |
| `FrontierLean/Capacity.lean` | 406 | Capacities `C`, `H`, `Gh`, `nmax`, universal pigeonhole bounds (`le_F_of_length`, `goal_of_nmax_le_length`) |
| `FrontierLean/Game.lean` | 187 | Two-player move tree, `Strategy`, `play`, Zermelo--Kuhn determinacy (`Game.determined`) |
| `FrontierLean/CapacityBounds.lean` | 983 | Lemma 2.1 (`lem:capacities`): `C(2,2)=6`, `C(2,3)=14`, `Gh(1,2,2)=10`, `Gh(1,2,3)=20`, monotonicity/defect bounds, `C_mono_right`, `C_le_two_mul_pow` (`2 ≤ q`), `H_le_two_mul_pow` |
| `FrontierLean/FineWilfSplit.lean` | 456 | Lemma 3.1 (`lem:fw-checkpoint`) Parts 1--3: `fw_high_period`, `fw_tail_at_most_one`, `fw_low_period_no_break`, `fw_low_period_break` (retaining both congruence and upper cap) |
| `FrontierLean/Race.lean` | 1,585 | Section 1.1, Proposition 2.3 (`prop:dominance`), Theorem 2.4 (`thm:scalar`), Theorem 2.5 (`thm:symmetries`), Eq. (2.7) (`eq:prefix-mono`): minimal `stopPly`, `A_cut`/`s_cut`/`W_cut`/`V_val`, simultaneous optimality, quota dominance, equal-length exactness, starter shift, finite role duality, prefix monotonicity, linear bounds, `ENNReal` `ugamma`/`ogamma` positivity/finiteness/reciprocity |
| `FrontierLean/Certificate214.lean` | 1,283 | Lemma 2.2(2) (`lem:greedy`), Definition 3.2(1) (`def:certificates`), Table 3 (`tab:214-potentials`), Theorem 4.12(1) (`thm:exact-214`): online scorer `spRun_nu`, analytical `ReachInv`, kernel `by decide` over all 16 binary targets / 1,488 transitions (`starACheck214_eq_true`, `transitionCount214_eq`), semantic lift `cert214_valid`, complement-reply upper bounds `exact_214_upper_A`/`B` & `(2,1,3)` corollaries |
| **Total** | **5,453** | |

## Paper-to-Lean Mapping

### Core Foundation (35 declarations)
- `Basic.lean`, `Greedy.lean`: `hasPeriod_length`, `nu_isPacking`, `greedy_cover`, `packing_length_le_nu`, `nu_eq_sSup`, `greedyStarts_append_singleton`, `nu_append_singleton`, `nu_defect`.
- `FineWilf.lean`: `hasPeriod_iff_list`, `HasPeriod.gcd`, `per_pos`, `hasPeriod_per`, `per_le_of_hasPeriod`, `per_le_length`, `per_dvd_of_hasPeriod`, `per_dvd_of_hasPeriod'`.
- `Capacity.lean`: `Occ.hasPeriod_sub`, `Occ.per_le_sub`, `occCount_le_capTerm_mul_nu`, `occCount_le_length_mul_nu`, `sum_occCount`, `sum_occCount'`, `length_le_C_mul_F`, `le_F_of_length`, `pow_le_C`, `C_le`, `C_one`, `occCount_le_guarded`, `exists_guardedPacking_of_length`, `Gh_one_left`, `H_le`, `min_H_le_nmax`, `goal_of_minH_le_length`, `goal_of_nmax_le_length`.
- `Game.lean`: `Game.determined`.

### Extended Formalization (`CapacityBounds`, `FineWilfSplit`, `Race`, `Certificate214`, 136 declarations)
- **Capacity values, monotonicity, and `2q^k` bound** (`CapacityBounds.lean`, Lemma 2.1):
  - Exact periods & small capacities: `per_pair`, `per_triple`, `C_two_two`, `C_two_three`, `Gh_one_two_two`, `Gh_one_two_three`.
  - Prefix/suffix/cons/append/length bounds: `nu_le_of_prefix`, `nu_le_of_suffix`, `nu_cons_le`, `F_nil`, `nu_mul_length_le`, `F_mul_length_le`, `F_le_length`, `F_le_of_prefix`, `F_le_of_suffix`, `F_cons_le`, `F_append_le`, `F_mono_length`.
  - Capacity monotonicity & sharp bound: `C_mono_left`, `C_mono_right` (`2 ≤ q → 1 ≤ k`), `Gh_mono_left`, `H_mono_r`, `H_add`, `C_le_two_mul_pow` (`2 ≤ q → 1 ≤ k`; sharp at `q = 1` since `C(1,3) = 3 > 2·1³`), `H_le_two_mul_pow`.
- **Fine--Wilf checkpoint decomposition** (`FineWilfSplit.lean`, Lemma 3.1):
  - `fw_high_period`, `fw_tail_at_most_one`, `fw_low_period_no_break`, and `fw_low_period_break` (establishing both congruence `B_k ≡ t_k + j [MOD p]` and upper bound `B_k ≤ T_k^{lim}`).
- **First-completion race, scalar reduction, symmetries, and asymptotics** (`Race.lean`, Section 1.1, Proposition 2.3, Theorems 2.4--2.5, Eq. (2.7); holds uniformly for `1 ≤ q`):
  - Exact `Nat.find` stopping plies & outcomes: `stopA`, `stopB`, `stopPly`, `raceOutcome`, `AForceSoleWin`, `AForceNonLoss`, `BForceSoleWin`, `A_cut`, `s_cut`, `W_cut`.
  - `scalar_reduction` and specialization `V_val`, `A_cut_eq_V_div_two`, `s_cut_eq_V_add_one_div_two`, `V_val_eq_A_add_s`, `W_sub_A_mem`, `exists_simultaneous_optimal`.
  - `dominance_mono`, `A_cut_mono_b`, `s_cut_mono_b`, `equal_length_exact`, `starter_shift`, `role_duality_A`, `role_duality_s`, `prefix_monotonicity`, `A_cut_ge_linear`, `s_cut_le_linear`.
  - Asymptotics in `ENNReal`: `ugamma`, `ogamma`, `ugamma_starter_indep`, `ogamma_starter_indep`, `ugamma_eq_s_cut`, `ugamma_eq_W_cut`, `ogamma_eq_s_cut`, `ogamma_eq_W_cut`, `ugamma_pos`, `ogamma_lt_top`, `gamma_equal_length`, `ugamma_prefix_mono`, `ogamma_prefix_mono`, `ugamma_reciprocity`, `ogamma_reciprocity`.
- **Online scorer, Table 3 certificate, and `(2,1,4)` upper bound** (`Certificate214.lean`, Lemma 2.2(2), Definition 3.2(1), Table 3, Theorem 4.12(1)):
  - `SPState`, `spInit`, `spStep`, `spRun`, `spRun_nu` (exact counter equivalence with `nu`).
  - `ReachInv`, `reachInv_init`, `reachInv_step`, `spRun_reachInv`.
  - Kernel-reduced `by decide` certificate verification via bounded `allBelow` loops: `starACheck214_eq_true` and `transitionCount214_eq` (`= 1488`), both with zero axioms (`[]`) and zero `native_decide`.
  - Semantic soundness bridge `cert214_valid` lifting the cleared integer check to exact rational `ℚ` `(\star_{\mathrm{A}})` inequalities (`α₀ = 4`) on all reachable `S_P(2,1,4)` transitions.
  - Deterministic complement-reply upper bounds: `compExpand`, `compReply`, `exact_214_upper_A` (`W_cut 2 1 4 b .A ≤ 4 * b - 1`), `exact_214_upper_B` (`W_cut 2 1 4 b .B ≤ 4 * b`), and prefix-monotonicity corollaries `exact_213_upper_A`, `exact_213_upper_B`.

## Building & Scope Boundaries

- **Build:** Run `lake build` inside `verification/frontier-lean/` using Lean `4.36.0` (`lean-toolchain`).
- **Source hygiene:** `grep -rnE "sorry|admit|axiom|native_decide" FrontierLean.lean FrontierLean/` returns `0` matches.
- **Axiom profile:** All `171` public declarations (`35` core + `136` extended) use only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`, or `[]` for pure kernel-reduced `Certificate214` decidability lemmas).
- **Out-of-scope / future work:** The probabilistic martingale lifts (Theorems 3.3 and 3.4) and Proposition 3.5, together with the infinite-family asymptotic theorems of Section 4, are established by analytical proof in `../../paper.tex`; finite-state certificates such as Lemma 4.1(2), Table 4, and Proposition 4.17 are checked in exact Python/C++ arithmetic rather than Lean.
