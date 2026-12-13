import FrontierLean.CapacityBounds
import FrontierLean.Game

/-!
# Alternating first-completion pattern race, scalar reduction, and symmetries

Paper: `paper.tex`, §1.1 (eq. `eq:gamma-def`),
§2.2 Proposition 2.3 (`prop:dominance`), Theorem 2.4 (`thm:scalar`),
Theorem 2.5 (`thm:symmetries`), and §2.3 eq. (`eq:prefix-mono`).

Notation mapping (`paper.tex` vs alternative `V_t(a,c;d)` notation):
* `V_val q m L b hm hL t` formalizes the paper's `V_t(q,m,L;b)` (Theorem 2.4, eq. `eq:vt-relations`),
  which also appears in older/abbreviated notation as `V_t(a,c;d)` with `(a, c, d) = (m, L, b)`.
* `A_cut q m L b hm hL t`, `s_cut q m L b hm hL t`, `W_cut q m L b hm hL t` formalize
  `A_b^t(q,m,L)`, `s_b^t(q,m,L)`, and `W_b^t(q,m,L) = s_b^t(q,m,L) + 1`.
* `ugamma` and `ogamma` formalize `underline{\gamma}(q,m,L)` and `overline{\gamma}(q,m,L)`
  in `ENNReal` (`ℝ≥0∞`).

Main results:
* `altTurn`, `Outcome`, `stopA`, `stopB`, `stopPly`, `raceOutcome` :
  true first-completion stopping race (terminated at minimal `stopPly`, not fixed horizon);
* `scalar_reduction` : abstract finite-horizon monotone step-≤1 move-tree reduction
  (Theorem 2.4, both cutoff identities and simultaneous optimal strategy pair);
* `A_cut_eq_V_div_two`, `s_cut_eq_V_add_one_div_two`, `V_val_eq_A_add_s`, `W_sub_A_mem`,
  `exists_simultaneous_optimal` : Theorem 2.4 specialized to `(q,m,L;b)`;
* `dominance_mono`, `equal_length_exact` : Proposition 2.3;
* `starter_shift`, `role_duality_A`, `role_duality_s` : Theorem 2.5;
* `prefix_monotonicity`, `A_cut_ge_linear`, `s_cut_le_linear` : eq. `eq:prefix-mono` & linear bounds;
* `ugamma_starter_indep`, `ogamma_starter_indep`, `ugamma_pos`, `ogamma_lt_top`,
  `gamma_equal_length`, `ugamma_prefix_mono`, `ogamma_prefix_mono`,
  `ugamma_reciprocity`, `ogamma_reciprocity` : asymptotic quota ratios & reciprocity.
-/

open Filter

namespace Frontier

/-! ### Alternating turn schedule and outcome -/

/-- Alternating turn schedule starting with `t` at ply `0`. -/
def altTurn (t : Player) (n : ℕ) : Player :=
  if n % 2 = 0 then t else t.swap

@[simp] lemma altTurn_zero (t : Player) : altTurn t 0 = t := rfl

lemma altTurn_succ (t : Player) (n : ℕ) : altTurn t (n + 1) = altTurn t.swap n := by
  unfold altTurn
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) % 2 = 1 := by omega
    have h2 : (k + k) % 2 = 0 := by omega
    simp [h1, h2]
  · have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    simp [h1, h2]

/-- Outcome of a first-completion race. -/
inductive Outcome
  | AWin
  | Draw
  | BWin
  deriving DecidableEq, Repr

/-! ### Step-≤1 helper for `F` on singleton append -/

lemma F_append_singleton_le {q k : ℕ} (hk : 1 ≤ k) (s : List (Fin q)) (x : Fin q) :
    F k s ≤ F k (s ++ [x]) ∧ F k (s ++ [x]) ≤ F k s + 1 := by
  refine ⟨F_le_of_prefix (List.prefix_append _ _), ?_⟩
  unfold F
  apply Finset.sup_le
  intro f _
  have h1 := nu_append_singleton (List.ofFn f) s x (ofFn_ne_nil hk f)
  have h2 := nu_le_F f s
  unfold F at h2
  split_ifs at h1 <;> omega

/-! ### First-completion stopping times and race outcome -/

lemma stopA_exists {q m a : ℕ} (hm : 1 ≤ m) (σA σB : Game.Strategy (Fin q)) (t : Player) :
    ∃ n, a ≤ F m (Game.play (altTurn t) σA σB n) :=
  ⟨H q m a, le_F_of_length hm (by simp)⟩

lemma stopB_exists {q L b : ℕ} (hL : 1 ≤ L) (σA σB : Game.Strategy (Fin q)) (t : Player) :
    ∃ n, b ≤ F L (Game.play (altTurn t) σA σB n) :=
  ⟨H q L b, le_F_of_length hL (by simp)⟩

lemma stopPly_exists {q m L a b : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (σA σB : Game.Strategy (Fin q)) (t : Player) :
    ∃ n, a ≤ F m (Game.play (altTurn t) σA σB n) ∨ b ≤ F L (Game.play (altTurn t) σA σB n) :=
  ⟨nmax q m L a b, goal_of_nmax_le_length hm hL (by simp)⟩

/-- First ply at which `A` reaches quota `a` for length `m`. -/
noncomputable def stopA (q m a : ℕ) (hm : 1 ≤ m) (σA σB : Game.Strategy (Fin q)) (t : Player) : ℕ :=
  Nat.find (stopA_exists (q := q) (m := m) (a := a) hm σA σB t)

/-- First ply at which `B` reaches quota `b` for length `L`. -/
noncomputable def stopB (q L b : ℕ) (hL : 1 ≤ L) (σA σB : Game.Strategy (Fin q)) (t : Player) : ℕ :=
  Nat.find (stopB_exists (q := q) (L := L) (b := b) hL σA σB t)

/-- First ply at which either player reaches their quota. -/
noncomputable def stopPly (q m L a b : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (σA σB : Game.Strategy (Fin q)) (t : Player) : ℕ :=
  Nat.find (stopPly_exists (q := q) (m := m) (L := L) (a := a) (b := b) hm hL σA σB t)

/-- Outcome of the first-completion race `(q,m,L;a,b;t)` under strategies `(σA, σB)`. -/
noncomputable def raceOutcome (q m L a b : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (σA σB : Game.Strategy (Fin q)) (t : Player) : Outcome :=
  let s := Game.play (altTurn t) σA σB (stopPly q m L a b hm hL σA σB t)
  if a ≤ F m s ∧ b ≤ F L s then .Draw
  else if a ≤ F m s then .AWin
  else .BWin

lemma stopA_le_H {q m a : ℕ} (hm : 1 ≤ m) (σA σB : Game.Strategy (Fin q)) (t : Player) :
    stopA q m a hm σA σB t ≤ H q m a := by
  unfold stopA
  exact Nat.find_min' _ (le_F_of_length hm (by simp))

lemma stopB_le_H {q L b : ℕ} (hL : 1 ≤ L) (σA σB : Game.Strategy (Fin q)) (t : Player) :
    stopB q L b hL σA σB t ≤ H q L b := by
  unfold stopB
  exact Nat.find_min' _ (le_F_of_length hL (by simp))

lemma stopPly_le_nmax {q m L a b : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (σA σB : Game.Strategy (Fin q)) (t : Player) :
    stopPly q m L a b hm hL σA σB t ≤ nmax q m L a b := by
  unfold stopPly
  exact Nat.find_min' _ (goal_of_nmax_le_length hm hL (by simp))

lemma stopA_pos {q m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (σA σB : Game.Strategy (Fin q)) (t : Player) :
    0 < stopA q m a hm σA σB t := by
  by_contra h0
  have heq : stopA q m a hm σA σB t = 0 := by omega
  have hspec := Nat.find_spec (stopA_exists (q := q) (m := m) (a := a) hm σA σB t)
  change a ≤ F m (Game.play (altTurn t) σA σB (stopA q m a hm σA σB t)) at hspec
  rw [heq] at hspec
  simp [Game.play, F_nil] at hspec
  omega

lemma stopB_pos {q L b : ℕ} (hL : 1 ≤ L) (hb : 1 ≤ b) (σA σB : Game.Strategy (Fin q)) (t : Player) :
    0 < stopB q L b hL σA σB t := by
  by_contra h0
  have heq : stopB q L b hL σA σB t = 0 := by omega
  have hspec := Nat.find_spec (stopB_exists (q := q) (L := L) (b := b) hL σA σB t)
  change b ≤ F L (Game.play (altTurn t) σA σB (stopB q L b hL σA σB t)) at hspec
  rw [heq] at hspec
  simp [Game.play, F_nil] at hspec
  omega

lemma F_play_mono {q k : ℕ} (σA σB : Game.Strategy (Fin q)) (t : Player) {m n : ℕ} (h : m ≤ n) :
    F k (Game.play (altTurn t) σA σB m) ≤ F k (Game.play (altTurn t) σA σB n) :=
  F_le_of_prefix (Game.run_prefix_run (altTurn t) σA σB [] h)

lemma stopA_le_iff {q m a : ℕ} (hm : 1 ≤ m) (σA σB : Game.Strategy (Fin q)) (t : Player) (n : ℕ) :
    stopA q m a hm σA σB t ≤ n ↔ a ≤ F m (Game.play (altTurn t) σA σB n) := by
  unfold stopA
  constructor
  · intro h
    exact (Nat.find_spec (stopA_exists (q := q) (m := m) (a := a) hm σA σB t)).trans
      (F_play_mono σA σB t h)
  · intro h
    exact Nat.find_min' _ h

lemma stopB_le_iff {q L b : ℕ} (hL : 1 ≤ L) (σA σB : Game.Strategy (Fin q)) (t : Player) (n : ℕ) :
    stopB q L b hL σA σB t ≤ n ↔ b ≤ F L (Game.play (altTurn t) σA σB n) := by
  unfold stopB
  constructor
  · intro h
    exact (Nat.find_spec (stopB_exists (q := q) (L := L) (b := b) hL σA σB t)).trans
      (F_play_mono σA σB t h)
  · intro h
    exact Nat.find_min' _ h

lemma stopPly_eq_min {q m L a b : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (σA σB : Game.Strategy (Fin q)) (t : Player) :
    stopPly q m L a b hm hL σA σB t = min (stopA q m a hm σA σB t) (stopB q L b hL σA σB t) := by
  apply le_antisymm
  · unfold stopPly
    apply Nat.find_min'
    rcases le_total (stopA q m a hm σA σB t) (stopB q L b hL σA σB t) with h | h
    · rw [min_eq_left h]; left; exact (stopA_le_iff hm σA σB t _).mp le_rfl
    · rw [min_eq_right h]; right; exact (stopB_le_iff hL σA σB t _).mp le_rfl
  · have hspec := Nat.find_spec (stopPly_exists (q := q) (m := m) (L := L) (a := a) (b := b) hm hL σA σB t)
    change a ≤ F m (Game.play (altTurn t) σA σB (stopPly q m L a b hm hL σA σB t)) ∨
      b ≤ F L (Game.play (altTurn t) σA σB (stopPly q m L a b hm hL σA σB t)) at hspec
    rcases hspec with hA | hB
    · exact min_le_of_left_le ((stopA_le_iff hm σA σB t _).mpr hA)
    · exact min_le_of_right_le ((stopB_le_iff hL σA σB t _).mpr hB)

lemma raceOutcome_AWin_iff {q m L a b : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (σA σB : Game.Strategy (Fin q)) (t : Player) :
    raceOutcome q m L a b hm hL σA σB t = .AWin ↔
      stopA q m a hm σA σB t < stopB q L b hL σA σB t := by
  unfold raceOutcome
  rw [stopPly_eq_min]
  dsimp only
  simp only [← stopA_le_iff hm σA σB t, ← stopB_le_iff hL σA σB t]
  split_ifs with h1 h2 <;> simp <;> omega

lemma raceOutcome_Draw_iff {q m L a b : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (σA σB : Game.Strategy (Fin q)) (t : Player) :
    raceOutcome q m L a b hm hL σA σB t = .Draw ↔
      stopA q m a hm σA σB t = stopB q L b hL σA σB t := by
  unfold raceOutcome
  rw [stopPly_eq_min]
  dsimp only
  simp only [← stopA_le_iff hm σA σB t, ← stopB_le_iff hL σA σB t]
  split_ifs with h1 h2 <;> simp <;> omega

lemma raceOutcome_BWin_iff {q m L a b : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (σA σB : Game.Strategy (Fin q)) (t : Player) :
    raceOutcome q m L a b hm hL σA σB t = .BWin ↔
      stopB q L b hL σA σB t < stopA q m a hm σA σB t := by
  unfold raceOutcome
  rw [stopPly_eq_min]
  dsimp only
  simp only [← stopA_le_iff hm σA σB t, ← stopB_le_iff hL σA σB t]
  split_ifs with h1 h2 <;> simp <;> omega

lemma raceOutcome_ne_BWin_iff {q m L a b : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (σA σB : Game.Strategy (Fin q)) (t : Player) :
    raceOutcome q m L a b hm hL σA σB t ≠ .BWin ↔
      stopA q m a hm σA σB t ≤ stopB q L b hL σA σB t := by
  rw [ne_eq, raceOutcome_BWin_iff]; omega

/-! ### Winning predicates and cutoffs `A_cut`, `s_cut`, `W_cut` -/

def AForceSoleWin (q m L a b : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) : Prop :=
  ∃ σA : Game.Strategy (Fin q), ∀ σB, raceOutcome q m L a b hm hL σA σB t = .AWin

def AForceNonLoss (q m L a b : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) : Prop :=
  ∃ σA : Game.Strategy (Fin q), ∀ σB, raceOutcome q m L a b hm hL σA σB t ≠ .BWin

def BForceSoleWin (q m L a b : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) : Prop :=
  ∃ σB : Game.Strategy (Fin q), ∀ σA, raceOutcome q m L a b hm hL σA σB t = .BWin

noncomputable def A_cut (q m L b : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) : ℕ :=
  sSup {a : ℕ | 1 ≤ a ∧ AForceSoleWin q m L a b hm hL t}

noncomputable def s_cut (q m L b : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) : ℕ :=
  sSup {a : ℕ | 1 ≤ a ∧ AForceNonLoss q m L a b hm hL t}

noncomputable def W_cut (q m L b : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) : ℕ :=
  s_cut q m L b hm hL t + 1

private lemma play_take_stopB {q L b : ℕ} (hL : 1 ≤ L) (σA σB : Game.Strategy (Fin q))
    (t : Player) {N : ℕ} (hN : H q L b ≤ N) :
    (Game.play (altTurn t) σA σB N).take (stopB q L b hL σA σB t) =
      Game.play (altTurn t) σA σB (stopB q L b hL σA σB t) :=
  Game.play_take (altTurn t) σA σB ((stopB_le_H hL σA σB t).trans hN)

lemma not_AForceNonLoss_iff {q m L a b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    ¬ AForceNonLoss q m L a b hm hL t ↔ BForceSoleWin q m L a b hm hL t := by
  classical
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let N := nmax q m L a b
  let W : List (Fin q) → Prop := fun s =>
    ∃ k ≤ N, a ≤ F m (s.take k) ∧ ∀ j < k, F L (s.take j) < b
  have hW_iff : ∀ σA σB,
      W (Game.play (altTurn t) σA σB N) ↔ raceOutcome q m L a b hm hL σA σB t ≠ .BWin := by
    intro σA σB
    rw [raceOutcome_ne_BWin_iff]
    let sa := stopA q m a hm σA σB t
    let sb := stopB q L b hL σA σB t
    constructor
    · rintro ⟨k, hkN, hkA, hkB⟩
      have hksa : sa ≤ k := by
        rw [stopA_le_iff]
        rwa [Game.play_take (altTurn t) σA σB hkN] at hkA
      have hksb : k ≤ sb := by
        by_contra hlt
        have h1 := hkB sb (by omega)
        have h2 := (stopB_le_iff hL σA σB t sb).mp le_rfl
        have hsb_le : sb ≤ N := by
          have : stopPly q m L a b hm hL σA σB t ≤ N := stopPly_le_nmax hm hL σA σB t
          rw [stopPly_eq_min] at this
          omega
        rw [Game.play_take (altTurn t) σA σB hsb_le] at h1
        omega
      exact hksa.trans hksb
    · intro hle
      have hsa_le : sa ≤ N := by
        have hply : stopPly q m L a b hm hL σA σB t ≤ N := stopPly_le_nmax hm hL σA σB t
        rw [stopPly_eq_min] at hply
        have : min sa sb = sa := min_eq_left hle
        exact this ▸ hply
      refine ⟨sa, hsa_le, ?_, ?_⟩
      · rw [Game.play_take (altTurn t) σA σB hsa_le]
        exact (stopA_le_iff hm σA σB t sa).mp le_rfl
      · intro j hj
        rw [Game.play_take (altTurn t) σA σB (by omega)]
        by_contra hge
        have : sb ≤ j := (stopB_le_iff hL σA σB t j).mpr (by omega)
        omega
  constructor
  · intro hnot
    rcases Game.determined (altTurn t) W N [] with ⟨σA, hσA⟩ | ⟨σB, hσB⟩
    · exact absurd ⟨σA, fun σB => (hW_iff σA σB).mp (hσA σB)⟩ hnot
    · refine ⟨σB, fun σA => ?_⟩
      by_contra hne
      exact hσB σA ((hW_iff σA σB).mpr hne)
  · rintro ⟨σB, hσB⟩ ⟨σA, hσA⟩
    exact hσA σB (hσB σA)

/-! ### Theorem 2.4: Abstract scalar reduction and specialization (`thm:scalar`) -/

section AbstractScalar

variable {α : Type*}

private noncomputable def treeStopB (turn : ℕ → Player) (QB : List α → Prop)
    (hN : ∃ N, ∀ s : List α, s.length = N → QB s)
    (σA σB : Game.Strategy α) : ℕ := by
  classical
  exact Nat.find (p := fun k => QB (Game.play turn σA σB k))
    ⟨hN.choose, hN.choose_spec _ (by simp)⟩

private lemma treeStopB_le {turn : ℕ → Player} {QB : List α → Prop} {N : ℕ}
    (hN : ∀ s : List α, s.length = N → QB s)
    (σA σB : Game.Strategy α) :
    treeStopB turn QB ⟨N, hN⟩ σA σB ≤ N := by
  classical
  unfold treeStopB
  exact Nat.find_min' _ (hN _ (by simp))

private lemma treeStopB_pos {turn : ℕ → Player} {QB : List α → Prop}
    (hQB0 : ¬ QB []) (hN : ∃ N, ∀ s : List α, s.length = N → QB s)
    (σA σB : Game.Strategy α) :
    0 < treeStopB turn QB hN σA σB := by
  classical
  by_contra h0
  have heq : treeStopB turn QB hN σA σB = 0 := by omega
  unfold treeStopB at heq
  have hspec := Nat.find_spec (p := fun k => QB (Game.play turn σA σB k))
    ⟨hN.choose, hN.choose_spec _ (by simp)⟩
  rw [heq] at hspec
  exact hQB0 hspec

private lemma treeStopB_le_iff {turn : ℕ → Player} {QB : List α → Prop}
    (hQB_mono : ∀ s x, QB s → QB (s ++ [x]))
    (hN : ∃ N, ∀ s : List α, s.length = N → QB s)
    (σA σB : Game.Strategy α) (k : ℕ) :
    treeStopB turn QB hN σA σB ≤ k ↔ QB (Game.play turn σA σB k) := by
  classical
  have hpref : ∀ {u v : List α}, u <+: v → QB u → QB v := by
    rintro u v ⟨t, rfl⟩ hu
    induction t using List.reverseRecOn with
    | nil => simpa using hu
    | append_singleton t x ih => rw [← List.append_assoc]; exact hQB_mono _ x ih
  unfold treeStopB
  constructor
  · intro h
    exact hpref (Game.run_prefix_run turn σA σB [] h)
      (Nat.find_spec (p := fun j => QB (Game.play turn σA σB j)) _)
  · intro h
    exact Nat.find_min' _ h

private noncomputable def treeS (turn : ℕ → Player) (score : List α → ℕ)
    (QB : List α → Prop) (hN : ∃ N, ∀ s : List α, s.length = N → QB s)
    (σA σB : Game.Strategy α) : ℕ :=
  score (Game.play turn σA σB (treeStopB turn QB hN σA σB - 1)) +
    score (Game.play turn σA σB (treeStopB turn QB hN σA σB))

/-- **Theorem 2.4 (Abstract all-quota scalar reduction)**: on any perfect-information
move tree with a monotone step-`≤ 1` score `score` (`score [] = 0`) and a prefix-monotone
inevitable opponent event `QB` (`¬ QB []`), a single integer `V` and a single strategy pair
`(σA*, σB*)` simultaneously govern all own quotas `a ≥ 1`. -/
theorem scalar_reduction [Nonempty α]
    (turn : ℕ → Player)
    (score : List α → ℕ)
    (hscore0 : score [] = 0)
    (hscore_step : ∀ s x, score s ≤ score (s ++ [x]) ∧ score (s ++ [x]) ≤ score s + 1)
    (QB : List α → Prop)
    (hQB0 : ¬ QB [])
    (hQB_mono : ∀ s x, QB s → QB (s ++ [x]))
    (N : ℕ)
    (hN : ∀ s : List α, s.length = N → QB s) :
    ∃ (V : ℕ) (σAstar σBstar : Game.Strategy α),
      (∀ σA σB, V ≤ treeS turn score QB ⟨N, hN⟩ σAstar σB ∧
        treeS turn score QB ⟨N, hN⟩ σA σBstar ≤ V) ∧
      ∀ a : ℕ, 1 ≤ a →
        ((∃ σA, ∀ σB, a ≤ score (Game.play turn σA σB (treeStopB turn QB ⟨N, hN⟩ σA σB - 1))) ↔
          a ≤ V / 2) ∧
        (a ≤ V / 2 → ∀ σB, a ≤ score (Game.play turn σAstar σB (treeStopB turn QB ⟨N, hN⟩ σAstar σB - 1))) ∧
        (V / 2 < a → ∀ σA, score (Game.play turn σA σBstar (treeStopB turn QB ⟨N, hN⟩ σA σBstar - 1)) < a) ∧
        ((∃ σA, ∀ σB, a ≤ score (Game.play turn σA σB (treeStopB turn QB ⟨N, hN⟩ σA σB))) ↔
          a ≤ (V + 1) / 2) ∧
        (a ≤ (V + 1) / 2 → ∀ σB, a ≤ score (Game.play turn σAstar σB (treeStopB turn QB ⟨N, hN⟩ σAstar σB))) ∧
        ((V + 1) / 2 < a → ∀ σA, score (Game.play turn σA σBstar (treeStopB turn QB ⟨N, hN⟩ σA σBstar)) < a) := by
  classical
  have hscore_le : ∀ s : List α, score s ≤ s.length := by
    intro s
    induction s using List.reverseRecOn with
    | nil => simp [hscore0]
    | append_singleton s x ih =>
      have := (hscore_step s x).2
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  have hsb_le : ∀ σA σB, treeStopB turn QB ⟨N, hN⟩ σA σB ≤ N := fun σA σB =>
    Nat.find_min' _ (hN _ (by simp))
  have hS_le : ∀ σA σB, treeS turn score QB ⟨N, hN⟩ σA σB ≤ 2 * N := by
    intro σA σB
    unfold treeS
    set sb := treeStopB turn QB ⟨N, hN⟩ σA σB
    have h1 := hscore_le (Game.play turn σA σB (sb - 1))
    have h2 := hscore_le (Game.play turn σA σB sb)
    simp only [Game.length_play] at h1 h2
    have h3 : sb ≤ N := hsb_le σA σB
    omega
  let Kset : Set ℕ := {v : ℕ | ∃ σA, ∀ σB, v ≤ treeS turn score QB ⟨N, hN⟩ σA σB}
  have hK0 : 0 ∈ Kset := ⟨fun _ => Classical.arbitrary α, fun _ => Nat.zero_le _⟩
  have hK_bdd : BddAbove Kset := ⟨2 * N, fun v ⟨σA, hσA⟩ =>
    (hσA (fun _ => Classical.arbitrary α)).trans (hS_le σA _)⟩
  let V := sSup Kset
  have hV_mem : V ∈ Kset := Nat.sSup_mem ⟨0, hK0⟩ hK_bdd
  obtain ⟨σAstar, hσAstar⟩ := hV_mem
  have hV_not : V + 1 ∉ Kset := fun h => by
    have := le_csSup hK_bdd h
    omega
  -- Express `V + 1 ≤ treeS` as a horizon-`N` terminal word predicate
  let W : List α → Prop := fun s =>
    ∃ k ≤ N, QB (s.take k) ∧ (∀ j < k, ¬ QB (s.take j)) ∧
      V + 1 ≤ score (s.take (k - 1)) + score (s.take k)
  have hW_iff : ∀ σA σB,
      W (Game.play turn σA σB N) ↔ V + 1 ≤ treeS turn score QB ⟨N, hN⟩ σA σB := by
    intro σA σB
    let sb := treeStopB turn QB ⟨N, hN⟩ σA σB
    have hsbl : sb ≤ N := hsb_le σA σB
    constructor
    · rintro ⟨k, hkN, hkQ, hkmin, hkS⟩
      have hkeq : k = sb := by
        apply le_antisymm
        · by_contra hlt
          have h1 := hkmin sb (by omega)
          rw [Game.play_take turn σA σB hsbl] at h1
          exact h1 ((treeStopB_le_iff hQB_mono ⟨N, hN⟩ σA σB sb).mp le_rfl)
        · rw [treeStopB_le_iff hQB_mono ⟨N, hN⟩ σA σB]
          rwa [Game.play_take turn σA σB hkN] at hkQ
      subst hkeq
      unfold treeS
      rwa [Game.play_take turn σA σB (by omega), Game.play_take turn σA σB hsbl] at hkS
    · intro hS
      refine ⟨sb, hsbl, ?_, ?_, ?_⟩
      · rw [Game.play_take turn σA σB hsbl]
        exact (treeStopB_le_iff hQB_mono ⟨N, hN⟩ σA σB sb).mp le_rfl
      · intro j hj
        rw [Game.play_take turn σA σB (by omega)]
        rw [← treeStopB_le_iff hQB_mono ⟨N, hN⟩ σA σB]
        omega
      · unfold treeS at hS
        rwa [Game.play_take turn σA σB (by omega), Game.play_take turn σA σB hsbl]
  obtain ⟨σBstar, hσBstar⟩ : ∃ σBstar, ∀ σA, treeS turn score QB ⟨N, hN⟩ σA σBstar ≤ V := by
    rcases Game.determined turn W N [] with ⟨σA, hσA⟩ | ⟨σB, hσB⟩
    · exact absurd ⟨σA, fun σB => (hW_iff σA σB).mp (hσA σB)⟩ hV_not
    · refine ⟨σB, fun σA => ?_⟩
      have hnotW : ¬ W (Game.play turn σA σB N) := hσB σA
      rw [hW_iff] at hnotW
      omega
  have hstep_uv : ∀ σA σB,
      let sb := treeStopB turn QB ⟨N, hN⟩ σA σB
      let u := score (Game.play turn σA σB (sb - 1))
      let v := score (Game.play turn σA σB sb)
      u ≤ v ∧ v ≤ u + 1 := by
    intro σA σB
    have hpos := treeStopB_pos (turn := turn) hQB0 ⟨N, hN⟩ σA σB
    have heq : Game.play turn σA σB (treeStopB turn QB ⟨N, hN⟩ σA σB) =
        Game.play turn σA σB (treeStopB turn QB ⟨N, hN⟩ σA σB - 1) ++
          [Game.move turn σA σB (Game.play turn σA σB (treeStopB turn QB ⟨N, hN⟩ σA σB - 1))] := by
      conv_lhs => rw [show treeStopB turn QB ⟨N, hN⟩ σA σB =
        (treeStopB turn QB ⟨N, hN⟩ σA σB - 1) + 1 by omega, Game.play_succ]
    dsimp only
    rw [heq]
    exact hscore_step _ _
  refine ⟨V, σAstar, σBstar, fun σA σB => ⟨hσAstar σB, hσBstar σA⟩, ?_⟩
  intro a ha
  have hA1 : a ≤ V / 2 → ∀ σB,
      a ≤ score (Game.play turn σAstar σB (treeStopB turn QB ⟨N, hN⟩ σAstar σB - 1)) := by
    intro haV σB
    have hV := hσAstar σB
    have huv := hstep_uv σAstar σB
    dsimp only at huv
    unfold treeS at hV
    omega
  have hA2 : V / 2 < a → ∀ σA,
      score (Game.play turn σA σBstar (treeStopB turn QB ⟨N, hN⟩ σA σBstar - 1)) < a := by
    intro hVa σA
    have hV := hσBstar σA
    have huv := hstep_uv σA σBstar
    dsimp only at huv
    unfold treeS at hV
    omega
  have hS1 : a ≤ (V + 1) / 2 → ∀ σB,
      a ≤ score (Game.play turn σAstar σB (treeStopB turn QB ⟨N, hN⟩ σAstar σB)) := by
    intro haV σB
    have hV := hσAstar σB
    have huv := hstep_uv σAstar σB
    dsimp only at huv
    unfold treeS at hV
    omega
  have hS2 : (V + 1) / 2 < a → ∀ σA,
      score (Game.play turn σA σBstar (treeStopB turn QB ⟨N, hN⟩ σA σBstar)) < a := by
    intro hVa σA
    have hV := hσBstar σA
    have huv := hstep_uv σA σBstar
    dsimp only at huv
    unfold treeS at hV
    omega
  refine ⟨⟨?_, fun h => ⟨σAstar, hA1 h⟩⟩, hA1, hA2, ⟨?_, fun h => ⟨σAstar, hS1 h⟩⟩, hS1, hS2⟩
  · rintro ⟨σA, hσA⟩
    by_contra hgt
    have := hA2 (by omega) σA
    have := hσA σBstar
    omega
  · rintro ⟨σA, hσA⟩
    by_contra hgt
    have := hS2 (by omega) σA
    have := hσA σBstar
    omega

end AbstractScalar

  set_option linter.unusedVariables false in
/-- The scalar minimax value `V_t(q,m,L;b)` (Theorem 2.4, `eq:vt-relations`). -/
noncomputable def V_val (q m L b : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) : ℕ :=
  sSup {v : ℕ | ∃ σA : Game.Strategy (Fin q), ∀ σB,
    v ≤ F m (Game.play (altTurn t) σA σB (stopB q L b hL σA σB t - 1)) +
        F m (Game.play (altTurn t) σA σB (stopB q L b hL σA σB t))}

private lemma scalar_race_spec {q m L b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (hb : 1 ≤ b)
    (t : Player) :
    ∃ σAstar σBstar : Game.Strategy (Fin q),
      (∀ σA σB, V_val q m L b hm hL t ≤
          F m (Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t - 1)) +
          F m (Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t)) ∧
        F m (Game.play (altTurn t) σA σBstar (stopB q L b hL σA σBstar t - 1)) +
          F m (Game.play (altTurn t) σA σBstar (stopB q L b hL σA σBstar t)) ≤
          V_val q m L b hm hL t) ∧
      ∀ a : ℕ, 1 ≤ a →
        (AForceSoleWin q m L a b hm hL t ↔ a ≤ V_val q m L b hm hL t / 2) ∧
        (AForceNonLoss q m L a b hm hL t ↔ a ≤ (V_val q m L b hm hL t + 1) / 2) ∧
        (BForceSoleWin q m L a b hm hL t ↔ (V_val q m L b hm hL t + 1) / 2 < a) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let N := H q L b
  have hN : ∀ s : List (Fin q), s.length = N → b ≤ F L s := fun s hs =>
    le_F_of_length hL (by omega)
  have hQB0 : ¬ b ≤ F L ([] : List (Fin q)) := by rw [F_nil]; omega
  have hQB_mono : ∀ (s : List (Fin q)) (x : Fin q), b ≤ F L s → b ≤ F L (s ++ [x]) :=
    fun s x hs => hs.trans (F_le_of_prefix (List.prefix_append _ _))
  obtain ⟨V, σAstar, σBstar, hopt, hcut⟩ := scalar_reduction (altTurn t) (F m) F_nil
    (fun s x => F_append_singleton_le hm s x) (fun s => b ≤ F L s) hQB0 hQB_mono N hN
  have hstop_eq : ∀ σA σB, treeStopB (altTurn t) (fun s => b ≤ F L s) ⟨N, hN⟩ σA σB =
      stopB q L b hL σA σB t := by
    intro σA σB
    apply le_antisymm
    · rw [treeStopB_le_iff hQB_mono ⟨N, hN⟩ σA σB]
      exact (stopB_le_iff hL σA σB t _).mp le_rfl
    · rw [stopB_le_iff]
      exact (treeStopB_le_iff hQB_mono ⟨N, hN⟩ σA σB _).mp le_rfl
  dsimp only [treeS] at hopt
  simp_rw [hstop_eq] at hopt hcut
  have hV_eq : V = V_val q m L b hm hL t := by
    unfold V_val
    apply le_antisymm
    · apply le_csSup
      · refine ⟨2 * N, ?_⟩
        rintro v ⟨σA, hσA⟩
        have h1 := F_le_length hm (Game.play (altTurn t) σA (fun _ => ⟨0, hq⟩)
          (stopB q L b hL σA (fun _ => ⟨0, hq⟩) t - 1))
        have h2 := F_le_length hm (Game.play (altTurn t) σA (fun _ => ⟨0, hq⟩)
          (stopB q L b hL σA (fun _ => ⟨0, hq⟩) t))
        simp only [Game.length_play] at h1 h2
        have h3 := stopB_le_H (b := b) hL σA (fun _ => ⟨0, hq⟩) t
        have := hσA (fun _ => ⟨0, hq⟩)
        omega
      · exact ⟨σAstar, fun σB => (hopt σAstar σB).1⟩
    · apply csSup_le
      · exact ⟨0, fun _ => ⟨0, hq⟩, fun _ => Nat.zero_le _⟩
      · rintro v ⟨σA, hσA⟩
        exact (hσA σBstar).trans (hopt σA σBstar).2
  subst hV_eq
  refine ⟨σAstar, σBstar, hopt, ?_⟩
  intro a ha
  obtain ⟨hA, _, _, hS, _, _⟩ := hcut a ha
  have hA_iff : AForceSoleWin q m L a b hm hL t ↔
      ∃ σA, ∀ σB, a ≤ F m (Game.play (altTurn t) σA σB (stopB q L b hL σA σB t - 1)) := by
    constructor <;> rintro ⟨σA, hσA⟩ <;> refine ⟨σA, fun σB => ?_⟩
    · have := (raceOutcome_AWin_iff hm hL σA σB t).mp (hσA σB)
      have hpos := stopB_pos hL hb σA σB t
      exact (stopA_le_iff hm σA σB t _).mp (by omega)
    · rw [raceOutcome_AWin_iff]
      have h1 := (stopA_le_iff hm σA σB t _).mpr (hσA σB)
      have hpos := stopB_pos hL hb σA σB t
      omega
  have hS_iff : AForceNonLoss q m L a b hm hL t ↔
      ∃ σA, ∀ σB, a ≤ F m (Game.play (altTurn t) σA σB (stopB q L b hL σA σB t)) := by
    constructor <;> rintro ⟨σA, hσA⟩ <;> refine ⟨σA, fun σB => ?_⟩
    · have := (raceOutcome_ne_BWin_iff hm hL σA σB t).mp (hσA σB)
      exact (stopA_le_iff hm σA σB t _).mp this
    · rw [raceOutcome_ne_BWin_iff]
      exact (stopA_le_iff hm σA σB t _).mpr (hσA σB)
  have hB_iff : BForceSoleWin q m L a b hm hL t ↔ ¬ AForceNonLoss q m L a b hm hL t :=
    (not_AForceNonLoss_iff hq hm hL t).symm
  rw [hA_iff, hB_iff, hS_iff, hA, hS]
  exact ⟨Iff.rfl, Iff.rfl, by omega⟩

theorem A_cut_eq_V_div_two {q m L b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (hb : 1 ≤ b)
    (t : Player) :
    A_cut q m L b hm hL t = V_val q m L b hm hL t / 2 := by
  obtain ⟨_, _, _, hspec⟩ := scalar_race_spec hq hm hL hb t
  unfold A_cut
  rcases Nat.eq_zero_or_pos (V_val q m L b hm hL t / 2) with h0 | hpos
  · rw [h0]
    have hempty : {a : ℕ | 1 ≤ a ∧ AForceSoleWin q m L a b hm hL t} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro ha
      rw [(hspec a ha).1]
      omega
    simp [hempty]
  · apply le_antisymm
    · apply csSup_le
      · exact ⟨1, by omega, (hspec 1 (by omega)).1.mpr hpos⟩
      · rintro a ⟨ha, hwin⟩
        exact (hspec a ha).1.mp hwin
    · apply le_csSup
      · refine ⟨V_val q m L b hm hL t / 2, ?_⟩
        rintro a ⟨ha, hwin⟩
        exact (hspec a ha).1.mp hwin
      · exact ⟨hpos, (hspec _ hpos).1.mpr le_rfl⟩

theorem s_cut_eq_V_add_one_div_two {q m L b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hb : 1 ≤ b) (t : Player) :
    s_cut q m L b hm hL t = (V_val q m L b hm hL t + 1) / 2 := by
  obtain ⟨_, _, _, hspec⟩ := scalar_race_spec hq hm hL hb t
  unfold s_cut
  rcases Nat.eq_zero_or_pos ((V_val q m L b hm hL t + 1) / 2) with h0 | hpos
  · rw [h0]
    have hempty : {a : ℕ | 1 ≤ a ∧ AForceNonLoss q m L a b hm hL t} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro ha
      rw [(hspec a ha).2.1]
      omega
    simp [hempty]
  · apply le_antisymm
    · apply csSup_le
      · exact ⟨1, by omega, (hspec 1 (by omega)).2.1.mpr hpos⟩
      · rintro a ⟨ha, hwin⟩
        exact (hspec a ha).2.1.mp hwin
    · apply le_csSup
      · refine ⟨(V_val q m L b hm hL t + 1) / 2, ?_⟩
        rintro a ⟨ha, hwin⟩
        exact (hspec a ha).2.1.mp hwin
      · exact ⟨hpos, (hspec _ hpos).2.1.mpr le_rfl⟩

theorem V_val_eq_A_add_s {q m L b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (hb : 1 ≤ b)
    (t : Player) :
    V_val q m L b hm hL t = A_cut q m L b hm hL t + s_cut q m L b hm hL t := by
  rw [A_cut_eq_V_div_two hq hm hL hb t, s_cut_eq_V_add_one_div_two hq hm hL hb t]
  omega

theorem W_sub_A_mem {q m L b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (hb : 1 ≤ b)
    (t : Player) :
    W_cut q m L b hm hL t - A_cut q m L b hm hL t = 1 ∨
      W_cut q m L b hm hL t - A_cut q m L b hm hL t = 2 := by
  unfold W_cut
  rw [A_cut_eq_V_div_two hq hm hL hb t, s_cut_eq_V_add_one_div_two hq hm hL hb t]
  omega

theorem AForceSoleWin_iff_le_A_cut {q m L a b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (t : Player) :
    AForceSoleWin q m L a b hm hL t ↔ a ≤ A_cut q m L b hm hL t := by
  rw [A_cut_eq_V_div_two hq hm hL hb t]
  exact (scalar_race_spec hq hm hL hb t).choose_spec.choose_spec.2 a ha |>.1

theorem AForceNonLoss_iff_le_s_cut {q m L a b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (t : Player) :
    AForceNonLoss q m L a b hm hL t ↔ a ≤ s_cut q m L b hm hL t := by
  rw [s_cut_eq_V_add_one_div_two hq hm hL hb t]
  exact (scalar_race_spec hq hm hL hb t).choose_spec.choose_spec.2 a ha |>.2.1

theorem BForceSoleWin_iff_W_cut_le {q m L a b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (t : Player) :
    BForceSoleWin q m L a b hm hL t ↔ W_cut q m L b hm hL t ≤ a := by
  unfold W_cut
  rw [s_cut_eq_V_add_one_div_two hq hm hL hb t]
  rw [(scalar_race_spec hq hm hL hb t).choose_spec.choose_spec.2 a ha |>.2.2]
  omega

theorem exists_simultaneous_optimal {q m L b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hb : 1 ≤ b) (t : Player) :
    ∃ σAstar σBstar : Game.Strategy (Fin q),
      ∀ a : ℕ, 1 ≤ a →
        (a ≤ A_cut q m L b hm hL t → ∀ σB, raceOutcome q m L a b hm hL σAstar σB t = .AWin) ∧
        (a ≤ s_cut q m L b hm hL t → ∀ σB, raceOutcome q m L a b hm hL σAstar σB t ≠ .BWin) ∧
        (W_cut q m L b hm hL t ≤ a → ∀ σA, raceOutcome q m L a b hm hL σA σBstar t = .BWin) := by
  obtain ⟨σAstar, σBstar, hopt, _⟩ := scalar_race_spec hq hm hL hb t
  refine ⟨σAstar, σBstar, ?_⟩
  intro a ha
  rw [A_cut_eq_V_div_two hq hm hL hb t]
  unfold W_cut
  rw [s_cut_eq_V_add_one_div_two hq hm hL hb t]
  refine ⟨fun h σB => ?_, fun h σB => ?_, fun h σA => ?_⟩
  · rw [raceOutcome_AWin_iff]
    have hV := (hopt σAstar σB).1
    have hpos := stopB_pos hL hb σAstar σB t
    have heq : Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t) =
        Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t - 1) ++
          [Game.move (altTurn t) σAstar σB (Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t - 1))] := by
      conv_lhs => rw [show stopB q L b hL σAstar σB t = (stopB q L b hL σAstar σB t - 1) + 1 by omega, Game.play_succ]
    have hstep := F_append_singleton_le hm (Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t - 1))
      (Game.move (altTurn t) σAstar σB (Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t - 1)))
    rw [← heq] at hstep
    have hA : a ≤ F m (Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t - 1)) := by omega
    have hstop := (stopA_le_iff hm σAstar σB t _).mpr hA
    omega
  · rw [raceOutcome_ne_BWin_iff, stopA_le_iff hm σAstar σB t]
    have hV := (hopt σAstar σB).1
    have hpos := stopB_pos hL hb σAstar σB t
    have heq : Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t) =
        Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t - 1) ++
          [Game.move (altTurn t) σAstar σB (Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t - 1))] := by
      conv_lhs => rw [show stopB q L b hL σAstar σB t = (stopB q L b hL σAstar σB t - 1) + 1 by omega, Game.play_succ]
    have hstep := F_append_singleton_le hm (Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t - 1))
      (Game.move (altTurn t) σAstar σB (Game.play (altTurn t) σAstar σB (stopB q L b hL σAstar σB t - 1)))
    rw [← heq] at hstep
    omega
  · rw [raceOutcome_BWin_iff]
    by_contra hle
    have hA : a ≤ F m (Game.play (altTurn t) σA σBstar (stopB q L b hL σA σBstar t)) :=
      (stopA_le_iff hm σA σBstar t _).mp (by omega)
    have hV := (hopt σA σBstar).2
    have hpos := stopB_pos hL hb σA σBstar t
    have heq : Game.play (altTurn t) σA σBstar (stopB q L b hL σA σBstar t) =
        Game.play (altTurn t) σA σBstar (stopB q L b hL σA σBstar t - 1) ++
          [Game.move (altTurn t) σA σBstar (Game.play (altTurn t) σA σBstar (stopB q L b hL σA σBstar t - 1))] := by
      conv_lhs => rw [show stopB q L b hL σA σBstar t = (stopB q L b hL σA σBstar t - 1) + 1 by omega, Game.play_succ]
    have hstep := F_append_singleton_le hm (Game.play (altTurn t) σA σBstar (stopB q L b hL σA σBstar t - 1))
      (Game.move (altTurn t) σA σBstar (Game.play (altTurn t) σA σBstar (stopB q L b hL σA σBstar t - 1)))
    rw [← heq] at hstep
    omega

/-! ### Proposition 2.3: Coordinatewise dominance and equal-length exactness -/

theorem dominance_mono {q m L a a' b b' : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L)
    (haa : a' ≤ a) (hbb : b ≤ b') (t : Player) :
    (AForceSoleWin q m L a b hm hL t → AForceSoleWin q m L a' b' hm hL t) ∧
    (AForceNonLoss q m L a b hm hL t → AForceNonLoss q m L a' b' hm hL t) := by
  have hstopA : ∀ σA σB, stopA q m a' hm σA σB t ≤ stopA q m a hm σA σB t := fun σA σB => by
    rw [stopA_le_iff]
    exact haa.trans ((stopA_le_iff hm σA σB t _).mp le_rfl)
  have hstopB : ∀ σA σB, stopB q L b hL σA σB t ≤ stopB q L b' hL σA σB t := fun σA σB => by
    rw [stopB_le_iff]
    exact hbb.trans ((stopB_le_iff hL σA σB t _).mp le_rfl)
  constructor
  · rintro ⟨σA, hσA⟩
    refine ⟨σA, fun σB => ?_⟩
    rw [raceOutcome_AWin_iff]
    have h1 := (raceOutcome_AWin_iff hm hL σA σB t).mp (hσA σB)
    have h2 := hstopA σA σB
    have h3 := hstopB σA σB
    omega
  · rintro ⟨σA, hσA⟩
    refine ⟨σA, fun σB => ?_⟩
    rw [raceOutcome_ne_BWin_iff]
    have h1 := (raceOutcome_ne_BWin_iff hm hL σA σB t).mp (hσA σB)
    have h2 := hstopA σA σB
    have h3 := hstopB σA σB
    omega

theorem A_cut_mono_b {q m L b b' : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hb : 1 ≤ b) (hbb : b ≤ b') (t : Player) :
    A_cut q m L b hm hL t ≤ A_cut q m L b' hm hL t := by
  rcases Nat.eq_zero_or_pos (A_cut q m L b hm hL t) with h0 | hpos
  · omega
  · rw [← AForceSoleWin_iff_le_A_cut hq hm hL hpos (by omega)]
    exact (dominance_mono hm hL le_rfl hbb t).1
      ((AForceSoleWin_iff_le_A_cut hq hm hL hpos hb t).mpr le_rfl)

theorem s_cut_mono_b {q m L b b' : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hb : 1 ≤ b) (hbb : b ≤ b') (t : Player) :
    s_cut q m L b hm hL t ≤ s_cut q m L b' hm hL t := by
  rcases Nat.eq_zero_or_pos (s_cut q m L b hm hL t) with h0 | hpos
  · omega
  · rw [← AForceNonLoss_iff_le_s_cut hq hm hL hpos (by omega)]
    exact (dominance_mono hm hL le_rfl hbb t).2
      ((AForceNonLoss_iff_le_s_cut hq hm hL hpos hb t).mpr le_rfl)

theorem equal_length_exact {q m b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hb : 1 ≤ b) (t : Player) :
    A_cut q m m b hm hm t = b - 1 ∧
    s_cut q m m b hm hm t = b ∧
    W_cut q m m b hm hm t = b + 1 ∧
    V_val q m m b hm hm t = 2 * b - 1 := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hS_const : ∀ σA σB : Game.Strategy (Fin q),
      F m (Game.play (altTurn t) σA σB (stopB q m b hm σA σB t - 1)) +
      F m (Game.play (altTurn t) σA σB (stopB q m b hm σA σB t)) = 2 * b - 1 := by
    intro σA σB
    have hpos := stopB_pos hm hb σA σB t
    have hge : b ≤ F m (Game.play (altTurn t) σA σB (stopB q m b hm σA σB t)) :=
      (stopB_le_iff hm σA σB t _).mp le_rfl
    have hlt : F m (Game.play (altTurn t) σA σB (stopB q m b hm σA σB t - 1)) < b := by
      by_contra hcon
      have hle : stopB q m b hm σA σB t ≤ stopB q m b hm σA σB t - 1 :=
        (stopB_le_iff hm σA σB t (stopB q m b hm σA σB t - 1)).mpr (Nat.le_of_not_lt hcon)
      omega
    have heq : Game.play (altTurn t) σA σB (stopB q m b hm σA σB t) =
        Game.play (altTurn t) σA σB (stopB q m b hm σA σB t - 1) ++
          [Game.move (altTurn t) σA σB (Game.play (altTurn t) σA σB (stopB q m b hm σA σB t - 1))] := by
      conv_lhs => rw [show stopB q m b hm σA σB t = (stopB q m b hm σA σB t - 1) + 1 by omega, Game.play_succ]
    have hstep := F_append_singleton_le hm (Game.play (altTurn t) σA σB (stopB q m b hm σA σB t - 1))
      (Game.move (altTurn t) σA σB (Game.play (altTurn t) σA σB (stopB q m b hm σA σB t - 1)))
    rw [← heq] at hstep
    omega
  obtain ⟨σAstar, σBstar, hopt, _⟩ := scalar_race_spec hq hm hm hb t
  have hV : V_val q m m b hm hm t = 2 * b - 1 := by
    have h1 := (hopt σAstar σBstar).1
    have h2 := (hopt σAstar σBstar).2
    rw [hS_const] at h1 h2
    omega
  refine ⟨?_, ?_, ?_, hV⟩
  · rw [A_cut_eq_V_div_two hq hm hm hb t, hV]; omega
  · rw [s_cut_eq_V_add_one_div_two hq hm hm hb t, hV]; omega
  · unfold W_cut; rw [s_cut_eq_V_add_one_div_two hq hm hm hb t, hV]; omega

/-! ### Theorem 2.5: Starter stability and exact role-exchange duality -/

private lemma starter_shift_step {q m L a b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (t : Player) :
    (AForceSoleWin q m L (a + 1) b hm hL t → AForceSoleWin q m L a b hm hL t.swap) ∧
    (AForceNonLoss q m L (a + 1) b hm hL t → AForceNonLoss q m L a b hm hL t.swap) := by
  have hcons_le : ∀ (x₀ : Fin q) (s : List (Fin q)) (k : ℕ),
      F k s ≤ F k (x₀ :: s) ∧ F k (x₀ :: s) ≤ F k s + 1 := fun x₀ s k => F_cons_le x₀ s
  have hvirtual_one : ∀ (x₀ : Fin q), F m [x₀] ≤ 1 := fun x₀ => by
    simpa using F_le_length hm [x₀]
  constructor
  · rintro ⟨σA, hσA⟩
    let x₀ : Fin q := match t with
      | .A => σA []
      | .B => ⟨0, hq⟩
    let σA' : Game.Strategy (Fin q) := fun s => σA (x₀ :: s)
    refine ⟨σA', fun σB' => ?_⟩
    let σB : Game.Strategy (Fin q) := fun v => match v with
      | [] => x₀
      | _ :: s => σB' s
    have hplay : ∀ n, Game.play (altTurn t) σA σB (n + 1) = x₀ :: Game.play (altTurn t.swap) σA' σB' n := by
      intro n
      induction n with
      | zero =>
        simp only [Game.play, Game.run_succ, Game.run_zero, List.nil_append, Game.move,
          List.length_nil, altTurn_zero]
        cases t <;> rfl
      | succ n ih =>
        rw [Game.play_succ (altTurn t) σA σB (n + 1),
          Game.play_succ (altTurn t.swap) σA' σB' n, ih, List.cons_append]
        congr 1
        simp only [Game.move, List.length_cons, altTurn_succ]
        cases altTurn t.swap (Game.play (altTurn t.swap) σA' σB' n).length <;> rfl
    have hwin := (raceOutcome_AWin_iff hm hL σA σB t).mp (hσA σB)
    have hsA_ge1 : 1 ≤ stopA q m (a + 1) hm σA σB t := stopA_pos hm (by omega) σA σB t
    have hnot1 : stopA q m (a + 1) hm σA σB t ≠ 1 := by
      intro h1
      have hsp := (stopA_le_iff (a := a + 1) hm σA σB t 1).mp (le_of_eq h1)
      rw [hplay 0] at hsp
      have h1' := hvirtual_one x₀
      simp only [Game.play, Game.run_zero] at hsp
      omega
    have hsA_ge2' : 2 ≤ stopA q m (a + 1) hm σA σB t := by omega
    let n := stopA q m (a + 1) hm σA σB t - 1
    have hn1 : 1 ≤ n := by dsimp [n]; omega
    have hAn : a ≤ F m (Game.play (altTurn t.swap) σA' σB' n) := by
      have hsp := (stopA_le_iff (a := a + 1) hm σA σB t (n + 1)).mp (by dsimp [n]; omega)
      rw [hplay n] at hsp
      have := (hcons_le x₀ (Game.play (altTurn t.swap) σA' σB' n) m).2
      omega
    have hBn : F L (Game.play (altTurn t.swap) σA' σB' n) < b := by
      have hlt : n + 1 < stopB q L b hL σA σB t := by dsimp [n]; omega
      have hsp : ¬ b ≤ F L (Game.play (altTurn t) σA σB (n + 1)) := by
        rw [← stopB_le_iff hL σA σB t]; omega
      rw [hplay n] at hsp
      have := (hcons_le x₀ (Game.play (altTurn t.swap) σA' σB' n) L).1
      omega
    rw [raceOutcome_AWin_iff]
    have hA' := (stopA_le_iff hm σA' σB' t.swap n).mpr hAn
    have hB' : n < stopB q L b hL σA' σB' t.swap := by
      by_contra hle
      have := (stopB_le_iff (b := b) hL σA' σB' t.swap n).mp (by omega)
      omega
    omega
  · rintro ⟨σA, hσA⟩
    let x₀ : Fin q := match t with
      | .A => σA []
      | .B => ⟨0, hq⟩
    let σA' : Game.Strategy (Fin q) := fun s => σA (x₀ :: s)
    refine ⟨σA', fun σB' => ?_⟩
    let σB : Game.Strategy (Fin q) := fun v => match v with
      | [] => x₀
      | _ :: s => σB' s
    have hplay : ∀ n, Game.play (altTurn t) σA σB (n + 1) = x₀ :: Game.play (altTurn t.swap) σA' σB' n := by
      intro n
      induction n with
      | zero =>
        simp only [Game.play, Game.run_succ, Game.run_zero, List.nil_append, Game.move,
          List.length_nil, altTurn_zero]
        cases t <;> rfl
      | succ n ih =>
        rw [Game.play_succ (altTurn t) σA σB (n + 1),
          Game.play_succ (altTurn t.swap) σA' σB' n, ih, List.cons_append]
        congr 1
        simp only [Game.move, List.length_cons, altTurn_succ]
        cases altTurn t.swap (Game.play (altTurn t.swap) σA' σB' n).length <;> rfl
    have hnl := (raceOutcome_ne_BWin_iff hm hL σA σB t).mp (hσA σB)
    let sb := stopB q L b hL σA' σB' t.swap
    have hsb_pos : 1 ≤ sb := stopB_pos hL hb σA' σB' t.swap
    have hBvirt : stopB q L b hL σA σB t ≤ sb + 1 := by
      rw [stopB_le_iff, hplay sb]
      have h1 := (stopB_le_iff hL σA' σB' t.swap sb).mp le_rfl
      have h2 := (hcons_le x₀ (Game.play (altTurn t.swap) σA' σB' sb) L).1
      omega
    have hAvirt : stopA q m (a + 1) hm σA σB t ≤ sb + 1 := hnl.trans hBvirt
    have hsp := (stopA_le_iff (a := a + 1) hm σA σB t (sb + 1)).mp hAvirt
    rw [hplay sb] at hsp
    have h2 := (hcons_le x₀ (Game.play (altTurn t.swap) σA' σB' sb) m).2
    rw [raceOutcome_ne_BWin_iff, stopA_le_iff hm σA' σB' t.swap]
    exact Nat.le_of_add_le_add_right (hsp.trans h2)

theorem starter_shift {q m L b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (hb : 1 ≤ b) :
    (A_cut q m L b hm hL .A ≤ A_cut q m L b hm hL .B + 1 ∧
     A_cut q m L b hm hL .B ≤ A_cut q m L b hm hL .A + 1) ∧
    (s_cut q m L b hm hL .A ≤ s_cut q m L b hm hL .B + 1 ∧
     s_cut q m L b hm hL .B ≤ s_cut q m L b hm hL .A + 1) ∧
    (V_val q m L b hm hL .A ≤ V_val q m L b hm hL .B + 2 ∧
     V_val q m L b hm hL .B ≤ V_val q m L b hm hL .A + 2) := by
  have hA_one : ∀ t : Player, A_cut q m L b hm hL t ≤ A_cut q m L b hm hL t.swap + 1 := by
    intro t
    by_cases hle : A_cut q m L b hm hL t ≤ 1
    · omega
    · let a := A_cut q m L b hm hL t - 1
      have ha : 1 ≤ a := by omega
      have hwin := (AForceSoleWin_iff_le_A_cut hq hm hL (by omega : 1 ≤ a + 1) hb t).mpr (by omega)
      have hwin' := (starter_shift_step hq hm hL ha hb t).1 hwin
      have hle' := (AForceSoleWin_iff_le_A_cut hq hm hL ha hb t.swap).mp hwin'
      omega
  have hs_one : ∀ t : Player, s_cut q m L b hm hL t ≤ s_cut q m L b hm hL t.swap + 1 := by
    intro t
    by_cases hle : s_cut q m L b hm hL t ≤ 1
    · omega
    · let a := s_cut q m L b hm hL t - 1
      have ha : 1 ≤ a := by omega
      have hnl := (AForceNonLoss_iff_le_s_cut hq hm hL (by omega : 1 ≤ a + 1) hb t).mpr (by omega)
      have hnl' := (starter_shift_step hq hm hL ha hb t).2 hnl
      have hle' := (AForceNonLoss_iff_le_s_cut hq hm hL ha hb t.swap).mp hnl'
      omega
  have hAA := hA_one .A
  have hAB := hA_one .B
  have hsA := hs_one .A
  have hsB := hs_one .B
  simp only [Player.swap_A, Player.swap_B] at hAA hAB hsA hsB
  have hVA := V_val_eq_A_add_s hq hm hL hb .A
  have hVB := V_val_eq_A_add_s hq hm hL hb .B
  omega

private lemma play_swap_roles {q : ℕ} (t : Player) (σA σB : Game.Strategy (Fin q)) (n : ℕ) :
    Game.play (altTurn t.swap) σB σA n = Game.play (altTurn t) σA σB n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Game.play_succ, Game.play_succ, ih]
    congr 2
    simp only [Game.move, altTurn]
    split_ifs with h
    · cases t <;> rfl
    · cases t <;> rfl

theorem role_duality_A {q m L a b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (t : Player) :
    a ≤ A_cut q m L b hm hL t ↔ s_cut q L m a hL hm t.swap < b := by
  rw [← AForceSoleWin_iff_le_A_cut hq hm hL ha hb t]
  have hB : s_cut q L m a hL hm t.swap < b ↔ BForceSoleWin q L m b a hL hm t.swap := by
    rw [BForceSoleWin_iff_W_cut_le hq hL hm hb ha t.swap]
    unfold W_cut
    omega
  rw [hB]
  constructor <;> rintro ⟨σ, hσ⟩ <;> refine ⟨σ, fun σ' => ?_⟩
  · have h := (raceOutcome_AWin_iff hm hL σ σ' t).mp (hσ σ')
    rw [raceOutcome_BWin_iff]
    have hAeq : stopA q L b hL σ' σ t.swap = stopB q L b hL σ σ' t := by
      apply le_antisymm
      · rw [stopA_le_iff, play_swap_roles]; exact (stopB_le_iff hL σ σ' t _).mp le_rfl
      · rw [stopB_le_iff, ← play_swap_roles]; exact (stopA_le_iff hL σ' σ t.swap _).mp le_rfl
    have hBeq : stopB q m a hm σ' σ t.swap = stopA q m a hm σ σ' t := by
      apply le_antisymm
      · rw [stopB_le_iff, play_swap_roles]; exact (stopA_le_iff hm σ σ' t _).mp le_rfl
      · rw [stopA_le_iff, ← play_swap_roles]; exact (stopB_le_iff hm σ' σ t.swap _).mp le_rfl
    omega
  · have h := (raceOutcome_BWin_iff hL hm σ' σ t.swap).mp (hσ σ')
    rw [raceOutcome_AWin_iff]
    have hAeq : stopA q L b hL σ' σ t.swap = stopB q L b hL σ σ' t := by
      apply le_antisymm
      · rw [stopA_le_iff, play_swap_roles]; exact (stopB_le_iff hL σ σ' t _).mp le_rfl
      · rw [stopB_le_iff, ← play_swap_roles]; exact (stopA_le_iff hL σ' σ t.swap _).mp le_rfl
    have hBeq : stopB q m a hm σ' σ t.swap = stopA q m a hm σ σ' t := by
      apply le_antisymm
      · rw [stopB_le_iff, play_swap_roles]; exact (stopA_le_iff hm σ σ' t _).mp le_rfl
      · rw [stopA_le_iff, ← play_swap_roles]; exact (stopB_le_iff hm σ' σ t.swap _).mp le_rfl
    omega

theorem role_duality_s {q m L a b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (t : Player) :
    a ≤ s_cut q m L b hm hL t ↔ A_cut q L m a hL hm t.swap < b := by
  have h := role_duality_A hq hL hm hb ha t.swap
  rw [Player.swap_swap] at h
  omega

/-! ### Prefix monotonicity (`eq:prefix-mono`) and linear bounds -/

theorem prefix_monotonicity {q m L₁ L₂ b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL1 : 1 ≤ L₁)
    (h12 : L₁ ≤ L₂) (hb : 1 ≤ b) (t : Player) :
    V_val q m L₁ b hm hL1 t ≤ V_val q m L₂ b hm (by omega) t ∧
    A_cut q m L₁ b hm hL1 t ≤ A_cut q m L₂ b hm (by omega) t ∧
    s_cut q m L₁ b hm hL1 t ≤ s_cut q m L₂ b hm (by omega) t := by
  have hL2 : 1 ≤ L₂ := by omega
  have hstopB_mono : ∀ σA σB, stopB q L₁ b hL1 σA σB t ≤ stopB q L₂ b hL2 σA σB t := by
    intro σA σB
    rw [stopB_le_iff]
    exact ((stopB_le_iff hL2 σA σB t _).mp le_rfl).trans (F_mono_length hL1 h12 _)
  have hV : V_val q m L₁ b hm hL1 t ≤ V_val q m L₂ b hm hL2 t := by
    obtain ⟨σA1, _, hopt1, _⟩ := scalar_race_spec hq hm hL1 hb t
    obtain ⟨_, σB2, hopt2, _⟩ := scalar_race_spec hq hm hL2 hb t
    have h1 := (hopt1 σA1 σB2).1
    have h2 := (hopt2 σA1 σB2).2
    have hs := hstopB_mono σA1 σB2
    have hFm1 : F m (Game.play (altTurn t) σA1 σB2 (stopB q L₁ b hL1 σA1 σB2 t - 1)) ≤
        F m (Game.play (altTurn t) σA1 σB2 (stopB q L₂ b hL2 σA1 σB2 t - 1)) :=
      F_play_mono σA1 σB2 t (by omega)
    have hFm2 : F m (Game.play (altTurn t) σA1 σB2 (stopB q L₁ b hL1 σA1 σB2 t)) ≤
        F m (Game.play (altTurn t) σA1 σB2 (stopB q L₂ b hL2 σA1 σB2 t)) :=
      F_play_mono σA1 σB2 t hs
    omega
  refine ⟨hV, ?_, ?_⟩
  · rw [A_cut_eq_V_div_two hq hm hL1 hb t, A_cut_eq_V_div_two hq hm hL2 hb t]
    exact Nat.div_le_div_right hV
  · rw [s_cut_eq_V_add_one_div_two hq hm hL1 hb t, s_cut_eq_V_add_one_div_two hq hm hL2 hb t]
    exact Nat.div_le_div_right (by omega)

theorem A_cut_ge_linear {q m L b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (hb : 1 ≤ b)
    (t : Player) :
    (b - 1) / (m * q ^ m) ≤ A_cut q m L b hm hL t := by
  set a := (b - 1) / (m * q ^ m)
  rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
  · omega
  · rw [← AForceSoleWin_iff_le_A_cut hq hm hL ha_pos hb t]
    have hmq_pos : 0 < m * q ^ m := Nat.mul_pos hm (pow_pos hq m)
    have hamul : a * (m * q ^ m) ≤ b - 1 := Nat.div_mul_le_self (b - 1) (m * q ^ m)
    have hH : H q m a ≤ a * (m * q ^ m) := by
      unfold H
      have hC := C_le q m
      have hm_le : m ≤ m * q ^ m := Nat.le_mul_of_pos_right m (pow_pos hq m)
      have hmul : (a - 1) * C q m ≤ (a - 1) * (m * q ^ m) := Nat.mul_le_mul_left _ hC
      have hadd : (a - 1) * (m * q ^ m) + m * q ^ m = a * (m * q ^ m) := by
        calc (a - 1) * (m * q ^ m) + m * q ^ m
            = (a - 1 + 1) * (m * q ^ m) := by ring
          _ = a * (m * q ^ m) := by rw [Nat.sub_add_cancel ha_pos]
      omega
    refine ⟨fun _ => ⟨0, hq⟩, fun σB => ?_⟩
    rw [raceOutcome_AWin_iff]
    have hsA : stopA q m a hm (fun _ => ⟨0, hq⟩) σB t ≤ H q m a := stopA_le_H hm _ _ t
    have hsB : H q m a < stopB q L b hL (fun _ => ⟨0, hq⟩) σB t := by
      by_contra hle
      have h1 := (stopB_le_iff (b := b) hL (fun _ => ⟨0, hq⟩) σB t (H q m a)).mp (by omega)
      have h2 := F_le_length hL (Game.play (altTurn t) (fun _ => ⟨0, hq⟩) σB (H q m a))
      simp only [Game.length_play] at h2
      omega
    omega

theorem s_cut_le_linear {q m L b : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (hb : 1 ≤ b)
    (t : Player) :
    s_cut q m L b hm hL t ≤ L * (q ^ L * (b - 1) + 1) := by
  rcases Nat.eq_zero_or_pos (s_cut q m L b hm hL t) with h0 | hpos
  · omega
  · obtain ⟨σA, hσA⟩ := (AForceNonLoss_iff_le_s_cut hq hm hL hpos hb t).mpr le_rfl
    have hnl := (raceOutcome_ne_BWin_iff hm hL σA (fun _ => ⟨0, hq⟩) t).mp (hσA (fun _ => ⟨0, hq⟩))
    have hFm := (stopA_le_iff hm σA (fun _ => ⟨0, hq⟩) t _).mp hnl
    have hlen := F_le_length hm (Game.play (altTurn t) σA (fun _ => ⟨0, hq⟩)
      (stopB q L b hL σA (fun _ => ⟨0, hq⟩) t))
    simp only [Game.length_play] at hlen
    have hsB := stopB_le_H (b := b) hL σA (fun _ => ⟨0, hq⟩) t
    have hHL := H_le q L b
    exact hFm.trans (hlen.trans (hsB.trans hHL))

/-! ### Asymptotic quota ratios `ugamma` and `ogamma` in `ENNReal` -/

/-- Lower asymptotic quota ratio `underline{\gamma}(q,m,L)` (eq. `eq:gamma-def`), in `ENNReal`. -/
noncomputable def ugamma (q m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) : ENNReal :=
  Filter.liminf (fun b : ℕ => (A_cut q m L (max b 1) hm hL t : ENNReal) / (max b 1 : ENNReal)) atTop

/-- Upper asymptotic quota ratio `overline{\gamma}(q,m,L)` (eq. `eq:gamma-def`), in `ENNReal`. -/
noncomputable def ogamma (q m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) : ENNReal :=
  Filter.limsup (fun b : ℕ => (A_cut q m L (max b 1) hm hL t : ENNReal) / (max b 1 : ENNReal)) atTop

private lemma tendsto_const_div_nat_zero (C : ℕ) :
    Tendsto (fun b : ℕ => (C : ENNReal) / (b : ENNReal)) atTop (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases htop : ε = ⊤
  · subst htop
    rw [Filter.eventually_atTop]
    exact ⟨1, fun b _ => le_top⟩
  · have hne : (C : ENNReal) * ε⁻¹ ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.mpr hε.ne')
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hne
    rw [Filter.eventually_atTop]
    refine ⟨max N 1, fun b hb => ?_⟩
    have hNle : (N : ENNReal) ≤ (b : ENNReal) := Nat.cast_le.mpr (by omega)
    have hinv : (C : ENNReal) * ε⁻¹ ≤ (b : ENNReal) := hN.le.trans hNle
    have hmul := mul_le_mul_of_nonneg_left hinv (bot_le : (0 : ENNReal) ≤ ε)
    have h1 : (C : ENNReal) ≤ ε * (b : ENNReal) := by
      calc (C : ENNReal) = ε * ((C : ENNReal) * ε⁻¹) := by
            rw [mul_left_comm, ENNReal.mul_inv_cancel hε.ne' htop, mul_one]
        _ ≤ ε * (b : ENNReal) := hmul
    exact ENNReal.div_le_of_le_mul' (by rwa [mul_comm])

private lemma liminf_div_le_of_eventually_add {f g : ℕ → ℕ} (C : ℕ)
    (hdiff : ∀ᶠ b in atTop, f b ≤ g b + C) :
    Filter.liminf (fun b => (f b : ENNReal) / (b : ENNReal)) atTop ≤
      Filter.liminf (fun b => (g b : ENNReal) / (b : ENNReal)) atTop := by
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv1, hv2⟩ := exists_between hlt
  obtain ⟨w, hw1, hw2⟩ := exists_between hv2
  have hpos : 0 < w - v := tsub_pos_of_lt hw1
  have hC : ∀ᶠ (b : ℕ) in atTop, (C : ENNReal) / (b : ENNReal) < w - v :=
    (tendsto_const_div_nat_zero C).eventually_lt tendsto_const_nhds hpos
  have hf : ∀ᶠ (b : ℕ) in atTop, w < (f b : ENNReal) / (b : ENNReal) :=
    Filter.eventually_lt_of_lt_liminf hw2
  have hg : ∃ᶠ (b : ℕ) in atTop, (g b : ENNReal) / (b : ENNReal) < v :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hv1
  obtain ⟨b, hgb, hfb, hCb, hle⟩ := (hg.and_eventually (hf.and (hC.and hdiff))).exists
  have hdiv : (f b : ENNReal) / (b : ENNReal) ≤ (g b : ENNReal) / (b : ENNReal) + (C : ENNReal) / (b : ENNReal) := by
    calc (f b : ENNReal) / (b : ENNReal)
        ≤ ((g b + C : ℕ) : ENNReal) / (b : ENNReal) := ENNReal.div_le_div_right (by exact_mod_cast hle) _
      _ = ((g b : ENNReal) + (C : ENNReal)) / (b : ENNReal) := by rw [Nat.cast_add]
      _ = (g b : ENNReal) / (b : ENNReal) + (C : ENNReal) / (b : ENNReal) := ENNReal.add_div
  have hvw : v + (w - v) = w := add_tsub_cancel_of_le hw1.le
  have hlt_w : (f b : ENNReal) / (b : ENNReal) < w := by
    calc (f b : ENNReal) / (b : ENNReal)
        ≤ (g b : ENNReal) / (b : ENNReal) + (C : ENNReal) / (b : ENNReal) := hdiv
      _ < v + (w - v) := ENNReal.add_lt_add hgb hCb
      _ = w := hvw
  exact absurd hlt_w (not_lt_of_ge hfb.le)

private lemma limsup_div_le_of_eventually_add {f g : ℕ → ℕ} (C : ℕ)
    (hdiff : ∀ᶠ b in atTop, f b ≤ g b + C) :
    Filter.limsup (fun b => (f b : ENNReal) / (b : ENNReal)) atTop ≤
      Filter.limsup (fun b => (g b : ENNReal) / (b : ENNReal)) atTop := by
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv1, hv2⟩ := exists_between hlt
  obtain ⟨w, hw1, hw2⟩ := exists_between hv2
  have hpos : 0 < w - v := tsub_pos_of_lt hw1
  have hC : ∀ᶠ (b : ℕ) in atTop, (C : ENNReal) / (b : ENNReal) < w - v :=
    (tendsto_const_div_nat_zero C).eventually_lt tendsto_const_nhds hpos
  have hg : ∀ᶠ (b : ℕ) in atTop, (g b : ENNReal) / (b : ENNReal) < v :=
    Filter.eventually_lt_of_limsup_lt hv1
  have hf : ∃ᶠ (b : ℕ) in atTop, w < (f b : ENNReal) / (b : ENNReal) :=
    Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hw2
  obtain ⟨b, hfb, hgb, hCb, hle⟩ := (hf.and_eventually (hg.and (hC.and hdiff))).exists
  have hdiv : (f b : ENNReal) / (b : ENNReal) ≤ (g b : ENNReal) / (b : ENNReal) + (C : ENNReal) / (b : ENNReal) := by
    calc (f b : ENNReal) / (b : ENNReal)
        ≤ ((g b + C : ℕ) : ENNReal) / (b : ENNReal) := ENNReal.div_le_div_right (by exact_mod_cast hle) _
      _ = ((g b : ENNReal) + (C : ENNReal)) / (b : ENNReal) := by rw [Nat.cast_add]
      _ = (g b : ENNReal) / (b : ENNReal) + (C : ENNReal) / (b : ENNReal) := ENNReal.add_div
  have hvw : v + (w - v) = w := add_tsub_cancel_of_le hw1.le
  have hlt_w : (f b : ENNReal) / (b : ENNReal) < w := by
    calc (f b : ENNReal) / (b : ENNReal)
        ≤ (g b : ENNReal) / (b : ENNReal) + (C : ENNReal) / (b : ENNReal) := hdiv
      _ < v + (w - v) := ENNReal.add_lt_add hgb hCb
      _ = w := hvw
  exact absurd hlt_w (not_lt_of_ge hfb.le)

private lemma ugamma_eq_liminf_nat {q m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    ugamma q m L hm hL t =
      Filter.liminf (fun b : ℕ => (A_cut q m L b hm hL t : ENNReal) / (b : ENNReal)) atTop := by
  unfold ugamma
  apply Filter.liminf_congr
  filter_upwards [Filter.Ici_mem_atTop 1] with b hb
  simp only [Set.mem_Ici] at hb
  rw [max_eq_left hb, max_eq_left (Nat.one_le_cast.mpr hb)]

private lemma ogamma_eq_limsup_nat {q m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    ogamma q m L hm hL t =
      Filter.limsup (fun b : ℕ => (A_cut q m L b hm hL t : ENNReal) / (b : ENNReal)) atTop := by
  unfold ogamma
  apply Filter.limsup_congr
  filter_upwards [Filter.Ici_mem_atTop 1] with b hb
  simp only [Set.mem_Ici] at hb
  rw [max_eq_left hb, max_eq_left (Nat.one_le_cast.mpr hb)]

theorem ugamma_starter_indep {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    ugamma q m L hm hL .A = ugamma q m L hm hL .B := by
  rw [ugamma_eq_liminf_nat, ugamma_eq_liminf_nat]
  apply le_antisymm
  · apply liminf_div_le_of_eventually_add 1
    rw [Filter.eventually_atTop]
    exact ⟨1, fun b hb => (starter_shift hq hm hL hb).1.1⟩
  · apply liminf_div_le_of_eventually_add 1
    rw [Filter.eventually_atTop]
    exact ⟨1, fun b hb => (starter_shift hq hm hL hb).1.2⟩

theorem ogamma_starter_indep {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    ogamma q m L hm hL .A = ogamma q m L hm hL .B := by
  rw [ogamma_eq_limsup_nat, ogamma_eq_limsup_nat]
  apply le_antisymm
  · apply limsup_div_le_of_eventually_add 1
    rw [Filter.eventually_atTop]
    exact ⟨1, fun b hb => (starter_shift hq hm hL hb).1.1⟩
  · apply limsup_div_le_of_eventually_add 1
    rw [Filter.eventually_atTop]
    exact ⟨1, fun b hb => (starter_shift hq hm hL hb).1.2⟩

theorem ugamma_eq_s_cut {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    ugamma q m L hm hL t =
      Filter.liminf (fun b : ℕ => (s_cut q m L b hm hL t : ENNReal) / (b : ENNReal)) atTop := by
  rw [ugamma_eq_liminf_nat]
  apply le_antisymm
  · apply liminf_div_le_of_eventually_add 0
    rw [Filter.eventually_atTop]
    refine ⟨1, fun b hb => ?_⟩
    have := W_sub_A_mem hq hm hL hb t
    unfold W_cut at this
    omega
  · apply liminf_div_le_of_eventually_add 1
    rw [Filter.eventually_atTop]
    refine ⟨1, fun b hb => ?_⟩
    have := W_sub_A_mem hq hm hL hb t
    unfold W_cut at this
    omega

theorem ugamma_eq_W_cut {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    ugamma q m L hm hL t =
      Filter.liminf (fun b : ℕ => (W_cut q m L b hm hL t : ENNReal) / (b : ENNReal)) atTop := by
  rw [ugamma_eq_liminf_nat]
  apply le_antisymm
  · apply liminf_div_le_of_eventually_add 0
    rw [Filter.eventually_atTop]
    refine ⟨1, fun b hb => ?_⟩
    have := W_sub_A_mem hq hm hL hb t
    omega
  · apply liminf_div_le_of_eventually_add 2
    rw [Filter.eventually_atTop]
    refine ⟨1, fun b hb => ?_⟩
    have := W_sub_A_mem hq hm hL hb t
    omega

theorem ogamma_eq_s_cut {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    ogamma q m L hm hL t =
      Filter.limsup (fun b : ℕ => (s_cut q m L b hm hL t : ENNReal) / (b : ENNReal)) atTop := by
  rw [ogamma_eq_limsup_nat]
  apply le_antisymm
  · apply limsup_div_le_of_eventually_add 0
    rw [Filter.eventually_atTop]
    refine ⟨1, fun b hb => ?_⟩
    have := W_sub_A_mem hq hm hL hb t
    unfold W_cut at this
    omega
  · apply limsup_div_le_of_eventually_add 1
    rw [Filter.eventually_atTop]
    refine ⟨1, fun b hb => ?_⟩
    have := W_sub_A_mem hq hm hL hb t
    unfold W_cut at this
    omega

theorem ogamma_eq_W_cut {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    ogamma q m L hm hL t =
      Filter.limsup (fun b : ℕ => (W_cut q m L b hm hL t : ENNReal) / (b : ENNReal)) atTop := by
  rw [ogamma_eq_limsup_nat]
  apply le_antisymm
  · apply limsup_div_le_of_eventually_add 0
    rw [Filter.eventually_atTop]
    refine ⟨1, fun b hb => ?_⟩
    have := W_sub_A_mem hq hm hL hb t
    omega
  · apply limsup_div_le_of_eventually_add 2
    rw [Filter.eventually_atTop]
    refine ⟨1, fun b hb => ?_⟩
    have := W_sub_A_mem hq hm hL hb t
    omega

theorem ugamma_pos {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    (1 : ENNReal) / ((m * q ^ m : ℕ) : ENNReal) ≤ ugamma q m L hm hL t ∧
      0 < ugamma q m L hm hL t := by
  rw [ugamma_eq_liminf_nat]
  set M := m * q ^ m
  have hMpos : 0 < M := Nat.mul_pos hm (pow_pos hq m)
  have hM0 : (M : ENNReal) ≠ 0 := by simp [hMpos.ne']
  have hMtop : (M : ENNReal) ≠ ⊤ := by simp
  have hlb : (1 : ENNReal) / (M : ENNReal) ≤
      Filter.liminf (fun b : ℕ => (A_cut q m L b hm hL t : ENNReal) / (b : ENNReal)) atTop := by
    by_contra hlt
    push Not at hlt
    obtain ⟨v, hv1, hv2⟩ := exists_between hlt
    have hpos : 0 < (1 : ENNReal) / (M : ENNReal) - v := tsub_pos_of_lt hv2
    have hinv := (tendsto_const_div_nat_zero 1).eventually (gt_mem_nhds hpos)
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hv1
    obtain ⟨b, hfb, h1b, hb1⟩ :=
      (hfreq.and_eventually (hinv.and (Filter.eventually_ge_atTop (max M 1)))).exists
    have hbpos : 0 < b := by omega
    have hb0 : (b : ENNReal) ≠ 0 := by simp [hbpos.ne']
    have hbtop : (b : ENNReal) ≠ ⊤ := by simp
    have hlin := A_cut_ge_linear hq hm hL (by omega : 1 ≤ b) t
    have hnat : b ≤ M * (A_cut q m L b hm hL t + 1) := by
      have hdm := Nat.div_add_mod (b - 1) M
      have hmod := Nat.mod_lt (b - 1) hMpos
      have hmul : M * ((b - 1) / M) ≤ M * A_cut q m L b hm hL t := Nat.mul_le_mul_left M hlin
      rw [Nat.mul_add, mul_one]
      omega
    have henn : (b : ENNReal) ≤ (M : ENNReal) * ((A_cut q m L b hm hL t : ENNReal) + 1) := by
      exact_mod_cast hnat
    have hdiv1 : (1 : ENNReal) / (M : ENNReal) ≤
        ((A_cut q m L b hm hL t : ENNReal) + 1) / (b : ENNReal) := by
      calc (1 : ENNReal) / (M : ENNReal)
          = ((b : ENNReal) * 1) / ((b : ENNReal) * (M : ENNReal)) :=
            (ENNReal.mul_div_mul_left 1 (M : ENNReal) hb0 hbtop).symm
        _ = (b : ENNReal) / ((M : ENNReal) * (b : ENNReal)) := by rw [mul_one, mul_comm (b : ENNReal)]
        _ ≤ ((M : ENNReal) * ((A_cut q m L b hm hL t : ENNReal) + 1)) / ((M : ENNReal) * (b : ENNReal)) :=
            ENNReal.div_le_div_right henn _
        _ = ((A_cut q m L b hm hL t : ENNReal) + 1) / (b : ENNReal) :=
            ENNReal.mul_div_mul_left _ _ hM0 hMtop
    have hsum : ((A_cut q m L b hm hL t : ENNReal) + 1) / (b : ENNReal) < (1 : ENNReal) / (M : ENNReal) := by
      rw [ENNReal.add_div]
      have hsub : v + ((1 : ENNReal) / (M : ENNReal) - v) = (1 : ENNReal) / (M : ENNReal) :=
        add_tsub_cancel_of_le hv2.le
      calc (A_cut q m L b hm hL t : ENNReal) / (b : ENNReal) + (1 : ENNReal) / (b : ENNReal)
          < v + ((1 : ENNReal) / (M : ENNReal) - v) := ENNReal.add_lt_add hfb h1b
        _ = (1 : ENNReal) / (M : ENNReal) := hsub
    exact absurd hdiv1 (not_le_of_gt hsum)
  exact ⟨hlb, lt_of_lt_of_le (ENNReal.div_pos one_ne_zero hMtop) hlb⟩

theorem ogamma_lt_top {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    ogamma q m L hm hL t ≤ ((L * q ^ L : ℕ) : ENNReal) ∧
      ogamma q m L hm hL t < ⊤ := by
  rw [ogamma_eq_s_cut hq hm hL t]
  set K := L * q ^ L
  have hle : Filter.limsup (fun b : ℕ => (s_cut q m L b hm hL t : ENNReal) / (b : ENNReal)) atTop ≤
      (K : ENNReal) := by
    by_contra hgt
    push Not at hgt
    obtain ⟨v, hv1, hv2⟩ := exists_between hgt
    have hpos : 0 < v - (K : ENNReal) := tsub_pos_of_lt hv1
    have hinv := (tendsto_const_div_nat_zero L).eventually_lt tendsto_const_nhds hpos
    have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hv2
    obtain ⟨b, hfb, hLb, hb1⟩ :=
      (hfreq.and_eventually (hinv.and (Filter.eventually_ge_atTop 1))).exists
    have hbpos : 0 < b := hb1
    have hb0 : (b : ENNReal) ≠ 0 := by simp [hbpos.ne']
    have hbtop : (b : ENNReal) ≠ ⊤ := by simp
    have hlin := s_cut_le_linear hq hm hL hb1 t
    have hnat : s_cut q m L b hm hL t ≤ K * b + L := by
      have hmul : L * (q ^ L * (b - 1) + 1) ≤ K * b + L := by
        have h1 : L * (q ^ L * (b - 1) + 1) = L * (q ^ L * (b - 1)) + L := by ring
        have h2 : L * (q ^ L * (b - 1)) ≤ K * b := by
          calc L * (q ^ L * (b - 1)) = K * (b - 1) := by ring
            _ ≤ K * b := Nat.mul_le_mul_left K (Nat.sub_le b 1)
        omega
      exact hlin.trans hmul
    have henn : (s_cut q m L b hm hL t : ENNReal) ≤ (K : ENNReal) * (b : ENNReal) + (L : ENNReal) := by
      exact_mod_cast hnat
    have hdiv : (s_cut q m L b hm hL t : ENNReal) / (b : ENNReal) ≤
        (K : ENNReal) + (L : ENNReal) / (b : ENNReal) := by
      calc (s_cut q m L b hm hL t : ENNReal) / (b : ENNReal)
          ≤ ((K : ENNReal) * (b : ENNReal) + (L : ENNReal)) / (b : ENNReal) :=
            ENNReal.div_le_div_right henn _
        _ = ((K : ENNReal) * (b : ENNReal)) / (b : ENNReal) + (L : ENNReal) / (b : ENNReal) :=
            ENNReal.add_div
        _ = (K : ENNReal) + (L : ENNReal) / (b : ENNReal) := by
            rw [ENNReal.mul_div_cancel_right hb0 hbtop]
    have hlt_v : (s_cut q m L b hm hL t : ENNReal) / (b : ENNReal) < v := by
      calc (s_cut q m L b hm hL t : ENNReal) / (b : ENNReal)
          ≤ (K : ENNReal) + (L : ENNReal) / (b : ENNReal) := hdiv
        _ < (K : ENNReal) + (v - (K : ENNReal)) := ENNReal.add_lt_add_left (by simp) hLb
        _ = v := add_tsub_cancel_of_le hv1.le
    exact absurd hlt_v (not_lt_of_ge hfb.le)
  exact ⟨hle, lt_of_le_of_lt hle (by simp)⟩

theorem gamma_equal_length {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (t : Player) :
    ugamma q m m hm hm t = 1 ∧ ogamma q m m hm hm t = 1 := by
  rw [ugamma_eq_s_cut hq hm hm t, ogamma_eq_s_cut hq hm hm t]
  have hev : (fun b : ℕ => (s_cut q m m b hm hm t : ENNReal) / (b : ENNReal)) =ᶠ[atTop] fun _ => 1 := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun b hb => ?_⟩
    have hb1 : 1 ≤ b := Set.mem_Ici.mp hb
    dsimp only
    rw [(equal_length_exact hq hm hb1 t).2.1]
    exact ENNReal.div_self (by simp; omega) (by simp)
  rw [Filter.liminf_congr hev, Filter.limsup_congr hev]
  exact ⟨Filter.liminf_const 1, Filter.limsup_const 1⟩

theorem ugamma_prefix_mono {q m L₁ L₂ : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL1 : 1 ≤ L₁)
    (h12 : L₁ ≤ L₂) (t : Player) :
    ugamma q m L₁ hm hL1 t ≤ ugamma q m L₂ hm (by omega) t := by
  rw [ugamma_eq_liminf_nat, ugamma_eq_liminf_nat]
  apply liminf_div_le_of_eventually_add 0
  rw [Filter.eventually_atTop]
  exact ⟨1, fun b hb => by simpa using (prefix_monotonicity hq hm hL1 h12 hb t).2.1⟩

theorem ogamma_prefix_mono {q m L₁ L₂ : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL1 : 1 ≤ L₁)
    (h12 : L₁ ≤ L₂) (t : Player) :
    ogamma q m L₁ hm hL1 t ≤ ogamma q m L₂ hm (by omega) t := by
  rw [ogamma_eq_limsup_nat, ogamma_eq_limsup_nat]
  apply limsup_div_le_of_eventually_add 0
  rw [Filter.eventually_atTop]
  exact ⟨1, fun b hb => by simpa using (prefix_monotonicity hq hm hL1 h12 hb t).2.1⟩

private lemma tendsto_s_cut_atTop {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    Tendsto (fun a : ℕ => s_cut q m L a hm hL t) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set M := m * q ^ m
  refine ⟨B * M + M + 1, fun a ha => ?_⟩
  have h1 := A_cut_ge_linear hq hm hL (by omega : 1 ≤ a) t
  have h2 := W_sub_A_mem hq hm hL (by omega : 1 ≤ a) t
  unfold W_cut at h2
  have hMpos : 0 < M := Nat.mul_pos hm (pow_pos hq m)
  have hdiv : B + 1 ≤ (a - 1) / M := (Nat.le_div_iff_mul_le hMpos).mpr (by
    calc (B + 1) * M = B * M + M := by ring
      _ ≤ a - 1 := by omega)
  have hAs : A_cut q m L a hm hL t ≤ s_cut q m L a hm hL t := by omega
  exact le_trans (by omega) (le_trans hdiv (le_trans h1 hAs))

private lemma tendsto_W_cut_atTop {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    Tendsto (fun b : ℕ => W_cut q m L b hm hL t) atTop atTop := by
  have h := tendsto_s_cut_atTop hq hm hL t
  rw [Filter.tendsto_atTop_atTop] at h ⊢
  intro B
  obtain ⟨N, hN⟩ := h B
  exact ⟨N, fun b hb => by unfold W_cut; have := hN b hb; omega⟩

private lemma ennreal_inv_lt_iff_one_lt_mul {a b : ENNReal} (ha0 : a ≠ 0) (hatop : a ≠ ⊤) :
    a⁻¹ < b ↔ 1 < a * b := by
  calc a⁻¹ < b ↔ a * a⁻¹ < a * b := (ENNReal.mul_lt_mul_iff_right ha0 hatop).symm
    _ ↔ 1 < a * b := by rw [ENNReal.mul_inv_cancel ha0 hatop]

private lemma ennreal_mul_lt_one_iff_lt_inv {a b : ENNReal} (ha0 : a ≠ 0) (hatop : a ≠ ⊤) :
    a * b < 1 ↔ b < a⁻¹ := by
  calc a * b < 1 ↔ a * b < a * a⁻¹ := by rw [ENNReal.mul_inv_cancel ha0 hatop]
    _ ↔ b < a⁻¹ := ENNReal.mul_lt_mul_iff_right ha0 hatop

private lemma ennreal_div_mul_div_self {a b : ENNReal} (ha0 : a ≠ 0) (hatop : a ≠ ⊤)
    (hb0 : b ≠ 0) (hbtop : b ≠ ⊤) :
    (a / b) * (b / a) = 1 := by
  calc (a / b) * (b / a) = (a * b⁻¹) * (b * a⁻¹) := by simp [div_eq_mul_inv]
    _ = (a * a⁻¹) * (b * b⁻¹) := by ring
    _ = 1 * 1 := by rw [ENNReal.mul_inv_cancel ha0 hatop, ENNReal.mul_inv_cancel hb0 hbtop]
    _ = 1 := one_mul 1

private lemma ogamma_eq_swap {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    ogamma q m L hm hL t = ogamma q m L hm hL t.swap := by
  cases t
  · exact ogamma_starter_indep hq hm hL
  · exact (ogamma_starter_indep hq hm hL).symm

theorem ugamma_reciprocity {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    ugamma q L m hL hm t = (ogamma q m L hm hL t)⁻¹ := by
  apply ENNReal.eq_inv_of_mul_eq_one_left
  have hu_pos : 0 < ugamma q L m hL hm t := (ugamma_pos hq hL hm t).2
  have ho_pos : 0 < ogamma q m L hm hL t :=
    lt_of_lt_of_le (ugamma_pos hq hm hL t).2 (by
      rw [ugamma_eq_liminf_nat, ogamma_eq_limsup_nat]
      exact Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
  have ho_top : ogamma q m L hm hL t < ⊤ := (ogamma_lt_top hq hm hL t).2
  have hu_top : ugamma q L m hL hm t < ⊤ :=
    lt_of_le_of_lt (by
      rw [ugamma_eq_liminf_nat, ogamma_eq_limsup_nat]
      exact Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
      (ogamma_lt_top hq hL hm t).2
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hc_sup : ∀ c < ugamma q L m hL hm t, ∀ d < ogamma q m L hm hL t, c * d ≤ 1 := by
      intro c hc d hd
      rw [ugamma_eq_liminf_nat] at hc
      rw [ogamma_eq_swap hq hm hL t] at hd
      have hd_s : d < Filter.limsup (fun a : ℕ => (s_cut q m L a hm hL t.swap : ENNReal) / (a : ENNReal)) atTop := by
        rwa [← ogamma_eq_s_cut hq hm hL t.swap]
      have hev_c : ∀ᶠ b in atTop, c < (A_cut q L m b hL hm t : ENNReal) / (b : ENNReal) :=
        Filter.eventually_lt_of_lt_liminf hc
      rw [Filter.eventually_atTop] at hev_c
      obtain ⟨B₀, hB₀⟩ := hev_c
      have htend := tendsto_s_cut_atTop hq hm hL t.swap
      rw [Filter.tendsto_atTop_atTop] at htend
      obtain ⟨A₀, hA₀⟩ := htend (max B₀ 1)
      have hfreq_d : ∃ᶠ a in atTop, d < (s_cut q m L a hm hL t.swap : ENNReal) / (a : ENNReal) :=
        Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hd_s
      obtain ⟨a, ha_d, ha_ge⟩ := (hfreq_d.and_eventually (Filter.eventually_ge_atTop (max A₀ 1))).exists
      set b := s_cut q m L a hm hL t.swap
      have hb_ge : max B₀ 1 ≤ b := hA₀ a (by omega)
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have hcb := hB₀ b (by omega)
      have hdual := (role_duality_s hq hm hL hb1 ha1 t.swap).mp le_rfl
      rw [Player.swap_swap] at hdual
      have hb0 : (b : ENNReal) ≠ 0 := by simp [show b ≠ 0 by omega]
      have hbtop : (b : ENNReal) ≠ ⊤ := by simp
      have ha0 : (a : ENNReal) ≠ 0 := by simp [show a ≠ 0 by omega]
      have hatop : (a : ENNReal) ≠ ⊤ := by simp
      have h1 : c * d ≤ ((a : ENNReal) / (b : ENNReal)) * ((b : ENNReal) / (a : ENNReal)) := by
        have hA_le : (A_cut q L m b hL hm t : ENNReal) ≤ (a : ENNReal) := by exact_mod_cast hdual.le
        have hcb_le : c ≤ (a : ENNReal) / (b : ENNReal) :=
          hcb.le.trans (ENNReal.div_le_div_right hA_le _)
        exact mul_le_mul' hcb_le ha_d.le
      exact h1.trans (ennreal_div_mul_div_self ha0 hatop hb0 hbtop).le
    have hleft : ∀ c < ugamma q L m hL hm t, c * ogamma q m L hm hL t ≤ 1 := by
      intro c hc
      by_contra hcgt
      push Not at hcgt
      have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hcgt
      have hctop : c ≠ ⊤ := ne_top_of_lt (lt_trans hc hu_top)
      have hdiv : c⁻¹ < ogamma q m L hm hL t := (ennreal_inv_lt_iff_one_lt_mul hc0 hctop).mpr hcgt
      obtain ⟨d, hd1, hd2⟩ := exists_between hdiv
      have hcd := hc_sup c hc d hd2
      have h1lt : 1 < c * d := (ennreal_inv_lt_iff_one_lt_mul hc0 hctop).mp hd1
      exact absurd (h1lt.trans_le hcd) (lt_irrefl 1)
    have hdiv : (ogamma q m L hm hL t)⁻¹ < ugamma q L m hL hm t := by
      rw [ennreal_inv_lt_iff_one_lt_mul ho_pos.ne' ho_top.ne, mul_comm]
      exact hgt
    obtain ⟨c, hc1, hc2⟩ := exists_between hdiv
    have hco := hleft c hc2
    have h1lt : 1 < c * ogamma q m L hm hL t := by
      rw [mul_comm]
      exact (ennreal_inv_lt_iff_one_lt_mul ho_pos.ne' ho_top.ne).mp hc1
    exact absurd (h1lt.trans_le hco) (lt_irrefl 1)
  · by_contra hlt
    push Not at hlt
    have hinv_u : ugamma q L m hL hm t < (ogamma q m L hm hL t)⁻¹ := by
      rw [← ennreal_mul_lt_one_iff_lt_inv ho_pos.ne' ho_top.ne, mul_comm]
      exact hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between hinv_u
    have hc_mul : c * ogamma q m L hm hL t < 1 := by
      rw [mul_comm]
      exact (ennreal_mul_lt_one_iff_lt_inv ho_pos.ne' ho_top.ne).mpr hc2
    have hc_top : c ≠ ⊤ := ne_top_of_lt (hc2.trans_le le_top)
    have hc_pos : 0 < c := lt_of_lt_of_le hu_pos hc1.le
    have hinv_c : ogamma q m L hm hL t < c⁻¹ :=
      (ennreal_mul_lt_one_iff_lt_inv hc_pos.ne' hc_top).mp hc_mul
    obtain ⟨d, hd1, hd2⟩ := exists_between hinv_c
    have hcd : c * d < 1 := (ennreal_mul_lt_one_iff_lt_inv hc_pos.ne' hc_top).mpr hd2
    have hc_W : Filter.liminf (fun b : ℕ => (W_cut q L m b hL hm t : ENNReal) / (b : ENNReal)) atTop < c := by
      rwa [← ugamma_eq_W_cut hq hL hm t]
    have hd_A : Filter.limsup (fun a : ℕ => (A_cut q m L a hm hL t.swap : ENNReal) / (a : ENNReal)) atTop < d := by
      rw [← ogamma_eq_limsup_nat hm hL t.swap]
      rw [ogamma_eq_swap hq hm hL t] at hd1
      exact hd1
    have hev_d : ∀ᶠ a in atTop, (A_cut q m L a hm hL t.swap : ENNReal) / (a : ENNReal) < d :=
      Filter.eventually_lt_of_limsup_lt hd_A
    rw [Filter.eventually_atTop] at hev_d
    obtain ⟨A₀, hA₀⟩ := hev_d
    have htend := tendsto_W_cut_atTop hq hL hm t
    rw [Filter.tendsto_atTop_atTop] at htend
    obtain ⟨B₀, hB₀⟩ := htend (max A₀ 1)
    have hfreq_c : ∃ᶠ b in atTop, (W_cut q L m b hL hm t : ENNReal) / (b : ENNReal) < c :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hc_W
    obtain ⟨b, hbc, hb_ge⟩ := (hfreq_c.and_eventually (Filter.eventually_ge_atTop (max B₀ 1))).exists
    set a := W_cut q L m b hL hm t
    have hb1 : 1 ≤ b := by omega
    have ha_ge : max A₀ 1 ≤ a := hB₀ b (by omega)
    have ha1 : 1 ≤ a := by omega
    have had := hA₀ a (by omega)
    have hs_lt : s_cut q L m b hL hm t < a := by simp only [a, W_cut]; omega
    have hdual := (role_duality_A hq hm hL hb1 ha1 t.swap).mpr (by simpa [Player.swap_swap] using hs_lt)
    have hb0 : (b : ENNReal) ≠ 0 := by simp [show b ≠ 0 by omega]
    have hbtop : (b : ENNReal) ≠ ⊤ := by simp
    have ha0 : (a : ENNReal) ≠ 0 := by simp [show a ≠ 0 by omega]
    have hatop : (a : ENNReal) ≠ ⊤ := by simp
    have h1 : 1 = ((a : ENNReal) / (b : ENNReal)) * ((b : ENNReal) / (a : ENNReal)) :=
      (ennreal_div_mul_div_self ha0 hatop hb0 hbtop).symm
    have hb_le : (b : ENNReal) ≤ (A_cut q m L a hm hL t.swap : ENNReal) := by exact_mod_cast hdual
    have h2 : ((a : ENNReal) / (b : ENNReal)) * ((b : ENNReal) / (a : ENNReal)) ≤ c * d :=
      mul_le_mul' hbc.le ((ENNReal.div_le_div_right hb_le _).trans had.le)
    rw [← h1] at h2
    exact absurd (h2.trans_lt hcd) (lt_irrefl 1)

theorem ogamma_reciprocity {q m L : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hL : 1 ≤ L) (t : Player) :
    ogamma q L m hL hm t = (ugamma q m L hm hL t)⁻¹ := by
  have h := ugamma_reciprocity hq hL hm t
  rw [h, inv_inv]

end Frontier
