import FrontierLean.Greedy
import FrontierLean.Race

/-!
# Online greedy scorer `S_P`, analytical reachability, `tab:214-potentials` certificate, and `thm:exact-214(1)`

Paper: `paper.tex`,
* §2.1 Lemma 2.2(2) (`lem:greedy`): online finite-state scorer `S_P(q,m,L)`;
* §3.2 Definition 3.2(1) (`def:certificates`): two-sided support-restricted certificate `(\star_\A)`;
* §4 / Appendix `tab:214-potentials` & Theorem 4.12 (`thm:exact-214`):
  (1) deterministic complement-reply upper bound `W_b^\A(2,1,4) ≤ 4b - 1`, `W_b^\B(2,1,4) ≤ 4b`
      (and same for `(2,1,3)` by prefix monotonicity),
  (2) kernel-checked `(\star_\A)` verification of `tab:214-potentials` across all 16 binary targets
      and all 1,488 reachable 2-ply transitions (`by decide` via nested `allBelow` loops, zero extra
      assumptions, purely kernel-reduced), lifted semantically to reachable states of `S_P(2,1,4)`.
-/

namespace Frontier

/-! ### 1. Exact online greedy scorer automaton `S_P(q,m,L)` (`lem:greedy(2)`) -/

/-- State of the single-pattern quotient greedy scorer `S_P(q, m, L)`. -/
structure SPState (q m L : ℕ) where
  suf : List (Fin q)
  agesM : (Fin m → Fin q) → ℕ
  ageP : ℕ

/-- Initial state `([], (m), L)` of `S_P(q, m, L)`. -/
def spInit (q m L : ℕ) : SPState q m L :=
  ⟨[], fun _ => m, L⟩

/-- One-symbol transition `(st, x) ↦ (st', rA, rB)` of `S_P(q, m, L)`. -/
def spStep {q : ℕ} (P : List (Fin q)) (m L : ℕ) (st : SPState q m L) (x : Fin q) :
    SPState q m L × ((Fin m → Fin q) → ℕ) × ℕ :=
  let ns := st.suf ++ [x]
  let rA : (Fin m → Fin q) → ℕ := fun w =>
    if m ≤ ns.length ∧ List.ofFn w <:+ ns ∧ min (st.agesM w + 1) m = m then 1 else 0
  let agesM' : (Fin m → Fin q) → ℕ := fun w =>
    if rA w = 1 then 0 else min (st.agesM w + 1) m
  let naP := min (st.ageP + 1) L
  let rB := if L ≤ ns.length ∧ P <:+ ns ∧ naP = L then 1 else 0
  let ageP' := if rB = 1 then 0 else naP
  let Mmax := max m L
  let suf' := ns.drop (ns.length - (Mmax - 1))
  (⟨suf', agesM', ageP'⟩, rA, rB)

/-- Fold accumulator for `spRun`. -/
def spRunAux {q : ℕ} (P : List (Fin q)) (m L : ℕ)
    (acc : SPState q m L × ((Fin m → Fin q) → ℕ) × ℕ) (x : Fin q) :
    SPState q m L × ((Fin m → Fin q) → ℕ) × ℕ :=
  let res := spStep P m L acc.1 x
  (res.1, fun w => acc.2.1 w + res.2.1 w, acc.2.2 + res.2.2)

/-- Run `S_P(q, m, L)` on word `s`, returning final state and accumulated `nu` counters. -/
def spRun {q : ℕ} (P : List (Fin q)) (m L : ℕ) (s : List (Fin q)) :
    SPState q m L × ((Fin m → Fin q) → ℕ) × ℕ :=
  s.foldl (spRunAux P m L) (spInit q m L, fun _ => 0, 0)

lemma spRun_nil {q : ℕ} (P : List (Fin q)) (m L : ℕ) :
    spRun P m L [] = (spInit q m L, fun _ => 0, 0) := rfl

lemma spRun_append_singleton {q : ℕ} (P : List (Fin q)) (m L : ℕ) (s : List (Fin q)) (x : Fin q) :
    spRun P m L (s ++ [x]) = spRunAux P m L (spRun P m L s) x := by
  unfold spRun
  simp

private def GreedyCooldown {α : Type*} [DecidableEq α] (w s : List α) (age : ℕ) : Prop :=
  (greedyStarts w s = [] ∧ age = w.length) ∨
  (∃ u_last ∈ greedyStarts w s, (∀ u ∈ greedyStarts w s, u ≤ u_last) ∧
    age = min w.length (s.length - (u_last + w.length)))

private lemma suffix_drop_iff {α : Type*} {w s : List α} {K : ℕ} {x : α}
    (_hw1 : 1 ≤ w.length) (hwK : w.length ≤ K + 1) :
    (w.length ≤ (s.drop (s.length - K) ++ [x]).length ∧ w <:+ s.drop (s.length - K) ++ [x]) ↔
      w <:+ s ++ [x] := by
  have hdrop : s.drop (s.length - K) ++ [x] = (s ++ [x]).drop (s.length - K) := by
    rw [List.drop_append_of_le_length (Nat.sub_le _ _)]
  rw [hdrop]
  constructor
  · rintro ⟨_, hs⟩
    exact hs.trans (List.drop_suffix _ _)
  · intro hs
    have hlen := hs.length_le
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hk_le : s.length - K ≤ s.length + 1 - w.length := by omega
    refine ⟨?_, ?_⟩
    · simp only [List.length_drop, List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [List.suffix_iff_eq_drop] at hs ⊢
      rw [List.drop_drop, List.length_drop]
      have heq : s.length - K + ((s ++ [x]).length - (s.length - K) - w.length) =
          (s ++ [x]).length - w.length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      rw [heq]
      exact hs

private lemma greedyCooldown_step {α : Type*} [DecidableEq α] {w s : List α} {x : α} {age : ℕ}
    (hw : w ≠ []) (hcd : GreedyCooldown w s age) :
    (min (age + 1) w.length = w.length ↔
      ∀ u ∈ greedyStarts w s, u + w.length + w.length ≤ s.length + 1) ∧
    GreedyCooldown w (s ++ [x])
      (if w <:+ s ++ [x] ∧ min (age + 1) w.length = w.length then 0 else min (age + 1) w.length) := by
  have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hiff : min (age + 1) w.length = w.length ↔
      ∀ u ∈ greedyStarts w s, u + w.length + w.length ≤ s.length + 1 := by
    rcases hcd with ⟨hg, rfl⟩ | ⟨u_last, hul, hmax, rfl⟩
    · simp [hg]
    · have hle_u : u_last + w.length ≤ s.length := by
        have hpk := nu_isPacking w s
        rw [isPacking_iff] at hpk
        exact (hpk.2 u_last hul).add_length_le hw
      constructor
      · intro h u hu
        have hu_le := hmax u hu
        omega
      · intro h
        have := h u_last hul
        omega
  refine ⟨hiff, ?_⟩
  have hgs := greedyStarts_append_singleton w s x hw
  unfold newOcc at hgs
  by_cases hnew : w <:+ s ++ [x] ∧ min (age + 1) w.length = w.length
  · have hnew' : w <:+ s ++ [x] ∧ ∀ u ∈ greedyStarts w s, u + w.length + w.length ≤ s.length + 1 :=
      ⟨hnew.1, hiff.mp hnew.2⟩
    rw [ite_eq_left hnew]
    unfold GreedyCooldown
    rw [hgs, ite_eq_left hnew']
    right
    refine ⟨s.length + 1 - w.length, by simp, ?_, ?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · have := hnew'.2 u hu; omega
      · simp at hu; omega
    · have hlen := hnew.1.length_le
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega
  · have hnew' : ¬ (w <:+ s ++ [x] ∧ ∀ u ∈ greedyStarts w s, u + w.length + w.length ≤ s.length + 1) := by
      rintro ⟨h1, h2⟩
      exact hnew ⟨h1, hiff.mpr h2⟩
    rw [ite_eq_right hnew]
    unfold GreedyCooldown
    rw [hgs, ite_eq_right hnew', List.append_nil]
    rcases hcd with ⟨hg, rfl⟩ | ⟨u_last, hul, hmax, rfl⟩
    · left
      refine ⟨hg, by omega⟩
    · right
      refine ⟨u_last, hul, hmax, ?_⟩
      have hlen := (nu_isPacking w s)
      rw [isPacking_iff] at hlen
      have hu_add := (hlen.2 u_last hul).add_length_le hw
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private lemma ite_newOcc_eq_one {α : Type*} [DecidableEq α] (w s : List α) (x : α) :
    ((if newOcc w s x then (1 : ℕ) else 0) = 1) ↔ newOcc w s x := by
  split_ifs with h <;> simp [h]

/-- **Lemma 2.2(2)**: `spRun` maintains the length-`(max m L - 1)` suffix and cooldown registers,
and its accumulated counters coincide identically with `nu (List.ofFn w) s` and `nu P s`. -/
theorem spRun_nu {q m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) {P : List (Fin q)} (hP : P.length = L)
    (s : List (Fin q)) :
    (spRun P m L s).1.suf = s.drop (s.length - (max m L - 1)) ∧
    (∀ w : Fin m → Fin q, GreedyCooldown (List.ofFn w) s ((spRun P m L s).1.agesM w) ∧
      (spRun P m L s).2.1 w = nu (List.ofFn w) s) ∧
    (GreedyCooldown P s (spRun P m L s).1.ageP ∧ (spRun P m L s).2.2 = nu P s) := by
  have hPne : P ≠ [] := by intro h; rw [h] at hP; simp at hP; omega
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [spRun, spInit], fun w => ?_, ?_⟩
    · refine ⟨Or.inl ⟨by simp [greedyStarts, greedyAux.eq_1], by simp [spRun, spInit]⟩, ?_⟩
      simp [spRun, nu, greedyStarts, greedyAux.eq_1]
    · refine ⟨Or.inl ⟨by simp [greedyStarts, greedyAux.eq_1], by simp [spRun, spInit, hP]⟩, ?_⟩
      simp [spRun, nu, greedyStarts, greedyAux.eq_1]
  | append_singleton s x ih =>
    obtain ⟨ih_suf, ih_M, ih_P⟩ := ih
    rw [spRun_append_singleton]
    unfold spRunAux spStep
    dsimp only
    rw [ih_suf]
    set K := max m L - 1
    have hdrop : s.drop (s.length - K) ++ [x] = (s ++ [x]).drop (s.length - K) :=
      (List.drop_append_of_le_length (Nat.sub_le _ _)).symm
    have hsuf_eq : (s.drop (s.length - K) ++ [x]).drop
        ((s.drop (s.length - K) ++ [x]).length - K) = (s ++ [x]).drop ((s ++ [x]).length - K) := by
      rw [hdrop, List.drop_drop, List.length_drop]
      congr 1
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    refine ⟨hsuf_eq, fun w => ?_, ?_⟩
    · obtain ⟨hcdw, hnuw⟩ := ih_M w
      have hwne := ofFn_ne_nil hm w
      have hwlen : (List.ofFn w).length = m := by simp
      have hstep := greedyCooldown_step (x := x) hwne hcdw
      have hstep1' := hstep.1
      have hsuf_iff := suffix_drop_iff (w := List.ofFn w) (s := s) (K := K) (x := x)
        (by omega) (by omega)
      rw [hwlen] at hstep1' hsuf_iff
      have hrA : (if m ≤ (s.drop (s.length - K) ++ [x]).length ∧
          List.ofFn w <:+ s.drop (s.length - K) ++ [x] ∧
          min ((spRun P m L s).1.agesM w + 1) m = m then 1 else 0) =
          if newOcc (List.ofFn w) s x then 1 else 0 := by
        apply if_congr _ rfl rfl
        unfold newOcc
        rw [← hstep.1, hwlen, ← and_assoc, hsuf_iff]
      refine ⟨?_, ?_⟩
      · have hrA_eq : (if m ≤ (s.drop (s.length - K) ++ [x]).length ∧
            List.ofFn w <:+ s.drop (s.length - K) ++ [x] ∧
            min ((spRun P m L s).1.agesM w + 1) m = m then (1 : ℕ) else 0) = 1 ↔
            (List.ofFn w <:+ s ++ [x] ∧ min ((spRun P m L s).1.agesM w + 1) m = m) := by
          rw [hrA, ite_newOcc_eq_one]
          unfold newOcc
          rw [← hstep.1, hwlen]
        have hcd' := hstep.2
        rw [hwlen] at hcd'
        by_cases hcond : List.ofFn w <:+ s ++ [x] ∧ min ((spRun P m L s).1.agesM w + 1) m = m
        · have h1 : (if m ≤ (s.drop (s.length - K) ++ [x]).length ∧
              List.ofFn w <:+ s.drop (s.length - K) ++ [x] ∧
              min ((spRun P m L s).1.agesM w + 1) m = m then (1 : ℕ) else 0) = 1 :=
            hrA_eq.mpr hcond
          rw [ite_eq_left h1]
          rwa [ite_eq_left hcond] at hcd'
        · have h1 : (if m ≤ (s.drop (s.length - K) ++ [x]).length ∧
              List.ofFn w <:+ s.drop (s.length - K) ++ [x] ∧
              min ((spRun P m L s).1.agesM w + 1) m = m then (1 : ℕ) else 0) ≠ 1 := by
            intro hc; exact hcond (hrA_eq.mp hc)
          rw [ite_eq_right h1]
          rwa [ite_eq_right hcond] at hcd'
      · rw [hnuw, hrA, nu_append_singleton _ _ _ hwne]
    · obtain ⟨hcdP, hnuP⟩ := ih_P
      have hstep := greedyCooldown_step (x := x) hPne hcdP
      have hsuf_iff := suffix_drop_iff (w := P) (s := s) (K := K) (x := x)
        (by omega) (by omega)
      rw [hP] at hsuf_iff
      have hrB : (if L ≤ (s.drop (s.length - K) ++ [x]).length ∧
          P <:+ s.drop (s.length - K) ++ [x] ∧
          min ((spRun P m L s).1.ageP + 1) L = L then 1 else 0) =
          if newOcc P s x then 1 else 0 := by
        apply if_congr _ rfl rfl
        unfold newOcc
        rw [← hstep.1, hP, ← and_assoc, hsuf_iff]
      refine ⟨?_, ?_⟩
      · have hrB_eq : (if L ≤ (s.drop (s.length - K) ++ [x]).length ∧
            P <:+ s.drop (s.length - K) ++ [x] ∧
            min ((spRun P m L s).1.ageP + 1) L = L then (1 : ℕ) else 0) = 1 ↔
            (P <:+ s ++ [x] ∧ min ((spRun P m L s).1.ageP + 1) L = L) := by
          rw [hrB, ite_newOcc_eq_one]
          unfold newOcc
          rw [← hstep.1, hP]
        have hcd' := hstep.2
        rw [hP] at hcd'
        by_cases hcond : P <:+ s ++ [x] ∧ min ((spRun P m L s).1.ageP + 1) L = L
        · have h1 : (if L ≤ (s.drop (s.length - K) ++ [x]).length ∧
              P <:+ s.drop (s.length - K) ++ [x] ∧
              min ((spRun P m L s).1.ageP + 1) L = L then (1 : ℕ) else 0) = 1 :=
            hrB_eq.mpr hcond
          rw [ite_eq_left h1]
          rwa [ite_eq_left hcond] at hcd'
        · have h1 : (if L ≤ (s.drop (s.length - K) ++ [x]).length ∧
              P <:+ s.drop (s.length - K) ++ [x] ∧
              min ((spRun P m L s).1.ageP + 1) L = L then (1 : ℕ) else 0) ≠ 1 := by
            intro hc; exact hcond (hrB_eq.mp hc)
          rw [ite_eq_right h1]
          rwa [ite_eq_right hcond] at hcd'
      · rw [hnuP, hrB, nu_append_singleton _ _ _ hPne]

/-! ### 2. Exact analytical reachability invariant `ReachInv` for `S_P(q, m, L)` (`m ≤ L`) -/

/-- Exact analytical reachability invariant on `(suf, ageP)` for `S_P(q, m, L)` (`1 ≤ m ≤ L`).
Matches BFS `build_sp` 100% identically for `(2, 1, 3)` and `(2, 1, 4)`. -/
def ReachInv {q : ℕ} (P : List (Fin q)) (L : ℕ) (suf : List (Fin q)) (ageP : ℕ) : Prop :=
  suf.length ≤ L - 1 ∧ ageP ≤ L ∧
    if suf.length < L - 1 then ageP = L
    else (ageP = L ∨ (ageP < L ∧ P.drop (ageP + 1) <+: suf))

theorem reachInv_init {q : ℕ} (P : List (Fin q)) (L : ℕ) : ReachInv P L [] L := by
  unfold ReachInv
  split_ifs <;> simp

theorem reachInv_step {q m L : ℕ} (hm : 1 ≤ m) (hmL : m ≤ L) {P : List (Fin q)} (hP : P.length = L)
    (st : SPState q m L) (x : Fin q) (hinv : ReachInv P L st.suf st.ageP) :
    ReachInv P L (spStep P m L st x).1.suf (spStep P m L st x).1.ageP := by
  obtain ⟨hsl, hal, hcond⟩ := hinv
  unfold spStep ReachInv
  dsimp only
  have hmax : max m L = L := max_eq_right hmL
  rw [hmax]
  set ns := st.suf ++ [x]
  have hns_len : ns.length = st.suf.length + 1 := by simp [ns]
  have hsuf'_len : (ns.drop (ns.length - (L - 1))).length ≤ L - 1 := by
    rw [List.length_drop]; omega
  refine ⟨hsuf'_len, ?_, ?_⟩
  · split_ifs <;> omega
  · by_cases hlt : (ns.drop (ns.length - (L - 1))).length < L - 1
    · rw [ite_eq_left hlt]
      have hslt : st.suf.length < L - 1 := by
        rw [List.length_drop] at hlt
        omega
      rw [ite_eq_left hslt] at hcond
      rw [hcond]
      have hnotL : ¬ L ≤ ns.length := by omega
      simp [hnotL]
    · rw [ite_eq_right hlt]
      have hns_ge : L - 1 ≤ ns.length := by
        rw [List.length_drop] at hlt
        omega
      by_cases hrB : L ≤ ns.length ∧ P <:+ ns ∧ min (st.ageP + 1) L = L
      · rw [ite_eq_left hrB]
        simp only [↓reduceIte]
        right
        refine ⟨by omega, ?_⟩
        have hns_eq : ns.length = L := by omega
        have hPeq : P = ns := hrB.2.1.eq_of_length (by omega)
        rw [hns_eq, show L - (L - 1) = 1 by omega, hPeq]
      · rw [ite_eq_right hrB]
        simp only [Nat.zero_ne_one, ↓reduceIte]
        by_cases hslt : st.suf.length < L - 1
        · rw [ite_eq_left hslt] at hcond
          left; rw [hcond]; omega
        · rw [ite_eq_right hslt] at hcond
          have hseq : st.suf.length = L - 1 := by omega
          rcases hcond with hage | ⟨ha_lt, hpref⟩
          · left; rw [hage]; omega
          · by_cases ha1 : st.ageP + 1 = L
            · left; omega
            · right
              have hlt1 : st.ageP + 1 < L := by omega
              refine ⟨by omega, ?_⟩
              have hns_eq : ns.length = L := by omega
              rw [hns_eq, show L - (L - 1) = 1 by omega, show min (st.ageP + 1) L + 1 = (st.ageP + 1) + 1 by omega]
              have hdrop_ns : ns.drop 1 = st.suf.drop 1 ++ [x] := by
                have hpos : 1 ≤ st.suf.length := by omega
                simp only [ns]
                exact List.drop_append_of_le_length hpos
              rw [hdrop_ns]
              have h1 : (P.drop (st.ageP + 1)).drop 1 <+: st.suf.drop 1 := hpref.drop 1
              rw [List.drop_drop] at h1
              exact h1.trans (List.prefix_append _ _)

theorem spRun_reachInv {q m L : ℕ} (hm : 1 ≤ m) (hmL : m ≤ L) {P : List (Fin q)}
    (hP : P.length = L) (s : List (Fin q)) :
    ReachInv P L (spRun P m L s).1.suf (spRun P m L s).1.ageP := by
  induction s using List.reverseRecOn with
  | nil => exact reachInv_init P L
  | append_singleton s x ih =>
    rw [spRun_append_singleton]
    exact reachInv_step hm hmL hP _ x ih

/-! ### 3. Kernel-checked `(\star_\A)` certificate for `tab:214-potentials` (`γ(2,1,4) ≥ 4`) -/

/-- Pure `Nat` bounded universal quantifier for kernel `by decide` (avoids `List.range` `maxRecDepth`). -/
def allBelow (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allBelow k f && f k

lemma allBelow_iff {n : ℕ} {f : ℕ → Bool} : allBelow n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, fk⟩ i hi
      rcases (by omega : i < k ∨ i = k) with h | rfl
      · exact hk i h
      · exact fk
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

/-- Pure `Nat` bounded counter for transition-count verification. -/
def countBelow (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 => countBelow k f + f k

private def pow2Nat : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16

private def z0Code : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, c => if c == 0 then 1 else 0
  | 2, c => if c == 0 then 2 else if c % 2 == 0 then 1 else 0
  | _, c => if c == 0 then 3 else if c % 4 == 0 then 2 else if c % 2 == 0 then 1 else 0

/-- Twice the stationary policy probability `2 * p_rc(suf, x)` (`0`, `1`, or `2`). -/
def pRc2Code (len code x : ℕ) : ℕ :=
  if 2 ≤ len && code % 4 == 0 then (if x == 0 then 2 else 0)
  else if 2 ≤ len && code % 4 == 3 then (if x == 1 then 2 else 0)
  else 1

/-- Reachability predicate on `(pIdx, len, code, ageP)` matching `ReachInv` for `L = 4`. -/
def reach214Bool (pIdx len code ageP : ℕ) : Bool :=
  if len < 3 then ageP == 4
  else if ageP == 4 then true
  else if ageP == 0 then code == pIdx % 8
  else if ageP == 1 then code / 2 == pIdx % 4
  else if ageP == 2 then code / 4 == pIdx % 2
  else ageP == 3

private def lamCan6 (pIdx : ℕ) : ℕ × ℤ :=
  match pIdx with
  | 0 => (6, 0)
  | 1 => (6, 0)
  | 2 => (3, 3)
  | 3 => (3, 3)
  | 4 => (6, 0)
  | 5 => (2, 4)
  | 6 => (0, 6)
  | _ => (0, 6)

private def phiCan6 (pIdx len code ageP x : ℕ) : ℤ :=
  match pIdx with
  | 0 => 6 * (min (z0Code len code) ageP : ℤ)
  | 1 =>
    (if 2 ≤ len && code % 4 == 0 then (12 : ℤ) else 0) - (if x == 1 then (12 : ℤ) else 0)
  | 2 =>
    if len == 3 && code == 1 then (if x == 0 then (18 : ℤ) else (-6 : ℤ)) else 0
  | 3 =>
    if len == 3 && code == 1 then (if x == 1 then (18 : ℤ) else (-6 : ℤ)) else 0
  | 4 =>
    (if len == 3 && code == 2 && x == 0 then (12 : ℤ) else 0) -
    (if len == 3 && (code == 4 || code == 6) && x == 0 then (12 : ℤ) else 0) -
    (if len == 3 && (code == 1 || code == 7) && x == 1 then (12 : ℤ) else 0)
  | 5 =>
    let c1 := len == 3 && code == 2 && 3 ≤ ageP && x == 1
    let c2 := 2 ≤ len && code % 4 == 1 && 2 ≤ ageP && x == 0
    let c3 := 2 ≤ len && code % 4 == 1 && x == 1
    let c4 := ((2 ≤ len && code % 4 == 2) || (len == 3 && code == 5 && ageP == 0)) && x == 0
    (if c1 then (16 : ℤ) else 0) + (if c2 then (12 : ℤ) else 0) -
    (if c3 then (8 : ℤ) else 0) - (if c4 then (4 : ℤ) else 0)
  | 6 =>
    (if 2 ≤ len && code % 4 == 1 && x == 1 then (12 : ℤ) else 0) -
    (if 2 ≤ len && code % 4 == 2 && x == 1 then (12 : ℤ) else 0)
  | _ =>
    (if len == 3 && code == 3 then (12 : ℤ) else 0) -
    (if len == 3 && code == 7 then (12 : ℤ) else 0) -
    (if !(len == 3 && (code == 3 || code == 7)) && x == 0 then (12 : ℤ) else 0)

/-- `6 * λ_w^{(P)}` for any target `pIdx ∈ 0..15` and symbol `w ∈ {0, 1}`. -/
def lam6Code (pIdx w : ℕ) : ℤ :=
  let flip := 8 ≤ pIdx
  let pCan := if flip then 15 - pIdx else pIdx
  let (l0, l1) := lamCan6 pCan
  let w' := if flip then 1 - w else w
  if w' == 0 then l0 else l1

/-- `6 * φ^{(P)}((suf, ageP), x)` for any target `pIdx ∈ 0..15`. -/
def phi6Code (pIdx len code ageP x : ℕ) : ℤ :=
  let flip := 8 ≤ pIdx
  let pCan := if flip then 15 - pIdx else pIdx
  let code' := if flip then (pow2Nat len - 1) - code else code
  let x' := if flip then 1 - x else x
  phiCan6 pCan len code' ageP x'

/-- `12 * tilde{φ}^{(P)}(suf, ageP) = ∑_x (2 p_rc) * (6 φ)`. -/
def tildePhi12Code (pIdx len code ageP : ℕ) : ℤ :=
  (pRc2Code len code 0 : ℤ) * phi6Code pIdx len code ageP 0 +
  (pRc2Code len code 1 : ℤ) * phi6Code pIdx len code ageP 1

/-- Single coded step of `S_P(2, 1, 4)` returning `(len', code', ageP', rB)`. -/
def step214Code (pIdx len code ageP x : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let naP := min (ageP + 1) 4
  let rB := if len == 3 && code * 2 + x == pIdx && naP == 4 then 1 else 0
  let ageP' := if rB == 1 then 0 else naP
  let len' := min (len + 1) 3
  let code' := (code * 2 + x) % pow2Nat len'
  (len', code', ageP', rB)

/-- Cleared denominator-`12` `(\star_\A)` inequality (`≥ 0`) at a 2-ply transition `(x, y)`. -/
def starASlack12Code (pIdx len code ageP x y : ℕ) : ℤ :=
  let (len1, code1, ageP1, il1) := step214Code pIdx len code ageP x
  let (len2, code2, ageP2, il2) := step214Code pIdx len1 code1 ageP1 y
  let rA12 : ℤ := 2 * (lam6Code pIdx x + lam6Code pIdx y)
  let rB12 : ℤ := 48 * ((il1 + il2 : ℕ) : ℤ)
  rA12 - rB12 + 2 * phi6Code pIdx len code ageP x - tildePhi12Code pIdx len2 code2 ageP2

/-- Nested `allBelow` check of `(\star_\A)` across all 16 targets and all 1,488 reachable transitions. -/
def starACheck214 : Bool :=
  allBelow 16 fun pIdx =>
    allBelow 4 fun len =>
      allBelow (pow2Nat len) fun code =>
        allBelow 5 fun ageP =>
          if reach214Bool pIdx len code ageP then
            allBelow 2 fun x =>
              if pRc2Code len code x == 0 then true
              else allBelow 2 fun y =>
                decide (0 ≤ starASlack12Code pIdx len code ageP x y)
          else true

/-- Exact count of reachable support-restricted 2-ply transitions checked (`= 1,488`). -/
def transitionCount214 : ℕ :=
  countBelow 16 fun pIdx =>
    countBelow 4 fun len =>
      countBelow (pow2Nat len) fun code =>
        countBelow 5 fun ageP =>
          if reach214Bool pIdx len code ageP then
            countBelow 2 fun x =>
              if pRc2Code len code x == 0 then 0 else 2
          else 0

theorem starACheck214_eq_true : starACheck214 = true := by decide

theorem transitionCount214_eq : transitionCount214 = 1488 := by decide

/-! ### Semantic soundness bridge from `starACheck214_eq_true` to `S_P(2,1,4)` & `ℚ` -/

/-- Encode a binary word `l : List (Fin 2)` (MSB-first) as a natural number `< 2^|l|`. -/
def encodeBits : List (Fin 2) → ℕ
  | [] => 0
  | b :: rest => b.val * pow2Nat rest.length + encodeBits rest

private lemma encodeBits_lt {l : List (Fin 2)} (hl : l.length ≤ 4) :
    encodeBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [encodeBits]
  | cons b rest ih =>
    simp only [encodeBits, List.length_cons, pow_succ']
    have hpow : pow2Nat rest.length = 2 ^ rest.length := by
      have : rest.length ≤ 3 := by simp at hl; omega
      interval_cases rest.length <;> rfl
    rw [hpow]
    have hih := ih (by simp at hl; omega)
    fin_cases b <;> simp <;> omega

private lemma encodeBits_append_singleton {l : List (Fin 2)} (hl : l.length ≤ 3) (x : Fin 2) :
    encodeBits (l ++ [x]) = encodeBits l * 2 + x.val := by
  induction l with
  | nil => simp [encodeBits, pow2Nat]
  | cons b rest ih =>
    simp only [List.cons_append, encodeBits, List.length_append, List.length_cons, List.length_nil]
    have h1 : pow2Nat (rest.length + 1) = 2 * pow2Nat rest.length := by
      have : rest.length ≤ 2 := by simp at hl; omega
      interval_cases rest.length <;> rfl
    rw [h1, ih (by simp at hl; omega)]
    ring

private lemma encodeBits_injective {l₁ l₂ : List (Fin 2)} (hl1 : l₁.length ≤ 4) (hl2 : l₂.length ≤ 4)
    (hlen : l₁.length = l₂.length) (heq : encodeBits l₁ = encodeBits l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b1 r1 ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b2 r2 =>
      simp only [List.length_cons] at hlen hl1 hl2
      have hr : r1.length = r2.length := by omega
      simp only [encodeBits, hr] at heq
      have hpow : pow2Nat r2.length = 2 ^ r2.length := by
        have : r2.length ≤ 3 := by omega
        interval_cases r2.length <;> rfl
      have hlt1 : encodeBits r1 < 2 ^ r2.length := hr ▸ encodeBits_lt (by omega)
      have hlt2 : encodeBits r2 < 2 ^ r2.length := encodeBits_lt (by omega)
      rw [hpow] at heq
      have hbv : b1.val = b2.val := by
        fin_cases b1 <;> fin_cases b2 <;> simp at heq ⊢ <;> omega
      have hbe : b1 = b2 := Fin.ext hbv
      subst hbe
      congr 1
      exact ih (by omega) (by omega) hr (by omega)

private lemma encodeBits_drop {l : List (Fin 2)} (hl : l.length ≤ 4) {k : ℕ} (hk : k ≤ l.length) :
    encodeBits (l.drop k) = encodeBits l % 2 ^ (l.length - k) := by
  induction k generalizing l with
  | zero =>
    simp only [List.drop_zero, Nat.sub_zero]
    exact (Nat.mod_eq_of_lt (encodeBits_lt hl)).symm
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons b rest =>
      simp only [List.drop_succ_cons, List.length_cons] at hk hl ⊢
      have hih := ih (l := rest) (by omega) (by omega)
      rw [hih, encodeBits]
      have hpow : pow2Nat rest.length = 2 ^ rest.length := by
        have : rest.length ≤ 3 := by simp at hl; omega
        interval_cases rest.length <;> rfl
      rw [hpow]
      have hdiv : 2 ^ (rest.length + 1 - (k + 1)) ∣ 2 ^ rest.length :=
        Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := hdiv
      have hsub : rest.length + 1 - (k + 1) = rest.length - k := by omega
      rw [hsub] at hq ⊢
      rw [hq, mul_left_comm, Nat.mul_add_mod]

private lemma encodeBits_take_prefix {P suf : List (Fin 2)} (hP : P.length = 4)
    (hsuf : suf.length = 3) {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    P.drop k <+: suf ↔ encodeBits suf / 2 ^ (k - 1) = encodeBits P % 2 ^ (4 - k) := by
  have hdropP : (P.drop k).length = 4 - k := by simp [hP]
  have htakeS : (suf.take (4 - k)).length = 4 - k := by simp [hsuf]; omega
  have hpref_iff : P.drop k <+: suf ↔ P.drop k = suf.take (4 - k) := by
    constructor
    · rintro ⟨t, ht⟩
      rw [← ht, ← hdropP, List.take_left]
    · intro h
      rw [h]
      exact List.take_prefix _ _
  rw [hpref_iff]
  have henc_drop : encodeBits (P.drop k) = encodeBits P % 2 ^ (4 - k) := by
    simpa [hP] using encodeBits_drop (l := P) (by omega) (by omega)
  have henc_take : encodeBits (suf.take (4 - k)) = encodeBits suf / 2 ^ (k - 1) := by
    have hsplit : suf = suf.take (4 - k) ++ suf.drop (4 - k) := (List.take_append_drop _ _).symm
    have henc : encodeBits suf =
        encodeBits (suf.take (4 - k)) * pow2Nat (suf.drop (4 - k)).length +
        encodeBits (suf.drop (4 - k)) := by
      clear henc_drop hpref_iff
      have htake_drop : ∀ (a b : List (Fin 2)), (a ++ b).length ≤ 3 →
          encodeBits (a ++ b) = encodeBits a * pow2Nat b.length + encodeBits b := by
        intro a b hab
        induction a with
        | nil => simp [encodeBits]
        | cons x xs iha =>
          simp only [List.cons_append, encodeBits, List.length_append]
          simp only [List.length_cons, List.length_append] at hab
          have hxs_le : xs.length ≤ 2 := by omega
          have hb_le : b.length ≤ 2 := by omega
          have h1 : pow2Nat (xs.length + b.length) = pow2Nat xs.length * pow2Nat b.length := by
            interval_cases hxs : xs.length <;> interval_cases hb : b.length <;> first | omega | rfl
          rw [h1, iha (by rw [List.length_append]; omega)]
          ring
      conv_lhs => rw [hsplit]
      exact htake_drop _ _ (by rw [List.take_append_drop, hsuf])
    have hdlen : (suf.drop (4 - k)).length = k - 1 := by simp [hsuf]; omega
    have hpow : pow2Nat (suf.drop (4 - k)).length = 2 ^ (k - 1) := by
      rw [hdlen]
      have : k - 1 ≤ 3 := by omega
      interval_cases (k - 1) <;> rfl
    have hlt_rem : encodeBits (suf.drop (4 - k)) < 2 ^ (k - 1) := by
      simpa [hdlen] using encodeBits_lt (l := suf.drop (4 - k)) (by simp [hsuf]; omega)
    rw [henc, hpow, mul_comm, Nat.mul_add_div (pow_pos (by omega) _),
      Nat.div_eq_of_lt hlt_rem, add_zero]
  constructor
  · intro h
    rw [← henc_take, ← henc_drop, h]
  · intro h
    apply encodeBits_injective (by omega) (by omega) (by omega)
    rw [henc_drop, henc_take, h]

private lemma reach214Bool_of_reachInv {P suf : List (Fin 2)} (hP : P.length = 4)
    {ageP : ℕ} (hinv : ReachInv P 4 suf ageP) :
    reach214Bool (encodeBits P) suf.length (encodeBits suf) ageP = true := by
  obtain ⟨hsl, hal, hcond⟩ := hinv
  unfold reach214Bool
  by_cases hlt : suf.length < 3
  · rw [ite_eq_left (c := suf.length < 3) hlt]
    rw [ite_eq_left (by omega)] at hcond
    simp [hcond]
  · have hlen3 : suf.length = 3 := by omega
    rw [ite_eq_right (by simp; omega)]
    rw [ite_eq_right (by omega)] at hcond
    rcases hcond with rfl | ⟨ha_lt, hpref⟩
    · simp
    · have hiff := (encodeBits_take_prefix hP hlen3 (k := ageP + 1) (by omega) (by omega)).mp hpref
      interval_cases ageP <;> simp_all

private lemma step214Code_eq {P : List (Fin 2)} (hP : P.length = 4)
    (st : SPState 2 1 4) (hsl : st.suf.length ≤ 3) (x : Fin 2) :
    let res := spStep P 1 4 st x
    res.1.suf.length = (step214Code (encodeBits P) st.suf.length (encodeBits st.suf) st.ageP x.val).1 ∧
    encodeBits res.1.suf = (step214Code (encodeBits P) st.suf.length (encodeBits st.suf) st.ageP x.val).2.1 ∧
    res.1.ageP = (step214Code (encodeBits P) st.suf.length (encodeBits st.suf) st.ageP x.val).2.2.1 ∧
    res.2.2 = (step214Code (encodeBits P) st.suf.length (encodeBits st.suf) st.ageP x.val).2.2.2 := by
  unfold spStep step214Code
  dsimp only
  have hmax : max 1 4 = 4 := rfl
  rw [hmax]
  set ns := st.suf ++ [x]
  have hns_len : ns.length = st.suf.length + 1 := by simp [ns]
  have hlen_eq : (ns.drop (ns.length - 3)).length = min (st.suf.length + 1) 3 := by
    rw [List.length_drop]; omega
  have henc_ns : encodeBits ns = encodeBits st.suf * 2 + x.val :=
    encodeBits_append_singleton hsl x
  have hPsuf : (4 ≤ ns.length ∧ P <:+ ns) ↔
      (st.suf.length == 3 && encodeBits st.suf * 2 + x.val == encodeBits P) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, hns_len]
    constructor
    · rintro ⟨h4, hps⟩
      have hlen3 : st.suf.length = 3 := by omega
      have hpeq : P = ns := hps.eq_of_length (by omega)
      refine ⟨hlen3, ?_⟩
      rw [← henc_ns, hpeq]
    · rintro ⟨h3, henc⟩
      refine ⟨by omega, ?_⟩
      rw [List.suffix_iff_eq_drop]
      have hlen4 : ns.length = 4 := by omega
      rw [hlen4, hP, Nat.sub_self, List.drop_zero]
      exact (encodeBits_injective (by omega) (by omega) (by omega) (henc_ns.trans henc)).symm
  have hrB_eq : (if 4 ≤ ns.length ∧ P <:+ ns ∧ min (st.ageP + 1) 4 = 4 then (1 : ℕ) else 0) =
      if (st.suf.length == 3 && encodeBits st.suf * 2 + x.val == encodeBits P) &&
          min (st.ageP + 1) 4 == 4 then 1 else 0 := by
    apply if_congr _ rfl rfl
    simp only [Bool.and_eq_true, beq_iff_eq]
    rw [← and_assoc, hPsuf]
    simp only [Bool.and_eq_true, beq_iff_eq]
  have hdrop_code : encodeBits (ns.drop (ns.length - 3)) =
      (encodeBits st.suf * 2 + x.val) % pow2Nat (min (st.suf.length + 1) 3) := by
    have henc_drop := encodeBits_drop (l := ns) (by omega) (k := ns.length - 3) (by omega)
    have hpow : 2 ^ (ns.length - (ns.length - 3)) = pow2Nat (min (st.suf.length + 1) 3) := by
      have hsub : ns.length - (ns.length - 3) = min (st.suf.length + 1) 3 := by omega
      rw [hsub]
      have hle : min (st.suf.length + 1) 3 ≤ 3 := min_le_right _ _
      interval_cases min (st.suf.length + 1) 3 <;> rfl
    rw [henc_drop, hpow, henc_ns]
  refine ⟨hlen_eq, hdrop_code, ?_, hrB_eq⟩
  simp only [hrB_eq, beq_iff_eq]

private lemma spStep_rA_one_eq {q : ℕ} (P : List (Fin q)) (L : ℕ)
    (st : SPState q 1 L) (w : Fin 1 → Fin q) (x : Fin q) :
    (spStep P 1 L st x).2.1 w = if w 0 = x then 1 else 0 := by
  unfold spStep
  dsimp only
  have hof : List.ofFn w = [w 0] := by simp [List.ofFn_succ]
  have hns : 1 ≤ (st.suf ++ [x]).length := by simp
  have hmin : min (st.agesM w + 1) 1 = 1 := by omega
  have hsuf : [w 0] <:+ st.suf ++ [x] ↔ w 0 = x := by
    constructor
    · intro hs
      rw [List.suffix_iff_eq_drop] at hs
      have hdrop : (st.suf ++ [x]).drop ((st.suf ++ [x]).length - [w 0].length) = [x] := by
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel]
        rw [List.drop_append_of_le_length (le_refl _), List.drop_of_length_le (le_refl _), List.nil_append]
      rw [hdrop] at hs
      exact List.head_eq_of_cons_eq hs
    · intro h
      subst h
      exact List.suffix_append _ _
  simp only [hof, hns, hmin, hsuf, true_and, and_true]

/-- **Semantic soundness of `tab:214-potentials` (`cert214_valid`)**:
For every target `P ∈ {0,1}^4`, every `S_P(2,1,4)` state `st` reachable from `spInit` along any
history `w : List (Fin 2)`, every `x : Fin 2` in the support of `p_rc`, and every `y : Fin 2`:
both the cleared denominator-`12` integer `(\star_\A)` inequality (`starASlack12Code ≥ 0`) and
the exact rational `ℚ` `(\star_\A)` inequality (`def:certificates(1)`, eq. `eq:starA`, `α₀ = 4`)
hold for the real `S_P(2,1,4)` transitions `(spStep P 1 4 st x, spStep P 1 4 st1 y)`. -/
theorem cert214_valid (P : List (Fin 2)) (hP : P.length = 4) (w : List (Fin 2))
    (x y : Fin 2)
    (hx : pRc2Code (spRun P 1 4 w).1.suf.length (encodeBits (spRun P 1 4 w).1.suf) x.val ≠ 0) :
    let st := (spRun P 1 4 w).1
    let r1 := spStep P 1 4 st x
    let r2 := spStep P 1 4 r1.1 y
    let rA : ℚ := ((lam6Code (encodeBits P) 0 : ℚ) / 6) * ((r1.2.1 (fun _ => 0) + r2.2.1 (fun _ => 0) : ℕ) : ℚ) +
                  ((lam6Code (encodeBits P) 1 : ℚ) / 6) * ((r1.2.1 (fun _ => 1) + r2.2.1 (fun _ => 1) : ℕ) : ℚ)
    let rB : ℚ := ((r1.2.2 + r2.2.2 : ℕ) : ℚ)
    let phi : ℚ := (phi6Code (encodeBits P) st.suf.length (encodeBits st.suf) st.ageP x.val : ℚ) / 6
    let tildePhi2 : ℚ := (tildePhi12Code (encodeBits P) r2.1.suf.length (encodeBits r2.1.suf) r2.1.ageP : ℚ) / 12
    0 ≤ starASlack12Code (encodeBits P) st.suf.length (encodeBits st.suf) st.ageP x.val y.val ∧
    0 ≤ rA - 4 * rB + phi - tildePhi2 := by
  intro st r1 r2 rA rB phi tildePhi2
  have hinv : ReachInv P 4 st.suf st.ageP := spRun_reachInv (by omega) (by omega) hP w
  have hreach := reach214Bool_of_reachInv hP hinv
  have hp_lt : encodeBits P < 16 := by simpa [hP] using encodeBits_lt (l := P) (by omega)
  have hsl : st.suf.length ≤ 3 := hinv.1
  have hsuf_lt : encodeBits st.suf < pow2Nat st.suf.length := by
    have hlt := encodeBits_lt (l := st.suf) (by omega)
    have hpow : pow2Nat st.suf.length = 2 ^ st.suf.length := by
      interval_cases st.suf.length <;> rfl
    rw [hpow]; exact hlt
  have hage_lt : st.ageP < 5 := by have := hinv.2.1; omega
  have hall := allBelow_iff.mp starACheck214_eq_true (encodeBits P) hp_lt
  have h1 := allBelow_iff.mp hall st.suf.length (by omega)
  have h2 := allBelow_iff.mp h1 (encodeBits st.suf) hsuf_lt
  have h3 := allBelow_iff.mp h2 st.ageP hage_lt
  rw [ite_eq_left hreach] at h3
  have h4 := allBelow_iff.mp h3 x.val x.isLt
  have hpx_false : (pRc2Code st.suf.length (encodeBits st.suf) x.val == 0) = false := by
    simpa [beq_iff_eq] using hx
  rw [hpx_false] at h4
  simp only [Bool.false_eq_true, ↓reduceIte] at h4
  have h5 := decide_eq_true_iff.mp (allBelow_iff.mp h4 y.val y.isLt)
  refine ⟨h5, ?_⟩
  have hst1 := step214Code_eq hP st hsl x
  have hsl1 : r1.1.suf.length ≤ 3 := by
    rw [hst1.1]; unfold step214Code; dsimp only; exact min_le_right _ _
  have hst2 := step214Code_eq hP r1.1 hsl1 y
  have hrA1_0 : r1.2.1 (fun _ => 0) = if x.val = 0 then 1 else 0 := by
    rw [spStep_rA_one_eq]; fin_cases x <;> rfl
  have hrA1_1 : r1.2.1 (fun _ => 1) = if x.val = 1 then 1 else 0 := by
    rw [spStep_rA_one_eq]; fin_cases x <;> rfl
  have hrA2_0 : r2.2.1 (fun _ => 0) = if y.val = 0 then 1 else 0 := by
    rw [spStep_rA_one_eq]; fin_cases y <;> rfl
  have hrA2_1 : r2.2.1 (fun _ => 1) = if y.val = 1 then 1 else 0 := by
    rw [spStep_rA_one_eq]; fin_cases y <;> rfl
  have h12 : (0 : ℚ) ≤
      (starASlack12Code (encodeBits P) st.suf.length (encodeBits st.suf) st.ageP x.val y.val : ℚ) := by
    exact_mod_cast h5
  dsimp only [rA, rB, phi, tildePhi2]
  rw [hrA1_0, hrA1_1, hrA2_0, hrA2_1, hst1.2.2.2, hst2.2.2.2]
  rw [hst2.1, hst2.2.1, hst2.2.2.1, hst1.1, hst1.2.1, hst1.2.2.1]
  dsimp only [starASlack12Code] at h12
  fin_cases x <;> fin_cases y <;> simp at h12 ⊢ <;> linarith

/-! ### 4. Theorem 4.12(1): Deterministic complement-reply upper bound (`thm:exact-214(1)`) -/

/-- Complement-reply word expansion `E(x) = (x_1, 1 - x_1) ... (x_n, 1 - x_n)`. -/
def compExpand : List (Fin 2) → List (Fin 2)
  | [] => []
  | b :: rest => b :: (1 - b) :: compExpand rest

@[simp] lemma compExpand_append (u v : List (Fin 2)) :
    compExpand (u ++ v) = compExpand u ++ compExpand v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [compExpand, ih]

@[simp] lemma compExpand_length (x : List (Fin 2)) :
    (compExpand x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [compExpand, ih]; ring

/-- `B`'s deterministic complement-reply strategy `y_t = 1 - x_t`. -/
def compReply : Game.Strategy (Fin 2) := fun s =>
  match s.getLast? with
  | none => 0
  | some b => 1 - b

private lemma play_compReply_even (σA : Game.Strategy (Fin 2)) (n : ℕ) :
    ∃ x : List (Fin 2), x.length = n ∧
      Game.play (altTurn .A) σA compReply (2 * n) = compExpand x := by
  induction n with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨x, hxlen, hxplay⟩ := ih
    let s2n := Game.play (altTurn .A) σA compReply (2 * n)
    have ht0 : altTurn .A s2n.length = .A := by
      simp [s2n, altTurn]
    have ht0' : altTurn .A (2 * n) = .A := by
      simp [altTurn]
    let hx_move := σA s2n
    let s2n1 := Game.play (altTurn .A) σA compReply (2 * n + 1)
    have hs2n1 : s2n1 = s2n ++ [hx_move] := by
      dsimp only [s2n1]
      rw [Game.play_succ]
      simp [s2n, Game.move, ht0', hx_move]
    have ht1 : altTurn .A s2n1.length = .B := by
      simp [s2n1, altTurn]
    have hy_move : compReply s2n1 = 1 - hx_move := by
      simp [compReply, hs2n1]
    refine ⟨x ++ [hx_move], by simp [hxlen], ?_⟩
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Game.play_succ]
    change s2n1 ++ [Game.move (altTurn .A) σA compReply s2n1] = compExpand (x ++ [hx_move])
    rw [Game.move, ht1, hy_move, hs2n1]
    dsimp only [s2n]
    rw [hxplay, compExpand_append, compExpand, List.append_assoc]
    rfl

private lemma nu_singleton_pair (c b : Fin 2) (s : List (Fin 2)) :
    nu [c] (b :: (1 - b) :: s) ≤ 1 + nu [c] s := by
  have hw : ([c] : List (Fin 2)) ≠ [] := by simp
  set I := greedyStarts [c] (b :: (1 - b) :: s)
  have hlen : I.length = nu [c] (b :: (1 - b) :: s) := rfl
  have hpk := nu_isPacking [c] (b :: (1 - b) :: s)
  rw [isPacking_iff] at hpk
  obtain ⟨hp, ho⟩ := hpk
  have hshift_pack : ∀ (J : List ℕ), J.Pairwise (fun i j => i + 1 ≤ j) →
      (∀ j ∈ J, Occ [c] (b :: (1 - b) :: s) j) →
      (∀ j ∈ J, 2 ≤ j) →
      J.length ≤ nu [c] s := by
    intro J hJp hJo hJ2
    have hpkJ : IsPacking [c] s (J.map (· - 2)) := by
      rw [isPacking_iff]
      refine ⟨List.pairwise_map.2 (hJp.imp_of_mem fun ha hb hab => ?_), ?_⟩
      · have := hJ2 _ ha; have := hJ2 _ hb; simp only [List.length_cons, List.length_nil] at hab ⊢; omega
      · intro k hk
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
        have hj2 := hJ2 j hj
        have hoj := hJo j hj
        unfold Occ at hoj ⊢
        rwa [show j = (j - 2) + 2 by omega, List.drop_succ_cons, List.drop_succ_cons] at hoj
    simpa using packing_length_le_nu hw hpkJ
  cases hI : I with
  | nil => rw [← hlen, hI]; simp
  | cons i rest =>
    rw [← hlen, hI, List.length_cons]
    have hp' : (i :: rest).Pairwise (fun u v => u + ([c] : List (Fin 2)).length ≤ v) := hI ▸ hp
    have ho' : ∀ k ∈ i :: rest, Occ [c] (b :: (1 - b) :: s) k := by
      rw [← hI]; exact ho
    rw [List.pairwise_cons] at hp'
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
    · cases hrest : rest with
      | nil => simp
      | cons j rest2 =>
        have hp_rest : (j :: rest2).Pairwise (fun u v => u + ([c] : List (Fin 2)).length ≤ v) :=
          hrest ▸ hp'.2
        have h0j : 0 + ([c] : List (Fin 2)).length ≤ j := hp'.1 j (hrest ▸ List.mem_cons_self)
        have h1j : 1 ≤ j := by simp at h0j; exact h0j
        have hj2 : 2 ≤ j := by
          by_contra hlt
          have hj1 : j = 1 := by omega
          subst hj1
          have ho0 := ho' 0 List.mem_cons_self
          have ho1 := ho' 1 (List.mem_cons_of_mem _ (hrest ▸ List.mem_cons_self))
          obtain ⟨t0, ht0⟩ := ho0
          obtain ⟨t1, ht1⟩ := ho1
          simp only [List.drop_zero, List.drop_succ_cons, List.cons_append, List.nil_append,
            List.cons.injEq] at ht0 ht1
          have hbb : (b : Fin 2) = 1 - b := ht0.1.symm.trans ht1.1
          fin_cases b <;> simp at hbb
        have hall2 : ∀ k ∈ j :: rest2, 2 ≤ k := by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk'
          · exact hj2
          · have hjk := (List.pairwise_cons.mp hp_rest).1 k hk'
            simp at hjk; omega
        have hle := hshift_pack (j :: rest2) hp_rest
          (fun k hk => ho' k (List.mem_cons_of_mem _ (hrest ▸ hk))) hall2
        simp only [List.length_cons] at hle ⊢
        omega
    · have hall2 : ∀ k ∈ rest, 2 ≤ k := by
        intro k hk
        have h1k := hp'.1 k hk
        simp at h1k; omega
      have hle := hshift_pack rest hp'.2 (fun k hk => ho' k (List.mem_cons_of_mem _ hk)) hall2
      omega
    · have hall2 : ∀ k ∈ i :: rest, 2 ≤ k := by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact hi2
        · have hik := hp'.1 k hk'; simp at hik; omega
      have hle := hshift_pack (i :: rest) (hI ▸ hp) ho' hall2
      simp only [List.length_cons] at hle ⊢
      omega

private lemma nu_singleton_compExpand (c : Fin 2) (x : List (Fin 2)) :
    nu [c] (compExpand x) ≤ x.length := by
  induction x with
  | nil => simp [compExpand, nu, greedyStarts, greedyAux.eq_1]
  | cons b x ih =>
    simp only [compExpand, List.length_cons]
    exact (nu_singleton_pair c b (compExpand x)).trans (by omega)

private lemma occ_append_right {α : Type*} {w u v : List α} (hw : w ≠ []) {i : ℕ}
    (ho : Occ w u i) : Occ w (u ++ v) i := by
  have hle : i + w.length ≤ u.length := ho.add_length_le hw
  have hiu : i ≤ u.length := by omega
  unfold Occ at ho ⊢
  rw [List.drop_append_of_le_length hiu]
  exact ho.trans (List.prefix_append _ _)

private lemma occ_append_left {α : Type*} {w u v : List α} {j : ℕ} (ho : Occ w v j) :
    Occ w (u ++ v) (u.length + j) := by
  unfold Occ at ho ⊢
  rw [← List.drop_drop, List.drop_left]
  exact ho

private lemma nu_append_add {α : Type*} [DecidableEq α] {w : List α} (hw : w ≠ [])
    (u v : List α) : nu w u + nu w v ≤ nu w (u ++ v) := by
  set I := greedyStarts w u
  set J := greedyStarts w v
  have hpkI := nu_isPacking w u
  have hpkJ := nu_isPacking w v
  rw [isPacking_iff] at hpkI hpkJ
  have hI_bound : ∀ i ∈ I, i + w.length ≤ u.length := fun i hi =>
    (hpkI.2 i hi).add_length_le hw
  have hpk : IsPacking w (u ++ v) (I ++ J.map (· + u.length)) := by
    rw [isPacking_iff]
    refine ⟨List.pairwise_append.2 ⟨hpkI.1, ?_, ?_⟩, ?_⟩
    · exact List.pairwise_map.2 (hpkJ.1.imp_of_mem fun _ _ h => by omega)
    · intro i hi b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
      have := hI_bound i hi
      omega
    · intro k hk
      rcases List.mem_append.1 hk with hkI | hkJ
      · exact occ_append_right hw (hpkI.2 k hkI)
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hkJ
        have := hpkJ.2 j hj
        rw [Nat.add_comm]
        exact occ_append_left (u := u) this
  simpa [nu] using packing_length_le_nu hw hpk

private lemma nu_alt4_replicate (a : Fin 2) :
    ∀ ℓ : ℕ, ℓ / 2 ≤ nu [a, 1 - a, a, 1 - a] (compExpand (List.replicate ℓ a))
  | 0 => Nat.zero_le _
  | 1 => Nat.zero_le _
  | k + 2 => by
    have hrep : List.replicate (k + 2) a = [a, a] ++ List.replicate k a := by
      simp [List.replicate_succ]
    rw [hrep, compExpand_append]
    have ih := nu_alt4_replicate a k
    have h1 : 1 ≤ nu [a, 1 - a, a, 1 - a] (compExpand [a, a]) := by
      have hpk : IsPacking [a, 1 - a, a, 1 - a] (compExpand [a, a]) [0] := by
        rw [isPacking_iff]
        refine ⟨by simp, fun i hi => ?_⟩
        simp only [List.mem_singleton] at hi; subst hi
        change [a, 1 - a, a, 1 - a] <+: (compExpand [a, a]).drop 0
        simp [compExpand]
      simpa using packing_length_le_nu (by simp) hpk
    have hadd := nu_append_add (w := [a, 1 - a, a, 1 - a]) (by simp)
      (compExpand [a, a]) (compExpand (List.replicate k a))
    omega

private def compTail (a : Fin 2) (ℓ : ℕ) : List (Fin 2) :=
  (compExpand (List.replicate ℓ a)).drop 1

private lemma compExpand_replicate_cons (a : Fin 2) (m : ℕ) :
    compExpand (List.replicate (m + 1) a) = a :: compTail a (m + 1) := by
  simp [compTail, List.replicate_succ, compExpand]

private lemma nu_alt4_tail_replicate (a : Fin 2) :
    ∀ ℓ : ℕ, (ℓ - 1) / 2 ≤ nu [1 - a, a, 1 - a, a] (compTail a ℓ)
  | 0 => Nat.zero_le _
  | 1 => Nat.zero_le _
  | 2 => Nat.zero_le _
  | k + 3 => by
    have htail : compTail a (k + 3) = [1 - a, a, 1 - a, a] ++ compTail a (k + 1) := by
      have h1 : List.replicate (k + 3) a = [a, a] ++ List.replicate (k + 1) a := by
        simp [List.replicate_succ]
      unfold compTail
      rw [h1, compExpand_append, compExpand_replicate_cons a k]
      simp [compExpand]
    rw [htail]
    have ih := nu_alt4_tail_replicate a (k + 1)
    have h1 : 1 ≤ nu [1 - a, a, 1 - a, a] [1 - a, a, 1 - a, a] := by
      have hpk : IsPacking [1 - a, a, 1 - a, a] [1 - a, a, 1 - a, a] [0] := by
        rw [isPacking_iff]
        refine ⟨by simp, fun i hi => ?_⟩
        simp only [List.mem_singleton] at hi; subst hi
        exact ⟨[], by simp⟩
      simpa using packing_length_le_nu (by simp) hpk
    have hadd := nu_append_add (w := [1 - a, a, 1 - a, a]) (by simp)
      [1 - a, a, 1 - a, a] (compTail a (k + 1))
    omega

private lemma nu_alt4_tail_replicate_full (a : Fin 2) (ℓ : ℕ) :
    (ℓ - 1) / 2 ≤ nu [1 - a, a, 1 - a, a] (compExpand (List.replicate ℓ a)) :=
  (nu_alt4_tail_replicate a ℓ).trans (nu_le_of_suffix (List.drop_suffix 1 _))

private lemma nu_bridge_compExpand (a : Fin 2) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (rest' : List (Fin 2)) :
    1 + nu [a, 1 - a, 1 - a, a] (compExpand ((1 - a) :: rest')) ≤
      nu [a, 1 - a, 1 - a, a] (compExpand (List.replicate ℓ a ++ (1 - a) :: rest')) := by
  set w : List (Fin 2) := [a, 1 - a, 1 - a, a]
  set s : List (Fin 2) := compExpand ((1 - a) :: rest')
  have hrep : List.replicate ℓ a = List.replicate (ℓ - 1) a ++ [a] := by
    rw [← List.replicate_succ', show ℓ - 1 + 1 = ℓ by omega]
  have hsuf : [a, 1 - a] ++ s <:+ compExpand (List.replicate ℓ a ++ (1 - a) :: rest') := by
    rw [hrep, List.append_assoc, compExpand_append]
    simp only [compExpand, List.cons_append, List.nil_append, s]
    exact List.suffix_append _ _
  refine le_trans ?_ (nu_le_of_suffix hsuf)
  set I := greedyStarts w s
  have hpk := nu_isPacking w s
  rw [isPacking_iff] at hpk
  have hge2 : ∀ j ∈ I, 2 ≤ j := by
    intro j hj
    have ho := hpk.2 j hj
    by_contra hlt
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · obtain ⟨t0, ht0⟩ := ho
      simp only [s, compExpand, List.drop_zero, List.cons_append, List.cons.injEq, w] at ht0
      have : a = 1 - a := ht0.1
      fin_cases a <;> simp at this
    · cases rest' with
      | nil =>
        have hlen := ho.length_le
        simp [s, compExpand, w] at hlen
      | cons b rest'' =>
        obtain ⟨t1, ht1⟩ := ho
        simp only [s, compExpand, List.drop_succ_cons, List.drop_zero, List.cons_append,
          List.cons.injEq, w] at ht1
        have hb1 : 1 - a = b := ht1.2.1
        have hb2 : 1 - a = 1 - b := ht1.2.2.1
        have hbb : (b : Fin 2) = 1 - b := hb1.symm.trans hb2
        fin_cases b <;> simp at hbb
  have hpk_new : IsPacking w ([a, 1 - a] ++ s) (0 :: I.map (· + 2)) := by
    rw [isPacking_iff]
    refine ⟨List.pairwise_cons.2 ⟨fun k hk => ?_, List.pairwise_map.2 (hpk.1.imp_of_mem fun _ _ h => by omega)⟩, ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
      have := hge2 j hj
      simp [w]; omega
    · intro k hk
      rcases List.mem_cons.1 hk with rfl | hk'
      · simp only [s, compExpand, List.cons_append, w, Occ, List.drop_zero]
        exact ⟨compExpand rest', by simp⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk'
        have := hpk.2 j hj
        rw [Nat.add_comm]
        exact occ_append_left (u := [a, 1 - a]) this
  have hle : (0 :: I.map (· + 2)).length ≤ nu w ([a, 1 - a] ++ s) :=
    packing_length_le_nu (w := w) (by simp [w]) hpk_new
  simp only [List.length_cons, List.length_map] at hle
  have hI : I.length = nu w s := rfl
  omega

private lemma takeWhile_append_dropWhile {α : Type*} (p : α → Bool) (l : List α) :
    l.takeWhile p ++ l.dropWhile p = l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : p y = true
    · simp [List.takeWhile, List.dropWhile, h, ih]
    · simp [List.takeWhile, List.dropWhile, h]

private lemma compExpand_packings_aux : ∀ n : ℕ, ∀ x : List (Fin 2), x.length = n → 1 ≤ x.length →
    x.length - 1 ≤
      nu [0, 1, 0, 1] (compExpand x) +
      nu [1, 0, 1, 0] (compExpand x) +
      nu [0, 1, 1, 0] (compExpand x) +
      nu [1, 0, 0, 1] (compExpand x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hxn hxpos
    cases x with
    | nil => simp at hxpos
    | cons a t =>
      let ℓ := 1 + (t.takeWhile (· == a)).length
      let rest := t.dropWhile (· == a)
      have hℓ_pos : 1 ≤ ℓ := by omega
      have hsplit : a :: t = List.replicate ℓ a ++ rest := by
        have htw : t.takeWhile (· == a) = List.replicate (t.takeWhile (· == a)).length a := by
          apply List.eq_replicate_iff.2
          refine ⟨rfl, fun b hb => ?_⟩
          have := List.mem_takeWhile_imp hb
          simpa [beq_iff_eq] using this
        have htd := takeWhile_append_dropWhile (· == a) t
        rw [htw] at htd
        simp only [ℓ, Nat.add_comm 1, List.replicate_succ, List.cons_append]
        exact congrArg (a :: ·) htd.symm
      have hsum_eq : ∀ (l : List (Fin 2)) (b : Fin 2),
          nu [b, 1 - b, b, 1 - b] (compExpand l) +
          nu [1 - b, b, 1 - b, b] (compExpand l) +
          nu [b, 1 - b, 1 - b, b] (compExpand l) +
          nu [1 - b, b, b, 1 - b] (compExpand l) =
          nu [0, 1, 0, 1] (compExpand l) +
          nu [1, 0, 1, 0] (compExpand l) +
          nu [0, 1, 1, 0] (compExpand l) +
          nu [1, 0, 0, 1] (compExpand l) := by
        intro l b
        fin_cases b
        · simp
        · simp; omega
      rw [← hsum_eq (a :: t) a]
      cases hrest : rest with
      | nil =>
        have hx_rep : a :: t = List.replicate ℓ a := by simpa [hrest] using hsplit
        rw [hx_rep, List.length_replicate]
        have h1 := nu_alt4_replicate a ℓ
        have h2 := nu_alt4_tail_replicate_full a ℓ
        omega
      | cons b rest' =>
        have hne : b ≠ a := by
          have hdw := List.head?_dropWhile_not (p := (· == a)) (l := t)
          have hb_mem : (t.dropWhile (· == a)).head? = some b := by simp [rest, hrest]
          rw [hb_mem] at hdw
          intro hba
          rw [hba] at hdw
          simp at hdw
        have hb : b = 1 - a := by fin_cases a <;> fin_cases b <;> simp_all
        subst hb
        have hxlen : (a :: t).length = ℓ + ((1 - a) :: rest').length := by
          have := congrArg List.length hsplit
          simpa [hrest, List.length_replicate] using this
        have hrest_pos : 1 ≤ ((1 - a) :: rest').length := by simp
        have hrest_lt : ((1 - a) :: rest').length < n := by omega
        have hih := ih ((1 - a) :: rest').length hrest_lt ((1 - a) :: rest') rfl hrest_pos
        rw [← hsum_eq ((1 - a) :: rest') a] at hih
        have hrew : compExpand (a :: t) = compExpand (List.replicate ℓ a) ++ compExpand ((1 - a) :: rest') := by
          rw [hsplit, hrest, compExpand_append]
        have hA := (nu_alt4_replicate a ℓ)
        have hB := (nu_alt4_tail_replicate_full a ℓ)
        have h1 : nu [a, 1 - a, a, 1 - a] (compExpand (List.replicate ℓ a)) +
            nu [a, 1 - a, a, 1 - a] (compExpand ((1 - a) :: rest')) ≤
            nu [a, 1 - a, a, 1 - a] (compExpand (a :: t)) := by
          rw [hrew]; exact nu_append_add (by simp) _ _
        have h2 : nu [1 - a, a, 1 - a, a] (compExpand (List.replicate ℓ a)) +
            nu [1 - a, a, 1 - a, a] (compExpand ((1 - a) :: rest')) ≤
            nu [1 - a, a, 1 - a, a] (compExpand (a :: t)) := by
          rw [hrew]; exact nu_append_add (by simp) _ _
        have h3 : 1 + nu [a, 1 - a, 1 - a, a] (compExpand ((1 - a) :: rest')) ≤
            nu [a, 1 - a, 1 - a, a] (compExpand (a :: t)) := by
          rw [hsplit, hrest]
          exact nu_bridge_compExpand a ℓ hℓ_pos rest'
        have h4 : nu [1 - a, a, a, 1 - a] (compExpand ((1 - a) :: rest')) ≤
            nu [1 - a, a, a, 1 - a] (compExpand (a :: t)) := by
          rw [hrew]
          exact nu_le_of_suffix (List.suffix_append _ _)
        omega

private lemma compExpand_packings (x : List (Fin 2)) (hx : 1 ≤ x.length) :
    x.length - 1 ≤
      nu [0, 1, 0, 1] (compExpand x) +
      nu [1, 0, 1, 0] (compExpand x) +
      nu [0, 1, 1, 0] (compExpand x) +
      nu [1, 0, 0, 1] (compExpand x) :=
  compExpand_packings_aux x.length x rfl hx

private lemma max4_ge_of_sum_ge {a b c d t : ℕ} (ht : 4 * t ≤ a + b + c + d + 3) :
    t ≤ max a (max b (max c d)) := by
  omega

/-- **Theorem 4.12(1) (`thm:exact-214(1)`) — `.A`-starts upper bound**:
For `(q, m, L) = (2, 1, 4)` and every `b ≥ 1`, `B`'s deterministic complement-reply strategy
`y_t = 1 - x_t` (`compReply`) forces `W_b^\A(2,1,4) ≤ 4b - 1`. -/
theorem exact_214_upper_A (b : ℕ) (hb : 1 ≤ b) :
    W_cut 2 1 4 b (by omega) (by omega) .A ≤ 4 * b - 1 := by
  rw [← BForceSoleWin_iff_W_cut_le (by omega) (by omega) (by omega) (by omega) hb .A]
  refine ⟨compReply, fun σA => ?_⟩
  let n := 4 * b - 2
  have hn : 1 ≤ n := by dsimp [n]; omega
  obtain ⟨x, hxlen, hxplay⟩ := play_compReply_even σA n
  have hpack := compExpand_packings x (by omega)
  have hsum : 4 * b ≤ nu [0, 1, 0, 1] (compExpand x) + nu [1, 0, 1, 0] (compExpand x) +
      nu [0, 1, 1, 0] (compExpand x) + nu [1, 0, 0, 1] (compExpand x) + 3 := by
    omega
  have hmax : b ≤ max (nu [0, 1, 0, 1] (compExpand x))
      (max (nu [1, 0, 1, 0] (compExpand x))
      (max (nu [0, 1, 1, 0] (compExpand x)) (nu [1, 0, 0, 1] (compExpand x)))) :=
    max4_ge_of_sum_ge hsum
  have hF4 : b ≤ F 4 (compExpand x) := by
    have h0101 : nu [0, 1, 0, 1] (compExpand x) ≤ F 4 (compExpand x) := by
      have heq : List.ofFn (![0, 1, 0, 1] : Fin 4 → Fin 2) = ([0, 1, 0, 1] : List (Fin 2)) := rfl
      rw [← heq]; unfold F
      exact Finset.le_sup (f := fun w : Fin 4 → Fin 2 => nu (List.ofFn w) (compExpand x))
        (Finset.mem_univ (![0, 1, 0, 1] : Fin 4 → Fin 2))
    have h1010 : nu [1, 0, 1, 0] (compExpand x) ≤ F 4 (compExpand x) := by
      have heq : List.ofFn (![1, 0, 1, 0] : Fin 4 → Fin 2) = ([1, 0, 1, 0] : List (Fin 2)) := rfl
      rw [← heq]; unfold F
      exact Finset.le_sup (f := fun w : Fin 4 → Fin 2 => nu (List.ofFn w) (compExpand x))
        (Finset.mem_univ (![1, 0, 1, 0] : Fin 4 → Fin 2))
    have h0110 : nu [0, 1, 1, 0] (compExpand x) ≤ F 4 (compExpand x) := by
      have heq : List.ofFn (![0, 1, 1, 0] : Fin 4 → Fin 2) = ([0, 1, 1, 0] : List (Fin 2)) := rfl
      rw [← heq]; unfold F
      exact Finset.le_sup (f := fun w : Fin 4 → Fin 2 => nu (List.ofFn w) (compExpand x))
        (Finset.mem_univ (![0, 1, 1, 0] : Fin 4 → Fin 2))
    have h1001 : nu [1, 0, 0, 1] (compExpand x) ≤ F 4 (compExpand x) := by
      have heq : List.ofFn (![1, 0, 0, 1] : Fin 4 → Fin 2) = ([1, 0, 0, 1] : List (Fin 2)) := rfl
      rw [← heq]; unfold F
      exact Finset.le_sup (f := fun w : Fin 4 → Fin 2 => nu (List.ofFn w) (compExpand x))
        (Finset.mem_univ (![1, 0, 0, 1] : Fin 4 → Fin 2))
    omega
  have hsB : stopB 2 4 b (by omega) σA compReply .A ≤ 2 * n := by
    rw [stopB_le_iff, hxplay]
    exact hF4
  have hF1 : F 1 (compExpand x) ≤ n := by
    unfold F
    apply Finset.sup_le
    intro f _
    have hof : List.ofFn f = [f 0] := by simp [List.ofFn_succ]
    rw [hof]
    exact (nu_singleton_compExpand (f 0) x).trans (le_of_eq hxlen)
  have hsA : 2 * n < stopA 2 1 (4 * b - 1) (by omega) σA compReply .A := by
    by_contra hle
    have h := (stopA_le_iff (m := 1) (a := 4 * b - 1) (by omega) σA compReply .A (2 * n)).mp (by omega)
    rw [hxplay] at h
    omega
  rw [raceOutcome_BWin_iff]
  omega

/-- **Theorem 4.12(1) (`thm:exact-214(1)`) — `.B`-starts upper bound**:
`W_b^\B(2,1,4) ≤ 4b` via starter-shift (`starter_shift`) from `exact_214_upper_A`. -/
theorem exact_214_upper_B (b : ℕ) (hb : 1 ≤ b) :
    W_cut 2 1 4 b (by omega) (by omega) .B ≤ 4 * b := by
  have hA := exact_214_upper_A b hb
  have hsh := (starter_shift (q := 2) (m := 1) (L := 4) (b := b) (by omega) (by omega) (by omega) hb).2.1.2
  unfold W_cut at hA ⊢
  omega

/-- Prefix-monotonicity corollary for `(2, 1, 3)` (`W_b^\A(2,1,3) ≤ 4b - 1`). -/
theorem exact_213_upper_A (b : ℕ) (hb : 1 ≤ b) :
    W_cut 2 1 3 b (by omega) (by omega) .A ≤ 4 * b - 1 := by
  have hpm := (prefix_monotonicity (q := 2) (m := 1) (L₁ := 3) (L₂ := 4) (b := b)
    (by omega) (by omega) (by omega) (by omega) hb .A).2.2
  have h214 := exact_214_upper_A b hb
  unfold W_cut at h214 ⊢
  omega

/-- Prefix-monotonicity corollary for `(2, 1, 3)` (`W_b^\B(2,1,3) ≤ 4b`). -/
theorem exact_213_upper_B (b : ℕ) (hb : 1 ≤ b) :
    W_cut 2 1 3 b (by omega) (by omega) .B ≤ 4 * b := by
  have hpm := (prefix_monotonicity (q := 2) (m := 1) (L₁ := 3) (L₂ := 4) (b := b)
    (by omega) (by omega) (by omega) (by omega) hb .B).2.2
  have h214 := exact_214_upper_B b hb
  unfold W_cut at h214 ⊢
  omega

end Frontier
