import FrontierLean.Greedy
import FrontierLean.FineWilf

/-!
# Occurrence capacities (paper Lemma 2.1) and the termination horizon (Lemma 2.2(3))

Paper: `paper.tex`, §2.1, Lemma 2.1 (`lem:capacities`)
and Lemma 2.2(3) (`lem:greedy`, eq. (2.2)).

Notation. For a nonempty word `w` with `k = |w|` and `p = per w`, the paper's
`⌈k/p⌉` is the natural number `capTerm w = (k + p - 1) / p` (Mathlib's `k ⌈/⌉ p`).
The paper's `N_w(s)` is `occCount w s`, `ν_w(s)` is `nu w s`, `F_k(s)` is `F k s`.

Main results (`k ≥ 1` throughout):
* `occCount_le_capTerm_mul_nu` : `N_w(s) ≤ ⌈k/per w⌉ · ν_w(s)`          (Lemma 2.1(1), eq. (2.1));
* `occCount_le_length_mul_nu`  : `N_w(s) ≤ k · ν_w(s)`                  (eq. (2.1), right);
* `sum_occCount`               : `∑_{w ∈ Σ_q^k} N_w(s) = |s| + 1 - k`   (`= N - k + 1` when `k ≤ N`);
* `le_F_of_length`             : `|s| ≥ (r-1)·C(q,k) + k ⇒ F_k(s) ≥ r`, i.e. `U(q,k,r) ≤ H(q,k,r)`;
* `pow_le_C`, `C_le`           : `q^k ≤ C(q,k) ≤ k·q^k`; `C_one` : `C(q,1) = q`;
* `occCount_le_guarded`, `exists_guardedPacking_of_length` : Lemma 2.1(2), for every guard
  `h ≥ 0` (the paper's case is `h = 1`): `N_w(s) ≤ ⌈(k+h)/per w⌉ · ν^{[h]}_w(s)` and
  `H_h(q,k,r) ≤ (r-1)·G_h(q,k) + k`; `Gh_one_left` : `G(q,1) = 2q`;
* `H_le`, `min_H_le_nmax`, `goal_of_nmax_le_length` : Lemma 2.2(3), eq. (2.2): every word of
  length `≥ n_max(q,m,L;a,b)` satisfies `F_m ≥ a` or `F_L ≥ b`.

The guarded count `ν^{[h]}_w(s)` is not defined as a number here; Lemma 2.1(2) is stated
with an arbitrary bound `r` on the lengths of all `h`-guarded packings, and `H_h` is stated
as the existence of a length-`r` guarded packing, which is exactly its definition.
-/

open Finset

namespace Frontier

variable {α : Type*} [DecidableEq α]

/-! ### Occurrences -/

omit [DecidableEq α] in
theorem occ_iff_getElem? {w s : List α} {i : ℕ} :
    Occ w s i ↔ ∀ x (h : x < w.length), s[i + x]? = some w[x] := by
  simp [Occ, List.prefix_iff_getElem?, List.getElem?_drop]

omit [DecidableEq α] in
theorem Occ.getElem? {w s : List α} {i x : ℕ} (h : Occ w s i) (hx : x < w.length) :
    s[i + x]? = w[x]? := by
  rw [occ_iff_getElem?.mp h x hx, List.getElem?_eq_getElem hx]

omit [DecidableEq α] in
/-- Two occurrences at `i ≤ j` make `j - i` a period of `w`. -/
theorem Occ.hasPeriod_sub {w s : List α} {i j : ℕ} (hi : Occ w s i) (hj : Occ w s j)
    (hij : i ≤ j) : HasPeriod w (j - i) := by
  intro x hx
  have h1 := hi.getElem? (x := x + (j - i)) hx
  have h2 := hj.getElem? (x := x) (by omega)
  rw [show i + (x + (j - i)) = j + x by omega] at h1
  rw [← h1, h2]

/-- Distinct occurrences of `w` start at least `per w` apart. -/
theorem Occ.per_le_sub {w s : List α} {i j : ℕ} (hi : Occ w s i) (hj : Occ w s j)
    (hij : i < j) : per w ≤ j - i :=
  per_le_of_hasPeriod (by omega) (hi.hasPeriod_sub hj hij.le)

/-- The set of occurrence starts, whose cardinality is `occCount`. -/
def occSet (w s : List α) : Finset ℕ := (Finset.range s.length).filter (fun i => Occ w s i)

theorem occCount_eq_card (w s : List α) : occCount w s = (occSet w s).card := rfl

theorem mem_occSet {w s : List α} {t : ℕ} : t ∈ occSet w s ↔ t < s.length ∧ Occ w s t := by
  simp [occSet]

/-! ### Counting points in a window -/

theorem sub_lt_of_div_eq {a b p : ℕ} (hp : 0 < p) (h : a / p = b / p) (hab : a ≤ b) :
    b - a < p := by
  have h1 := Nat.div_add_mod a p
  have h2 := Nat.div_add_mod b p
  have h3 := Nat.mod_lt a hp
  have h4 := Nat.mod_lt b hp
  rw [h] at h1
  generalize p * (b / p) = M at h1 h2
  omega

/-- A set of naturals inside a window of length `D` whose elements are pairwise at least
`p` apart has at most `⌈D/p⌉ = (D + p - 1) / p` elements. -/
theorem card_le_ceil_of_spaced {S : Finset ℕ} {u D p : ℕ} (hp : 0 < p)
    (hS : ∀ t ∈ S, u ≤ t ∧ t < u + D)
    (hsep : ∀ t ∈ S, ∀ t' ∈ S, t < t' → p ≤ t' - t) :
    S.card ≤ (D + p - 1) / p := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have : S = ∅ := by
      ext t
      simp only [Finset.notMem_empty, iff_false]
      intro ht
      have := hS t ht
      omega
    simp [this]
  have hceil : (D + p - 1) / p = (D - 1) / p + 1 := by
    rw [show D + p - 1 = (D - 1) + p by omega, Nat.add_div_right _ hp]
  calc S.card ≤ (Finset.range ((D + p - 1) / p)).card := by
        apply Finset.card_le_card_of_injOn (fun t => (t - u) / p)
        · intro t ht
          simp only [Finset.coe_range, Set.mem_Iio]
          have := hS t ht
          have : (t - u) / p ≤ (D - 1) / p := Nat.div_le_div_right (by omega)
          omega
        · intro t ht t' ht' heq
          simp only at heq
          have h1 := hS t ht
          have h2 := hS t' ht'
          rcases lt_trichotomy t t' with h | h | h
          · have := hsep t ht t' ht' h
            have := sub_lt_of_div_eq hp heq (by omega)
            omega
          · exact h
          · have := hsep t' ht' t ht h
            have := sub_lt_of_div_eq hp heq.symm (by omega)
            omega
    _ = (D + p - 1) / p := Finset.card_range _

/-- If every occurrence of `w` starts in a window `[u, u + D)` with `u ∈ L`, then
`N_w(s) ≤ ⌈D / per w⌉ · |L|`. -/
theorem occCount_le_of_cover {w s : List α} (hw : w ≠ []) (D : ℕ) (L : List ℕ)
    (hcov : ∀ t, Occ w s t → ∃ u ∈ L, u ≤ t ∧ t < u + D) :
    occCount w s ≤ (D + per w - 1) / per w * L.length := by
  rw [occCount_eq_card]
  set G := L.toFinset
  have hsub : occSet w s ⊆
      G.biUnion (fun u => (occSet w s).filter (fun t => u ≤ t ∧ t < u + D)) := by
    intro t ht
    obtain ⟨u, hu, h1, h2⟩ := hcov t (mem_occSet.mp ht).2
    exact Finset.mem_biUnion.mpr
      ⟨u, List.mem_toFinset.mpr hu, Finset.mem_filter.mpr ⟨ht, h1, h2⟩⟩
  calc (occSet w s).card
      ≤ (G.biUnion (fun u => (occSet w s).filter (fun t => u ≤ t ∧ t < u + D))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ G, ((occSet w s).filter (fun t => u ≤ t ∧ t < u + D)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ G, (D + per w - 1) / per w := by
        apply Finset.sum_le_sum
        intro u _
        apply card_le_ceil_of_spaced (per_pos hw)
        · intro t ht
          exact (Finset.mem_filter.mp ht).2
        · intro t ht t' ht' htt'
          exact Occ.per_le_sub (mem_occSet.mp (Finset.mem_filter.mp ht).1).2
            (mem_occSet.mp (Finset.mem_filter.mp ht').1).2 htt'
    _ = G.card * ((D + per w - 1) / per w) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ L.length * ((D + per w - 1) / per w) :=
        Nat.mul_le_mul_right _ (List.toFinset_card_le _)
    _ = _ := Nat.mul_comm _ _

/-! ### Lemma 2.1(1): `N_w ≤ ⌈k/per w⌉ ν_w ≤ k ν_w` -/

/-- `⌈|w| / per w⌉`, the paper's per-word capacity in Lemma 2.1(1). -/
def capTerm (w : List α) : ℕ := (w.length + per w - 1) / per w

theorem ceil_div_le_self (k p : ℕ) : (k + p - 1) / p ≤ k := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  apply Nat.div_le_of_le_mul
  have : p' ≤ p' * k := Nat.le_mul_of_pos_right p' hk
  rw [Nat.add_mul, one_mul]
  omega

theorem one_le_ceil_div {k p : ℕ} (hp : 0 < p) (hpk : p ≤ k) : 1 ≤ (k + p - 1) / p := by
  rw [Nat.le_div_iff_mul_le hp]
  omega

theorem capTerm_le_length (w : List α) : capTerm w ≤ w.length := ceil_div_le_self _ _

theorem one_le_capTerm {w : List α} (hw : w ≠ []) : 1 ≤ capTerm w :=
  one_le_ceil_div (per_pos hw) (per_le_length hw)

/-- **Lemma 2.1(1), eq. (2.1), left inequality**: `N_w(s) ≤ ⌈k/per(w)⌉ · ν_w(s)`. -/
theorem occCount_le_capTerm_mul_nu {w s : List α} (hw : w ≠ []) :
    occCount w s ≤ capTerm w * nu w s :=
  occCount_le_of_cover hw w.length (greedyStarts w s) (fun _ ht => greedy_cover hw ht)

/-- **Lemma 2.1(1), eq. (2.1), right inequality**: `N_w(s) ≤ k · ν_w(s)`. -/
theorem occCount_le_length_mul_nu {w s : List α} (hw : w ≠ []) :
    occCount w s ≤ w.length * nu w s :=
  (occCount_le_capTerm_mul_nu hw).trans (Nat.mul_le_mul_right _ (capTerm_le_length w))

/-! ### Summing over all words of length `k` -/

theorem ofFn_ne_nil {q k : ℕ} (hk : 1 ≤ k) (f : Fin k → Fin q) : List.ofFn f ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this
  omega

/-- Each position `i` with `i + k ≤ |s|` is the start of exactly one word of length `k`. -/
theorem sum_occ_at {q k : ℕ} (hk : 1 ≤ k) (s : List (Fin q)) (i : ℕ) :
    (∑ f : Fin k → Fin q, if Occ (List.ofFn f) s i then 1 else 0) =
      if i + k ≤ s.length then 1 else 0 := by
  rw [← Finset.card_filter]
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨fun j => s[i + j]'(by omega), ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      occ_iff_getElem?, List.length_ofFn, List.getElem_ofFn]
    constructor
    · intro hf
      funext j
      have := hf j j.2
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact (Option.some.inj this).symm
    · rintro rfl x hx
      rw [List.getElem?_eq_getElem (by omega)]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ hf
    have := Occ.add_length_le (ofFn_ne_nil hk f) hf
    simp at this
    omega

/-- `∑_{w ∈ Σ_q^k} N_w(s) = |s| + 1 - k` (the paper's `N - k + 1`, valid for `k ≤ N`). -/
theorem sum_occCount {q k : ℕ} (hk : 1 ≤ k) (s : List (Fin q)) :
    ∑ f : Fin k → Fin q, occCount (List.ofFn f) s = s.length + 1 - k := by
  simp_rw [occCount_eq_card, occSet, Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun i _ => sum_occ_at hk s i), ← Finset.card_filter]
  rw [show (Finset.range s.length).filter (fun i => i + k ≤ s.length) =
      Finset.range (s.length + 1 - k) by ext i; simp; omega]
  exact Finset.card_range _

theorem sum_occCount' {q k : ℕ} (hk : 1 ≤ k) (s : List (Fin q)) (hks : k ≤ s.length) :
    s.length - k + 1 = ∑ f : Fin k → Fin q, occCount (List.ofFn f) s := by
  rw [sum_occCount hk]; omega

/-! ### `C(q,k)` and `U(q,k,r) ≤ (r-1) C(q,k) + k` -/

/-- `C(q,k) = ∑_{w ∈ Σ_q^k} ⌈k / per(w)⌉`. -/
def C (q k : ℕ) : ℕ := ∑ f : Fin k → Fin q, capTerm (List.ofFn f)

theorem nu_le_F {q k : ℕ} (f : Fin k → Fin q) (s : List (Fin q)) :
    nu (List.ofFn f) s ≤ F k s :=
  Finset.le_sup (f := fun w => nu (List.ofFn w) s) (Finset.mem_univ f)

theorem length_le_C_mul_F {q k : ℕ} (hk : 1 ≤ k) (s : List (Fin q)) :
    s.length + 1 - k ≤ C q k * F k s := by
  rw [← sum_occCount hk s, C, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro f _
  calc occCount (List.ofFn f) s ≤ capTerm (List.ofFn f) * nu (List.ofFn f) s :=
        occCount_le_capTerm_mul_nu (ofFn_ne_nil hk f)
    _ ≤ capTerm (List.ofFn f) * F k s := Nat.mul_le_mul_left _ (nu_le_F f s)

/-- `H(q,k,r) = (r-1)·C(q,k) + k`. -/
def H (q k r : ℕ) : ℕ := (r - 1) * C q k + k

/-- **Lemma 2.1(1)**: every word of length `≥ H(q,k,r) = (r-1)·C(q,k) + k` has
`F_k(s) ≥ r`; hence `U(q,k,r) ≤ (r-1)·C(q,k) + k`. -/
theorem le_F_of_length {q k r : ℕ} (hk : 1 ≤ k) {s : List (Fin q)}
    (hs : H q k r ≤ s.length) : r ≤ F k s := by
  unfold H at hs
  have h := length_le_C_mul_F hk s
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Nat.zero_le _
  have : C q k * (r - 1) < C q k * F k s := by
    calc C q k * (r - 1) = (r - 1) * C q k := Nat.mul_comm _ _
      _ < s.length + 1 - k := by omega
      _ ≤ _ := h
  have := Nat.lt_of_mul_lt_mul_left this
  omega

theorem card_fun_fin (q k : ℕ) : (Finset.univ : Finset (Fin k → Fin q)).card = q ^ k := by
  simp

/-- `q^k ≤ C(q,k)`. -/
theorem pow_le_C {q k : ℕ} (hk : 1 ≤ k) : q ^ k ≤ C q k := by
  calc q ^ k = ∑ _f : Fin k → Fin q, 1 := by simp
    _ ≤ C q k := Finset.sum_le_sum (fun f _ => one_le_capTerm (ofFn_ne_nil hk f))

/-- `C(q,k) ≤ k·q^k` (since `⌈k/per(w)⌉ ≤ k`). -/
theorem C_le (q k : ℕ) : C q k ≤ k * q ^ k := by
  calc C q k ≤ ∑ _f : Fin k → Fin q, k :=
        Finset.sum_le_sum (fun f _ => by
          simpa using capTerm_le_length (List.ofFn f))
    _ = k * q ^ k := by simp [Nat.mul_comm]

theorem per_singleton (a : α) : per [a] = 1 := by
  have h1 := per_pos (List.cons_ne_nil a [])
  have h2 := per_le_length (List.cons_ne_nil a [])
  simp at h2
  omega

/-- `C(q,1) = q`. -/
theorem C_one (q : ℕ) : C q 1 = q := by
  simp [C, capTerm, per_singleton]

/-! ### Lemma 2.1(2): guarded packings -/

/-- An `h`-guarded packing of `w` in `s`: occurrence starts differing by at least `|w| + h`
(`h = 0` is `IsPacking`). The paper's `ν_w^{[h]}(s)` is the maximum length of such a list. -/
def IsGuardedPacking (h : ℕ) (w s : List α) (l : List ℕ) : Prop :=
  l.IsChain (fun i j => i + (w.length + h) ≤ j) ∧ ∀ i ∈ l, Occ w s i

/-- Greedy spaced cover of a finite set of naturals: a `D`-spaced chain inside `O` such that
every element of `O` lies within `[u, u + D)` of a chain element `u`. -/
theorem exists_spaced_cover (D : ℕ) (hD : 0 < D) (O : Finset ℕ) :
    ∃ l : List ℕ, l.IsChain (fun i j => i + D ≤ j) ∧ (∀ x ∈ l, x ∈ O) ∧
      ∀ t ∈ O, ∃ u ∈ l, u ≤ t ∧ t < u + D := by
  induction O using Finset.strongInduction with
  | H O ih =>
    rcases O.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], List.isChain_nil, by simp, by simp⟩
    have hm : O.min' hne ∈ O := O.min'_mem hne
    obtain ⟨l, hl1, hl2, hl3⟩ := ih (O.filter (fun t => O.min' hne + D ≤ t))
      (Finset.filter_ssubset.mpr ⟨_, hm, by omega⟩)
    refine ⟨O.min' hne :: l, ?_, ?_, ?_⟩
    · apply hl1.cons
      intro y hy
      exact (Finset.mem_filter.mp (hl2 y (List.mem_of_mem_head? hy))).2
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hm
      · exact (Finset.mem_filter.mp (hl2 x hx)).1
    · intro t ht
      by_cases htm : O.min' hne + D ≤ t
      · obtain ⟨u, hu, h1, h2⟩ := hl3 t (Finset.mem_filter.mpr ⟨ht, htm⟩)
        exact ⟨u, List.mem_cons_of_mem _ hu, h1, h2⟩
      · exact ⟨O.min' hne, List.mem_cons_self, O.min'_le t ht, by omega⟩

/-- **Lemma 2.1(2)** (any guard `h`; paper: `h = 1`): if every `h`-guarded packing of `w` in
`s` has at most `r` elements (i.e. `ν^{[h]}_w(s) ≤ r`), then
`N_w(s) ≤ ⌈(k+h)/per(w)⌉ · r`. -/
theorem occCount_le_guarded {w s : List α} (hw : w ≠ []) (h r : ℕ)
    (hr : ∀ l, IsGuardedPacking h w s l → l.length ≤ r) :
    occCount w s ≤ (w.length + h + per w - 1) / per w * r := by
  obtain ⟨l, hl1, hl2, hl3⟩ :=
    exists_spaced_cover (w.length + h) (by have := List.length_pos_iff.mpr hw; omega)
      (occSet w s)
  have hpack : IsGuardedPacking h w s l := ⟨hl1, fun i hi => (mem_occSet.mp (hl2 i hi)).2⟩
  calc occCount w s ≤ (w.length + h + per w - 1) / per w * l.length :=
        occCount_le_of_cover hw _ l (fun t ht =>
          hl3 t (mem_occSet.mpr ⟨by
            have := Occ.add_length_le hw ht
            have := List.length_pos_iff.mpr hw
            omega, ht⟩))
    _ ≤ _ := Nat.mul_le_mul_left _ (hr l hpack)

/-- `G_h(q,k) = ∑_{w ∈ Σ_q^k} ⌈(k+h)/per(w)⌉`; the paper's `G(q,k)` is `Gh 1 q k`. -/
def Gh (h q k : ℕ) : ℕ := ∑ f : Fin k → Fin q, (k + h + per (List.ofFn f) - 1) / per (List.ofFn f)

/-- **Lemma 2.1(2)**: every word of length `≥ (r-1)·G_h(q,k) + k` contains `r` occurrences
of some `w ∈ Σ_q^k` with starts pairwise at distance `≥ k + h`; i.e.
`H_h(q,k,r) ≤ (r-1)·G_h(q,k) + k` (paper: `h = 1`). -/
theorem exists_guardedPacking_of_length {q k : ℕ} (hk : 1 ≤ k) (h r : ℕ) (s : List (Fin q))
    (hs : (r - 1) * Gh h q k + k ≤ s.length) :
    ∃ f : Fin k → Fin q, ∃ l, IsGuardedPacking h (List.ofFn f) s l ∧ r ≤ l.length := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨fun _ => s[0]'(by omega), [], ⟨List.isChain_nil, by simp⟩, le_rfl⟩
  by_contra hcon
  push Not at hcon
  have hb : ∀ f : Fin k → Fin q, occCount (List.ofFn f) s ≤
      (k + h + per (List.ofFn f) - 1) / per (List.ofFn f) * (r - 1) := by
    intro f
    have := occCount_le_guarded (ofFn_ne_nil hk f) h (r - 1)
      (fun l hl => by have := hcon f l hl; omega)
    simpa using this
  have hsum : s.length + 1 - k ≤ Gh h q k * (r - 1) := by
    rw [← sum_occCount hk s, Gh, Finset.sum_mul]
    exact Finset.sum_le_sum (fun f _ => hb f)
  have : Gh h q k * (r - 1) = (r - 1) * Gh h q k := Nat.mul_comm _ _
  omega

/-- `G(q,1) = 2q` (paper Lemma 2.1(2)). -/
theorem Gh_one_left (q : ℕ) : Gh 1 q 1 = 2 * q := by
  simp [Gh, per_singleton, Nat.mul_comm]

/-! ### Lemma 2.2(3): the universal termination horizon `n_max` -/

/-- `H(q,k,r) ≤ k·(q^k·(r-1) + 1)`. -/
theorem H_le (q k r : ℕ) : H q k r ≤ k * (q ^ k * (r - 1) + 1) := by
  unfold H
  calc (r - 1) * C q k + k ≤ (r - 1) * (k * q ^ k) + k :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (C_le q k)) _
    _ = k * (q ^ k * (r - 1) + 1) := by ring

/-- `n_max(q,m,L;a,b) = min(m(q^m(a-1)+1), L(q^L(b-1)+1))` (paper eq. (2.2)). -/
def nmax (q m L a b : ℕ) : ℕ := min (m * (q ^ m * (a - 1) + 1)) (L * (q ^ L * (b - 1) + 1))

/-- Paper eq. (2.2): `min(H(q,m,a), H(q,L,b)) ≤ n_max(q,m,L;a,b)`. -/
theorem min_H_le_nmax (q m L a b : ℕ) : min (H q m a) (H q L b) ≤ nmax q m L a b :=
  min_le_min (H_le q m a) (H_le q L b)

/-- **Lemma 2.2(3)**: every word of length `≥ min(H(q,m,a), H(q,L,b))` satisfies
`Q_{m,a}` (`F_m ≥ a`) or `Q_{L,b}` (`F_L ≥ b`). -/
theorem goal_of_minH_le_length {q m L a b : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) {s : List (Fin q)}
    (hs : min (H q m a) (H q L b) ≤ s.length) : a ≤ F m s ∨ b ≤ F L s := by
  rcases le_total (H q m a) (H q L b) with h | h
  · left; exact le_F_of_length hm (by rw [min_eq_left h] at hs; exact hs)
  · right; exact le_F_of_length hL (by rw [min_eq_right h] at hs; exact hs)

/-- **Lemma 2.2(3)**: every word of length `≥ n_max(q,m,L;a,b)` satisfies `F_m ≥ a` or
`F_L ≥ b`; in particular every play of `(q,m,L;a,b;t)` terminates by ply `n_max`. -/
theorem goal_of_nmax_le_length {q m L a b : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) {s : List (Fin q)}
    (hs : nmax q m L a b ≤ s.length) : a ≤ F m s ∨ b ≤ F L s :=
  goal_of_minH_le_length hm hL ((min_H_le_nmax q m L a b).trans hs)

end Frontier
