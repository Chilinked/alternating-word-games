import FrontierLean.Capacity

/-!
# Sharp capacity bounds, exact small capacities, and monotonicity lemmas

Paper: `paper.tex`, §2.1 Lemma 2.1 (`lem:capacities`),
and §2.2 Theorem 2.5(1) (`thm:symmetries`, 1-symbol prefix deletion) & prefix monotonicity.

Main results:
* `per_pair`, `per_triple` : exact minimal periods for words of length 2 and 3;
* `C_two_two`, `C_two_three`, `Gh_one_two_two`, `Gh_one_two_three` :
  `C(2,2) = 6`, `C(2,3) = 14`, `G_1(2,2) = 10`, `G_1(2,3) = 20`;
* `nu_le_of_prefix`, `nu_le_of_suffix`, `nu_cons_le`, `F_nil`, `F_le_length`,
  `F_le_of_prefix`, `F_le_of_suffix`, `F_cons_le`, `F_append_le`, `F_mono_length` :
  prefix/suffix/cons/length monotonicity and defect bounds for `nu` and `F`;
* `C_mono_left`, `C_mono_right`, `Gh_mono_left`, `H_mono_r`, `H_add` :
  monotonicity and additivity of capacity bounds `C`, `Gh`, `H`;
* `C_le_two_mul_pow`, `H_le_two_mul_pow` : sharp universal capacity bound `C(q,k) ≤ 2 * q^k`
  for `2 ≤ q`, `1 ≤ k` (note `C 1 3 = 3 > 2`, so `2 ≤ q` is necessary).
-/

open Finset

namespace Frontier

variable {α : Type*} [DecidableEq α]

/-! ### Exact periods and small capacities -/

theorem per_pair (a b : α) : per [a, b] = if a = b then 1 else 2 := by
  have hne : ([a, b] : List α) ≠ [] := by simp
  have hpos : 0 < per [a, b] := per_pos hne
  have hle : per [a, b] ≤ 2 := by simpa using per_le_length hne
  split_ifs with hab
  · subst hab
    have h1 : HasPeriod [a, a] 1 := by
      intro i hi
      simp at hi
      have : i = 0 := by omega
      subst this; rfl
    have := per_le_of_hasPeriod Nat.one_pos h1
    omega
  · have hnot : ¬ HasPeriod [a, b] 1 := by
      intro h
      have := h 0 (by simp)
      simp at this
      exact hab this
    have hp := hasPeriod_per hne
    have hne1 : per [a, b] ≠ 1 := fun h1 => hnot (h1 ▸ hp)
    omega

theorem per_triple (a b c : α) :
    per [a, b, c] = if a = b ∧ b = c then 1 else if a = c then 2 else 3 := by
  have hne : ([a, b, c] : List α) ≠ [] := by simp
  have hpos : 0 < per [a, b, c] := per_pos hne
  have hle : per [a, b, c] ≤ 3 := by simpa using per_le_length hne
  split_ifs with h123 h13
  · rcases h123 with ⟨rfl, rfl⟩
    have h1 : HasPeriod [a, a, a] 1 := by
      intro i hi
      simp at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
    have := per_le_of_hasPeriod Nat.one_pos h1
    omega
  · subst h13
    have hnot1 : ¬ HasPeriod [a, b, a] 1 := by
      intro h
      have := h 0 (by simp)
      simp at this
      exact h123 ⟨this, this.symm⟩
    have h2 : HasPeriod [a, b, a] 2 := by
      intro i hi
      simp at hi
      have : i = 0 := by omega
      subst this; rfl
    have hp := hasPeriod_per hne
    have hne1 : per [a, b, a] ≠ 1 := fun heq => hnot1 (heq ▸ hp)
    have hle2 := per_le_of_hasPeriod (by omega) h2
    omega
  · have hnot1 : ¬ HasPeriod [a, b, c] 1 := by
      intro h
      have h0 := h 0 (by simp)
      have h1 := h 1 (by simp)
      simp at h0 h1
      exact h13 (h0.trans h1)
    have hnot2 : ¬ HasPeriod [a, b, c] 2 := by
      intro h
      have h0 := h 0 (by simp)
      simp at h0
      exact h13 h0
    have hp := hasPeriod_per hne
    have hne1 : per [a, b, c] ≠ 1 := fun heq => hnot1 (heq ▸ hp)
    have hne2 : per [a, b, c] ≠ 2 := fun heq => hnot2 (heq ▸ hp)
    omega

private def equivFin2 (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private def equivFin3 (α : Type*) : (Fin 3 → α) ≃ α × α × α where
  toFun f := (f 0, f 1, f 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma ofFn_fin2 {α : Type*} (f : Fin 2 → α) :
    List.ofFn f = [f 0, f 1] := by
  simp [List.ofFn_succ]

private lemma ofFn_fin3 {α : Type*} (f : Fin 3 → α) :
    List.ofFn f = [f 0, f 1, f 2] := by
  simp [List.ofFn_succ]

theorem C_two_two : C 2 2 = 6 := by
  unfold C capTerm
  rw [← (equivFin2 (Fin 2)).symm.sum_comp]
  simp only [equivFin2, Equiv.coe_fn_symm_mk, ofFn_fin2, Matrix.cons_val_zero,
    Matrix.cons_val_one, List.length_cons, List.length_nil, per_pair]
  decide

theorem C_two_three : C 2 3 = 14 := by
  unfold C capTerm
  rw [← (equivFin3 (Fin 2)).symm.sum_comp]
  simp only [equivFin3, Equiv.coe_fn_symm_mk, ofFn_fin3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, List.length_cons, List.length_nil, per_triple]
  decide

theorem Gh_one_two_two : Gh 1 2 2 = 10 := by
  unfold Gh
  rw [← (equivFin2 (Fin 2)).symm.sum_comp]
  simp only [equivFin2, Equiv.coe_fn_symm_mk, ofFn_fin2, Matrix.cons_val_zero,
    Matrix.cons_val_one, per_pair]
  decide

theorem Gh_one_two_three : Gh 1 2 3 = 20 := by
  unfold Gh
  rw [← (equivFin3 (Fin 2)).symm.sum_comp]
  simp only [equivFin3, Equiv.coe_fn_symm_mk, ofFn_fin3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, per_triple]
  decide

/-! ### Monotonicity, prefix/suffix/cons/append defect lemmas -/

lemma nu_nil_word (s : List α) : nu ([] : List α) s = 0 := by
  suffices ∀ (s : List α) (p : ℕ), greedyAux ([] : List α) s p = [] by
    simp [nu, greedyStarts, this]
  intro s
  induction s with
  | nil => intro p; simp [greedyAux.eq_1]
  | cons x xs ihs => intro p; rw [greedyAux.eq_2]; simp; exact ihs (p + 1)

theorem nu_le_of_prefix {w u v : List α} (h : u <+: v) : nu w u ≤ nu w v := by
  by_cases hw : w = []
  · subst hw; simp [nu_nil_word]
  obtain ⟨t, rfl⟩ := h
  exact (nu_defect w u t hw).1.trans' (Nat.le_add_right _ _)

theorem nu_le_of_suffix {w u v : List α} (h : u <:+ v) : nu w u ≤ nu w v := by
  by_cases hw : w = []
  · subst hw; simp [nu_nil_word]
  obtain ⟨t, rfl⟩ := h
  exact (nu_defect w t u hw).1.trans' (Nat.le_add_left _ _)

theorem nu_cons_le (w : List α) (x : α) (s : List α) :
    nu w s ≤ nu w (x :: s) ∧ nu w (x :: s) ≤ nu w s + 1 := by
  refine ⟨nu_le_of_suffix (List.suffix_cons x s), ?_⟩
  by_cases hw : w = []
  · subst hw; simp [nu_nil_word]
  have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hpk := nu_isPacking w (x :: s)
  rw [isPacking_iff] at hpk
  cases hg : greedyStarts w (x :: s) with
  | nil => simp [nu, hg]
  | cons i rest =>
    have hp : (i :: rest).Pairwise (fun a b => a + w.length ≤ b) := by
      rw [← hg]; exact hpk.1
    have ho : ∀ j ∈ i :: rest, Occ w (x :: s) j := fun j hj => by
      apply hpk.2; rw [hg]; exact hj
    rw [List.pairwise_cons] at hp
    have hge1 : ∀ j ∈ rest, 1 ≤ j := fun j hj => by
      have := hp.1 j hj
      omega
    have hpk_rest : IsPacking w s (rest.map (· - 1)) := by
      rw [isPacking_iff]
      refine ⟨List.pairwise_map.2 (hp.2.imp_of_mem fun ha hb hab => ?_), ?_⟩
      · have := hge1 _ ha; have := hge1 _ hb; omega
      · intro k hk
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
        have hj1 := hge1 j hj
        have hoj := ho j (List.mem_cons_of_mem _ hj)
        unfold Occ at hoj ⊢
        rwa [show j = (j - 1) + 1 by omega, List.drop_succ_cons] at hoj
    have hle := packing_length_le_nu hw hpk_rest
    have hnu_eq : nu w (x :: s) = rest.length + 1 := by simp [nu, hg]
    simp only [List.length_map] at hle
    omega

theorem F_nil {q k : ℕ} : F k ([] : List (Fin q)) = 0 := by
  unfold F
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro f _
  by_cases hk : k = 0
  · subst hk
    have : List.ofFn f = [] := by simp
    rw [this, nu_nil_word]
  · have hlt : ([] : List (Fin q)).length < (List.ofFn f).length := by simp; omega
    unfold nu greedyStarts
    rw [greedyAux_eq_nil_of_length_lt _ _ 0 hlt]
    rfl

private lemma packing_mul_length_le_aux (k N : ℕ) (l : List ℕ) (p : ℕ)
    (hp : l.Pairwise (fun i j => i + k ≤ j))
    (hl : ∀ i ∈ l, p ≤ i ∧ i + k ≤ N) (hpN : p ≤ N) :
    p + l.length * k ≤ N := by
  induction l generalizing p with
  | nil => simpa using hpN
  | cons a rest ih =>
    rw [List.pairwise_cons] at hp
    obtain ⟨hpa, haN⟩ := hl a List.mem_cons_self
    have ih' := ih (a + k) hp.2 (fun i hi => ⟨hp.1 i hi, (hl i (List.mem_cons_of_mem _ hi)).2⟩) haN
    simp only [List.length_cons]
    have : (rest.length + 1) * k = k + rest.length * k := by ring
    omega

theorem nu_mul_length_le {w s : List α} (hw : w ≠ []) :
    nu w s * w.length ≤ s.length := by
  have hpk := nu_isPacking w s
  rw [isPacking_iff] at hpk
  simpa [nu] using packing_mul_length_le_aux w.length s.length (greedyStarts w s) 0
    hpk.1 (fun i hi => ⟨Nat.zero_le _, (hpk.2 i hi).add_length_le hw⟩) (Nat.zero_le _)

theorem F_mul_length_le {q k : ℕ} (hk : 1 ≤ k) (s : List (Fin q)) :
    F k s * k ≤ s.length := by
  unfold F
  by_cases hne : (Finset.univ : Finset (Fin k → Fin q)).Nonempty
  · obtain ⟨f, _, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun w => nu (List.ofFn w) s)
    rw [hmax]
    simpa using nu_mul_length_le (ofFn_ne_nil hk f)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

theorem F_le_length {q k : ℕ} (hk : 1 ≤ k) (s : List (Fin q)) : F k s ≤ s.length := by
  have h := F_mul_length_le hk s
  have hle : F k s ≤ F k s * k := Nat.le_mul_of_pos_right _ hk
  exact hle.trans h

theorem F_le_of_prefix {q k : ℕ} {u v : List (Fin q)} (h : u <+: v) : F k u ≤ F k v := by
  unfold F
  exact Finset.sup_mono_fun (fun f _ => nu_le_of_prefix h)

theorem F_le_of_suffix {q k : ℕ} {u v : List (Fin q)} (h : u <:+ v) : F k u ≤ F k v := by
  unfold F
  exact Finset.sup_mono_fun (fun f _ => nu_le_of_suffix h)

theorem F_cons_le {q k : ℕ} (x : Fin q) (s : List (Fin q)) :
    F k s ≤ F k (x :: s) ∧ F k (x :: s) ≤ F k s + 1 := by
  constructor
  · exact F_le_of_suffix (List.suffix_cons x s)
  · unfold F
    apply Finset.sup_le
    intro f _
    have h1 := (nu_cons_le (List.ofFn f) x s).2
    have h2 : nu (List.ofFn f) s ≤ F k s := nu_le_F f s
    unfold F at h2
    omega

theorem F_append_le {q k : ℕ} (u v : List (Fin q)) :
    F k u ≤ F k (u ++ v) ∧ F k v ≤ F k (u ++ v) ∧ F k (u ++ v) ≤ F k u + F k v + 1 := by
  refine ⟨F_le_of_prefix (List.prefix_append u v), F_le_of_suffix (List.suffix_append u v), ?_⟩
  by_cases hk : k = 0
  · subst hk
    have h0 : ∀ s : List (Fin q), F 0 s = 0 := fun s => by
      unfold F
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro f _
      have : List.ofFn f = [] := by simp
      rw [this, nu_nil_word]
    simp [h0]
  unfold F
  apply Finset.sup_le
  intro f _
  have h1 := (nu_defect (List.ofFn f) u v (ofFn_ne_nil (by omega) f)).2
  have hu : nu (List.ofFn f) u ≤ F k u := nu_le_F f u
  have hv : nu (List.ofFn f) v ≤ F k v := nu_le_F f v
  unfold F at hu hv
  omega

theorem F_mono_length {q L₁ L₂ : ℕ} (h1 : 1 ≤ L₁) (h12 : L₁ ≤ L₂) (s : List (Fin q)) :
    F L₂ s ≤ F L₁ s := by
  unfold F
  apply Finset.sup_le
  intro f _
  let g : Fin L₁ → Fin q := fun i => f ⟨i.1, by omega⟩
  have hpk := nu_isPacking (List.ofFn f) s
  rw [isPacking_iff] at hpk
  have hpk' : IsPacking (List.ofFn g) s (greedyStarts (List.ofFn f) s) := by
    rw [isPacking_iff]
    refine ⟨hpk.1.imp (by simp; omega), fun i hi => ?_⟩
    have ho := hpk.2 i hi
    rw [occ_iff_getElem?] at ho ⊢
    intro x hx
    simp only [List.length_ofFn] at hx
    have := ho x (by simp; omega)
    simpa [g] using this
  have hle := packing_length_le_nu (ofFn_ne_nil h1 g) hpk'
  have hsup : nu (List.ofFn g) s ≤ F L₁ s := nu_le_F g s
  unfold F at hsup
  exact hle.trans hsup

/-! ### Monotonicity and additivity of `C`, `Gh`, `H` -/

private lemma per_map_injective {q₁ q₂ : ℕ} (h : q₁ ≤ q₂) (w : List (Fin q₁)) :
    per (w.map (Fin.castLE h)) = per w := by
  have hmap : ∀ p, HasPeriod (w.map (Fin.castLE h)) p ↔ HasPeriod w p := by
    intro p
    constructor
    · intro hp i hi
      have := hp i (by simpa using hi)
      simp only [List.getElem?_map] at this
      have hi1 : i < w.length := by omega
      have hi2 : i + p < w.length := hi
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at this ⊢
      simp only [Option.map_some, Option.some.injEq] at this
      exact congrArg some (Fin.castLE_injective h this)
    · intro hp i hi
      simp only [List.length_map] at hi
      have := hp i hi
      simp only [List.getElem?_map, this]
  by_cases hw : w = []
  · subst hw; simp [per]
  have hw' : w.map (Fin.castLE h) ≠ [] := by simpa using hw
  apply le_antisymm
  · exact per_le_of_hasPeriod (per_pos hw) ((hmap _).mpr (hasPeriod_per hw))
  · exact per_le_of_hasPeriod (per_pos hw') ((hmap _).mp (hasPeriod_per hw'))

theorem C_mono_left {q₁ q₂ k : ℕ} (h : q₁ ≤ q₂) : C q₁ k ≤ C q₂ k := by
  unfold C capTerm
  let inj : (Fin k → Fin q₁) → (Fin k → Fin q₂) := fun f i => Fin.castLE h (f i)
  have hinj : Function.Injective inj := by
    intro f g hfg
    funext i
    exact Fin.castLE_injective h (congrFun hfg i)
  simp only [List.length_ofFn]
  calc ∑ f : Fin k → Fin q₁, (k + per (List.ofFn f) - 1) / per (List.ofFn f)
      = ∑ f : Fin k → Fin q₁, (k + per (List.ofFn (inj f)) - 1) / per (List.ofFn (inj f)) := by
        apply Finset.sum_congr rfl
        intro f _
        have hof : List.ofFn (inj f) = (List.ofFn f).map (Fin.castLE h) := by
          simp [inj, List.map_ofFn]; rfl
        rw [hof, per_map_injective h]
    _ ≤ ∑ g : Fin k → Fin q₂, (k + per (List.ofFn g) - 1) / per (List.ofFn g) := by
        rw [← Finset.sum_image (f := fun g : Fin k → Fin q₂ =>
            (k + per (List.ofFn g) - 1) / per (List.ofFn g)) (fun _ _ _ _ heq => hinj heq)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem Gh_mono_left {h q₁ q₂ k : ℕ} (hq : q₁ ≤ q₂) : Gh h q₁ k ≤ Gh h q₂ k := by
  unfold Gh
  let inj : (Fin k → Fin q₁) → (Fin k → Fin q₂) := fun f i => Fin.castLE hq (f i)
  have hinj : Function.Injective inj := by
    intro f g hfg
    funext i
    exact Fin.castLE_injective hq (congrFun hfg i)
  calc ∑ f : Fin k → Fin q₁, (k + h + per (List.ofFn f) - 1) / per (List.ofFn f)
      = ∑ f : Fin k → Fin q₁, (k + h + per (List.ofFn (inj f)) - 1) / per (List.ofFn (inj f)) := by
        apply Finset.sum_congr rfl
        intro f _
        have hof : List.ofFn (inj f) = (List.ofFn f).map (Fin.castLE hq) := by
          simp [inj, List.map_ofFn]; rfl
        rw [hof, per_map_injective hq]
    _ ≤ ∑ g : Fin k → Fin q₂, (k + h + per (List.ofFn g) - 1) / per (List.ofFn g) := by
        rw [← Finset.sum_image (f := fun g : Fin k → Fin q₂ =>
            (k + h + per (List.ofFn g) - 1) / per (List.ofFn g)) (fun _ _ _ _ heq => hinj heq)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem H_mono_r {q k r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : H q k r₁ ≤ H q k r₂ := by
  unfold H
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h 1)) _

theorem H_add {q k r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h2 : 1 ≤ r₂) :
    H q k (r₁ + r₂ - 1) + k = H q k r₁ + H q k r₂ := by
  unfold H
  have hr : r₁ + r₂ - 1 - 1 = (r₁ - 1) + (r₂ - 1) := by omega
  rw [hr, Nat.add_mul]
  omega

/-! ### Sharp capacity bound `C(q,k) ≤ 2 * q^k` -/

private def HasBorder (w : List α) (b : ℕ) : Prop :=
  0 < b ∧ b < w.length ∧ w.take b = w.drop (w.length - b)

instance (w : List α) (b : ℕ) : Decidable (HasBorder w b) := by
  unfold HasBorder; infer_instance

omit [DecidableEq α] in
private lemma hasBorder_iff_hasPeriod {w : List α} {b : ℕ} (hb0 : 0 < b) (hbw : b < w.length) :
    HasBorder w b ↔ HasPeriod w (w.length - b) := by
  constructor
  · rintro ⟨_, _, htd⟩ i hi
    have hib : i < b := by omega
    have h1 : (w.take b)[i]? = w[i]? := List.getElem?_take_of_lt hib
    have h2 : (w.drop (w.length - b))[i]? = w[w.length - b + i]? := List.getElem?_drop
    rw [htd] at h1
    rw [← h1, h2, show w.length - b + i = i + (w.length - b) by omega]
  · intro hp
    refine ⟨hb0, hbw, ?_⟩
    apply List.ext_getElem?
    intro i
    by_cases hib : i < b
    · rw [List.getElem?_take_of_lt hib, List.getElem?_drop]
      have hi : i + (w.length - b) < w.length := by omega
      rw [hp i hi, show w.length - b + i = i + (w.length - b) by omega]
    · have hlen1 : (w.take b).length ≤ i := by simp; omega
      have hlen2 : (w.drop (w.length - b)).length ≤ i := by simp; omega
      rw [List.getElem?_eq_none hlen1, List.getElem?_eq_none hlen2]

private lemma hasBorder_of_per_lt {w : List α} (hw : w ≠ []) (hlt : per w < w.length) :
    ∃ b, HasBorder w b := by
  have hp := per_pos hw
  refine ⟨w.length - per w, (hasBorder_iff_hasPeriod (by omega) (by omega)).mpr ?_⟩
  rw [show w.length - (w.length - per w) = per w by omega]
  exact hasPeriod_per hw

omit [DecidableEq α] in
private lemma hasBorder_short {w : List α} {b : ℕ} (hb : HasBorder w b) :
    ∃ b', 0 < b' ∧ 2 * b' ≤ w.length ∧ HasBorder w b' := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h2 : 2 * b ≤ w.length
    · exact ⟨b, hb.1, h2, hb⟩
    · have hb0 := hb.1
      have hbw := hb.2.1
      have hp : HasPeriod w (w.length - b) := (hasBorder_iff_hasPeriod hb0 hbw).mp hb
      let b' := 2 * b - w.length
      have hb'0 : 0 < b' := by omega
      have hb'lt : b' < b := by omega
      have hb'w : b' < w.length := by omega
      have hp' : HasPeriod w (w.length - b') := by
        intro i hi
        have heq1 : i + (w.length - b) < w.length := by omega
        have heq2 : (i + (w.length - b)) + (w.length - b) < w.length := by omega
        have h1 := hp i heq1
        have h2' := hp (i + (w.length - b)) heq2
        rw [h1, h2', show i + (w.length - b) + (w.length - b) = i + (w.length - b') by omega]
      exact ih b' hb'lt ((hasBorder_iff_hasPeriod hb'0 hb'w).mpr hp')

omit [DecidableEq α] in
private lemma hasPeriod_mod {w : List α} {d : ℕ} (hd : 0 < d) (hp : HasPeriod w d) :
    ∀ i, i < w.length → w[i]? = w[i % d]? := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hid : i < d
    · rw [Nat.mod_eq_of_lt hid]
    · have hlt : i - d < i := by omega
      have hstep := hp (i - d) (by omega)
      rw [show i - d + d = i by omega] at hstep
      rw [← hstep, ih (i - d) hlt (by omega)]
      rw [← Nat.add_mod_right (i - d) d, show (i - d) + d = i by omega]

private lemma card_hasPeriod_le {q k d : ℕ} (hd : 0 < d) (hdk : d ≤ k) :
    ((Finset.univ : Finset (Fin k → Fin q)).filter
      (fun f => HasPeriod (List.ofFn f) d)).card ≤ q ^ d := by
  let proj : (Fin k → Fin q) → (Fin d → Fin q) := fun f i => f ⟨i.1, by omega⟩
  calc ((Finset.univ : Finset (Fin k → Fin q)).filter
          (fun f => HasPeriod (List.ofFn f) d)).card
      ≤ (Finset.univ : Finset (Fin d → Fin q)).card := by
        apply Finset.card_le_card_of_injOn proj
        · intro _ _; exact Finset.mem_univ _
        · intro f hf g hg heq
          have hpf : HasPeriod (List.ofFn f) d := (Finset.mem_filter.mp hf).2
          have hpg : HasPeriod (List.ofFn g) d := (Finset.mem_filter.mp hg).2
          funext i
          have hmf := hasPeriod_mod hd hpf i.1 (by simp)
          have hmg := hasPeriod_mod hd hpg i.1 (by simp)
          have hmod : i.1 % d < d := Nat.mod_lt i.1 hd
          have hproj := congrFun heq ⟨i.1 % d, hmod⟩
          simp only [proj] at hproj
          have hfi : (List.ofFn f)[i.1]? = some (f i) := by simp
          have hgi : (List.ofFn g)[i.1]? = some (g i) := by simp
          have hfm : (List.ofFn f)[i.1 % d]? = some (f ⟨i.1 % d, by omega⟩) := by
            rw [List.getElem?_eq_getElem (by simp; omega)]; simp
          have hgm : (List.ofFn g)[i.1 % d]? = some (g ⟨i.1 % d, by omega⟩) := by
            rw [List.getElem?_eq_getElem (by simp; omega)]; simp
          rw [hfi, hfm] at hmf
          rw [hgi, hgm] at hmg
          exact Option.some.inj (hmf.trans (by rw [hproj]; exact hmg.symm))
    _ = q ^ d := by simp

private lemma card_filter_eq_two_coords {q n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ((Finset.univ : Finset (Fin n → Fin q)).filter (fun f => f i = f j)).card = q ^ (n - 1) := by
  have hcard : Fintype.card {k : Fin n // k ≠ j} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let dropEquiv : Fin (n - 1) ≃ {k : Fin n // k ≠ j} := (Fintype.equivFinOfCardEq hcard).symm
  let e : {f : Fin n → Fin q // f i = f j} ≃ (Fin (n - 1) → Fin q) :=
    { toFun := fun ⟨f, _⟩ k => f (dropEquiv k).1
      invFun := fun g =>
        ⟨fun k => if hk : k = j then g (dropEquiv.symm ⟨i, hij⟩) else g (dropEquiv.symm ⟨k, hk⟩),
         by simp [hij]⟩
      left_inv := fun ⟨f, hfj⟩ => by
        ext k
        by_cases hk : k = j
        · subst hk; simp [hfj]
        · simp [hk]
      right_inv := fun g => by
        funext k
        have hk : (dropEquiv k).1 ≠ j := (dropEquiv k).2
        simp [hk] }
  have h1 : ((Finset.univ : Finset (Fin n → Fin q)).filter (fun f => f i = f j)).card =
      Fintype.card {f : Fin n → Fin q // f i = f j} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨f, hf⟩ => ⟨f, (Finset.mem_filter.mp hf).2⟩
        invFun := fun ⟨f, hf⟩ => ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [h1, Fintype.card_congr e]
  simp

private lemma card_filter_ne_two_coords {q n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ((Finset.univ : Finset (Fin n → Fin q)).filter (fun f => f i ≠ f j)).card =
      q ^ n - q ^ (n - 1) := by
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin n → Fin q)).filter (fun f => f i = f j))
      ((Finset.univ : Finset (Fin n → Fin q)).filter (fun f => f i ≠ f j)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion :
      ((Finset.univ : Finset (Fin n → Fin q)).filter (fun f => f i = f j)) ∪
      ((Finset.univ : Finset (Fin n → Fin q)).filter (fun f => f i ≠ f j)) =
      Finset.univ := by
    ext f
    simp [em]
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    card_filter_eq_two_coords hij] at hsum
  omega

private lemma card_bad_border_le {q k b : ℕ} (hb2 : 2 ≤ b) (hb_half : 2 * b ≤ k) :
    ((Finset.univ : Finset (Fin k → Fin q)).filter
      (fun f => f ⟨0, by omega⟩ ≠ f ⟨k - 1, by omega⟩ ∧
        HasBorder (List.ofFn f) b)).card ≤
      q ^ (k - b - 1) * (q - 1) := by
  let S := (Finset.univ : Finset (Fin k → Fin q)).filter
      (fun f => f ⟨0, by omega⟩ ≠ f ⟨k - 1, by omega⟩ ∧ HasBorder (List.ofFn f) b)
  let T := (Finset.univ : Finset (Fin (k - b) → Fin q)).filter
      (fun g => g ⟨0, by omega⟩ ≠ g ⟨b - 1, by omega⟩)
  let proj : (Fin k → Fin q) → (Fin (k - b) → Fin q) := fun f i => f ⟨i.1, by omega⟩
  have hle : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn proj
    · intro f hf
      obtain ⟨hne, hb⟩ := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have htd := hb.2.2
      have hget : (List.ofFn f).take b = (List.ofFn f).drop (k - b) := by
        simpa using htd
      have hb1 : b - 1 < b := by omega
      have h1 : ((List.ofFn f).take b)[b - 1]? = some (f ⟨b - 1, by omega⟩) := by
        rw [List.getElem?_take_of_lt hb1, List.getElem?_eq_getElem (by simp; omega)]
        simp
      have h2 : ((List.ofFn f).drop (k - b))[b - 1]? = some (f ⟨k - 1, by omega⟩) := by
        rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp; omega)]
        simp [show k - b + (b - 1) = k - 1 by omega]
      rw [hget] at h1
      have heqb : f ⟨b - 1, by omega⟩ = f ⟨k - 1, by omega⟩ := Option.some.inj (h1.symm.trans h2)
      intro heq_proj
      apply hne
      rw [← heqb]
      simpa [proj] using heq_proj
    · intro f hf g hg heq
      have hbf := (Finset.mem_filter.mp hf).2.2
      have hbg := (Finset.mem_filter.mp hg).2.2
      have hpf : HasPeriod (List.ofFn f) (k - b) := by
        simpa using (hasBorder_iff_hasPeriod hbf.1 hbf.2.1).mp hbf
      have hpg : HasPeriod (List.ofFn g) (k - b) := by
        simpa using (hasBorder_iff_hasPeriod hbg.1 hbg.2.1).mp hbg
      funext i
      by_cases hi : i.1 < k - b
      · exact congrFun heq ⟨i.1, hi⟩
      · have hi' : i.1 - (k - b) < k - b := by omega
        have hstepf := hpf (i.1 - (k - b)) (by simp; omega)
        have hstepg := hpg (i.1 - (k - b)) (by simp; omega)
        rw [show i.1 - (k - b) + (k - b) = i.1 by omega] at hstepf hstepg
        have heqi := congrFun heq ⟨i.1 - (k - b), hi'⟩
        simp only [proj] at heqi
        have hf1 : (List.ofFn f)[i.1 - (k - b)]? = some (f ⟨i.1 - (k - b), by omega⟩) := by
          rw [List.getElem?_eq_getElem (by simp; omega)]; simp
        have hg1 : (List.ofFn g)[i.1 - (k - b)]? = some (g ⟨i.1 - (k - b), by omega⟩) := by
          rw [List.getElem?_eq_getElem (by simp; omega)]; simp
        have hf2 : (List.ofFn f)[i.1]? = some (f i) := by
          rw [List.getElem?_eq_getElem (by simp)]; simp
        have hg2 : (List.ofFn g)[i.1]? = some (g i) := by
          rw [List.getElem?_eq_getElem (by simp)]; simp
        rw [hf1, hf2] at hstepf
        rw [hg1, hg2] at hstepg
        exact Option.some.inj (hstepf.symm.trans (by rw [heqi]; exact hstepg))
  have hT : T.card = q ^ (k - b) - q ^ (k - b - 1) :=
    card_filter_ne_two_coords (by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega)
  have hkb : q ^ (k - b) = q ^ (k - b - 1) * q := by
    conv_lhs => rw [show k - b = (k - b - 1) + 1 by omega, pow_succ]
  rcases q with _ | q'
  · have hzero : 0 ^ (k - b) = 0 := zero_pow (by omega)
    have hzero' : 0 ^ (k - b - 1) = 0 := zero_pow (by omega)
    rw [hT, hzero, hzero'] at hle
    rw [hzero', zero_mul]
    exact hle
  · have hpow : q' + 1 - 1 = q' := by omega
    have hmul : (q' + 1) ^ (k - b) = (q' + 1) ^ (k - b - 1) * q' + (q' + 1) ^ (k - b - 1) := by
      rw [hkb, Nat.mul_succ]
    have hsub : (q' + 1) ^ (k - b) - (q' + 1) ^ (k - b - 1) = (q' + 1) ^ (k - b - 1) * q' := by
      rw [hmul]; omega
    rw [hT, hsub] at hle
    rw [hpow]
    exact hle

private lemma border_telescope (q k : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q) :
    (∑ b ∈ Finset.Icc 2 (k / 2), q ^ (k - b - 1) * (q - 1)) + q ^ (k - 1 - k / 2) = q ^ (k - 2) := by
  suffices ∀ m, 1 ≤ m → m ≤ k - 1 →
      (∑ b ∈ Finset.Icc 2 m, q ^ (k - b - 1) * (q - 1)) + q ^ (k - 1 - m) = q ^ (k - 2) by
    exact this (k / 2) (by omega) (by omega)
  intro m hm1 hm2
  induction m with
  | zero => omega
  | succ m ih =>
    rcases (by omega : m = 0 ∨ 1 ≤ m) with rfl | hm'
    · simp [show k - 1 - 1 = k - 2 by omega]
    · rw [Finset.sum_Icc_succ_top (by omega), add_assoc]
      have hstep : q ^ (k - (m + 1) - 1) * (q - 1) + q ^ (k - 1 - (m + 1)) = q ^ (k - 1 - m) := by
        have heq1 : k - (m + 1) - 1 = k - 1 - (m + 1) := by omega
        have heq2 : k - 1 - m = (k - 1 - (m + 1)) + 1 := by omega
        rw [heq1, heq2, pow_succ]
        rcases q with _ | q'
        · omega
        · simp [Nat.mul_succ]
      rw [hstep]
      exact ih hm' (by omega)

private lemma excess_bound_q2_large (k : ℕ) (hk : 12 ≤ k) :
    (k - 2) * 2 ^ ((k + 1) / 2) ≤ 2 ^ (k - 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases (by omega : k = 12 ∨ k = 13 ∨ 14 ≤ k) with rfl | rfl | hk14
    · decide
    · decide
    · have ih2 := ih (k - 2) (by omega) (by omega)
      have hdiv : (k + 1) / 2 = (k - 2 + 1) / 2 + 1 := by omega
      have hpow : 2 ^ (k - 2) = 4 * 2 ^ (k - 4) := by
        rw [show k - 2 = (k - 4) + 2 by omega, pow_add]; ring
      rw [hdiv, pow_succ, hpow]
      have : (k - 2) * 2 ≤ 4 * (k - 4) := by omega
      calc (k - 2) * (2 ^ ((k - 2 + 1) / 2) * 2)
          = ((k - 2) * 2) * 2 ^ ((k - 2 + 1) / 2) := by ring
        _ ≤ (4 * (k - 4)) * 2 ^ ((k - 2 + 1) / 2) := Nat.mul_le_mul_right _ this
        _ = 4 * ((k - 4) * 2 ^ ((k - 2 + 1) / 2)) := by ring
        _ ≤ 4 * 2 ^ (k - 4) := Nat.mul_le_mul_left 4 ih2

private lemma geom_sum_le (q M : ℕ) (hq : 2 ≤ q) :
    (q - 1) * ∑ d ∈ Finset.Icc 1 M, q ^ d ≤ q ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.mul_add]
    have hstep : (q - 1) * q ^ (m + 1) + q ^ (m + 1) = q ^ (m + 2) := by
      calc (q - 1) * q ^ (m + 1) + q ^ (m + 1) = ((q - 1) + 1) * q ^ (m + 1) := by ring
        _ = q * q ^ (m + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = q ^ (m + 1) * q := mul_comm _ _
        _ = q ^ (m + 2) := (pow_succ q (m + 1)).symm
    calc (q - 1) * ∑ d ∈ Finset.Icc 1 m, q ^ d + (q - 1) * q ^ (m + 1)
        ≤ q ^ (m + 1) + (q - 1) * q ^ (m + 1) := Nat.add_le_add_right ih _
      _ = q ^ (m + 2) := by rw [add_comm, hstep]
      _ = q ^ (m + 1 + 1) := by rfl

private lemma excess_bound_q3 (q k : ℕ) (hq : 3 ≤ q) (hk : 5 ≤ k) :
    (k - 2) * q ^ ((k - 1) / 2 + 1) ≤ 2 * (q ^ 2 - q - 1) * q ^ (k - 2) := by
  have hqq : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq
  have h5 : 5 ≤ q ^ 2 - q - 1 := by rw [sq]; omega
  have hlin : ∀ n, n + 3 ≤ 10 * 3 ^ (n / 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
      · decide
      · decide
      · have ih2 := ihn (n - 2) (by omega)
        rw [show n / 2 = (n - 2) / 2 + 1 by omega, pow_succ]
        omega
  have hk3 : k - 2 ≤ 10 * 3 ^ ((k - 5) / 2) := by
    simpa [show k - 5 + 3 = k - 2 by omega] using hlin (k - 5)
  have hq3 : 3 ^ ((k - 5) / 2) ≤ q ^ ((k - 5) / 2) := Nat.pow_le_pow_left hq _
  have hpow : q ^ ((k - 1) / 2 + 1) * q ^ ((k - 5) / 2) ≤ q ^ (k - 2) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc (k - 2) * q ^ ((k - 1) / 2 + 1)
      ≤ (10 * q ^ ((k - 5) / 2)) * q ^ ((k - 1) / 2 + 1) :=
        Nat.mul_le_mul_right _ (hk3.trans (Nat.mul_le_mul_left 10 hq3))
    _ = 10 * (q ^ ((k - 1) / 2 + 1) * q ^ ((k - 5) / 2)) := by ring
    _ ≤ 10 * q ^ (k - 2) := Nat.mul_le_mul_left 10 hpow
    _ ≤ (2 * (q ^ 2 - q - 1)) * q ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)

theorem C_le_two_mul_pow {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : C q k ≤ 2 * q ^ k := by
  classical
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · rw [C_one, pow_one]; omega
  let W := (Finset.univ : Finset (Fin k → Fin q))
  let Unb := W.filter (fun f => per (List.ofFn f) = k)
  let Diff := W.filter (fun f => f ⟨0, by omega⟩ ≠ f ⟨k - 1, by omega⟩)
  -- Step 1: lower bound on `Unb.card` via `Diff` and short borders `2 ≤ b ≤ k / 2`
  have hDiff_card : Diff.card = q ^ (k - 1) * (q - 1) := by
    rw [card_filter_ne_two_coords (by
      intro h; have := congrArg Fin.val h; simp at this; omega)]
    have h1 : q ^ k = q ^ (k - 1) * q := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have h2 : q ^ (k - 1) * (q - 1) + q ^ (k - 1) = q ^ k := by
      calc q ^ (k - 1) * (q - 1) + q ^ (k - 1) = q ^ (k - 1) * ((q - 1) + 1) := by ring
        _ = q ^ (k - 1) * q := by rw [Nat.sub_add_cancel (by omega)]
        _ = q ^ k := h1.symm
    omega
  have hDiff_sub : Diff ⊆ Unb ∪ (Finset.Icc 2 (k / 2)).biUnion
      (fun b => Diff.filter (fun f => HasBorder (List.ofFn f) b)) := by
    intro f hf
    by_cases hunb : per (List.ofFn f) = k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunb⟩)
    · apply Finset.mem_union_right
      have hfW := (Finset.mem_filter.mp hf)
      have hne : List.ofFn f ≠ [] := ofFn_ne_nil hk f
      have hplt : per (List.ofFn f) < (List.ofFn f).length := by
        have := per_le_length hne
        simp only [List.length_ofFn] at this ⊢
        omega
      obtain ⟨b0, hb0⟩ := hasBorder_of_per_lt hne hplt
      obtain ⟨b, hbp, hbh, hbb⟩ := hasBorder_short hb0
      simp only [List.length_ofFn] at hbh
      have hb2 : 2 ≤ b := by
        by_contra hb1
        have hbeq : b = 1 := by omega
        subst hbeq
        have htd := hbb.2.2
        simp only [List.length_ofFn] at htd
        have h0 : ((List.ofFn f).take 1)[0]? = some (f ⟨0, by omega⟩) := by
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by simp; omega)]; simp
        have h1 : ((List.ofFn f).drop (k - 1))[0]? = some (f ⟨k - 1, by omega⟩) := by
          rw [List.getElem?_drop, List.getElem?_eq_getElem (by simp; omega)]; simp
        rw [htd] at h0
        exact hfW.2 (Option.some.inj (h0.symm.trans h1))
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_Icc.mpr ⟨hb2, by omega⟩,
        Finset.mem_filter.mpr ⟨hf, hbb⟩⟩
  have hUnb_lb : q ^ (k - 1) * (q - 1) ≤
      Unb.card + ∑ b ∈ Finset.Icc 2 (k / 2), q ^ (k - b - 1) * (q - 1) := by
    calc q ^ (k - 1) * (q - 1) = Diff.card := hDiff_card.symm
      _ ≤ (Unb ∪ (Finset.Icc 2 (k / 2)).biUnion
            (fun b => Diff.filter (fun f => HasBorder (List.ofFn f) b))).card :=
          Finset.card_le_card hDiff_sub
      _ ≤ Unb.card + ((Finset.Icc 2 (k / 2)).biUnion
            (fun b => Diff.filter (fun f => HasBorder (List.ofFn f) b))).card :=
          Finset.card_union_le _ _
      _ ≤ Unb.card + ∑ b ∈ Finset.Icc 2 (k / 2),
            (Diff.filter (fun f => HasBorder (List.ofFn f) b)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ Unb.card + ∑ b ∈ Finset.Icc 2 (k / 2), q ^ (k - b - 1) * (q - 1) := by
          apply Nat.add_le_add_left
          apply Finset.sum_le_sum
          intro b hb
          have hbm := Finset.mem_Icc.mp hb
          have hsub : Diff.filter (fun f => HasBorder (List.ofFn f) b) ⊆
              W.filter (fun f => f ⟨0, by omega⟩ ≠ f ⟨k - 1, by omega⟩ ∧
                HasBorder (List.ofFn f) b) := by
            intro f hf
            rw [Finset.mem_filter] at hf ⊢
            have hfd := (Finset.mem_filter.mp hf.1).2
            exact ⟨Finset.mem_univ _, hfd, hf.2⟩
          exact (Finset.card_le_card hsub).trans
            (card_bad_border_le (q := q) (k := k) (b := b) hbm.1 (by omega))
  -- Step 2: upper bound on `C q k + Unb.card`
  have hC_ub : C q k + Unb.card ≤
      2 * q ^ k + ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d := by
    have hsplit : C q k + Unb.card =
        ∑ f ∈ W, (capTerm (List.ofFn f) + if per (List.ofFn f) = k then 1 else 0) := by
      unfold C
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.card_filter]
    have hsplit2 : ∑ f ∈ W, (capTerm (List.ofFn f) + if per (List.ofFn f) = k then 1 else 0) ≤
        2 * q ^ k + ∑ f ∈ W, if 2 * per (List.ofFn f) < k then
          capTerm (List.ofFn f) - 2 else 0 := by
      calc ∑ f ∈ W, (capTerm (List.ofFn f) + if per (List.ofFn f) = k then 1 else 0)
          ≤ ∑ f ∈ W, (2 + if 2 * per (List.ofFn f) < k then capTerm (List.ofFn f) - 2 else 0) := by
            apply Finset.sum_le_sum
            intro f _
            have hne := ofFn_ne_nil hk f
            have hp0 : 0 < per (List.ofFn f) := per_pos hne
            have hpk : per (List.ofFn f) ≤ k := by simpa using per_le_length hne
            by_cases hper : per (List.ofFn f) = k
            · have hct : capTerm (List.ofFn f) = 1 := by
                unfold capTerm
                rw [List.length_ofFn, hper]
                have h1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : k + k - 1 < 2 * k)
                have h2 := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by omega : 1 * k ≤ k + k - 1)
                omega
              rw [ite_eq_left hper, ite_eq_right (by omega : ¬ 2 * per (List.ofFn f) < k), hct]
            · rw [ite_eq_right hper, add_zero]
              by_cases h2p : 2 * per (List.ofFn f) < k
              · rw [ite_eq_left h2p]
                have : 1 ≤ capTerm (List.ofFn f) := one_le_capTerm hne
                omega
              · rw [ite_eq_right h2p, add_zero]
                unfold capTerm
                rw [List.length_ofFn]
                have hlt := (Nat.div_lt_iff_lt_mul hp0).mpr (by omega : k + per (List.ofFn f) - 1 < 3 * per (List.ofFn f))
                omega
        _ = 2 * q ^ k + ∑ f ∈ W, if 2 * per (List.ofFn f) < k then
              capTerm (List.ofFn f) - 2 else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, card_fun_fin]
            ring_nf
    have hexcess : (∑ f ∈ W, if 2 * per (List.ofFn f) < k then capTerm (List.ofFn f) - 2 else 0) ≤
        ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d := by
      have hsub_eq :
          (∑ f ∈ W, if 2 * per (List.ofFn f) < k then capTerm (List.ofFn f) - 2 else 0) ≤
          ∑ d ∈ Finset.Icc 1 ((k - 1) / 2),
            ∑ f ∈ W.filter (fun f => per (List.ofFn f) = d), ((k + d - 1) / d - 2) := by
        have hbi :
            ∑ d ∈ Finset.Icc 1 ((k - 1) / 2),
              ∑ f ∈ W.filter (fun f => per (List.ofFn f) = d), ((k + d - 1) / d - 2) =
            ∑ f ∈ (Finset.Icc 1 ((k - 1) / 2)).biUnion
                (fun d => W.filter (fun f => per (List.ofFn f) = d)),
              (capTerm (List.ofFn f) - 2) := by
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl
            intro d _
            apply Finset.sum_congr rfl
            intro f hf
            have hfd := (Finset.mem_filter.mp hf).2
            simp [capTerm, hfd]
          · intro d1 _ d2 _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro f hf1 hf2
            exact hne ((Finset.mem_filter.mp hf1).2.symm.trans (Finset.mem_filter.mp hf2).2)
        rw [hbi]
        have hsum_filt :
            ∑ f ∈ W, (if 2 * per (List.ofFn f) < k then capTerm (List.ofFn f) - 2 else 0) =
            ∑ f ∈ W.filter (fun f => 2 * per (List.ofFn f) < k),
              (capTerm (List.ofFn f) - 2) := by
          rw [Finset.sum_filter]
        rw [hsum_filt]
        apply Finset.sum_le_sum_of_subset
        intro f hf
        have h2p := (Finset.mem_filter.mp hf).2
        have hne := ofFn_ne_nil hk f
        have hp0 := per_pos hne
        exact Finset.mem_biUnion.mpr ⟨per (List.ofFn f),
          Finset.mem_Icc.mpr ⟨hp0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      refine hsub_eq.trans (Finset.sum_le_sum (fun d hd => ?_))
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hd2 : d ≤ k := by have := (Finset.mem_Icc.mp hd).2; omega
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      apply Nat.mul_le_mul_left
      calc (W.filter (fun f => per (List.ofFn f) = d)).card
          ≤ (W.filter (fun f => HasPeriod (List.ofFn f) d)).card := by
            apply Finset.card_le_card
            intro f hf
            have hfd := (Finset.mem_filter.mp hf).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [← hfd]
            exact hasPeriod_per (ofFn_ne_nil hk f)
        _ ≤ q ^ d := card_hasPeriod_le hd1 hd2
    omega
  -- Step 3: combine via border_telescope and numeric excess comparison
  have htel := border_telescope q k hk2 (by omega)
  have hex_vs_unb :
      ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d +
        ∑ b ∈ Finset.Icc 2 (k / 2), q ^ (k - b - 1) * (q - 1) ≤
      q ^ (k - 1) * (q - 1) := by
    have hsum_le :
        ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d + q ^ (k - 2) ≤
        q ^ (k - 1) * (q - 1) + q ^ (k - 1 - k / 2) := by
      rcases (by omega : q = 2 ∨ 3 ≤ q) with rfl | hq3
      · have hq2_rhs : 2 ^ (k - 1) * (2 - 1) = 2 * 2 ^ (k - 2) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']; ring
        rw [hq2_rhs]
        suffices h : ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * 2 ^ d ≤
            2 ^ (k - 2) + 2 ^ (k - 1 - k / 2) by omega
        by_cases hk12 : k ≤ 11
        · interval_cases k <;> decide
        · have hle_term : ∀ d ∈ Finset.Icc 1 ((k - 1) / 2),
              ((k + d - 1) / d - 2) * 2 ^ d ≤ (k - 2) * 2 ^ d := by
            intro d hd
            exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (ceil_div_le_self k d) 2)
          have hgeom := geom_sum_le 2 ((k - 1) / 2) (by omega)
          simp only [show 2 - 1 = 1 by rfl, one_mul] at hgeom
          calc ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * 2 ^ d
              ≤ ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), (k - 2) * 2 ^ d :=
                Finset.sum_le_sum hle_term
            _ = (k - 2) * ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), 2 ^ d := by
                rw [Finset.mul_sum]
            _ ≤ (k - 2) * 2 ^ ((k - 1) / 2 + 1) := Nat.mul_le_mul_left _ hgeom
            _ = (k - 2) * 2 ^ ((k + 1) / 2) := by congr 2; omega
            _ ≤ 2 ^ (k - 2) := excess_bound_q2_large k (by omega)
            _ ≤ 2 ^ (k - 2) + 2 ^ (k - 1 - k / 2) := Nat.le_add_right _ _
      · have hqq : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq3
        have hle_term : ∀ d ∈ Finset.Icc 1 ((k - 1) / 2),
            ((k + d - 1) / d - 2) * q ^ d ≤ (k - 2) * q ^ d := by
          intro d hd
          exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (ceil_div_le_self k d) 2)
        have hgeom := geom_sum_le q ((k - 1) / 2) (by omega)
        have hmain : (q - 1) * ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d ≤
            2 * (q ^ 2 - q - 1) * q ^ (k - 2) := by
          have h1 : (q - 1) * ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d ≤
              (k - 2) * q ^ ((k - 1) / 2 + 1) := by
            calc (q - 1) * ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d
                ≤ (q - 1) * ((k - 2) * ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), q ^ d) := by
                  apply Nat.mul_le_mul_left
                  calc ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d
                      ≤ ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), (k - 2) * q ^ d :=
                        Finset.sum_le_sum hle_term
                    _ = (k - 2) * ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), q ^ d := by
                        rw [Finset.mul_sum]
              _ = (k - 2) * ((q - 1) * ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), q ^ d) := by ring
              _ ≤ (k - 2) * q ^ ((k - 1) / 2 + 1) := Nat.mul_le_mul_left _ hgeom
          refine h1.trans ?_
          rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | rfl | hk5
          · simp
          · have hqle : q ≤ 2 * (q ^ 2 - q - 1) := by rw [sq]; omega
            calc (3 - 2) * q ^ ((3 - 1) / 2 + 1) = q * q := by ring
              _ ≤ (2 * (q ^ 2 - q - 1)) * q := Nat.mul_le_mul_right q hqle
              _ = 2 * (q ^ 2 - q - 1) * q ^ (3 - 2) := by simp
          · have h2le : 2 ≤ 2 * (q ^ 2 - q - 1) := by rw [sq]; omega
            calc (4 - 2) * q ^ ((4 - 1) / 2 + 1) = 2 * q ^ 2 := by norm_num
              _ ≤ (2 * (q ^ 2 - q - 1)) * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) h2le
              _ = 2 * (q ^ 2 - q - 1) * q ^ (4 - 2) := by norm_num
          · exact excess_bound_q3 q k hq3 hk5
        have h2le : 2 ≤ q - 1 := by omega
        have hmul2 : 2 * ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d ≤
            2 * ((q ^ 2 - q - 1) * q ^ (k - 2)) := by
          calc 2 * ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d
              ≤ (q - 1) * ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d :=
                Nat.mul_le_mul_right _ h2le
            _ ≤ 2 * (q ^ 2 - q - 1) * q ^ (k - 2) := hmain
            _ = 2 * ((q ^ 2 - q - 1) * q ^ (k - 2)) := by ring
        have hdiv2 : ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d ≤
            (q ^ 2 - q - 1) * q ^ (k - 2) := Nat.le_of_mul_le_mul_left hmul2 (by omega)
        have hq2_rhs : (q ^ 2 - q - 1) * q ^ (k - 2) + q ^ (k - 2) = q ^ (k - 1) * (q - 1) := by
          have : q ^ (k - 1) = q * q ^ (k - 2) := by
            rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
          rw [this]
          have h1 : 1 ≤ q ^ 2 - q := by rw [sq]; omega
          have hqsub : q ^ 2 - q = q * (q - 1) := by
            rcases q with _ | q'
            · omega
            · rw [sq, Nat.mul_sub_left_distrib, mul_one]
          calc (q ^ 2 - q - 1) * q ^ (k - 2) + q ^ (k - 2)
              = ((q ^ 2 - q - 1) + 1) * q ^ (k - 2) := by ring
            _ = (q ^ 2 - q) * q ^ (k - 2) := by rw [Nat.sub_add_cancel h1]
            _ = (q * (q - 1)) * q ^ (k - 2) := by rw [hqsub]
            _ = q * q ^ (k - 2) * (q - 1) := by ring
        calc ∑ d ∈ Finset.Icc 1 ((k - 1) / 2), ((k + d - 1) / d - 2) * q ^ d + q ^ (k - 2)
            ≤ (q ^ 2 - q - 1) * q ^ (k - 2) + q ^ (k - 2) := Nat.add_le_add_right hdiv2 _
          _ = q ^ (k - 1) * (q - 1) := hq2_rhs
          _ ≤ q ^ (k - 1) * (q - 1) + q ^ (k - 1 - k / 2) := Nat.le_add_right _ _
    omega
  omega

theorem C_mono_right {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) : C q k ≤ C q (k + 1) := by
  calc C q k ≤ 2 * q ^ k := C_le_two_mul_pow hq hk
    _ ≤ q * q ^ k := Nat.mul_le_mul_right _ hq
    _ = q ^ (k + 1) := (pow_succ' q k).symm
    _ ≤ C q (k + 1) := pow_le_C (by omega)

theorem H_le_two_mul_pow {q k r : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    H q k r ≤ (r - 1) * (2 * q ^ k) + k := by
  unfold H
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (C_le_two_mul_pow hq hk)) k

end Frontier
