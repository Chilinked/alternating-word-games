import FrontierLean.Basic

/-!
# Greedy characterisation of `ν_w` (paper Lemma 2.2(1)) and basic packing facts

API used by the other modules (all for nonempty `w`):
* `nu_isPacking`        : the greedy start list is a packing;
* `greedy_cover`        : every occurrence starts within `[u, u+|w|)` of some greedy start `u`;
* `packing_length_le_nu`: every packing has at most `nu w s` elements (so `nu` = max packing);
* `nu_append_singleton` : the online (earliest-ending, cooldown) update rule;
* `nu_defect`           : `ν(W) ≤ ν(UW) − ν(U) ≤ ν(W) + 1`.
-/

namespace Frontier

variable {α : Type*} [DecidableEq α]

/-- The online acceptance test of the earliest-ending greedy automaton: appending `x` to `s`
completes an occurrence of `w` that is disjoint from the last greedy occurrence in `s`. -/
def newOcc (w s : List α) (x : α) : Prop :=
  w <:+ s ++ [x] ∧ ∀ u ∈ greedyStarts w s, u + w.length + w.length ≤ s.length + 1

instance (w s : List α) (x : α) : Decidable (newOcc w s x) := by
  unfold newOcc; infer_instance

/-! ### Auxiliary facts -/

lemma isChain_sep_iff_pairwise (n : ℕ) (l : List ℕ) :
    l.IsChain (fun i j => i + n ≤ j) ↔ l.Pairwise (fun i j => i + n ≤ j) := by
  refine ⟨fun h => ?_, fun h => h.isChain⟩
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.isChain_cons] at h
    have hl := ih h.2
    refine List.pairwise_cons.2 ⟨fun j hj => ?_, hl⟩
    cases l with
    | nil => simp at hj
    | cons b l =>
      have hab : a + n ≤ b := h.1 b (by simp)
      rcases List.mem_cons.1 hj with rfl | hj
      · exact hab
      · have := (List.pairwise_cons.1 hl).1 j hj
        omega

omit [DecidableEq α] in
lemma isPacking_iff (w s : List α) (l : List ℕ) :
    IsPacking w s l ↔ l.Pairwise (fun i j => i + w.length ≤ j) ∧ ∀ i ∈ l, Occ w s i := by
  unfold IsPacking; rw [isChain_sep_iff_pairwise]

omit [DecidableEq α] in
lemma Occ.add_length_le {w s : List α} (hw : w ≠ []) {i : ℕ} (h : Occ w s i) :
    i + w.length ≤ s.length := by
  have h1 := List.IsPrefix.length_le h
  have h2 : 0 < w.length := List.length_pos_iff.mpr hw
  simp only [List.length_drop] at h1
  omega

omit [DecidableEq α] in
lemma Occ.len_le {w s : List α} {i : ℕ} (h : Occ w s i) : w.length ≤ s.length := by
  have h1 := List.IsPrefix.length_le h
  simp only [List.length_drop] at h1
  omega

lemma pairwise_or_of_mem {R : ℕ → ℕ → Prop} {l : List ℕ} (h : l.Pairwise R) {a b : ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact Or.inl (h.1 b hb')
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact Or.inr (h.1 a ha')
      · exact ih h.2 ha' hb'

/-- Packing property of the greedy list, with offset `p`. -/
lemma greedyAux_spec (w s : List α) (p : ℕ) :
    (greedyAux w s p).Pairwise (fun i j => i + w.length ≤ j) ∧
      ∀ i ∈ greedyAux w s p, p ≤ i ∧ Occ w s (i - p) := by
  induction s, p using greedyAux.induct w with
  | case1 p => simp [greedyAux.eq_1]
  | case2 p a t h ih =>
    rw [greedyAux.eq_2, dite_eq_left h]
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨List.pairwise_cons.2 ⟨fun j hj => (ih2 j hj).1, ih1⟩, ?_⟩
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · simpa [Occ] using h.2
    · obtain ⟨h1, h2⟩ := ih2 i hi
      refine ⟨by omega, ?_⟩
      unfold Occ at h2 ⊢
      rw [List.drop_drop] at h2
      have : w.length + (i - (p + w.length)) = i - p := by omega
      rwa [this] at h2
  | case3 p a t h ih =>
    rw [greedyAux.eq_2, dite_eq_right h]
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨ih1, fun i hi => ?_⟩
    obtain ⟨h1, h2⟩ := ih2 i hi
    refine ⟨by omega, ?_⟩
    unfold Occ at h2 ⊢
    have : i - p = (i - (p + 1)) + 1 := by omega
    rw [this, List.drop_succ_cons]
    exact h2

lemma greedyAux_cover {w : List α} (hw : w ≠ []) (s : List α) (p : ℕ) :
    ∀ t, Occ w s t → ∃ u ∈ greedyAux w s p, u ≤ t + p ∧ t + p < u + w.length := by
  induction s, p using greedyAux.induct w with
  | case1 p =>
    intro t ht
    simp [Occ] at ht
    exact absurd ht hw
  | case2 p a t' h ih =>
    intro t ht
    rw [greedyAux.eq_2, dite_eq_left h]
    by_cases htw : t < w.length
    · exact ⟨p, List.mem_cons_self, by omega, by omega⟩
    · have ht' : Occ w (List.drop w.length (a :: t')) (t - w.length) := by
        unfold Occ at ht ⊢
        rw [List.drop_drop]
        have : w.length + (t - w.length) = t := by omega
        rwa [this]
      obtain ⟨u, hu, h1, h2⟩ := ih _ ht'
      exact ⟨u, List.mem_cons_of_mem _ hu, by omega, by omega⟩
  | case3 p a t' h ih =>
    intro t ht
    rw [greedyAux.eq_2, dite_eq_right h]
    cases t with
    | zero =>
      exact absurd ⟨hw, by simpa [Occ] using ht⟩ h
    | succ k =>
      have ht' : Occ w t' k := by simpa [Occ] using ht
      obtain ⟨u, hu, h1, h2⟩ := ih k ht'
      exact ⟨u, hu, by omega, by omega⟩

/-! ### Main statements -/

theorem nu_isPacking (w s : List α) : IsPacking w s (greedyStarts w s) := by
  rw [isPacking_iff]
  obtain ⟨h1, h2⟩ := greedyAux_spec w s 0
  exact ⟨h1, fun i hi => by simpa using (h2 i hi).2⟩

theorem greedy_cover {w s : List α} (hw : w ≠ []) {t : ℕ} (ht : Occ w s t) :
    ∃ u ∈ greedyStarts w s, u ≤ t ∧ t < u + w.length := by
  simpa [greedyStarts] using greedyAux_cover hw s 0 t ht

theorem packing_length_le_nu {w s : List α} (hw : w ≠ []) {l : List ℕ}
    (hl : IsPacking w s l) : l.length ≤ nu w s := by
  rw [isPacking_iff] at hl
  obtain ⟨hp, ho⟩ := hl
  have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hnd : l.Nodup := hp.imp (fun h => by omega)
  have key : ∀ t ∈ l, ∃ u ∈ greedyStarts w s, u ≤ t ∧ t < u + w.length :=
    fun t ht => greedy_cover hw (ho t ht)
  choose! f hfmem hf1 hf2 using key
  rw [← List.toFinset_card_of_nodup hnd]
  calc l.toFinset.card ≤ (greedyStarts w s).toFinset.card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro t ht
          simp only [List.coe_toFinset, Set.mem_ofPred_eq] at ht ⊢
          exact hfmem t ht
        · intro a ha b hb hab
          simp only [List.coe_toFinset, Set.mem_ofPred_eq] at ha hb
          by_contra hne
          have := hf1 a ha; have := hf2 a ha; have := hf1 b hb; have := hf2 b hb
          rcases pairwise_or_of_mem hp ha hb hne with h | h <;> omega
    _ ≤ (greedyStarts w s).length := List.toFinset_card_le _

/-- `nu` is the maximum packing size: the paper's definition of `ν_w(s)`. -/
theorem nu_eq_sSup {w s : List α} (hw : w ≠ []) :
    nu w s = sSup {n | ∃ l, IsPacking w s l ∧ l.length = n} := by
  have h : IsGreatest {n | ∃ l, IsPacking w s l ∧ l.length = n} (nu w s) :=
    ⟨⟨_, nu_isPacking w s, rfl⟩, by rintro n ⟨l, hl, rfl⟩; exact packing_length_le_nu hw hl⟩
  exact h.csSup_eq.symm

lemma greedyAux_eq_nil_of_length_lt (w s : List α) (p : ℕ) (h : s.length < w.length) :
    greedyAux w s p = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro i hi
  have := ((greedyAux_spec w s p).2 i hi).2.len_le
  omega

lemma greedyAux_append_singleton (w : List α) (x : α) (hw : w ≠ []) :
    ∀ (s : List α) (p : ℕ), greedyAux w (s ++ [x]) p = greedyAux w s p ++
      (if w <:+ s ++ [x] ∧ ∀ u ∈ greedyAux w s p, u + w.length + w.length ≤ p + s.length + 1
        then [p + s.length + 1 - w.length] else []) := by
  have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
  have hnil : ∀ p, greedyAux w (([] : List α) ++ [x]) p = greedyAux w ([] : List α) p ++
      (if w <:+ ([] : List α) ++ [x] ∧ ∀ u ∈ greedyAux w ([] : List α) p,
          u + w.length + w.length ≤ p + ([] : List α).length + 1
        then [p + ([] : List α).length + 1 - w.length] else []) := by
    intro p
    by_cases hx : w = [x]
    · subst hx; simp [greedyAux.eq_1, greedyAux.eq_2]
    · have h1 : ¬ w <+: [x] := fun h =>
        hx (h.eq_of_length (by have := h.length_le; simp at this ⊢; omega))
      have h2 : ¬ w <:+ [x] := fun h =>
        hx (h.eq_of_length (by have := h.length_le; simp at this ⊢; omega))
      simp [greedyAux.eq_1, greedyAux.eq_2, h1, h2]
  suffices H : ∀ n, ∀ s : List α, s.length ≤ n → ∀ p, greedyAux w (s ++ [x]) p =
      greedyAux w s p ++
      (if w <:+ s ++ [x] ∧ ∀ u ∈ greedyAux w s p, u + w.length + w.length ≤ p + s.length + 1
        then [p + s.length + 1 - w.length] else []) from fun s p => H _ s le_rfl p
  intro n
  induction n with
  | zero =>
    intro s hs p
    have hs0 : s = [] := List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hs)
    subst hs0
    exact hnil p
  | succ n ih =>
    intro s hs p
    cases s with
    | nil => exact hnil p
    | cons a t =>
      simp only [List.length_cons] at hs
      by_cases hpre : w <+: a :: t
      · -- both runs take the occurrence at `p`
        have hlen : w.length ≤ (a :: t).length := hpre.length_le
        have hpre' : w <+: a :: (t ++ [x]) := hpre.trans (List.prefix_append _ [x])
        rw [List.cons_append, greedyAux.eq_2, dite_eq_left ⟨hw, hpre'⟩, greedyAux.eq_2,
          dite_eq_left ⟨hw, hpre⟩, ← List.cons_append, List.drop_append_of_le_length hlen]
        set s' := List.drop w.length (a :: t) with hs'
        have hs'len : s'.length = (a :: t).length - w.length := List.length_drop
        rw [ih s' (by simp only [hs'len, List.length_cons]; omega) (p + w.length)]
        have hsuf : s' ++ [x] <:+ (a :: t) ++ [x] := by
          rw [hs', ← List.drop_append_of_le_length hlen]; exact List.drop_suffix _ _
        by_cases h1 : w <:+ s' ++ [x] ∧ ∀ u ∈ greedyAux w s' (p + w.length),
            u + w.length + w.length ≤ p + w.length + s'.length + 1
        · have h2 : w <:+ (a :: t) ++ [x] ∧ ∀ u ∈ p :: greedyAux w s' (p + w.length),
              u + w.length + w.length ≤ p + (a :: t).length + 1 := by
            refine ⟨h1.1.trans hsuf, fun u hu => ?_⟩
            have hl1 := h1.1.length_le
            simp only [List.length_append, List.length_cons, List.length_nil] at hl1 hs'len
            rcases List.mem_cons.1 hu with rfl | hu
            · simp only [List.length_cons]; omega
            · have := h1.2 u hu; simp only [List.length_cons]; omega
          rw [ite_eq_left h1, ite_eq_left h2]
          simp only [List.cons_append, List.length_cons, List.cons.injEq, List.append_cancel_left_eq,
            true_and, and_true]
          simp only [List.length_cons] at hlen hs'len
          omega
        · have h2 : ¬ (w <:+ (a :: t) ++ [x] ∧ ∀ u ∈ p :: greedyAux w s' (p + w.length),
              u + w.length + w.length ≤ p + (a :: t).length + 1) := by
            rintro ⟨h2a, h2b⟩
            have hp := h2b p List.mem_cons_self
            apply h1
            refine ⟨List.suffix_of_suffix_length_le h2a hsuf (by
              simp only [List.length_append, List.length_cons, List.length_nil] at hp hs'len ⊢
              omega), fun u hu => ?_⟩
            have := h2b u (List.mem_cons_of_mem _ hu)
            simp only [List.length_cons] at this hs'len
            omega
          rw [ite_eq_right h1, ite_eq_right h2]
          simp
      · by_cases hpre' : w <+: a :: (t ++ [x])
        · -- the new occurrence is the whole word
          have hlen : (a :: t).length < w.length := by
            by_contra hc
            exact hpre (List.prefix_of_prefix_length_le hpre' (List.prefix_append (a :: t) [x])
              (by omega))
          have hlen' := hpre'.length_le
          simp only [List.length_cons, List.length_append, List.length_nil] at hlen hlen'
          have hweq : w = a :: (t ++ [x]) := hpre'.eq_of_length (by simp; omega)
          rw [List.cons_append, greedyAux.eq_2, dite_eq_left ⟨hw, hpre'⟩,
            List.drop_eq_nil_of_le (by simp; omega), greedyAux.eq_1,
            greedyAux_eq_nil_of_length_lt w (a :: t) p (by simp; omega)]
          rw [ite_eq_left ⟨by rw [hweq], by simp⟩]
          simp only [List.nil_append, List.length_cons, List.cons.injEq, and_true]
          omega
        · have hnp : ¬ (w ≠ [] ∧ w <+: a :: t) := fun h => hpre h.2
          rw [List.cons_append, greedyAux.eq_2, dite_eq_right (fun h => hpre' h.2), greedyAux.eq_2,
            dite_eq_right hnp, ih t (by omega) (p + 1)]
          have hc : (w <:+ t ++ [x] ∧ ∀ u ∈ greedyAux w t (p + 1),
                u + w.length + w.length ≤ p + 1 + t.length + 1) ↔
              (w <:+ (a :: t) ++ [x] ∧ ∀ u ∈ greedyAux w t (p + 1),
                u + w.length + w.length ≤ p + (a :: t).length + 1) := by
            simp only [List.length_cons]
            refine and_congr ?_ (by constructor <;> intro h u hu <;> have := h u hu <;> omega)
            constructor
            · intro h; rw [List.cons_append]; exact h.trans (List.suffix_cons _ _)
            · intro h
              rw [List.cons_append] at h
              by_cases hl : w.length ≤ (t ++ [x]).length
              · exact List.suffix_of_suffix_length_le h (List.suffix_cons _ _) hl
              · exfalso
                have := h.length_le
                simp only [List.length_cons, List.length_append, List.length_nil] at this hl
                exact hpre' (by rw [h.eq_of_length (by simp; omega)])
          congr 1
          exact if_congr hc (by simp only [List.length_cons, List.cons.injEq, and_true]; omega) rfl

theorem greedyStarts_append_singleton (w s : List α) (x : α) (hw : w ≠ []) :
    greedyStarts w (s ++ [x]) =
      greedyStarts w s ++ (if newOcc w s x then [s.length + 1 - w.length] else []) := by
  unfold greedyStarts newOcc
  rw [greedyAux_append_singleton w x hw s 0]
  congr 1
  exact if_congr (by simp [greedyStarts]) (by simp) rfl

theorem nu_append_singleton (w s : List α) (x : α) (hw : w ≠ []) :
    nu w (s ++ [x]) = nu w s + if newOcc w s x then 1 else 0 := by
  unfold nu
  rw [greedyStarts_append_singleton w s x hw, List.length_append]
  split_ifs <;> simp

/-- Paper (defect) inequality: `ν(W) ≤ ν(UW) − ν(U) ≤ ν(W) + 1`. -/
theorem nu_defect (w u v : List α) (hw : w ≠ []) :
    nu w u + nu w v ≤ nu w (u ++ v) ∧ nu w (u ++ v) ≤ nu w u + nu w v + 1 := by
  have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
  constructor
  · -- concatenate the two greedy packings
    have hu := (isPacking_iff _ _ _).1 (nu_isPacking w u)
    have hv := (isPacking_iff _ _ _).1 (nu_isPacking w v)
    have hP : IsPacking w (u ++ v)
        (greedyStarts w u ++ (greedyStarts w v).map (· + u.length)) := by
      rw [isPacking_iff]
      refine ⟨List.pairwise_append.2 ⟨hu.1, List.pairwise_map.2 (hv.1.imp (by omega)), ?_⟩, ?_⟩
      · intro a ha b hb
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
        have := (hu.2 a ha).add_length_le hw
        omega
      · intro i hi
        rcases List.mem_append.1 hi with hi | hi
        · have := hu.2 i hi
          unfold Occ at this ⊢
          rw [List.drop_append]
          exact this.trans (List.prefix_append _ _)
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hi
          have := hv.2 b hb
          unfold Occ at this ⊢
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
          simpa using this
    have := packing_length_le_nu hw hP
    simpa [nu] using this
  · -- split the greedy packing of `u ++ v`
    obtain ⟨hp, ho⟩ := (isPacking_iff _ _ _).1 (nu_isPacking w (u ++ v))
    set g := greedyStarts w (u ++ v)
    set f : ℕ → Bool := fun i => decide (i + w.length ≤ u.length)
    have hsplit := List.length_eq_length_filter_add (l := g) f
    have hA : (g.filter f).length ≤ nu w u := by
      apply packing_length_le_nu hw
      rw [isPacking_iff]
      refine ⟨hp.filter f, fun i hi => ?_⟩
      obtain ⟨hig, hif⟩ := List.mem_filter.1 hi
      have hif' : i + w.length ≤ u.length := by simpa [f] using hif
      have := ho i hig
      unfold Occ at this ⊢
      rw [List.drop_append] at this
      exact List.prefix_of_prefix_length_le this (List.prefix_append _ _) (by simp; omega)
    have hC : (g.filter (fun x => !f x)).length ≤ nu w v + 1 := by
      have hpC := hp.filter (fun x => !f x)
      have hmemC : ∀ i ∈ g.filter (fun x => !f x), i ∈ g ∧ u.length < i + w.length := by
        intro i hi
        obtain ⟨hig, hif⟩ := List.mem_filter.1 hi
        exact ⟨hig, by simpa [f] using hif⟩
      generalize g.filter (fun x => !f x) = C at hpC hmemC
      cases C with
      | nil => simp
      | cons c rest =>
        rw [List.pairwise_cons] at hpC
        have hc := (hmemC c List.mem_cons_self).2
        have hge : ∀ j ∈ rest, u.length ≤ j := fun j hj => by have := hpC.1 j hj; omega
        have hR : IsPacking w v (rest.map (· - u.length)) := by
          rw [isPacking_iff]
          refine ⟨List.pairwise_map.2 (hpC.2.imp_of_mem fun ha hb h => ?_), fun i hi => ?_⟩
          · have := hge _ ha; have := hge _ hb; omega
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
            have := ho j (hmemC j (List.mem_cons_of_mem _ hj)).1
            unfold Occ at this ⊢
            rw [List.drop_append, List.drop_eq_nil_of_le (by have := hge j hj; omega),
              List.nil_append] at this
            exact this
        have := packing_length_le_nu hw hR
        simp only [List.length_map] at this
        simp only [List.length_cons]
        omega
    show g.length ≤ nu w u + nu w v + 1
    omega

end Frontier
