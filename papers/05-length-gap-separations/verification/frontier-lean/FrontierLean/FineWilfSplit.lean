import FrontierLean.FineWilf
import FrontierLean.Capacity

/-!
# Fine–Wilf period-splitting and checkpoint injection (paper Lemma 3.1)

Paper: `paper.tex`, §3.1 Lemma 3.1 (`lem:fw-checkpoint`).

Indexing convention: `paper.tex` uses 1-indexed `s[1..n]`, `w = P[1..m]`, `t_k = u_k + m - 1`,
`T_k^{lim} = min(n, u_k + 2m - p + j - 1)`, and `s[1..n-g]`.
In 0-indexed `List α`:
* `w = P.take m` (`|P| = m + g`);
* `s[1..n-g]` is `s.take (s.length - g)`;
* `u` is a 0-indexed start in `greedyStarts w (s.take (s.length - g))`;
* `t_k = u + m - 1` (0-indexed end of `w`), so `t_k + 1 = u + m` is the first position after `w`;
* `T_k^{lim} = min (s.length - 1) (u + 2 * m - p + j - 1)`;
* `B_k` is the least `t ∈ [t_k + 1, T_k^{lim}]` with `s[t]? ≠ s[t - p]?` (`none` if empty);
* In Part 3, `B_k ≤ n - g + j` (1-indexed) is `B_k ≤ s.length - g + j - 1` (0-indexed),
  `B_k ≡ t_k + j [MOD p]`, and `s[B_k .. B_k + g - j] = P[m + j .. m + g]` is
  `(s.drop B_k).take (g - j + 1) = P.drop (m + j - 1)`.

Main declarations:
* `fw_high_period`           : Lemma 3.1(1) (`p > p₀`);
* `fw_tail_at_most_one`      : uniqueness of `s_k ∈ (u + m - p, u + m)` in `I_k^{(2)}`;
* `fw_low_period_no_break`   : Lemma 3.1(2) (`HasPeriod P p`);
* `fw_low_period_break`      : Lemma 3.1(3) (minimal period break `j ∈ [1, g]`).
-/

namespace Frontier

variable {α : Type*} [DecidableEq α]

/-! ### Shared prefix & bucket helpers -/

omit [DecidableEq α] in
private lemma take_ne_nil {P : List α} {m g : ℕ} (hm : 1 ≤ m) (hP : P.length = m + g) :
    P.take m ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [hP] at this
  omega

private lemma per_take_le {P : List α} {m g : ℕ} (hm : 1 ≤ m) (hP : P.length = m + g) :
    per (P.take m) ≤ m := by
  have hle := per_le_length (take_ne_nil hm hP)
  simpa [hP] using hle

private lemma per_take_pos {P : List α} {m g : ℕ} (hm : 1 ≤ m) (hP : P.length = m + g) :
    0 < per (P.take m) :=
  per_pos (take_ne_nil hm hP)

omit [DecidableEq α] in
lemma occ_P_iff_take {P s : List α} {m g t : ℕ} (hm : 1 ≤ m) (hP : P.length = m + g) :
    Occ P s t ↔ Occ (P.take m) (s.take (s.length - g)) t ∧ (s.drop (t + m)).take g = P.drop m := by
  constructor
  · intro h
    have hlen := h.length_le
    simp only [List.length_drop, hP] at hlen
    have htm : t + m ≤ s.length - g := by omega
    refine ⟨?_, ?_⟩
    · rw [occ_iff_getElem?]
      intro x hx
      simp only [List.length_take, hP] at hx
      have hxm : x < m := by omega
      have h1 := (occ_iff_getElem?.mp h) x (by omega)
      rw [List.getElem?_take_of_lt (by omega), h1, List.getElem_take]
    · apply List.ext_getElem?
      intro i
      by_cases hig : i < g
      · rw [List.getElem?_take_of_lt hig, List.getElem?_drop]
        have h1 := (occ_iff_getElem?.mp h) (m + i) (by omega)
        rw [← add_assoc] at h1
        rw [h1, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
      · have h1 : ((s.drop (t + m)).take g).length ≤ i := by simp; omega
        have h2 : (P.drop m).length ≤ i := by simp [hP]; omega
        rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  · rintro ⟨hw, hsuf⟩
    have hlen := hw.length_le
    simp only [List.length_drop, List.length_take, hP] at hlen
    have hmle : m ≤ m + g := by omega
    rw [min_eq_left hmle] at hlen
    have hlt_s : m ≤ min (s.length - g) s.length := by omega
    have hg_lt : g < s.length := by omega
    have hmg : t + m + g ≤ s.length := by omega
    rw [occ_iff_getElem?]
    intro x hx
    rw [hP] at hx
    by_cases hxm : x < m
    · have h1 := (occ_iff_getElem?.mp hw) x (by simp [hP]; omega)
      rw [List.getElem?_take_of_lt (by omega)] at h1
      rw [h1, List.getElem_take]
    · have hxg : x - m < g := by omega
      have h1 : ((s.drop (t + m)).take g)[x - m]? = (P.drop m)[x - m]? := by rw [hsuf]
      rw [List.getElem?_take_of_lt hxg, List.getElem?_drop, List.getElem?_drop] at h1
      rw [show t + m + (x - m) = t + x by omega, show m + (x - m) = x by omega] at h1
      rw [h1, List.getElem?_eq_getElem (by omega)]

private lemma exists_unique_greedy_bucket {P s : List α} {m g t : ℕ}
    (hm : 1 ≤ m) (hP : P.length = m + g) (ht : Occ P s t) :
    ∃! u, u ∈ greedyStarts (P.take m) (s.take (s.length - g)) ∧ u ≤ t ∧ t < u + m := by
  have hwne := take_ne_nil hm hP
  have hwt := ((occ_P_iff_take hm hP).mp ht).1
  obtain ⟨u, hu, hu1, hu2⟩ := greedy_cover hwne hwt
  have hwlen : (P.take m).length = m := by simp [hP]
  rw [hwlen] at hu2
  refine ⟨u, ⟨hu, hu1, hu2⟩, ?_⟩
  rintro u' ⟨hu', hu'1, hu'2⟩
  have hpk := nu_isPacking (P.take m) (s.take (s.length - g))
  rw [isPacking_iff, hwlen] at hpk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := pairwise_or_of_mem hpk.1 hu' hu hne
    rcases this with h | h <;> omega
  · have := pairwise_or_of_mem hpk.1 hu hu' (Ne.symm hne)
    rcases this with h | h <;> omega

private lemma packing_inj_into_greedy {P s : List α} {m g : ℕ}
    (hm : 1 ≤ m) (hg : 1 ≤ g) (hP : P.length = m + g)
    (J1 J2 : ℕ → ℕ)
    (hcov : ∀ t, Occ P s t → ∀ u ∈ greedyStarts (P.take m) (s.take (s.length - g)),
      u ≤ t → t < u + m → J1 u = 1 ∨ J2 u = 1) :
    nu P s ≤ List.sum ((greedyStarts (P.take m) (s.take (s.length - g))).map (fun u => max (J1 u) (J2 u))) := by
  classical
  let l := greedyStarts P s
  let G := greedyStarts (P.take m) (s.take (s.length - g))
  have hpkP := nu_isPacking P s
  rw [isPacking_iff] at hpkP
  have hpkW := nu_isPacking (P.take m) (s.take (s.length - g))
  rw [isPacking_iff] at hpkW
  have hwlen : (P.take m).length = m := by simp [hP]
  rw [hwlen] at hpkW
  have hndG : G.Nodup := hpkW.1.imp (fun h => by omega)
  have hndL : l.Nodup := hpkP.1.imp (fun h => by rw [hP] at h; omega)
  have hchoose : ∀ t ∈ l, ∃ u ∈ G, u ≤ t ∧ t < u + m := by
    intro t ht
    obtain ⟨u, hu, _⟩ := exists_unique_greedy_bucket hm hP (hpkP.2 t ht)
    exact ⟨u, hu⟩
  choose! f hfmem hf1 hf2 using hchoose
  let Gpos := G.toFinset.filter (fun u => max (J1 u) (J2 u) ≥ 1)
  have hcard : l.toFinset.card ≤ Gpos.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro t ht
      rw [List.coe_toFinset, Set.mem_ofPred_eq] at ht
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hfmem t ht), ?_⟩
      rcases hcov t (hpkP.2 t ht) (f t) (hfmem t ht) (hf1 t ht) (hf2 t ht) with h1 | h2
      · exact le_trans (by omega) (le_max_left _ _)
      · exact le_trans (by omega) (le_max_right _ _)
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [List.coe_toFinset, Set.mem_ofPred_eq] at ht₁ ht₂
      by_contra hne
      have h1 := hf1 t₁ ht₁; have h2 := hf2 t₁ ht₁
      have h3 := hf1 t₂ ht₂; have h4 := hf2 t₂ ht₂
      rcases pairwise_or_of_mem hpkP.1 ht₁ ht₂ hne with h | h
      · rw [hP] at h; rw [heq] at h2; omega
      · rw [hP] at h; rw [heq] at h2; omega
  calc nu P s = l.length := rfl
    _ = l.toFinset.card := (List.toFinset_card_of_nodup hndL).symm
    _ ≤ Gpos.card := hcard
    _ ≤ ∑ u ∈ G.toFinset, max (J1 u) (J2 u) := by
        calc Gpos.card = ∑ _u ∈ Gpos, 1 := by simp
          _ ≤ ∑ u ∈ Gpos, max (J1 u) (J2 u) :=
              Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
          _ ≤ ∑ u ∈ G.toFinset, max (J1 u) (J2 u) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = (G.map (fun u => max (J1 u) (J2 u))).sum := by
        rw [← List.sum_toFinset _ hndG]

omit [DecidableEq α] in
private lemma list_sum_max_le_add (l : List ℕ) (f1 f2 : ℕ → ℕ) :
    (l.map (fun u => max (f1 u) (f2 u))).sum ≤ (l.map (fun u => f1 u + f2 u)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have : max (f1 a) (f2 a) ≤ f1 a + f2 a := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega

/-! ### Part 1: High-period prefix (`p > p₀`) -/

theorem fw_high_period {P s : List α} {m g a p₀ : ℕ}
    (hm : 2 ≤ m) (hg : 1 ≤ g) (hP : P.length = m + g)
    (hnu : nu (P.take m) (s.take (s.length - g)) ≤ a - 1)
    (hp : p₀ < per (P.take m)) :
    (∀ t, Occ P s t →
      ∃! u, u ∈ greedyStarts (P.take m) (s.take (s.length - g)) ∧ u ≤ t ∧ t < u + m) ∧
    occCount (P.take m) (s.take (s.length - g)) ≤ ((m + (p₀ + 1) - 1) / (p₀ + 1)) * (a - 1) ∧
    nu P s ≤ a - 1 := by
  refine ⟨fun t ht => exists_unique_greedy_bucket (by omega) hP ht, ?_, ?_⟩
  · have hwne := take_ne_nil (by omega : 1 ≤ m) hP
    have hocc := occCount_le_capTerm_mul_nu (w := P.take m) (s := s.take (s.length - g)) hwne
    unfold capTerm at hocc
    rw [List.length_take, hP, min_eq_left (by omega)] at hocc
    have hdiv : (m + per (P.take m) - 1) / per (P.take m) ≤ (m + (p₀ + 1) - 1) / (p₀ + 1) := by
      have hp1 : p₀ + 1 ≤ per (P.take m) := hp
      have hceil1 : (m + per (P.take m) - 1) / per (P.take m) = (m - 1) / per (P.take m) + 1 := by
        rw [show m + per (P.take m) - 1 = (m - 1) + per (P.take m) by omega,
          Nat.add_div_right _ (by omega)]
      have hceil2 : (m + (p₀ + 1) - 1) / (p₀ + 1) = (m - 1) / (p₀ + 1) + 1 := by
        rw [show m + (p₀ + 1) - 1 = (m - 1) + (p₀ + 1) by omega,
          Nat.add_div_right _ (by omega)]
      rw [hceil1, hceil2]
      exact Nat.add_le_add_right (Nat.div_le_div_left hp1 (by omega)) 1
    calc occCount (P.take m) (s.take (s.length - g))
        ≤ (m + per (P.take m) - 1) / per (P.take m) * nu (P.take m) (s.take (s.length - g)) := hocc
      _ ≤ ((m + (p₀ + 1) - 1) / (p₀ + 1)) * (a - 1) := Nat.mul_le_mul hdiv hnu
  · have hbound := packing_inj_into_greedy (P := P) (s := s) (by omega) hg hP (fun _ => 1) (fun _ => 0)
      (fun _ _ _ _ _ _ => Or.inl rfl)
    have hsum1 : ((greedyStarts (P.take m) (s.take (s.length - g))).map (fun _ => max 1 0)).sum =
        nu (P.take m) (s.take (s.length - g)) := by
      unfold nu
      induction greedyStarts (P.take m) (s.take (s.length - g)) with
      | nil => simp
      | cons _ _ ih => simp; omega
    omega

/-! ### Tail bucket uniqueness and indicator (`J_k^{(2)}`) -/

theorem fw_tail_at_most_one {P s : List α} {m g u s₁ s₂ : ℕ}
    (_hm : 1 ≤ m) (_hP : P.length = m + g)
    (hs₁ : u + m - per (P.take m) < s₁ ∧ s₁ < u + m ∧ Occ (P.take m) (s.take (s.length - g)) s₁)
    (hs₂ : u + m - per (P.take m) < s₂ ∧ s₂ < u + m ∧ Occ (P.take m) (s.take (s.length - g)) s₂) :
    s₁ = s₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Occ.per_le_sub hs₁.2.2 hs₂.2.2 hlt
    omega
  · have := Occ.per_le_sub hs₂.2.2 hs₁.2.2 hgt
    omega

/-- Tail bucket indicator `J_k^{(2)}` at greedy copy `u`: equals `1` iff there exists
`s_k ∈ (u + m - p, u + m)` starting `w = P.take m` in `s.take (|s| - g)` whose following
`g` letters equal `P.drop m` (note `s_k` is unique by `fw_tail_at_most_one`). -/
noncomputable def fwTailInd (P : List α) (m g : ℕ) (s : List α) (u : ℕ) : ℕ :=
  by
    classical
    exact if ∃ sk, u + m - per (P.take m) < sk ∧ sk < u + m ∧
      Occ (P.take m) (s.take (s.length - g)) sk ∧ (s.drop (sk + m)).take g = P.drop m then 1 else 0

private lemma fwTailInd_eq_one_of_occ {P s : List α} {m g u t : ℕ}
    (hm : 1 ≤ m) (hP : P.length = m + g)
    (ht : Occ P s t) (h1 : u + m - per (P.take m) < t) (h2 : t < u + m) :
    fwTailInd P m g s u = 1 := by
  classical
  unfold fwTailInd
  rw [ite_eq_left]
  obtain ⟨hw, hsuf⟩ := (occ_P_iff_take hm hP).mp ht
  exact ⟨t, h1, h2, hw, hsuf⟩

/-! ### Part 2: Low-period prefix, no break in `g` steps -/

/-- Periodic bucket indicator `J_k^{(1)}` in Lemma 3.1(2) (no break in `g` steps). -/
def fwPeriodicNoBreakInd (P : List α) (m g : ℕ) (s : List α) (u : ℕ) : ℕ :=
  if (s.drop (u + m)).take g = P.drop m then 1 else 0

omit [DecidableEq α] in
private lemma getElem?_eq_of_hasPeriod_mod {w : List α} {p i j : ℕ}
    (hp0 : 0 < p) (hp : HasPeriod w p) (hi : i < w.length) (hj : j < w.length)
    (hmod : i % p = j % p) :
    w[i]? = w[j]? := by
  have mod_eq : ∀ k, k < w.length → w[k]? = w[k % p]? := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases hkp : k < p
      · rw [Nat.mod_eq_of_lt hkp]
      · have hstep := hp (k - p) (by omega)
        rw [show k - p + p = k by omega] at hstep
        rw [← hstep, ih (k - p) (by omega) (by omega)]
        rw [← Nat.add_mod_right (k - p) p, show (k - p) + p = k by omega]
  rw [mod_eq i hi, hmod, ← mod_eq j hj]

theorem fw_low_period_no_break {P s : List α} {m g : ℕ}
    (hm : 2 ≤ m) (hg : 1 ≤ g) (hP : P.length = m + g)
    (hperP : HasPeriod P (per (P.take m))) :
    nu P s ≤
      ((greedyStarts (P.take m) (s.take (s.length - g))).map
        (fun u => max (fwPeriodicNoBreakInd P m g s u) (fwTailInd P m g s u))).sum ∧
    ((greedyStarts (P.take m) (s.take (s.length - g))).map
        (fun u => max (fwPeriodicNoBreakInd P m g s u) (fwTailInd P m g s u))).sum ≤
      ((greedyStarts (P.take m) (s.take (s.length - g))).map
        (fun u => fwPeriodicNoBreakInd P m g s u + fwTailInd P m g s u)).sum := by
  refine ⟨?_, list_sum_max_le_add _ _ _⟩
  apply packing_inj_into_greedy (by omega) hg hP
  intro t ht u hu hut1 hut2
  have hp0 := per_take_pos (by omega : 1 ≤ m) hP
  have hpm := per_take_le (by omega : 1 ≤ m) hP
  by_cases hI1 : t ≤ u + m - per (P.take m)
  · left
    unfold fwPeriodicNoBreakInd
    have hgu : Occ (P.take m) (s.take (s.length - g)) u := by
      have hpk := nu_isPacking (P.take m) (s.take (s.length - g))
      rw [isPacking_iff] at hpk
      exact hpk.2 u hu
    have hgt : Occ (P.take m) (s.take (s.length - g)) t := ((occ_P_iff_take (by omega : 1 ≤ m) hP).mp ht).1
    have hdvd : per (P.take m) ∣ t - u := by
      apply per_dvd_of_hasPeriod' (take_ne_nil (by omega : 1 ≤ m) hP)
      · exact Occ.hasPeriod_sub hgu hgt hut1
      · simp only [List.length_take, hP, min_eq_left (by omega : m ≤ m + g)]
        omega
    have heq : (s.drop (u + m)).take g = P.drop m := by
      apply List.ext_getElem?
      intro r
      by_cases hrg : r < g
      · have htlen := ht.length_le
        simp only [List.length_drop, hP] at htlen
        rw [List.getElem?_take_of_lt hrg, List.getElem?_drop, List.getElem?_drop]
        have htr := (occ_iff_getElem?.mp ht) (m + r - (t - u)) (by rw [hP]; omega)
        have hidx : t + (m + r - (t - u)) = u + m + r := by omega
        rw [hidx] at htr
        rw [htr]
        have hmod : (m + r - (t - u)) % per (P.take m) = (m + r) % per (P.take m) := by
          obtain ⟨q, hq⟩ := hdvd
          have heq' : m + r = (m + r - (t - u)) + per (P.take m) * q := by omega
          conv_rhs => rw [heq']
          rw [Nat.add_mul_mod_self_left]
        have hPeq := getElem?_eq_of_hasPeriod_mod hp0 hperP (by rw [hP]; omega) (by rw [hP]; omega) hmod
        rw [List.getElem?_eq_getElem (by rw [hP]; omega)] at hPeq
        rw [hPeq, List.getElem?_eq_getElem (by rw [hP]; omega)]
      · have h1 : ((s.drop (u + m)).take g).length ≤ r := by simp; omega
        have h2 : (P.drop m).length ≤ r := by simp [hP]; omega
        rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    simp [heq]
  · right
    exact fwTailInd_eq_one_of_occ (by omega) hP ht (by omega) hut2

/-! ### Part 3: Low-period prefix, period breaks at minimal `j ∈ [1, g]` -/

/-- End position `t_k = u_k + m - 1` of the `k`-th greedy copy (0-indexed). -/
def fwTk (m u : ℕ) : ℕ := u + m - 1

/-- Continuation window right endpoint `T_k^{lim} = min(n - 1, u_k + 2m - p + j - 1)` (0-indexed). -/
def fwTlim (m p j : ℕ) (s : List α) (u : ℕ) : ℕ :=
  min (s.length - 1) (u + 2 * m - p + j - 1)

/-- Period-break predicate at 0-indexed position `t ∈ [t_k + 1, T_k^{lim}]`. -/
def IsBreakAt (m p j : ℕ) (s : List α) (u t : ℕ) : Prop :=
  fwTk m u + 1 ≤ t ∧ t ≤ fwTlim m p j s u ∧ s[t]? ≠ s[t - p]?

instance (m p j : ℕ) (s : List α) (u t : ℕ) : Decidable (IsBreakAt m p j s u t) := by
  unfold IsBreakAt; infer_instance

/-- Earliest period-break stopping time `B_k` in `[t_k + 1, T_k^{lim}]` (`none` if none). -/
noncomputable def fwBreakOpt (m p j : ℕ) (s : List α) (u : ℕ) : Option ℕ :=
  by
    classical
    exact if h : ∃ t, IsBreakAt m p j s u t then some (Nat.find h) else none

/-- Periodic bucket indicator `J_k^{(1)}` in Lemma 3.1(3) (eq. `eq:fw-jk1`). -/
noncomputable def fwPeriodicBreakInd (P : List α) (m g j : ℕ) (s : List α) (u : ℕ) : ℕ :=
  match fwBreakOpt m (per (P.take m)) j s u with
  | none => 0
  | some B =>
    if fwTk m u + j ≤ B ∧
       B ≤ s.length - g + j - 1 ∧
       B ≡ fwTk m u + j [MOD per (P.take m)] ∧
       (s.drop B).take (g - j + 1) = P.drop (m + j - 1)
    then 1 else 0

theorem fw_low_period_break {P s : List α} {m g j : ℕ}
    (hm : 2 ≤ m) (hg : 1 ≤ g) (hj1 : 1 ≤ j) (hjg : j ≤ g) (hP : P.length = m + g)
    (hper_pref : HasPeriod (P.take (m + j - 1)) (per (P.take m)))
    (hbreak : P[m + j - 1]? ≠ P[m + j - 1 - per (P.take m)]?) :
    nu P s ≤
      ((greedyStarts (P.take m) (s.take (s.length - g))).map
        (fun u => max (fwPeriodicBreakInd P m g j s u) (fwTailInd P m g s u))).sum ∧
    ((greedyStarts (P.take m) (s.take (s.length - g))).map
        (fun u => max (fwPeriodicBreakInd P m g j s u) (fwTailInd P m g s u))).sum ≤
      ((greedyStarts (P.take m) (s.take (s.length - g))).map
        (fun u => fwPeriodicBreakInd P m g j s u + fwTailInd P m g s u)).sum := by
  refine ⟨?_, list_sum_max_le_add _ _ _⟩
  apply packing_inj_into_greedy (by omega) hg hP
  intro t ht u hu hut1 hut2
  have hp0 := per_take_pos (by omega : 1 ≤ m) hP
  have hpm := per_take_le (by omega : 1 ≤ m) hP
  by_cases hI1 : t ≤ u + m - per (P.take m)
  · left
    set p := per (P.take m)
    have hgu : Occ (P.take m) (s.take (s.length - g)) u := by
      have hpk := nu_isPacking (P.take m) (s.take (s.length - g))
      rw [isPacking_iff] at hpk
      exact hpk.2 u hu
    have hgt : Occ (P.take m) (s.take (s.length - g)) t := ((occ_P_iff_take (by omega : 1 ≤ m) hP).mp ht).1
    have hdvd : p ∣ t - u := by
      apply per_dvd_of_hasPeriod' (take_ne_nil (by omega : 1 ≤ m) hP)
      · exact Occ.hasPeriod_sub hgu hgt hut1
      · simp only [List.length_take, hP, min_eq_left (by omega : m ≤ m + g)]
        omega
    have htlen := ht.length_le
    simp only [List.length_drop, hP] at htlen
    let bStar := t + m + j - 1
    have hbStar_ge : fwTk m u + 1 ≤ bStar := by unfold fwTk; omega
    have hbStar_le : bStar ≤ fwTlim m p j s u := by
      unfold fwTlim
      omega
    have hbStar_brk : s[bStar]? ≠ s[bStar - p]? := by
      have h1 := (occ_iff_getElem?.mp ht) (m + j - 1) (by rw [hP]; omega)
      have h2 := (occ_iff_getElem?.mp ht) (m + j - 1 - p) (by rw [hP]; omega)
      have hi1 : t + (m + j - 1) = bStar := by omega
      have hi2 : t + (m + j - 1 - p) = bStar - p := by omega
      rw [hi1] at h1
      rw [hi2] at h2
      rw [h1, h2, ← List.getElem?_eq_getElem (by rw [hP]; omega),
          ← List.getElem?_eq_getElem (by rw [hP]; omega)]
      exact hbreak
    have hno_earlier : ∀ r, fwTk m u + 1 ≤ r → r < bStar → s[r]? = s[r - p]? := by
      intro r hr1 hr2
      have hrp : p ≤ r - t := by unfold fwTk at hr1; omega
      have hrt : r - t < m + j - 1 := by omega
      have hrtp : r - p - t = (r - t) - p := by omega
      have hper_r := hper_pref (r - t - p) (by simp [hP]; omega)
      rw [show r - t - p + p = r - t by omega] at hper_r
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at hper_r
      have h1 := (occ_iff_getElem?.mp ht) (r - t) (by rw [hP]; omega)
      have h2 := (occ_iff_getElem?.mp ht) (r - t - p) (by rw [hP]; omega)
      rw [show t + (r - t) = r by omega] at h1
      rw [show t + (r - t - p) = r - p by omega] at h2
      rw [h1, h2, ← List.getElem?_eq_getElem (by rw [hP]; omega),
          ← List.getElem?_eq_getElem (by rw [hP]; omega)]
      exact hper_r.symm
    have hex : ∃ r, IsBreakAt m p j s u r := ⟨bStar, hbStar_ge, hbStar_le, hbStar_brk⟩
    have hfind_eq : Nat.find hex = bStar := by
      apply le_antisymm
      · exact Nat.find_min' hex ⟨hbStar_ge, hbStar_le, hbStar_brk⟩
      · by_contra hlt
        have hspec := Nat.find_spec hex
        exact hspec.2.2 (hno_earlier _ hspec.1 (by omega))
    classical
    unfold fwPeriodicBreakInd fwBreakOpt
    rw [dite_eq_left hex, hfind_eq]
    have hc1 : fwTk m u + j ≤ bStar := by unfold fwTk; omega
    have hc2 : bStar ≤ s.length - g + j - 1 := by omega
    have hc3 : bStar ≡ fwTk m u + j [MOD p] := by
      unfold fwTk
      obtain ⟨q, hq⟩ := hdvd
      have hmod1 : bStar = (u + m - 1 + j) + p * q := by omega
      rw [hmod1]
      exact Nat.ModEq.symm (by simp [Nat.ModEq])
    have hc4 : (s.drop bStar).take (g - j + 1) = P.drop (m + j - 1) := by
      apply List.ext_getElem?
      intro r
      by_cases hrg : r < g - j + 1
      · rw [List.getElem?_take_of_lt hrg, List.getElem?_drop, List.getElem?_drop]
        have htr := (occ_iff_getElem?.mp ht) (m + j - 1 + r) (by rw [hP]; omega)
        have hi : t + (m + j - 1 + r) = bStar + r := by omega
        rw [hi] at htr
        rw [htr, List.getElem?_eq_getElem (by rw [hP]; omega)]
      · have h1 : ((s.drop bStar).take (g - j + 1)).length ≤ r := by simp; omega
        have h2 : (P.drop (m + j - 1)).length ≤ r := by simp [hP]; omega
        rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    dsimp only
    rw [ite_eq_left ⟨hc1, hc2, hc3, hc4⟩]
  · right
    exact fwTailInd_eq_one_of_occ (by omega) hP ht (by omega) hut2

end Frontier
