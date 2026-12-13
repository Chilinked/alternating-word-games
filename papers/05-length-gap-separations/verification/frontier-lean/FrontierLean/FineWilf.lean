import FrontierLean.Basic

/-!
# The Fine–Wilf periodicity theorem and basic facts about `per`

Paper: `paper.tex`, used in Lemma 3.1 (Fine–Wilf
checkpoint injection) and cited as [FineWilf1965].

Mathlib already contains the Periodicity Lemma (`List.HasPeriod.gcd`, in
`Mathlib/Data/List/PeriodicityLemma.lean`, by Š. Holub) for its own notion
`List.HasPeriod w p := w <+: take p w ++ w`. We prove that this notion agrees with the
index-based `Frontier.HasPeriod` of `FrontierLean.Basic` and transfer the theorem.

Main declarations:
* `Frontier.hasPeriod_iff_list`  : `Frontier.HasPeriod w p ↔ List.HasPeriod w p`;
* `Frontier.HasPeriod.gcd`       : **Fine–Wilf**: periods `p, d` with `p + d - gcd p d ≤ |w|`
  give the period `gcd p d`;
* `Frontier.per_pos`, `Frontier.per_le_length`, `Frontier.hasPeriod_per`,
  `Frontier.per_le_of_hasPeriod`: `per w` is the least positive period;
* `Frontier.per_dvd_of_hasPeriod`: a period `d` with `d + per w ≤ |w| + gcd d (per w)`
  is a multiple of `per w` (Fine–Wilf + minimality, as used in the proof of Lemma 3.1).
-/

namespace Frontier

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem hasPeriod_iff_list {w : List α} {p : ℕ} : HasPeriod w p ↔ List.HasPeriod w p := by
  rw [List.hasPeriod_iff_getElem?]
  constructor
  · intro h i hi; exact h i (by omega)
  · intro h i hi; exact h i (by omega)

omit [DecidableEq α] in
/-- **Fine–Wilf periodicity theorem** [FineWilf1965]: if `p` and `d` are periods of `w`
and `p + d - gcd p d ≤ |w|`, then `gcd p d` is a period of `w`. -/
theorem HasPeriod.gcd {w : List α} {p d : ℕ} (hp : HasPeriod w p) (hd : HasPeriod w d)
    (len : p + d - p.gcd d ≤ w.length) : HasPeriod w (p.gcd d) :=
  hasPeriod_iff_list.mpr
    (List.HasPeriod.gcd (hasPeriod_iff_list.mp hp) (hasPeriod_iff_list.mp hd) len)

theorem per_spec {w : List α} (hw : w ≠ []) : 0 < per w ∧ HasPeriod w (per w) := by
  simp only [per, hw, ↓reduceDIte]
  exact Nat.find_spec (p := fun p => 0 < p ∧ HasPeriod w p)
    ⟨w.length, List.length_pos_iff.mpr hw, hasPeriod_length w⟩

theorem per_pos {w : List α} (hw : w ≠ []) : 0 < per w := (per_spec hw).1

theorem hasPeriod_per {w : List α} (hw : w ≠ []) : HasPeriod w (per w) := (per_spec hw).2

theorem per_le_of_hasPeriod {w : List α} {d : ℕ} (hd0 : 0 < d) (hd : HasPeriod w d) :
    per w ≤ d := by
  by_cases hw : w = []
  · simp [per, hw]
  simp only [per, hw, ↓reduceDIte]
  exact Nat.find_min' (p := fun p => 0 < p ∧ HasPeriod w p) _ ⟨hd0, hd⟩

theorem per_le_length {w : List α} (hw : w ≠ []) : per w ≤ w.length :=
  per_le_of_hasPeriod (List.length_pos_iff.mpr hw) (hasPeriod_length w)

/-- Fine–Wilf + minimality of `per`: a period `d` of `w` with
`d + per w - gcd d (per w) ≤ |w|` is a multiple of `per w`. In particular every period
`d` with `d + per w ≤ |w|` is a multiple of `per w`. -/
theorem per_dvd_of_hasPeriod {w : List α} (hw : w ≠ []) {d : ℕ} (hd : HasPeriod w d)
    (len : d + per w - d.gcd (per w) ≤ w.length) : per w ∣ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · exact dvd_zero _
  have hg := HasPeriod.gcd hd (hasPeriod_per hw) len
  have hgpos : 0 < d.gcd (per w) := Nat.gcd_pos_of_pos_left _ hd0
  have h1 := per_le_of_hasPeriod hgpos hg
  have h2 : d.gcd (per w) ≤ per w := Nat.le_of_dvd (per_pos hw) (Nat.gcd_dvd_right _ _)
  have : d.gcd (per w) = per w := le_antisymm h2 h1
  rw [← this]; exact Nat.gcd_dvd_left _ _

theorem per_dvd_of_hasPeriod' {w : List α} (hw : w ≠ []) {d : ℕ} (hd : HasPeriod w d)
    (len : d + per w ≤ w.length) : per w ∣ d :=
  per_dvd_of_hasPeriod hw hd (by omega)

end Frontier
