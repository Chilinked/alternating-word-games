import Mathlib

/-!
# Core definitions: words, occurrences, disjoint packings and the greedy count

Paper: `paper.tex`, §1.1 (eq. (1.1)) and §2.1.

Conventions.
* A word over `Σ_q` is a `List (Fin q)`; most definitions are stated for an arbitrary
  alphabet `α` with decidable equality.
* Positions are **0-indexed** (the paper is 1-indexed): `Occ w s i` means
  `s[i..i+|w|-1] = w` in 0-indexed notation, i.e. the paper's start `i+1`.
* A *packing* of `w` in `s` is a list of start positions, each an occurrence of `w`,
  consecutive starts differing by at least `|w|` (pairwise disjoint occurrences,
  gaps permitted).
* `nu w s` is defined as the length of the leftmost-greedy packing; the theorems
  `nu_isPacking` and `packing_length_le_nu` (module `FrontierLean.Greedy`) show that it is the
  maximum packing size `ν_w(s)` of the paper (Lemma 2.2(1)).
-/

namespace Frontier

variable {α : Type*} [DecidableEq α]

/-- `w` occurs in `s` at 0-indexed start position `i`. -/
def Occ (w s : List α) (i : ℕ) : Prop := w <+: s.drop i

instance (w s : List α) (i : ℕ) : Decidable (Occ w s i) := by
  unfold Occ; infer_instance

/-- A packing of `w` in `s`: increasing starts with spacing `≥ |w|`, each an occurrence. -/
def IsPacking (w s : List α) (l : List ℕ) : Prop :=
  l.IsChain (fun i j => i + w.length ≤ j) ∧ ∀ i ∈ l, Occ w s i

/-- Leftmost-greedy packing, scanning from position `p`. -/
def greedyAux (w : List α) (s : List α) (p : ℕ) : List ℕ :=
  match s with
  | [] => []
  | a :: t =>
    if h : w ≠ [] ∧ w <+: a :: t then
      p :: greedyAux w ((a :: t).drop w.length) (p + w.length)
    else greedyAux w t (p + 1)
termination_by s.length
decreasing_by
  · simp only [List.length_drop, List.length_cons]
    have : 0 < w.length := List.length_pos_iff.mpr h.1
    omega
  · simp

/-- The leftmost (equivalently earliest-ending) greedy start list of `w` in `s`. -/
def greedyStarts (w s : List α) : List ℕ := greedyAux w s 0

/-- `ν_w(s)`: the number of greedy disjoint occurrences (proved maximal in `Greedy`). -/
def nu (w s : List α) : ℕ := (greedyStarts w s).length

/-- `N_w(s)`: number of (possibly overlapping) occurrences of `w` in `s`. -/
def occCount (w s : List α) : ℕ := ((List.range s.length).filter (fun i => decide (Occ w s i))).length

/-- `F_k(s) = max_{w ∈ Σ_q^k} ν_w(s)` (paper eq. (1.1)). -/
def F {q : ℕ} (k : ℕ) (s : List (Fin q)) : ℕ :=
  (Finset.univ : Finset (Fin k → Fin q)).sup fun w => nu (List.ofFn w) s

/-- `p` is a period of `w` (`w[i] = w[i+p]` whenever both are defined). -/
def HasPeriod (w : List α) (p : ℕ) : Prop := ∀ i, i + p < w.length → w[i]? = w[i + p]?

instance (w : List α) (p : ℕ) : Decidable (HasPeriod w p) := by
  unfold HasPeriod
  exact decidable_of_iff (∀ i < w.length, i + p < w.length → w[i]? = w[i + p]?)
    ⟨fun h i hi => h i (by omega) hi, fun h i _ hi => h i hi⟩

lemma hasPeriod_length (w : List α) : HasPeriod w w.length := fun i hi => by omega

/-- Minimal positive period `per(w)` of a nonempty word (`= |w|` if unbordered);
`per [] = 0` is a junk value. -/
def per (w : List α) : ℕ :=
  if h : w = [] then 0 else
    Nat.find (p := fun p => 0 < p ∧ HasPeriod w p)
      ⟨w.length, List.length_pos_iff.mpr h, hasPeriod_length w⟩

end Frontier
