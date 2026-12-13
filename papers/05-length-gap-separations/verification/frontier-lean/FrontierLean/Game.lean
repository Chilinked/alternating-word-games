import FrontierLean.Basic

/-!
# Alternating word games and finite-horizon determinacy

Paper: `paper.tex`, §1.1 (alternating word-building play)
and §2.2 (finite-game determinacy [Kuhn1953]).

This module provides the abstract alternating word-building game layer:
* `Player` (`A` / `B`) and role exchange `Player.swap`.
* Positions are finite words `List α`; `turn : ℕ → Player` gives the mover at each ply length,
  and deterministic full-history strategies are maps `Strategy α := List α → α`.
* `run turn σA σB s n` executes `n` plies from position `s`; `play` starts from `[]`.
* `determined`: finite-horizon Zermelo–Kuhn determinacy — for every horizon `n`, starting word `s`,
  and predicate `W : List α → Prop` on the length-`(|s| + n)` word, either `A` has a deterministic
  strategy forcing `W` or `B` has a deterministic strategy forcing `¬ W`.

The race-specific stopping rule, cutoff functions `A_b^t, s_b^t, W_b^t`, scalar reduction
(Theorem 2.4), and role-exchange symmetries (Theorem 2.5) are formalized on top of this layer
in `FrontierLean/Race.lean`.
-/

namespace Frontier

/-- The two players. -/
inductive Player
  | A
  | B
  deriving DecidableEq, Repr

/-- Exchange of the player labels (`t ↦ t̄`). -/
def Player.swap : Player → Player
  | .A => .B
  | .B => .A

@[simp] lemma Player.swap_A : Player.A.swap = .B := rfl
@[simp] lemma Player.swap_B : Player.B.swap = .A := rfl
@[simp] lemma Player.swap_swap (t : Player) : t.swap.swap = t := by cases t <;> rfl

namespace Game

variable {α : Type*}

/-- A deterministic full-history strategy. -/
abbrev Strategy (α : Type*) := List α → α

/-- The symbol appended at position `s` when `A` plays `σA` and `B` plays `σB`. -/
def move (turn : ℕ → Player) (σA σB : Strategy α) (s : List α) : α :=
  match turn s.length with
  | .A => σA s
  | .B => σB s

/-- Play `n` plies starting from position `s`. -/
def run (turn : ℕ → Player) (σA σB : Strategy α) : List α → ℕ → List α
  | s, 0 => s
  | s, n + 1 => run turn σA σB (s ++ [move turn σA σB s]) n

/-- The position after `n` plies from the empty word. -/
def play (turn : ℕ → Player) (σA σB : Strategy α) (n : ℕ) : List α := run turn σA σB [] n

section run

variable (turn : ℕ → Player) (σA σB : Strategy α)

@[simp] lemma run_zero (s : List α) : run turn σA σB s 0 = s := rfl

lemma run_succ (s : List α) (n : ℕ) :
    run turn σA σB s (n + 1) = run turn σA σB (s ++ [move turn σA σB s]) n := rfl

lemma run_add (s : List α) (n k : ℕ) :
    run turn σA σB s (n + k) = run turn σA σB (run turn σA σB s n) k := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, run_succ, ih, run_succ]

lemma run_succ' (s : List α) (n : ℕ) :
    run turn σA σB s (n + 1) = run turn σA σB s n ++ [move turn σA σB (run turn σA σB s n)] := by
  rw [run_add]; rfl

@[simp] lemma length_run (s : List α) (n : ℕ) : (run turn σA σB s n).length = s.length + n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [run_succ, ih]; simp; omega

lemma prefix_run (s : List α) (n : ℕ) : s <+: run turn σA σB s n := by
  induction n generalizing s with
  | zero => exact List.prefix_refl s
  | succ n ih => rw [run_succ]; exact (List.prefix_append _ _).trans (ih _)

lemma run_prefix_run (s : List α) {n N : ℕ} (h : n ≤ N) :
    run turn σA σB s n <+: run turn σA σB s N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [run_add]; exact prefix_run _ _ _ _ _

@[simp] lemma length_play (n : ℕ) : (play turn σA σB n).length = n := by simp [play]

lemma play_succ (n : ℕ) :
    play turn σA σB (n + 1) = play turn σA σB n ++ [move turn σA σB (play turn σA σB n)] :=
  run_succ' _ _ _ _ _

lemma play_take {n N : ℕ} (h : n ≤ N) : (play turn σA σB N).take n = play turn σA σB n := by
  have hp := run_prefix_run turn σA σB [] h
  obtain ⟨u, hu⟩ := hp
  simp only [play]
  rw [← hu, List.take_append_of_le_length (by simp)]
  simp

/-- Runs only depend on the moves made at positions extending the starting position. -/
lemma run_congr {σA' σB' : Strategy α} (s : List α) (n : ℕ)
    (h : ∀ t, s <+: t → move turn σA σB t = move turn σA' σB' t) :
    run turn σA σB s n = run turn σA' σB' s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, run_succ, h s (List.prefix_refl s)]
    exact ih _ fun t ht => h t ((List.prefix_append _ _).trans ht)

end run

/-- **Finite-horizon determinacy** (Zermelo–Kuhn): for every predicate `W` of the position
reached after `n` plies from `s`, either `A` can force `W` or `B` can force `¬ W`. -/
theorem determined [Nonempty α] (turn : ℕ → Player) (W : List α → Prop) (n : ℕ) (s : List α) :
    (∃ σA : Strategy α, ∀ σB, W (run turn σA σB s n)) ∨
      (∃ σB : Strategy α, ∀ σA, ¬ W (run turn σA σB s n)) := by
  classical
  induction n generalizing s with
  | zero =>
    by_cases h : W s
    · exact Or.inl ⟨fun _ => Classical.arbitrary α, fun _ => h⟩
    · exact Or.inr ⟨fun _ => Classical.arbitrary α, fun _ => h⟩
  | succ n ih =>
    -- reading the symbol played at position `s` off a longer position
    let d : α := Classical.arbitrary α
    let at_s : List α → α := fun t => (t[s.length]?).getD d
    have at_s_eq : ∀ x t, s ++ [x] <+: t → at_s t = x := by
      rintro x t ⟨u, rfl⟩; simp [at_s]
    have ne_s : ∀ x t, s ++ [x] <+: t → t ≠ s := by
      rintro x t ht rfl; have := ht.length_le; simp at this
    cases hturn : turn s.length with
    | A =>
      by_cases hx : ∃ x, ∃ σA : Strategy α, ∀ σB, W (run turn σA σB (s ++ [x]) n)
      · obtain ⟨x, σA, hσ⟩ := hx
        refine Or.inl ⟨fun t => if t = s then x else σA t, fun σB => ?_⟩
        rw [run_succ]
        have hm : move turn (fun t => if t = s then x else σA t) σB s = x := by
          simp [move, hturn]
        rw [hm, run_congr turn _ _ (σA' := σA) (σB' := σB) (s ++ [x]) n]
        · exact hσ σB
        · intro t ht; simp [move, ne_s x t ht]
      · push Not at hx
        have hB : ∀ x, ∃ σB : Strategy α, ∀ σA, ¬ W (run turn σA σB (s ++ [x]) n) := by
          intro x
          rcases ih (s ++ [x]) with ⟨σA, hσA⟩ | h
          · obtain ⟨σB, hσB⟩ := hx x σA; exact absurd (hσA σB) hσB
          · exact h
        choose g hg using hB
        refine Or.inr ⟨fun t => g (at_s t) t, fun σA => ?_⟩
        have hm : move turn σA (fun t => g (at_s t) t) s = σA s := by simp [move, hturn]
        rw [run_succ, hm, run_congr turn _ _ (σA' := σA) (σB' := g (σA s)) _ n]
        · exact hg _ σA
        · intro t ht; simp only [move]; split <;> simp [at_s_eq _ t ht]
    | B =>
      by_cases hx : ∃ x, ∃ σB : Strategy α, ∀ σA, ¬ W (run turn σA σB (s ++ [x]) n)
      · obtain ⟨x, σB, hσ⟩ := hx
        refine Or.inr ⟨fun t => if t = s then x else σB t, fun σA => ?_⟩
        rw [run_succ]
        have hm : move turn σA (fun t => if t = s then x else σB t) s = x := by
          simp [move, hturn]
        rw [hm, run_congr turn _ _ (σA' := σA) (σB' := σB) (s ++ [x]) n]
        · exact hσ σA
        · intro t ht; simp [move, ne_s x t ht]
      · push Not at hx
        have hA : ∀ x, ∃ σA : Strategy α, ∀ σB, W (run turn σA σB (s ++ [x]) n) := by
          intro x
          rcases ih (s ++ [x]) with h | ⟨σB, hσB⟩
          · exact h
          · obtain ⟨σA, hσA⟩ := hx x σB; exact absurd hσA (hσB σA)
        choose g hg using hA
        refine Or.inl ⟨fun t => g (at_s t) t, fun σB => ?_⟩
        have hm : move turn (fun t => g (at_s t) t) σB s = σB s := by simp [move, hturn]
        rw [run_succ, hm, run_congr turn _ _ (σA' := g (σB s)) (σB' := σB) _ n]
        · exact hg _ σB
        · intro t ht; simp only [move]; split <;> simp [at_s_eq _ t ht]

end Game

end Frontier
