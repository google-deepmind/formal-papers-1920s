/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: D. Mirimanoff, "A propos de l'interprétation géométrique du problème du scrutin" (1923).
-/
module

public import Papers.mirimanoff_ballot_paths.Reflection
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Cutting a monotone grid path on a fixed antidiagonal

A path of length `l` is determined by the subset of the `l` positions at which it takes a
horizontal step. Cutting the ordered positions at time `s` gives the prefix and suffix moves
without reordering either segment.
-/

@[expose] public section

namespace Papers.mirimanoff_ballot_paths

/-- The positions occupied by the horizontal moves, amongst the ordered step positions. -/
abbrev Moves (ι : Type*) (k : ℕ) := {w : Finset ι // w.card = k}

/-- Number of monotone paths with `k` horizontal moves in `l` steps. -/
theorem card_paths (l k : ℕ) : Fintype.card (Moves (Fin l) k) = l.choose k := by
  simp [Moves]

/-- Reindexing preserves the actual subset of horizontal steps. -/
def reindex {α β : Type*} (e : α ≃ β) (k : ℕ) : Moves α k ≃ Moves β k where
  toFun w := ⟨w.val.map e.toEmbedding, by simp [w.property]⟩
  invFun w := ⟨w.val.map e.symm.toEmbedding, by simp [w.property]⟩
  left_inv w := by ext; simp
  right_inv w := by ext; simp

/-- First `s` positions (the left summand) and remaining `t` positions (the right summand).
Under `finSumFinEquiv`, these are the two consecutive intervals of the actual word. -/
def cutPositions (s t k : ℕ) : Moves (Fin (s + t)) k ≃ Moves (Fin s ⊕ Fin t) k :=
  reindex finSumFinEquiv.symm k

/-- Left slots are the original positions before the cut, preserving their order. -/
theorem mem_prefix {s t k : ℕ} (w : Moves (Fin (s + t)) k) (i : Fin s) :
    i ∈ (cutPositions s t k w).val.toLeft ↔ Fin.castAdd t i ∈ w.val := by
  simp [cutPositions, reindex]

/-- Right slots are the original positions after the cut, preserving their order. -/
theorem mem_suffix {s t k : ℕ} (w : Moves (Fin (s + t)) k) (i : Fin t) :
    i ∈ (cutPositions s t k w).val.toRight ↔ Fin.natAdd s i ∈ w.val := by
  simp [cutPositions, reindex]

/-- Number of horizontal moves before the cut. -/
def prefixMoves {s t k : ℕ} (w : Moves (Fin s ⊕ Fin t) k) : Fin (k + 1) :=
  ⟨w.val.toLeft.card, by
    have h := Finset.card_toLeft_le (u := w.val)
    rw [w.property] at h
    omega⟩

/-- The cut visits exactly one box on the antidiagonal of coordinate sum `s`. -/
theorem unique_cut_box {s t k : ℕ} (w : Moves (Fin s ⊕ Fin t) k) :
    ∃! b : ℕ × ℕ, b.1 + b.2 = s ∧ b.1 = (prefixMoves w).val := by
  have h : (prefixMoves w).val ≤ s := by
    simpa [prefixMoves] using Finset.card_le_univ w.val.toLeft
  exact ⟨⟨(prefixMoves w).val, s - (prefixMoves w).val⟩, ⟨by dsimp; omega, rfl⟩,
    fun ⟨i, j⟩ ⟨hij, hi⟩ => Prod.ext hi (by dsimp at *; omega)⟩

/-- A path crossing a specified box is precisely a pair: a path into that box and a path
from the box to the final point. Infeasible boxes have empty fibers automatically. -/
def throughBoxEquiv (s t k : ℕ) (j : Fin (k + 1)) :
    {w : Moves (Fin s ⊕ Fin t) k // prefixMoves w = j} ≃
    Moves (Fin s) j.val × Moves (Fin t) (k - j.val) where
  toFun x := by
    have h : x.val.val.toLeft.card = j.val := congrArg Fin.val x.property
    have hc := Finset.card_toLeft_add_card_toRight (u := x.val.val)
    rw [x.val.property, h] at hc
    exact (⟨x.val.val.toLeft, h⟩, ⟨x.val.val.toRight, by omega⟩)
  invFun x := by
    have hj := j.isLt
    refine ⟨⟨x.1.val.disjSum x.2.val, ?_⟩, ?_⟩
    · rw [Finset.card_disjSum, x.1.property, x.2.property]
      omega
    · apply Fin.ext
      simpa [prefixMoves] using x.1.property
  left_inv x := Subtype.ext (Subtype.ext Finset.toLeft_disjSum_toRight)
  right_inv x := by
    apply Prod.ext <;> apply Subtype.ext
    · exact Finset.toLeft_disjSum ..
    · exact Finset.toRight_disjSum ..

/-- The number of paths meeting the given intermediate box factors into two binomial counts. -/
theorem card_through_box (s t k : ℕ) (j : Fin (k + 1)) :
    Fintype.card {w : Moves (Fin s ⊕ Fin t) k // prefixMoves w = j} =
      s.choose j.val * t.choose (k - j.val) := by
  rw [Fintype.card_congr (throughBoxEquiv s t k j), Fintype.card_prod, card_paths, card_paths]

/-- Summing the disjoint intermediate-box counts gives the path proof of the convolution. -/
theorem cut_convolution (s t k : ℕ) :
    (s + t).choose k = ∑ j : Fin (k + 1), s.choose j.val * t.choose (k - j.val) := by
  classical
  calc
    (s + t).choose k = Fintype.card (Moves (Fin (s + t)) k) := (card_paths _ _).symm
    _ = Fintype.card (Moves (Fin s ⊕ Fin t) k) := Fintype.card_congr (cutPositions s t k)
    _ = ∑ j : Fin (k + 1), Fintype.card {w : Moves (Fin s ⊕ Fin t) k // prefixMoves w = j} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv (@prefixMoves s t k)).symm
    _ = _ := Finset.sum_congr rfl (fun j _ => card_through_box s t k j)

/-- The paper's special case: a row of squared binomial coefficients. -/
theorem sum_squared_row (n : ℕ) :
    ∑ j : Fin (n + 1), (n.choose j.val) ^ 2 = (2 * n).choose n := by
  rw [show 2 * n = n + n by omega, cut_convolution]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.choose_symm (show j.val ≤ n by omega), Nat.pow_two]

/-- Partitioning paths by their final step gives Pascal's recurrence. -/
theorem pascal (i k : ℕ) :
    Fintype.card (Moves (Fin (i + k + 2)) (k + 1)) =
      Fintype.card (Moves (Fin (i + k + 1)) k) +
        Fintype.card (Moves (Fin (i + k + 1)) (k + 1)) := by
  simp only [card_paths]
  change (i + k + 1 + 1).choose (k + 1) = _
  rw [cut_convolution (i + k + 1) 1 (k + 1), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hzero (j : Fin k) : (1 : ℕ).choose ((k + 1) - j.val) = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  simp [hzero, show k + 1 - k = 1 by omega]

/-- The usual factorial expression, with no natural-division rounding. -/
theorem factorial_count (i k : ℕ) :
    Fintype.card (Moves (Fin (i + k)) k) * (k.factorial * i.factorial) = (i + k).factorial := by
  rw [card_paths]
  have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ i + k by omega)
  simpa [Nat.add_sub_cancel, Nat.mul_assoc] using h

end Papers.mirimanoff_ballot_paths
