/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: D. Mirimanoff, "A propos de l'interprétation géométrique du problème du scrutin" (1923).
-/
module

public import Mathlib.Data.List.Count
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Two distinct ballot correspondences

The first return to a tie determines the segment to be reflected (Aebly), or the two pieces to
be exchanged (André). The vote `true` denotes A; `false` denotes B.
-/

@[expose] public section

namespace Papers.mirimanoff_ballot_paths

/-- Change in the lead of A when this vote is counted. -/
def step (b : Bool) : ℤ := if b then 1 else -1

private theorem step_not (b : Bool) : step (!b) = -(step b) := by cases b <;> rfl

/-- Lead of A after counting a list. -/
def lead (w : List Bool) : ℤ := (w.count true : ℤ) - w.count false

private theorem lead_cons (b : Bool) (w : List Bool) : lead (b :: w) = step b + lead w := by
  cases b <;> simp [lead, step] <;> omega

private theorem votes_length (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

/-- A tie is reached at a nonempty prefix, starting from the integer lead `z`. -/
def Touches (z : ℤ) : List Bool → Prop
  | [] => False
  | b :: w => z + step b = 0 ∨ Touches (z + step b) w

/-- A remains strictly ahead at each nonempty prefix. -/
def StaysAhead (z : ℤ) : List Bool → Prop
  | [] => True
  | b :: w => 0 < z + step b ∧ StaysAhead (z + step b) w

/-- This operational condition uses ordinary nonempty prefixes, with the original strict
comparison (ties are failures). -/
theorem staysAhead_iff_nonempty_prefix (z : ℤ) (w : List Bool) :
    StaysAhead z w ↔ ∀ i, 0 < i → i ≤ w.length → 0 < z + lead (w.take i) := by
  induction w generalizing z with
  | nil => simp [StaysAhead]
  | cons b w ih =>
    rw [StaysAhead, ih]
    constructor
    · rintro ⟨hb, ht⟩ i hpos hlen
      cases i with
      | zero => omega
      | succ i =>
        cases i with
        | zero => cases b <;> simpa [lead, step] using hb
        | succ i =>
          have hh := ht (i+1) (by omega) (by simpa using hlen)
          simpa [List.take_succ_cons, lead_cons, Int.add_assoc] using hh
    · intro h
      constructor
      · have hh := h 1 (by decide) (by simp)
        cases b <;> simpa [lead, step] using hh
      · intro i hip hil
        have hh := h (i+1) (by omega) (by simpa using hil)
        simpa [List.take_succ_cons, lead_cons, Int.add_assoc] using hh

/-- Swap the two letters through the first tie (inclusive) and leave the rest unchanged.
If a tie is never reached, this transposes the entire word. -/
def reflect (z : ℤ) : List Bool → List Bool
  | [] => []
  | b :: w => (!b) :: if z + step b = 0 then w else reflect (z + step b) w

private theorem reflect_cons (z : ℤ) (b : Bool) (w : List Bool) :
    reflect z (b :: w) = (!b) :: if z + step b = 0 then w else reflect (z + step b) w := rfl

private theorem reflect_length (w : List Bool) (z : ℤ) : (reflect z w).length = w.length := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih => rw [reflect_cons]; split <;> simp [ih]

/-- Mirroring twice, with the starting lead mirrored as well, returns exactly the original word. -/
theorem reflect_involutive (w : List Bool) (z : ℤ) : reflect (-z) (reflect z w) = w := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih =>
    rw [reflect_cons, reflect_cons, step_not]
    have e : -z + -step b = -(z + step b) := by omega
    rw [e]
    by_cases h : z + step b = 0 <;> simp [h, ih]

/-- Reflecting through the first tie preserves the existence of such a tie. -/
theorem touches_reflect (w : List Bool) (z : ℤ) :
    Touches (-z) (reflect z w) ↔ Touches z w := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih =>
    rw [reflect_cons, Touches, Touches, step_not]
    have e : -z + -step b = -(z + step b) := by omega
    rw [e]
    by_cases h : z + step b = 0 <;> simp [h, ih]

private theorem lead_reflect_of_touches {w : List Bool} (z : ℤ) (h : Touches z w) :
    lead (reflect z w) = lead w + 2 * z := by
  induction w generalizing z with
  | nil => exact h.elim
  | cons b w ih =>
    rw [reflect_cons, lead_cons, lead_cons, step_not]
    by_cases he : z + step b = 0
    · simp [he]; omega
    · have ht : Touches (z + step b) w := h.resolve_left he
      simp [he, ih _ ht]; omega

/-- When started at zero, the reflected tie-prefix is balanced, preserving both vote totals. -/
theorem reflect_counts {w : List Bool} (h : Touches 0 w) :
    (reflect 0 w).count true = w.count true ∧ (reflect 0 w).count false = w.count false := by
  have hh := lead_reflect_of_touches 0 h
  have hlen := votes_length (reflect 0 w)
  rw [reflect_length] at hlen
  have hlen' := votes_length w
  unfold lead at hh
  omega

private theorem step_bounds (b : Bool) : -1 ≤ step b ∧ step b ≤ 1 := by
  cases b <;> decide

private theorem stays_iff_not_touches {z : ℤ} (hz : 0 < z) (w : List Bool) :
    StaysAhead z w ↔ ¬ Touches z w := by
  induction w generalizing z with
  | nil => simp [StaysAhead, Touches]
  | cons b w ih =>
    rw [StaysAhead, Touches]
    have hb := step_bounds b
    by_cases hn : z + step b = 0
    · simp [hn]
    · have hp : 0 < z + step b := by omega
      simp [hn, hp, ih hp]

private theorem must_cross {z : ℤ} (hz : z < 0) (w : List Bool) (h : 0 ≤ z + lead w) :
    Touches z w := by
  induction w generalizing z with
  | nil => simp [lead] at h; omega
  | cons b w ih =>
    rw [Touches]
    rw [lead_cons] at h
    by_cases hn : z + step b = 0
    · exact Or.inl hn
    · have hb := step_bounds b
      exact Or.inr (ih (by omega) (by omega))

/-- An initial vote for B must be followed by a tie if A eventually catches or overtakes B. -/
theorem touches_of_false {w : List Bool} (hf : w.head? = some false) (h : 0 ≤ lead w) :
    Touches 0 w := by
  cases w with
  | nil => simp at hf
  | cons b w =>
    simp only [List.head?_cons, Option.some.injEq] at hf
    subst b
    rw [Touches]
    right
    rw [lead_cons] at h
    exact must_cross (by decide) w (by simpa [step] using h)

/-- For A-first words, loss of the strict lead and the existence of a tie are equivalent. -/
theorem not_stays_of_true {w : List Bool} (ht : w.head? = some true) :
    (¬ StaysAhead 0 w) ↔ Touches 0 w := by
  cases w with
  | nil => simp at ht
  | cons b w =>
    simp only [List.head?_cons, Option.some.injEq] at ht
    subst b
    simp only [StaysAhead, step, ↓reduceIte, Int.zero_add, Int.reduceLT, true_and, Touches,
      Int.reduceEq, false_or]
    exact not_congr (stays_iff_not_touches (by decide : (0 : ℤ) < 1) w) |>.trans not_not

/-- The reflected word begins with the opposite letter. -/
theorem head_reflect {w : List Bool} {b : Bool} (h : w.head? = some b) :
    (reflect 0 w).head? = some (!b) := by
  cases w with
  | nil => simp at h
  | cons c w => simp [reflect, (show c = b from Option.some.inj h)]

/-- Mirimanoff's first lemma: reflecting the first balanced prefix gives a bijection between
unfavourable A-first ballots and all B-first ballots with the fixed winning totals. -/
def badBallotsEquiv (p q : ℕ) (hpq : q ≤ p) :
    {w : List Bool // w.count true = p ∧ w.count false = q ∧
      w.head? = some true ∧ ¬ StaysAhead 0 w} ≃
    {w : List Bool // w.count true = p ∧ w.count false = q ∧ w.head? = some false} where
  toFun w := by
    obtain ⟨ha, hb, hc, hd⟩ := w.property
    have h := (not_stays_of_true hc).mp hd
    obtain ⟨r, s⟩ := reflect_counts h
    exact ⟨reflect 0 w.val, r.trans ha, s.trans hb, head_reflect hc⟩
  invFun w := by
    obtain ⟨ha, hb, hc⟩ := w.property
    have h := touches_of_false hc (by simp [lead, ha, hb]; omega)
    obtain ⟨r, s⟩ := reflect_counts h
    have head : (reflect 0 w.val).head? = some true := head_reflect hc
    have ht : Touches 0 (reflect 0 w.val) := by simpa using (touches_reflect w.val 0).mpr h
    exact ⟨reflect 0 w.val, r.trans ha, s.trans hb, head, (not_stays_of_true head).mpr ht⟩
  left_inv w := Subtype.ext (by simpa using reflect_involutive w.val 0)
  right_inv w := Subtype.ext (by simpa using reflect_involutive w.val 0)

/-- First tied prefix, separated at its last letter: initial part, tying vote, and suffix. -/
def cut (z : ℤ) : List Bool → Option (List Bool × Bool × List Bool)
  | [] => none
  | b :: w =>
    if z + step b = 0 then some ([], b, w)
    else (cut (z + step b) w).map fun (p, c, s) => (b :: p, c, s)

/-- The decomposition used by André exists exactly when a nonempty prefix reaches a tie. -/
theorem touches_iff_has_cut (z : ℤ) (w : List Bool) : Touches z w ↔ (cut z w).isSome := by
  induction w generalizing z with
  | nil => simp [Touches, cut]
  | cons b w ih =>
    by_cases h : z + step b = 0 <;> simp [Touches, cut, h, ih]

/-- André's rotation as recalled by Mirimanoff. The tying letter is moved to the front. -/
def rotateAtTie (w : List Bool) : List Bool :=
  match cut 0 w with
  | none => w
  | some (p, b, s) => b :: (s ++ p)

/-- With a first tie cut at `p ++ [b]`, the actual reflection is the transposition of
every letter of `p ++ [b]`; unlike André's rotation, the suffix never moves. -/
theorem reflect_of_cut {w p s : List Bool} {b : Bool} (z : ℤ)
    (h : cut z w = some (p, b, s)) :
    w = p ++ b :: s ∧ reflect z w = p.map Bool.not ++ (!b) :: s := by
  induction w generalizing z p b s with
  | nil => simp [cut] at h
  | cons c w ih =>
    by_cases hc : z + step c = 0
    · simp only [cut, hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, List.nil_eq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [reflect, hc]
    · simp only [cut, hc, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists,
        ↓existsAndEq, and_true, exists_eq_right_right] at h
      obtain ⟨u, hx, rfl⟩ := h
      obtain ⟨ha, hb⟩ := ih _ hx
      simpa [reflect, hc] using
        And.intro (congrArg (List.cons c) ha) (congrArg (List.cons (!c)) hb)

/-- The cut is at the first nonempty tying prefix, not just an arbitrarily balanced prefix. -/
theorem cut_is_first {w p s : List Bool} {b : Bool} (z : ℤ)
    (h : cut z w = some (p, b, s)) :
    z + lead (p ++ [b]) = 0 ∧
    ∀ i, 0 < i → i ≤ p.length → z + lead (p.take i) ≠ 0 := by
  induction w generalizing z p b s with
  | nil => simp [cut] at h
  | cons c w ih =>
    by_cases hc : z + step c = 0
    · simp only [cut, hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, List.nil_eq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      cases c <;> simpa [lead, step] using hc
    · simp only [cut, hc, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists,
        ↓existsAndEq, and_true, exists_eq_right_right] at h
      obtain ⟨u, hx, rfl⟩ := h
      obtain ⟨he, hn⟩ := ih _ hx
      constructor
      · simpa [lead_cons, Int.add_assoc] using he
      · intro i hpos hlen
        cases i with
        | zero => omega
        | succ i =>
          cases i with
          | zero => cases c <;> simpa [lead, step] using hc
          | succ j =>
            have hh := hn (j+1) (by omega) (by simpa using hlen)
            simpa [List.take_succ_cons, lead_cons, Int.add_assoc] using hh

/-- The rotation associated to a concrete first tie. -/
theorem rotateAtTie_of_cut {w p s : List Bool} {b : Bool} (h : cut 0 w = some (p, b, s)) :
    rotateAtTie w = b :: (s ++ p) := by simp [rotateAtTie, h]

/-- In the example the first tie occurs at the sixth vote, as printed. -/
theorem printed_first_tie :
    let a := true
    let b := false
    cut 0 [a,a,b,a,b,b,a,b,a,a] = some ([a,a,b,a,b], b, [a,b,a,a]) := by
  decide

/-- The two distinct words obtained in the printed ten-vote example. -/
theorem printed_comparison :
    let a := true
    let b := false
    let w := [a,a,b,a,b,b,a,b,a,a]
    rotateAtTie w = [b,a,b,a,a,a,a,b,a,b] ∧ reflect 0 w = [b,b,a,b,a,a,a,b,a,a] := by
  decide

end Papers.mirimanoff_ballot_paths
