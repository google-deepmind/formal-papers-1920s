/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

public section

namespace Papers.angelesco_courbes_ensembles_discrets_1923

open Polynomial Complex

/-!
# Angelesco (1923): Determination of Certain Curves by Discrete Point Sets

Formalization of A. Angelesco, *Détermination de certaines courbes par des ensembles discrets de
points*, Bulletin de la S. M. F., tome 51 (1923), p. 236–238.
-/

/-! ## Section 1: Differential and Shift Operators (Equations (1)–(3)) -/

/-- Linear constant-coefficient differential operator `L_P(f)(x) = ∑_k P.coeff k * f^(k)(x)`
associated to a characteristic polynomial `P : ℂ[X]` (Equation (1)). -/
@[expose] noncomputable def diffOp (P : ℂ[X]) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  P.sum fun k c => c * iteratedDeriv k f x

/-- Finite-difference shift operator `Q(S_λ)(f)(x) = ∑_k Q.coeff k * f(x + k * λ)`
associated to a polynomial `Q : ℂ[X]` and step `lam : ℝ` (Equation (2)). -/
@[expose] noncomputable def shiftOp (Q : ℂ[X]) (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  Q.sum fun k c => c * f (x + (k : ℝ) * lam)

/-- The shift-recurrence characteristic polynomial
`∏_{i : Fin n} (X - e^{λ r_i})` of Equation (3). -/
@[expose] noncomputable def shiftPoly {n : ℕ} (r : Fin n → ℂ) (lam : ℝ) : ℂ[X] :=
  ∏ i : Fin n, (X - C (Complex.exp ((lam : ℂ) * r i)))

/-- The characteristic polynomial `∏_{i : Fin n} (X - r_i)` associated to roots `r : Fin n → ℂ`
(Equation (1)). -/
@[expose] noncomputable def charPoly {n : ℕ} (r : Fin n → ℂ) : ℂ[X] :=
  ∏ i : Fin n, (X - C (r i))

lemma diffOp_zero (f : ℝ → ℂ) (x : ℝ) : diffOp 0 f x = 0 := by
  simp [diffOp]

lemma diffOp_C (c : ℂ) (f : ℝ → ℂ) (x : ℝ) : diffOp (C c) f x = c * f x := by
  simp [diffOp, Polynomial.sum_C_index]

lemma diffOp_add (P Q : ℂ[X]) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (P + Q) f x = diffOp P f x + diffOp Q f x := by
  unfold diffOp
  apply Polynomial.sum_add_index
  · intro _
    exact zero_mul _
  · intro _ _ _
    exact add_mul _ _ _

lemma diffOp_C_mul (c : ℂ) (P : ℂ[X]) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (C c * P) f x = c * diffOp P f x := by
  simp only [diffOp, Polynomial.sum_def, Finset.mul_sum, Polynomial.coeff_C_mul, mul_assoc]
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hk ⊢
    exact right_ne_zero_of_mul hk
  · intro k _ hk
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_C_mul, not_not] at hk
    rw [← mul_assoc, hk, zero_mul]

lemma diffOp_X_sub_C (r : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    diffOp (X - C r) f x = deriv f x - r * f x := by
  rw [sub_eq_add_neg, ← map_neg, diffOp_add, diffOp_C]
  simp [diffOp, Polynomial.sum_def, iteratedDeriv_one]
  ring

lemma diffOp_f_add (P : ℂ[X]) {f g : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (x : ℝ) :
    diffOp P (fun t => f t + g t) x = diffOp P f x + diffOp P g x := by
  simp only [diffOp, Polynomial.sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change P.coeff k * iteratedDeriv k (f + g) x = _
  rw [iteratedDeriv_add (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), mul_add]

lemma diffOp_f_const_mul (P : ℂ[X]) (c : ℂ) {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (x : ℝ) :
    diffOp P (fun t => c * f t) x = c * diffOp P f x := by
  simp only [diffOp, Polynomial.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_const_mul c (hf.contDiffAt.of_le le_top)]
  ring

lemma diffOp_X_mul (P : ℂ[X]) {f : ℝ → ℂ} (_hf : ContDiff ℝ ⊤ f) (x : ℝ) :
    diffOp (X * P) f x = diffOp P (deriv f) x := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q hp hq
    rw [mul_add, diffOp_add, diffOp_add, hp, hq]
  · intro n a
    have hX : X * Polynomial.monomial n a = Polynomial.monomial (n + 1) a := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      ring
    rw [hX]
    simp [diffOp, Polynomial.sum_monomial_index, iteratedDeriv_succ']

lemma diffOp_mul (P Q : ℂ[X]) {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (x : ℝ) :
    diffOp (P * Q) f x = diffOp P (diffOp Q f) x := by
  have hcd_deriv : ∀ (g : ℝ → ℂ), ContDiff ℝ ⊤ g → ContDiff ℝ ⊤ (deriv g) := fun g hg =>
    (hg.fderiv_right le_top).clm_apply contDiff_const
  have hiter : ∀ (g : ℝ → ℂ), ContDiff ℝ ⊤ g → ∀ k, ContDiff ℝ ⊤ (iteratedDeriv k g) := by
    intro g hg k
    induction k with
    | zero => simpa using hg
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact hcd_deriv _ ih
  have hcd : ∀ (g : ℝ → ℂ), ContDiff ℝ ⊤ g → ContDiff ℝ ⊤ (diffOp Q g) := by
    intro g hg
    have hfun : diffOp Q g = fun t => ∑ k ∈ Q.support, Q.coeff k * iteratedDeriv k g t := by
      ext t; rfl
    rw [hfun]
    exact ContDiff.sum fun k _ => contDiff_const.mul (hiter g hg k)
  have hderiv : ∀ (g : ℝ → ℂ), ContDiff ℝ ⊤ g → deriv (diffOp Q g) = diffOp Q (deriv g) := by
    intro g hg
    ext t
    have hfun : diffOp Q g = fun s => ∑ k ∈ Q.support, Q.coeff k * iteratedDeriv k g s := by
      ext s; rfl
    rw [hfun, deriv_fun_sum]
    · simp only [diffOp, Polynomial.sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [deriv_const_mul _ ((hiter g hg k).differentiable (by simp) t), ← iteratedDeriv_succ,
        iteratedDeriv_succ']
    · intro k _
      exact (contDiff_const.mul (hiter g hg k)).differentiable (by simp) t
  suffices ∀ (P : ℂ[X]) (f : ℝ → ℂ), ContDiff ℝ ⊤ f → ∀ x,
      diffOp (P * Q) f x = diffOp P (diffOp Q f) x from this P f hf x
  intro P
  refine Polynomial.induction_on P ?_ ?_ ?_
  · intro a f _ x
    rw [diffOp_C_mul, diffOp_C]
  · intro P₁ P₂ h₁ h₂ f hf x
    rw [add_mul, diffOp_add, diffOp_add, h₁ f hf x, h₂ f hf x]
  · intro n a ih f hf x
    have h1 : C a * X ^ (n + 1) * Q = X * (C a * X ^ n * Q) := by ring
    have h2 : C a * X ^ (n + 1) = X * (C a * X ^ n) := by ring
    rw [h1, h2, diffOp_X_mul _ hf, diffOp_X_mul _ (hcd f hf), hderiv f hf,
      ih (deriv f) (hcd_deriv f hf) x]

lemma contDiff_diffOp (P : ℂ[X]) {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (diffOp P f) := by
  unfold diffOp Polynomial.sum
  refine ContDiff.sum fun k _ => contDiff_const.mul ?_
  change ContDiff ℝ ⊤ (iteratedDeriv k f)
  have h : iteratedDeriv k f =
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℂ (fun _ => 1) ∘
        iteratedFDeriv ℝ k f := by
    ext x
    exact iteratedDeriv_eq_iteratedFDeriv
  rw [h]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℂ (fun _ => 1)).contDiff.comp
    (hf.iteratedFDeriv_right le_top)

lemma shiftOp_zero (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) : shiftOp 0 lam f x = 0 := by
  simp [shiftOp]

lemma shiftOp_C (c : ℂ) (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    shiftOp (C c) lam f x = c * f x := by
  simp [shiftOp, Polynomial.sum_C_index]

lemma shiftOp_add (P Q : ℂ[X]) (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    shiftOp (P + Q) lam f x = shiftOp P lam f x + shiftOp Q lam f x := by
  simp only [shiftOp]
  exact Polynomial.sum_add_index P Q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma shiftOp_C_mul (c : ℂ) (P : ℂ[X]) (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    shiftOp (C c * P) lam f x = c * shiftOp P lam f x := by
  simp only [shiftOp, Polynomial.sum_def, Finset.mul_sum]
  rw [Finset.sum_subset (s₂ := P.support)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul, mul_assoc]
  · intro k hk
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hk ⊢
    exact fun h => hk (by simp [h])
  · intro k _ hk
    simp only [Polynomial.mem_support_iff, not_not] at hk
    simp [hk]

lemma shiftOp_X_sub_C (c : ℂ) (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    shiftOp (X - C c) lam f x = f (x + lam) - c * f x := by
  rw [sub_eq_add_neg, ← map_neg C, shiftOp_add, shiftOp_C]
  have hX : shiftOp X lam f x = f (x + lam) := by
    simp [shiftOp, Polynomial.X, Polynomial.sum_monomial_index]
  rw [hX]
  ring

lemma shiftOp_mul (P Q : ℂ[X]) (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    shiftOp (P * Q) lam f x = shiftOp P lam (shiftOp Q lam f) x := by
  have hmon : ∀ (n : ℕ) (a : ℂ) (g : ℝ → ℂ) (y : ℝ),
      shiftOp (monomial n a) lam g y = a * g (y + (n : ℝ) * lam) := fun n a g y => by
    simp [shiftOp, Polynomial.sum_monomial_index]
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul, shiftOp_add, shiftOp_add, hp₁, hp₂]
  | monomial n a =>
    induction Q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [mul_add, shiftOp_add, hq₁, hq₂, hmon, hmon, hmon, shiftOp_add, mul_add]
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, hmon, hmon, hmon, mul_assoc]
      have harg : x + ((n + m : ℕ) : ℝ) * lam = x + (n : ℝ) * lam + (m : ℝ) * lam := by
        push_cast
        ring
      rw [harg]

lemma contDiff_shiftOp (Q : ℂ[X]) (lam : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (shiftOp Q lam f) := by
  change ContDiff ℝ ⊤ (fun x => ∑ k ∈ Q.support, Q.coeff k * f (x + (k : ℝ) * lam))
  exact ContDiff.sum fun k _ => contDiff_const.mul (hf.comp (contDiff_id.add contDiff_const))

lemma diffOp_comm_shiftOp_X_sub_C (P : ℂ[X]) (c : ℂ) (lam : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ⊤ f) (x : ℝ) :
    diffOp P (shiftOp (X - C c) lam f) x = shiftOp (X - C c) lam (diffOp P f) x := by
  have hshift : ∀ k (t : ℝ),
      iteratedDeriv k (fun y => f (y + lam)) t = iteratedDeriv k f (t + lam) := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun y => f (y + lam)) = fun y => iteratedDeriv k f (y + lam) :=
        funext ih
      rw [hfun]
      have hf' : ContDiff ℝ (⊤ : ℕ∞) f := hf.of_le le_top
      have hd : Differentiable ℝ (iteratedDeriv k f) :=
        (contDiff_iff_iteratedDeriv.mp hf').2 k (by simp)
      have hderiv := (hd (t + lam)).hasDerivAt.scomp t ((hasDerivAt_id t).add_const lam)
      simpa [Function.comp_def] using hderiv.deriv
  have hfun : shiftOp (X - C c) lam f = fun t => f (t + lam) + (-c) * f t := by
    ext t
    rw [shiftOp_X_sub_C]
    ring
  rw [hfun, shiftOp_X_sub_C]
  have h1 : ContDiff ℝ ⊤ (fun t => f (t + lam)) := hf.comp (contDiff_id.add contDiff_const)
  have h2 : ContDiff ℝ ⊤ (fun t => (-c) * f t) := contDiff_const.mul hf
  rw [diffOp_f_add P h1 h2]
  rw [diffOp_f_const_mul P (-c) hf]
  have hdiff_shift : diffOp P (fun t => f (t + lam)) x = diffOp P f (x + lam) := by
    simp only [diffOp, Polynomial.sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hshift k x]
  rw [hdiff_shift]
  ring

lemma first_order_ode_implies_shift (r : ℂ) (lam : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ⊤ f) (hode : ∀ x, deriv f x - r * f x = 0) (x : ℝ) :
    f (x + lam) - Complex.exp ((lam : ℂ) * r) * f x = 0 := by
  let g : ℝ → ℂ := fun t => Complex.exp ((-r) * (t : ℂ)) * f t
  have hg : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun z : ℂ => (-r) * z) (-r) (t : ℂ) := by
      simpa [mul_one] using (hasDerivAt_id (t : ℂ)).const_mul (-r)
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((-r) * (s : ℂ)))
        (Complex.exp ((-r) * (t : ℂ)) * (-r)) t :=
      h1.cexp.comp_ofReal
    have hf' : HasDerivAt f (deriv f t) t :=
      (hf.differentiable (by simp) t).hasDerivAt
    have hmul := hexp.mul hf'
    have hzero : Complex.exp ((-r) * (t : ℂ)) * (-r) * f t +
        Complex.exp ((-r) * (t : ℂ)) * deriv f t = 0 := by
      calc Complex.exp ((-r) * (t : ℂ)) * (-r) * f t +
            Complex.exp ((-r) * (t : ℂ)) * deriv f t
          = Complex.exp ((-r) * (t : ℂ)) * (deriv f t - r * f t) := by ring
        _ = 0 := by rw [hode t, mul_zero]
    rwa [hzero] at hmul
  have hconst : g (x + lam) = g x :=
    is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) (x + lam) x
  have hmul := congr_arg (fun z => Complex.exp (r * ((x + lam : ℝ) : ℂ)) * z) hconst
  dsimp only [g] at hmul
  have hlhs : Complex.exp (r * ((x + lam : ℝ) : ℂ)) *
      (Complex.exp ((-r) * ((x + lam : ℝ) : ℂ)) * f (x + lam)) = f (x + lam) := by
    rw [← mul_assoc, ← Complex.exp_add]
    have : r * ((x + lam : ℝ) : ℂ) + (-r) * ((x + lam : ℝ) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero, one_mul]
  have hrhs : Complex.exp (r * ((x + lam : ℝ) : ℂ)) *
      (Complex.exp ((-r) * (x : ℂ)) * f x) = Complex.exp ((lam : ℂ) * r) * f x := by
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hlhs, hrhs] at hmul
  exact sub_eq_zero.mpr hmul

lemma ode_implies_shift_recurrence_list (l : List ℂ) (lam : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ⊤ f)
    (hode : ∀ x, diffOp (l.map fun r => X - C r).prod f x = 0) (x : ℝ) :
    shiftOp (l.map fun r => X - C (Complex.exp ((lam : ℂ) * r))).prod lam f x = 0 := by
  induction l generalizing f x with
  | nil =>
    simp only [List.map_nil, List.prod_nil, ← C_1, diffOp_C, shiftOp_C, one_mul] at hode ⊢
    exact hode x
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons] at hode ⊢
    set P : ℂ[X] := (rs.map fun r => X - C r).prod
    set Q : ℂ[X] := (rs.map fun r => X - C (Complex.exp ((lam : ℂ) * r))).prod
    set c : ℂ := Complex.exp ((lam : ℂ) * r)
    have hode_g : ∀ y, deriv (diffOp P f) y - r * diffOp P f y = 0 := by
      intro y
      have h := hode y
      rw [diffOp_mul (X - C r) P hf y, diffOp_X_sub_C] at h
      exact h
    have hshift_g : ∀ y, diffOp P (shiftOp (X - C c) lam f) y = 0 := by
      intro y
      rw [diffOp_comm_shiftOp_X_sub_C P c lam hf y, shiftOp_X_sub_C]
      exact first_order_ode_implies_shift r lam (contDiff_diffOp P hf) hode_g y
    rw [mul_comm, shiftOp_mul]
    exact ih (contDiff_shiftOp (X - C c) lam hf) hshift_g x

/-- Main identity (Equations (1), (2), (3) of Angelesco 1923): every smooth solution `f` of the
linear constant-coefficient ODE `diffOp (charPoly r) f = 0` (with arbitrary roots `r : Fin n → ℂ`,
distinct or repeated) identically satisfies the shift recurrence
`shiftOp (shiftPoly r lam) lam f x = 0` for all `x : ℝ`. -/
public theorem ode_implies_shift_recurrence {n : ℕ} (r : Fin n → ℂ) (lam : ℝ) (f : ℝ → ℂ)
    (hf : ContDiff ℝ ⊤ f) (hode : ∀ x, diffOp (charPoly r) f x = 0) (x : ℝ) :
    shiftOp (shiftPoly r lam) lam f x = 0 := by
  let l : List ℂ := (Finset.univ : Finset (Fin n)).toList.map r
  have hprod (g : Fin n → ℂ[X]) : ∏ i, g i = ((Finset.univ : Finset (Fin n)).toList.map g).prod
      := by
    rw [Finset.prod_eq_multiset_prod, ← Multiset.coe_toList Finset.univ.val, Multiset.map_coe,
      Multiset.prod_coe]
    rfl
  have hchar : charPoly r = (l.map fun c => X - C c).prod := by
    simp only [charPoly, l, List.map_map, Function.comp_def, hprod]
  have hshift : shiftPoly r lam = (l.map fun c => X - C (Complex.exp ((lam : ℂ) * c))).prod := by
    simp only [shiftPoly, l, List.map_map, Function.comp_def, hprod]
  rw [hshift]
  exact ode_implies_shift_recurrence_list l lam hf (fun y => hchar ▸ hode y) x

/-- Uniqueness of the shift coefficients `C_1, ..., C_n` from the linear system (Equations (2)–(3)):
when the values `e^{λ r_i}` are pairwise distinct, the unique monic polynomial `Q` of degree `n`
satisfying `Q.eval (e^{λ r_i}) = 0` for all `i : Fin n` is `shiftPoly r lam`. -/
public theorem shift_coeffs_unique_of_distinct_exp {n : ℕ} (r : Fin n → ℂ) (lam : ℝ) (Q : ℂ[X])
    (hinj : Function.Injective fun i : Fin n => Complex.exp ((lam : ℂ) * r i))
    (hmonic : Q.Monic) (hdeg : Q.natDegree = n)
    (hsys : ∀ i : Fin n, Q.eval (Complex.exp ((lam : ℂ) * r i)) = 0) :
    Q = shiftPoly r lam := by
  have hdvd : shiftPoly r lam ∣ Q := by
    unfold shiftPoly
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      have hne : Complex.exp ((lam : ℂ) * r j) - Complex.exp ((lam : ℂ) * r i) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hij (hinj h.symm))
      refine ⟨C (Complex.exp ((lam : ℂ) * r j) - Complex.exp ((lam : ℂ) * r i))⁻¹,
        -C (Complex.exp ((lam : ℂ) * r j) - Complex.exp ((lam : ℂ) * r i))⁻¹, ?_⟩
      calc
        C (Complex.exp ((lam : ℂ) * r j) - Complex.exp ((lam : ℂ) * r i))⁻¹ *
            (X - C (Complex.exp ((lam : ℂ) * r i))) +
          -C (Complex.exp ((lam : ℂ) * r j) - Complex.exp ((lam : ℂ) * r i))⁻¹ *
            (X - C (Complex.exp ((lam : ℂ) * r j)))
          = C (Complex.exp ((lam : ℂ) * r j) - Complex.exp ((lam : ℂ) * r i))⁻¹ *
              C (Complex.exp ((lam : ℂ) * r j) - Complex.exp ((lam : ℂ) * r i)) := by
            rw [map_sub]; ring
        _ = C ((Complex.exp ((lam : ℂ) * r j) - Complex.exp ((lam : ℂ) * r i))⁻¹ *
              (Complex.exp ((lam : ℂ) * r j) - Complex.exp ((lam : ℂ) * r i))) := by
            rw [← map_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
    · intro i _
      exact Polynomial.dvd_iff_isRoot.mpr (hsys i)
  have hS_monic : (shiftPoly r lam).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hS_deg : (shiftPoly r lam).natDegree = n := by
    unfold shiftPoly
    rw [Polynomial.natDegree_prod _ _ (fun i _ => (Polynomial.monic_X_sub_C _).ne_zero)]
    simp
  rcases hdvd with ⟨R, hR⟩
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hR
    exact hmonic.ne_zero hR
  have hR_deg : R.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hS_monic.ne_zero hR_ne
    rw [← hR, hdeg, hS_deg] at hmul
    omega
  have hR_lc : R.leadingCoeff = 1 := by
    have hlc : Q.leadingCoeff = (shiftPoly r lam).leadingCoeff * R.leadingCoeff := by
      rw [hR, Polynomial.leadingCoeff_mul]
    rw [hmonic.leadingCoeff, hS_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hR_one : R = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
    have h0 : R.coeff 0 = R.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hR_deg]
    rw [h0, hR_lc, map_one]
  rw [hR, hR_one, mul_one]

/-- Reality of the shift-recurrence coefficients (Equations (1)–(3)): if the characteristic
polynomial `P ∈ ℝ[X]` has real coefficients and splits over `ℂ` with roots `r : Fin n → ℂ`,
then for any real `lam : ℝ`, every coefficient of `shiftPoly r lam` is real. -/
public theorem real_ode_shiftPoly_real_coeffs {n : ℕ} (P : ℝ[X]) (r : Fin n → ℂ) (lam : ℝ)
    (hP : P.map Complex.ofRealHom = charPoly r) (k : ℕ) :
    ((shiftPoly r lam).coeff k).im = 0 := by
  let s : Multiset ℂ := Finset.univ.val.map r
  have hchar_conj : (charPoly r).map (starRingEnd ℂ) = charPoly r := by
    rw [← hP, Polynomial.map_map]
    congr 1
    ext x
    simp
  have h1 : charPoly r = (s.map (fun a => X - C a)).prod := by
    simp [charPoly, s, Finset.prod_eq_multiset_prod, Function.comp_def]
  have h2 : (charPoly r).map (starRingEnd ℂ) =
      ((s.map (starRingEnd ℂ)).map (fun a => X - C a)).prod := by
    rw [h1, Polynomial.map_multiset_prod]
    congr 1
    conv_lhs => rw [Multiset.map_map]
    conv_rhs => rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro a _
    simp
  have hs : s.map (starRingEnd ℂ) = s := by
    have hroots := congr_arg Polynomial.roots hchar_conj
    rw [h2, h1, Polynomial.roots_multiset_prod_X_sub_C,
      Polynomial.roots_multiset_prod_X_sub_C] at hroots
    exact hroots
  have hshift : shiftPoly r lam =
      (s.map (fun a => X - C (Complex.exp ((lam : ℂ) * a)))).prod := by
    simp [shiftPoly, s, Finset.prod_eq_multiset_prod, Function.comp_def]
  have hshift_conj : (shiftPoly r lam).map (starRingEnd ℂ) = shiftPoly r lam := by
    rw [hshift, Polynomial.map_multiset_prod]
    conv_rhs => rw [← hs]
    congr 1
    conv_lhs => rw [Multiset.map_map]
    conv_rhs => rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro a _
    simp [← Complex.exp_conj]
  have hk := congr_arg (fun q => q.coeff k) hshift_conj
  simp only [Polynomial.coeff_map, Complex.conj_eq_iff_im] at hk
  exact hk

lemma exp_poly_solves_ode (r : ℂ) (m : ℕ) (x : ℝ) :
    diffOp ((X - C r) ^ (m + 1)) (fun t : ℝ => (t : ℂ) ^ m * Complex.exp (r * (t : ℂ))) x = 0 := by
  have hcd : ∀ k : ℕ, ContDiff ℝ ⊤ (fun t : ℝ => (t : ℂ) ^ k * Complex.exp (r * (t : ℂ)))
      := fun k =>
    (Complex.ofRealCLM.contDiff.pow k).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  induction m generalizing x with
  | zero =>
    simp only [zero_add, pow_zero, pow_one, one_mul, diffOp_X_sub_C]
    have h : HasDerivAt (fun t : ℝ => Complex.exp (r * (t : ℂ))) _ x :=
      (((hasDerivAt_id' x).ofReal_comp).const_mul r).cexp
    rw [h.deriv]
    simp
    ring
  | succ m ih =>
    rw [pow_succ, diffOp_mul _ _ (hcd (m + 1))]
    have hstep : diffOp (X - C r) (fun t : ℝ => (t : ℂ) ^ (m + 1) * Complex.exp (r * (t : ℂ))) =
        fun t : ℝ => (m + 1 : ℂ) * ((t : ℂ) ^ m * Complex.exp (r * (t : ℂ))) := by
      funext t
      rw [diffOp_X_sub_C]
      have h : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (m + 1) * Complex.exp (r * (t : ℂ))) _ t :=
        (((hasDerivAt_id' t).ofReal_comp).pow (m + 1)).mul
          ((((hasDerivAt_id' t).ofReal_comp).const_mul r).cexp)
      rw [h.deriv]
      simp
      ring
    rw [hstep, diffOp_f_const_mul _ _ (hcd m), ih, mul_zero]

/-- Particular real integrals (Equation (1) & (4)): if `α + β * I` is a root of multiplicity at
least `m + 1` of a real-coefficient polynomial `P : ℝ[X]`, then both real functions
`t ↦ t^m e^{α t} cos(β t)` and `t ↦ t^m e^{α t} sin(β t)` satisfy the ODE `diffOp P = 0`. -/
public theorem real_basis_solves_ode (P : ℝ[X]) (α β : ℝ) (m : ℕ)
    (hdvd : (X - C ((α : ℂ) + (β : ℂ) * I)) ^ (m + 1) ∣ P.map Complex.ofRealHom) :
    (∀ x : ℝ, diffOp (P.map Complex.ofRealHom)
      (fun t : ℝ => ((t ^ m * Real.exp (α * t) * Real.cos (β * t) : ℝ) : ℂ)) x = 0) ∧
    (∀ x : ℝ, diffOp (P.map Complex.ofRealHom)
      (fun t : ℝ => ((t ^ m * Real.exp (α * t) * Real.sin (β * t) : ℝ) : ℂ)) x = 0) := by
  have hiter_real : ∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g → ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv k (fun t : ℝ => (g t : ℂ)) x = ((iteratedDeriv k g x : ℝ) : ℂ) := by
    intro g hg k
    induction k with
    | zero => intro x; simp [iteratedDeriv_zero]
    | succ k ih =>
      intro x
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun t : ℝ => (g t : ℂ)) =
          fun t => ((iteratedDeriv k g t : ℝ) : ℂ) := funext ih
      rw [hfun]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv k g) x :=
        (hg.differentiable_iteratedDeriv k (by simp)) x
      exact (hdiff.hasDerivAt.ofReal_comp).deriv
  have hdiffOp_real : ∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g → ∀ x : ℝ,
      ∃ r : ℝ, diffOp (P.map Complex.ofRealHom) (fun t : ℝ => (g t : ℂ)) x = (r : ℂ) := by
    intro g hg x
    refine ⟨P.sum fun k c => c * iteratedDeriv k g x, ?_⟩
    simp only [diffOp, Polynomial.sum_def]
    rw [Polynomial.support_map_of_injective P Complex.ofReal_injective]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_map, Complex.ofRealHom_eq_coe, hiter_real g hg k x]
  set r : ℂ := (α : ℂ) + (β : ℂ) * I
  set u : ℝ → ℝ := fun t => t ^ m * Real.exp (α * t) * Real.cos (β * t)
  set v : ℝ → ℝ := fun t => t ^ m * Real.exp (α * t) * Real.sin (β * t)
  set f : ℝ → ℂ := fun t => (t : ℂ) ^ m * Complex.exp (r * (t : ℂ))
  have hu : ContDiff ℝ ⊤ u :=
    ((contDiff_id.pow m).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hv : ContDiff ℝ ⊤ v :=
    ((contDiff_id.pow m).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hu_c : ContDiff ℝ ⊤ (fun t : ℝ => (u t : ℂ)) := Complex.ofRealCLM.contDiff.comp hu
  have hv_c : ContDiff ℝ ⊤ (fun t : ℝ => (v t : ℂ)) := Complex.ofRealCLM.contDiff.comp hv
  have hf : ContDiff ℝ ⊤ f :=
    (Complex.ofRealCLM.contDiff.pow m).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hf_eq : f = fun t => (u t : ℂ) + I * (v t : ℂ) := by
    ext t
    simp only [f, u, v, r]
    have hexp : Complex.exp (((α : ℂ) + (β : ℂ) * I) * (t : ℂ)) =
        (Real.exp (α * t) : ℂ) * ((Real.cos (β * t) : ℂ) + (Real.sin (β * t) : ℂ) * I) := by
      rw [add_mul, Complex.exp_add, Complex.ofReal_exp]
      congr 1
      · push_cast; ring_nf
      · rw [show (β : ℂ) * I * (t : ℂ) = ((β * t : ℝ) : ℂ) * I by push_cast; ring]
        rw [← Complex.cos_add_sin_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp]
    push_cast
    ring
  have hf_ode : ∀ x : ℝ, diffOp (P.map Complex.ofRealHom) f x = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd
    intro x
    rw [hQ, mul_comm, diffOp_mul Q ((X - C r) ^ (m + 1)) hf x]
    have hzero : diffOp ((X - C r) ^ (m + 1)) f = fun _ => (0 : ℂ) := by
      ext t
      exact exp_poly_solves_ode r m t
    rw [hzero]
    have h0 := diffOp_f_const_mul Q 0 (contDiff_const (c := (0 : ℂ))) x
    simpa using h0
  have hboth : ∀ x : ℝ,
      diffOp (P.map Complex.ofRealHom) (fun t => (u t : ℂ)) x = 0 ∧
      diffOp (P.map Complex.ofRealHom) (fun t => (v t : ℂ)) x = 0 := by
    intro x
    have h0 := hf_ode x
    rw [hf_eq, diffOp_f_add _ hu_c (contDiff_const.mul hv_c) x,
      diffOp_f_const_mul _ I hv_c x] at h0
    obtain ⟨a, ha⟩ := hdiffOp_real u hu x
    obtain ⟨b, hb⟩ := hdiffOp_real v hv x
    rw [ha, hb] at h0 ⊢
    have hre : a = 0 := by
      have := congr_arg Complex.re h0
      simpa using this
    have him : b = 0 := by
      have := congr_arg Complex.im h0
      simpa using this
    simp [hre, him]
  exact ⟨fun x => (hboth x).1, fun x => (hboth x).2⟩

/-! ## Section 2: Discrete Point Sequences and Parametric Curves (Equations (4)–(6)) -/

/-- The `n × n` evaluation matrix `M_{p, j} = u_j(t_0 + p λ_0)` of Equation (4). -/
@[expose] def evalMatrix {n : ℕ} (u : Fin n → ℝ → ℝ) (t0 lam0 : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p j => u j (t0 + (p : ℝ) * lam0)

/-- The parametric curve `t ↦ (∑ a_j u_j(t)) + i (∑ b_j u_j(t))` of Equation (6). -/
@[expose] def parametricCurve {n : ℕ} (u : Fin n → ℝ → ℝ) (a b : Fin n → ℝ) (t : ℝ) : ℂ :=
  ((∑ j : Fin n, a j * u j t : ℝ) : ℂ) + ((∑ j : Fin n, b j * u j t : ℝ) : ℂ) * I

/-- Symbolic linear recurrence (Equation (5)): `∑_k Q.coeff k * z (p + k) = 0` for all `p : ℕ`.
When `Q = shiftPoly r lam0`, this is Angelesco's symbolic identity
`z^p (z - e^{λ_0 r_1})···(z - e^{λ_0 r_n}) = 0` with `z^m ↦ z_m`. -/
@[expose] def SatisfiesRecurrence (Q : ℂ[X]) (z : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, Q.sum (fun k c => c * z (p + k)) = 0

lemma shiftPoly_monic {n : ℕ} (r : Fin n → ℂ) (lam : ℝ) : (shiftPoly r lam).Monic := by
  exact Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _

lemma shiftPoly_natDegree {n : ℕ} (r : Fin n → ℂ) (lam : ℝ) :
    (shiftPoly r lam).natDegree = n := by
  rw [shiftPoly, Polynomial.natDegree_prod_of_monic]
  · simp
  · exact fun i _ => Polynomial.monic_X_sub_C _

lemma recurrence_unique_of_initial {n : ℕ} {Q : ℂ[X]} (hmonic : Q.Monic) (hdeg : Q.natDegree = n)
    {z w : ℕ → ℂ} (hz : SatisfiesRecurrence Q z) (hw : SatisfiesRecurrence Q w)
    (hinit : ∀ p : Fin n, z p = w p) (m : ℕ) : z m = w m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < n
    · exact hinit ⟨m, hm⟩
    · set p := m - n
      have hpn : p + n = m := by omega
      have hsub : Q.support ⊆ Finset.range (n + 1) := by
        intro k hk
        rw [Finset.mem_range]
        have := Polynomial.le_natDegree_of_mem_supp k hk
        omega
      have hsum (u : ℕ → ℂ) :
          Q.sum (fun k c => c * u (p + k)) =
            ∑ k ∈ Finset.range n, Q.coeff k * u (p + k) + u (p + n) := by
        rw [Polynomial.sum_def, Finset.sum_subset hsub]
        · rw [Finset.sum_range_succ]
          have hcoeff : Q.coeff n = 1 := by
            rw [← hdeg]
            exact hmonic.leadingCoeff
          rw [hcoeff, one_mul]
        · intro k _ hk
          simp only [Polynomial.mem_support_iff, ne_eq, Decidable.not_not] at hk
          rw [hk, zero_mul]
      have hz' := hz p
      have hw' := hw p
      rw [hsum z, hpn] at hz'
      rw [hsum w, hpn] at hw'
      have hsum_eq :
          ∑ k ∈ Finset.range n, Q.coeff k * z (p + k) =
            ∑ k ∈ Finset.range n, Q.coeff k * w (p + k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ih (p + k) (by omega)]
      rw [hsum_eq] at hz'
      exact add_left_cancel (hz'.trans hw'.symm)

/-- Main Curve Membership Theorem (Equations (4), (5), (6) of Angelesco 1923):
if `u_1, ..., u_n` are smooth real solutions of the ODE with roots `r : Fin n → ℂ`,
`a, b : Fin n → ℝ` satisfy the interpolation relations (4) at `z 0, ..., z (n - 1)`,
and the sequence `z : ℕ → ℂ` satisfies the recurrence (5) for `shiftPoly r lam0`,
then every point `z m` (`m ∈ ℕ`) lies on the parametric curve (6) at `t = t_0 + m λ_0`. -/
public theorem recurrence_points_on_curve {n : ℕ} (r : Fin n → ℂ) (u : Fin n → ℝ → ℝ)
    (hu_smooth : ∀ j, ContDiff ℝ ⊤ (fun t : ℝ => (u j t : ℂ)))
    (hu_ode : ∀ j x, diffOp (charPoly r) (fun t : ℝ => (u j t : ℂ)) x = 0)
    (t0 lam0 : ℝ) (a b : Fin n → ℝ) (z : ℕ → ℂ)
    (hinit : ∀ p : Fin n, z p = parametricCurve u a b (t0 + (p : ℝ) * lam0))
    (hrec : SatisfiesRecurrence (shiftPoly r lam0) z) (m : ℕ) :
    z m = parametricCurve u a b (t0 + (m : ℝ) * lam0) := by
  have hf_eq : parametricCurve u a b =
      fun t => ∑ j : Fin n, ((a j : ℂ) + (b j : ℂ) * I) * (u j t : ℂ) := by
    ext t
    simp only [parametricCurve, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsum : ∀ (s : Finset (Fin n)),
      ContDiff ℝ ⊤ (fun t => ∑ j ∈ s, ((a j : ℂ) + (b j : ℂ) * I) * (u j t : ℂ)) ∧
      ∀ x, diffOp (charPoly r)
        (fun t => ∑ j ∈ s, ((a j : ℂ) + (b j : ℂ) * I) * (u j t : ℂ)) x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using contDiff_const, fun x => ?_⟩
      simpa using diffOp_f_const_mul (charPoly r) 0 (f := fun _ : ℝ => (0 : ℂ)) contDiff_const x
    | insert j s hj ih =>
      have hterm : ContDiff ℝ ⊤ (fun t => ((a j : ℂ) + (b j : ℂ) * I) * (u j t : ℂ)) :=
        contDiff_const.mul (hu_smooth j)
      have hfun : (fun t => ∑ i ∈ insert j s, ((a i : ℂ) + (b i : ℂ) * I) * (u i t : ℂ)) =
          fun t => ((a j : ℂ) + (b j : ℂ) * I) * (u j t : ℂ) +
            ∑ i ∈ s, ((a i : ℂ) + (b i : ℂ) * I) * (u i t : ℂ) := by
        ext t
        exact Finset.sum_insert hj
      rw [hfun]
      refine ⟨hterm.add ih.1, fun x => ?_⟩
      rw [diffOp_f_add _ hterm ih.1, diffOp_f_const_mul _ _ (hu_smooth j), hu_ode j x, ih.2 x]
      ring
  have hf_smooth : ContDiff ℝ ⊤ (parametricCurve u a b) := by
    rw [hf_eq]
    exact (hsum Finset.univ).1
  have hf_ode : ∀ x, diffOp (charPoly r) (parametricCurve u a b) x = 0 := by
    rw [hf_eq]
    exact (hsum Finset.univ).2
  have hw : SatisfiesRecurrence (shiftPoly r lam0)
      (fun k : ℕ => parametricCurve u a b (t0 + (k : ℝ) * lam0)) := by
    intro p
    have hshift := ode_implies_shift_recurrence r lam0 (parametricCurve u a b) hf_smooth hf_ode
      (t0 + (p : ℝ) * lam0)
    rw [← hshift]
    simp only [shiftOp, Polynomial.sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    push_cast
    ring
  exact recurrence_unique_of_initial (shiftPoly_monic r lam0) (shiftPoly_natDegree r lam0)
    hrec hw hinit m

/-- Existence and uniqueness of the interpolating curve (Equations (4)–(6)):
whenever the evaluation matrix `evalMatrix u t0 lam0` has nonzero determinant, for any `n`
initial points `z0 : Fin n → ℂ` there exist unique `a, b : Fin n → ℝ` satisfying (4), and
every sequence `z : ℕ → ℂ` extending `z0` via recurrence (5) lies on the resulting curve (6). -/
public theorem exists_unique_curve_of_det_ne_zero {n : ℕ} (r : Fin n → ℂ) (u : Fin n → ℝ → ℝ)
    (hu_smooth : ∀ j, ContDiff ℝ ⊤ (fun t : ℝ => (u j t : ℂ)))
    (hu_ode : ∀ j x, diffOp (charPoly r) (fun t : ℝ => (u j t : ℂ)) x = 0)
    (t0 lam0 : ℝ) (hdet : (evalMatrix u t0 lam0).det ≠ 0) (z0 : Fin n → ℂ) :
    ∃! ab : (Fin n → ℝ) × (Fin n → ℝ),
      (∀ p : Fin n, z0 p = parametricCurve u ab.1 ab.2 (t0 + (p : ℝ) * lam0)) ∧
      (∀ z : ℕ → ℂ, (∀ p : Fin n, z p = z0 p) → SatisfiesRecurrence (shiftPoly r lam0) z →
        ∀ m : ℕ, z m = parametricCurve u ab.1 ab.2 (t0 + (m : ℝ) * lam0)) := by
  set M := evalMatrix u t0 lam0
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  set a : Fin n → ℝ := M⁻¹.mulVec (fun p => (z0 p).re)
  set b : Fin n → ℝ := M⁻¹.mulVec (fun p => (z0 p).im)
  have hmulVec_eq : ∀ (v : Fin n → ℝ) (p : Fin n),
      M.mulVec v p = ∑ j : Fin n, v j * u j (t0 + (p : ℝ) * lam0) := by
    intro v p
    simp only [M, evalMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hinterp : ∀ p : Fin n, z0 p = parametricCurve u a b (t0 + (p : ℝ) * lam0) := by
    intro p
    have ha : M.mulVec a = fun q => (z0 q).re := by
      simp only [a, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
    have hb : M.mulVec b = fun q => (z0 q).im := by
      simp only [b, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
    apply Complex.ext
    · simp only [parametricCurve, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rw [← hmulVec_eq a p, ha]
    · simp only [parametricCurve, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      rw [← hmulVec_eq b p, hb]
  refine ⟨(a, b), ⟨hinterp, ?_⟩, ?_⟩
  · intro z hz0 hrec m
    exact recurrence_points_on_curve r u hu_smooth hu_ode t0 lam0 a b z
      (fun p => (hz0 p).trans (hinterp p)) hrec m
  · rintro ⟨a', b'⟩ ⟨h', _⟩
    have ha' : M.mulVec a' = fun q => (z0 q).re := by
      ext p
      rw [hmulVec_eq a' p]
      have hre := congr_arg Complex.re (h' p)
      simp only [parametricCurve, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
      exact hre.symm
    have hb' : M.mulVec b' = fun q => (z0 q).im := by
      ext p
      rw [hmulVec_eq b' p]
      have him := congr_arg Complex.im (h' p)
      simp only [parametricCurve, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
      exact him.symm
    refine Prod.ext ?_ ?_
    · calc a' = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec a' := (Matrix.one_mulVec a').symm
        _ = (M⁻¹ * M).mulVec a' := by rw [Matrix.nonsing_inv_mul M hunit]
        _ = M⁻¹.mulVec (M.mulVec a') := (Matrix.mulVec_mulVec _ _ _).symm
        _ = a := by rw [ha']
    · calc b' = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec b' := (Matrix.one_mulVec b').symm
        _ = (M⁻¹ * M).mulVec b' := by rw [Matrix.nonsing_inv_mul M hunit]
        _ = M⁻¹.mulVec (M.mulVec b') := (Matrix.mulVec_mulVec _ _ _).symm
        _ = b := by rw [hb']

/-! ## Section 3: Application to `y''' - k y' = 0` and Pompeiu's Theorem (Equation (7)) -/

/-- A square root `s ∈ ℂ` of `k ∈ ℝ` (`s^2 = k`), chosen as `√k` for `k ≥ 0` and `i √(-k)` for
`k < 0`. -/
@[expose] noncomputable def pompeiuRoot (k : ℝ) : ℂ :=
  if 0 ≤ k then (Real.sqrt k : ℂ) else (Real.sqrt (-k) : ℂ) * I

/-- The three characteristic roots `(0, √k, -√k)` of `y''' - k y' = 0`. -/
@[expose] noncomputable def pompeiuRoots (k : ℝ) : Fin 3 → ℂ :=
  ![0, pompeiuRoot k, -pompeiuRoot k]

/-- The real parameter `μ = 1 + e^{λ_0 √k} + e^{-λ_0 √k}` of Equation (7). -/
@[expose] noncomputable def pompeiuMu (k lam0 : ℝ) : ℝ :=
  (1 + Complex.exp ((lam0 : ℂ) * pompeiuRoot k) +
    Complex.exp (-((lam0 : ℂ) * pompeiuRoot k))).re

lemma pompeiuRoot_sq (k : ℝ) : (pompeiuRoot k) ^ 2 = (k : ℂ) := by
  unfold pompeiuRoot
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring

lemma pompeiu_mu_eq_complex (k lam0 : ℝ) :
    (pompeiuMu k lam0 : ℂ) =
      1 + Complex.exp ((lam0 : ℂ) * pompeiuRoot k) +
        Complex.exp (-((lam0 : ℂ) * pompeiuRoot k)) := by
  apply Complex.ext
  · simp [pompeiuMu]
  · simp only [pompeiuMu, Complex.ofReal_im, Complex.add_im, Complex.one_im, zero_add,
      Complex.exp_im, pompeiuRoot]
    split_ifs <;> simp [Real.sin_neg]

lemma pompeiu_mu_pos {k lam0 : ℝ} (hk : 0 < k) (hlam : lam0 ≠ 0) :
    pompeiuMu k lam0 =
      1 + Real.exp (lam0 * Real.sqrt k) + Real.exp (-(lam0 * Real.sqrt k)) ∧
    3 < pompeiuMu k lam0 := by
  have hmu : pompeiuMu k lam0 =
      1 + Real.exp (lam0 * Real.sqrt k) + Real.exp (-(lam0 * Real.sqrt k)) := by
    simp [pompeiuMu, pompeiuRoot, hk.le, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp]
  refine ⟨hmu, ?_⟩
  rw [hmu]
  set x := lam0 * Real.sqrt k
  have hx : x ≠ 0 := mul_ne_zero hlam (Real.sqrt_pos.mpr hk).ne'
  have hpos : 0 < (Real.exp x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by simp [hx]))
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul : 0 < Real.exp x * (Real.exp x + Real.exp (-x) - 2) := by nlinarith
  have hsub : 0 < Real.exp x + Real.exp (-x) - 2 :=
    pos_of_mul_pos_right hmul (Real.exp_pos x).le
  linarith

lemma pompeiu_mu_zero (lam0 : ℝ) : pompeiuMu 0 lam0 = 3 := by
  simp [pompeiuMu, pompeiuRoot]
  norm_num

lemma pompeiu_mu_neg {k lam0 : ℝ} (hk : k < 0) :
    pompeiuMu k lam0 = 1 + 2 * Real.cos (lam0 * Real.sqrt (-k)) := by
  have hnot : ¬ (0 ≤ k) := not_le.mpr hk
  simp [pompeiuMu, pompeiuRoot, hnot, Complex.exp_re]
  ring

/-- Shift polynomial and recurrence for `y''' - k y' = 0` (Equation (7) of Angelesco 1923):
`shiftPoly (pompeiuRoots k) lam0 = X^3 - μ X^2 + μ X - 1`, and a sequence satisfies recurrence (5)
if and only if `z_{p+3} - z_p = μ (z_{p+2} - z_{p+1})` for all `p` (equivalently
`(z_{p+3} - z_p) / (z_{p+2} - z_{p+1}) = μ` whenever `z_{p+2} ≠ z_{p+1}`). -/
public theorem pompeiu_shiftPoly_eq (k lam0 : ℝ) :
    shiftPoly (pompeiuRoots k) lam0 =
      X ^ 3 - C (pompeiuMu k lam0 : ℂ) * X ^ 2 + C (pompeiuMu k lam0 : ℂ) * X - 1 ∧
    (∀ z : ℕ → ℂ, SatisfiesRecurrence (shiftPoly (pompeiuRoots k) lam0) z ↔
      ∀ p : ℕ, z (p + 3) - z p = (pompeiuMu k lam0 : ℂ) * (z (p + 2) - z (p + 1))) := by
  have hpoly : shiftPoly (pompeiuRoots k) lam0 =
      X ^ 3 - C (pompeiuMu k lam0 : ℂ) * X ^ 2 + C (pompeiuMu k lam0 : ℂ) * X - 1 := by
    set w : ℂ := (lam0 : ℂ) * pompeiuRoot k
    have hprod : Complex.exp w * Complex.exp (-w) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hmu : (pompeiuMu k lam0 : ℂ) = 1 + Complex.exp w + Complex.exp (-w) :=
      pompeiu_mu_eq_complex k lam0
    rw [shiftPoly, Fin.prod_univ_three]
    simp only [pompeiuRoots, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_zero, Complex.exp_zero, map_one, mul_neg]
    rw [hmu, map_add, map_add, map_one]
    have hCprod : C (Complex.exp w) * C (Complex.exp (-w)) = 1 := by
      rw [← map_mul, hprod, map_one]
    linear_combination (X - 1) * hCprod
  have hsum (z : ℕ → ℂ) (p : ℕ) :
      (X ^ 3 - C (pompeiuMu k lam0 : ℂ) * X ^ 2 + C (pompeiuMu k lam0 : ℂ) * X - 1).sum
        (fun j c => c * z (p + j)) =
      z (p + 3) - z p - (pompeiuMu k lam0 : ℂ) * (z (p + 2) - z (p + 1)) := by
    set Q : ℂ[X] :=
      X ^ 3 - C (pompeiuMu k lam0 : ℂ) * X ^ 2 + C (pompeiuMu k lam0 : ℂ) * X - 1
    have hdeg : Q.natDegree = 3 := by rw [← hpoly, shiftPoly_natDegree]
    rw [Polynomial.sum_def, Finset.sum_subset (s₂ := Finset.range 4)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, Q,
        Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
      norm_num
      ring
    · intro m hm
      rw [Finset.mem_range]
      have := Polynomial.le_natDegree_of_mem_supp m hm
      omega
    · intro m _ hm
      rw [Polynomial.notMem_support_iff.mp hm, zero_mul]
  refine ⟨hpoly, fun z => ?_⟩
  rw [hpoly]
  simp only [SatisfiesRecurrence, hsum, sub_eq_zero]

/-- Equation (7) in ratio form: if `z` satisfies the Pompeiu recurrence for `y''' - k y' = 0`
and `z (p + 2) ≠ z (p + 1)`, then `(z (p + 3) - z p) / (z (p + 2) - z (p + 1)) = μ`. -/
public theorem pompeiu_ratio_eq (k lam0 : ℝ) (z : ℕ → ℂ)
    (hrec : SatisfiesRecurrence (shiftPoly (pompeiuRoots k) lam0) z) (p : ℕ)
    (hne : z (p + 2) ≠ z (p + 1)) :
    (z (p + 3) - z p) / (z (p + 2) - z (p + 1)) = (pompeiuMu k lam0 : ℂ) := by
  have h := (pompeiu_shiftPoly_eq k lam0).2 z |>.mp hrec p
  rw [div_eq_iff (sub_ne_zero.mpr hne)]
  exact h

/-! ### Conic Sections and Non-Collinearity -/

/-- A real planar quadratic equation `A x^2 + B x y + C y^2 + D x + E y + F = 0`. -/
public structure Conic where
  /-- Coefficient of `x^2`. -/
  A : ℝ
  /-- Coefficient of `x * y`. -/
  B : ℝ
  /-- Coefficient of `y^2`. -/
  C : ℝ
  /-- Coefficient of `x`. -/
  D : ℝ
  /-- Coefficient of `y`. -/
  E : ℝ
  /-- Constant term. -/
  F : ℝ

/-- Evaluation of a conic equation at `(x, y) ∈ ℝ^2`. -/
@[expose] def Conic.eval (q : Conic) (x y : ℝ) : ℝ :=
  q.A * x ^ 2 + q.B * x * y + q.C * y ^ 2 + q.D * x + q.E * y + q.F

/-- Quadratic discriminant `Δ = B^2 - 4 A C` of a conic. -/
@[expose] def Conic.disc (q : Conic) : ℝ := q.B ^ 2 - 4 * q.A * q.C

/-- Determinant of the `3 × 3` symmetric conic matrix (nonzero iff nondegenerate). -/
@[expose] noncomputable def Conic.det3 (q : Conic) : ℝ :=
  q.A * (q.C * q.F - (q.E / 2) ^ 2) -
    (q.B / 2) * ((q.B / 2) * q.F - (q.D / 2) * (q.E / 2)) +
    (q.D / 2) * ((q.B / 2) * (q.E / 2) - q.C * (q.D / 2))

/-- A conic is a real nondegenerate ellipse
(`B^2 - 4 A C < 0`, `det3 ≠ 0`, and `(A + C) * det3 < 0`). -/
@[expose] def Conic.IsEllipse (q : Conic) : Prop :=
  q.disc < 0 ∧ q.det3 ≠ 0 ∧ (q.A + q.C) * q.det3 < 0

/-- A conic is a nondegenerate parabola (`B^2 - 4 A C = 0`, quadratic part nonzero, `det3 ≠ 0`). -/
@[expose] def Conic.IsParabola (q : Conic) : Prop :=
  q.disc = 0 ∧ (q.A ≠ 0 ∨ q.B ≠ 0 ∨ q.C ≠ 0) ∧ q.det3 ≠ 0

/-- A conic is a nondegenerate hyperbola (`B^2 - 4 A C > 0` and `det3 ≠ 0`). -/
@[expose] def Conic.IsHyperbola (q : Conic) : Prop := 0 < q.disc ∧ q.det3 ≠ 0

/-- Three complex points `z0, z1, z2` are non-collinear iff the signed triangle area is nonzero. -/
@[expose] def NonCollinear (z0 z1 z2 : ℂ) : Prop :=
  (z1.re - z0.re) * (z2.im - z0.im) - (z1.im - z0.im) * (z2.re - z0.re) ≠ 0

/-- Real solution basis for `y''' - k y' = 0` when `k < 0`: `(1, cos(√(-k) t), sin(√(-k) t))`. -/
private noncomputable def basisNeg (k : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun _ => 1, fun t => Real.cos (Real.sqrt (-k) * t), fun t => Real.sin (Real.sqrt (-k) * t)]

/-- Real solution basis for `y''' = 0` (`k = 0`): `(1, t, t^2)`. -/
private def basisZero : Fin 3 → ℝ → ℝ :=
  ![fun _ => 1, fun t => t, fun t => t ^ 2]

/-- Real solution basis for `y''' - k y' = 0` when `k > 0`: `(1, e^{√k t}, e^{-√k t})`. -/
private noncomputable def basisPos (k : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun _ => 1, fun t => Real.exp (Real.sqrt k * t), fun t => Real.exp (-(Real.sqrt k * t))]

private lemma basisNeg_solves_ode {k : ℝ} (hk : k < 0) (j : Fin 3) :
    ContDiff ℝ ⊤ (fun t : ℝ => (basisNeg k j t : ℂ)) ∧
    ∀ x : ℝ, diffOp (charPoly (pompeiuRoots k)) (fun t : ℝ => (basisNeg k j t : ℂ)) x = 0 := by
  let P : ℝ[X] := X ^ 3 - C k * X
  have hchar : charPoly (pompeiuRoots k) =
      (X - C 0) * ((X - C (pompeiuRoot k)) * (X - C (-pompeiuRoot k))) := by
    simp [charPoly, pompeiuRoots, Fin.prod_univ_three, mul_assoc]
  have hP : P.map Complex.ofRealHom = charPoly (pompeiuRoots k) := by
    rw [hchar]
    have h1 : (X - C (pompeiuRoot k)) * (X - C (-pompeiuRoot k)) = X ^ 2 - C (k : ℂ) := by
      rw [map_neg]
      have hsq : C (pompeiuRoot k) ^ 2 = C (k : ℂ) := by
        rw [← map_pow, pompeiuRoot_sq]
      rw [← hsq]
      ring
    rw [h1]
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C, map_zero, sub_zero]
    change X ^ 3 - C (k : ℂ) * X = X * (X ^ 2 - C (k : ℂ))
    ring
  have hroot : pompeiuRoot k = (0 : ℂ) + (Real.sqrt (-k) : ℂ) * I := by
    simp [pompeiuRoot, not_le.mpr hk]
  have hdvd_trig :
      (X - C ((0 : ℂ) + (Real.sqrt (-k) : ℂ) * I)) ^ (0 + 1) ∣ P.map Complex.ofRealHom := by
    rw [hP, hchar, ← hroot, pow_one]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  fin_cases j
  · simp only [Fin.zero_eta, basisNeg, Matrix.cons_val_zero]
    refine ⟨contDiff_const, ?_⟩
    have hdvd0 : (X - C ((0 : ℂ) + (0 : ℂ) * I)) ^ (0 + 1) ∣ P.map Complex.ofRealHom := by
      rw [hP, hchar, zero_mul, add_zero, pow_one]
      exact dvd_mul_right (X - C (0 : ℂ)) _
    have h0 := (real_basis_solves_ode P 0 0 0 hdvd0).1
    simpa [hP] using h0
  · simp only [Fin.mk_one, basisNeg, Matrix.cons_val_one]
    refine ⟨Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)), ?_⟩
    have h1 := (real_basis_solves_ode P 0 (Real.sqrt (-k)) 0 hdvd_trig).1
    simpa [hP] using h1
  · simp only [Fin.reduceFinMk, basisNeg, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)), ?_⟩
    have h2 := (real_basis_solves_ode P 0 (Real.sqrt (-k)) 0 hdvd_trig).2
    simpa [hP] using h2

private lemma basisZero_solves_ode (j : Fin 3) :
    ContDiff ℝ ⊤ (fun t : ℝ => (basisZero j t : ℂ)) ∧
    ∀ x : ℝ, diffOp (charPoly (pompeiuRoots 0)) (fun t : ℝ => (basisZero j t : ℂ)) x = 0 := by
  have hP : charPoly (pompeiuRoots 0) = (X ^ 3 : ℝ[X]).map Complex.ofRealHom := by
    simp [charPoly, pompeiuRoots, pompeiuRoot, Fin.prod_univ_three, pow_three, mul_assoc]
  rw [hP]
  fin_cases j
  · refine ⟨?_, ?_⟩
    · simpa [basisZero] using (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ => (1 : ℂ)))
    · have h := (real_basis_solves_ode (X ^ 3) 0 0 0 (by simp)).1
      simpa [basisZero] using h
  · refine ⟨?_, ?_⟩
    · simpa [basisZero] using Complex.ofRealCLM.contDiff.pow 1
    · have h := (real_basis_solves_ode (X ^ 3) 0 0 1 (by
        simpa using pow_dvd_pow (X : ℂ[X]) (by decide : 2 ≤ 3))).1
      simpa [basisZero] using h
  · refine ⟨?_, ?_⟩
    · simpa [basisZero] using Complex.ofRealCLM.contDiff.pow 2
    · have h := (real_basis_solves_ode (X ^ 3) 0 0 2 (by simp)).1
      simpa [basisZero] using h

private lemma basisPos_solves_ode {k : ℝ} (hk : 0 < k) (j : Fin 3) :
    ContDiff ℝ ⊤ (fun t : ℝ => (basisPos k j t : ℂ)) ∧
    ∀ x : ℝ, diffOp (charPoly (pompeiuRoots k)) (fun t : ℝ => (basisPos k j t : ℂ)) x = 0 := by
  have hroot : pompeiuRoot k = (Real.sqrt k : ℂ) := by
    simp [pompeiuRoot, hk.le]
  have hchar : charPoly (pompeiuRoots k) =
      (X - C 0) * (X - C (Real.sqrt k : ℂ)) * (X - C (-(Real.sqrt k : ℂ))) := by
    simp [charPoly, pompeiuRoots, Fin.prod_univ_three, hroot]
  have hdiff_zero : ∀ (P : ℂ[X]) (x : ℝ), diffOp P (fun _ => (0 : ℂ)) x = 0 := by
    intro P x
    have h := diffOp_f_const_mul P 0 (f := fun _ => (0 : ℂ)) contDiff_const x
    simpa using h
  have hexp_sol : ∀ (a : ℝ) (P : ℂ[X]),
      ContDiff ℝ ⊤ (fun t : ℝ => Complex.exp ((a : ℂ) * (t : ℂ))) ∧
      ∀ x : ℝ, diffOp (P * (X - C (a : ℂ)))
        (fun t : ℝ => Complex.exp ((a : ℂ) * (t : ℂ))) x = 0 := by
    intro a P
    have hcd : ContDiff ℝ ⊤ (fun t : ℝ => Complex.exp ((a : ℂ) * (t : ℂ))) := by
      have heq : (fun t : ℝ => Complex.exp ((a : ℂ) * (t : ℂ))) =
          fun t : ℝ => (Real.exp (a * t) : ℂ) := by
        funext t
        rw [Complex.ofReal_exp, Complex.ofReal_mul]
      rw [heq]
      exact Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    refine ⟨hcd, fun x => ?_⟩
    rw [diffOp_mul P (X - C (a : ℂ)) hcd x]
    have h0 : diffOp (X - C (a : ℂ)) (fun t : ℝ => Complex.exp ((a : ℂ) * (t : ℂ)))
        = fun _ => 0 := by
      funext t
      simpa using exp_poly_solves_ode (a : ℂ) 0 t
    rw [h0]
    exact hdiff_zero P x
  fin_cases j
  · have hf : (fun t : ℝ => (basisPos k 0 t : ℂ)) =
        fun t : ℝ => Complex.exp (((0 : ℝ) : ℂ) * (t : ℂ)) := by
      funext t
      simp [basisPos]
    have hp : charPoly (pompeiuRoots k) =
        ((X - C (Real.sqrt k : ℂ)) * (X - C (-(Real.sqrt k : ℂ)))) * (X - C ((0 : ℝ) : ℂ)) := by
      rw [hchar]
      simp only [Complex.ofReal_zero]
      ring
    have hsol := hexp_sol 0 ((X - C (Real.sqrt k : ℂ)) * (X - C (-(Real.sqrt k : ℂ))))
    rw [← hf, ← hp] at hsol
    exact hsol
  · have hf : (fun t : ℝ => (basisPos k 1 t : ℂ)) =
        fun t : ℝ => Complex.exp ((Real.sqrt k : ℂ) * (t : ℂ)) := by
      funext t
      simp [basisPos, Complex.ofReal_exp]
    have hp : charPoly (pompeiuRoots k) =
        ((X - C 0) * (X - C (-(Real.sqrt k : ℂ)))) * (X - C (Real.sqrt k : ℂ)) := by
      rw [hchar]
      ring
    have hsol := hexp_sol (Real.sqrt k) ((X - C 0) * (X - C (-(Real.sqrt k : ℂ))))
    rw [← hf, ← hp] at hsol
    exact hsol
  · have hf : (fun t : ℝ => (basisPos k 2 t : ℂ)) =
        fun t : ℝ => Complex.exp (((-Real.sqrt k : ℝ) : ℂ) * (t : ℂ)) := by
      funext t
      simp [basisPos, Complex.ofReal_exp]
    have hp : charPoly (pompeiuRoots k) =
        ((X - C 0) * (X - C (Real.sqrt k : ℂ))) * (X - C ((-Real.sqrt k : ℝ) : ℂ)) := by
      rw [hchar]
      simp only [Complex.ofReal_neg]
    have hsol := hexp_sol (-Real.sqrt k) ((X - C 0) * (X - C (Real.sqrt k : ℂ)))
    rw [← hf, ← hp] at hsol
    exact hsol

private lemma evalMatrix_det_basisNeg {k : ℝ} (t0 lam0 : ℝ) :
    (evalMatrix (basisNeg k) t0 lam0).det =
      2 * Real.sin (lam0 * Real.sqrt (-k)) * (1 - Real.cos (lam0 * Real.sqrt (-k))) := by
  let s := Real.sqrt (-k)
  let a := s * t0
  let b := lam0 * s
  have h0 : Real.sqrt (-k) * t0 = a := rfl
  have h1 : Real.sqrt (-k) * (t0 + lam0) = a + b := by ring
  have h2 : Real.sqrt (-k) * (t0 + 2 * lam0) = a + 2 * b := by ring
  have hrew :
      (evalMatrix (basisNeg k) t0 lam0).det =
        (Real.cos (a + b) * Real.sin (a + 2 * b) - Real.sin (a + b) * Real.cos (a + 2 * b)) -
        (Real.cos a * Real.sin (a + 2 * b) - Real.sin a * Real.cos (a + 2 * b)) +
        (Real.cos a * Real.sin (a + b) - Real.sin a * Real.cos (a + b)) := by
    simp only [Matrix.det_fin_three, evalMatrix, basisNeg, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_mul, add_zero, one_mul]
    rw [h0, h1, h2]
    ring
  have hsub (x y : ℝ) : Real.cos x * Real.sin y - Real.sin x * Real.cos y = Real.sin (y - x) := by
    rw [Real.sin_sub]
    ring
  have e1 : (a + 2 * b) - (a + b) = b := by ring
  have e2 : (a + 2 * b) - a = 2 * b := by ring
  have e3 : (a + b) - a = b := by ring
  rw [hrew, hsub, hsub, hsub, e1, e2, e3, Real.sin_two_mul]
  dsimp only [b, s]
  ring

private lemma evalMatrix_det_basisZero (t0 lam0 : ℝ) :
    (evalMatrix basisZero t0 lam0).det = 2 * lam0 ^ 3 := by
  simp [Matrix.det_fin_three, evalMatrix, basisZero]
  ring

private lemma evalMatrix_det_basisPos {k : ℝ} (t0 lam0 : ℝ) :
    (evalMatrix (basisPos k) t0 lam0).det =
      (Real.exp (lam0 * Real.sqrt k) - Real.exp (-(lam0 * Real.sqrt k))) *
        (Real.exp (lam0 * Real.sqrt k) + Real.exp (-(lam0 * Real.sqrt k)) - 2) := by
  rw [Matrix.det_fin_three]
  simp only [evalMatrix, basisPos, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.isValue,
      Matrix.of_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_mul, add_zero,
      Matrix.cons_val_zero, Nat.one_mod, Nat.cast_one, one_mul, Matrix.cons_val_one, Nat.mod_succ,
      Nat.cast_ofNat, Matrix.cons_val, mul_one]
  have h1 : Real.sqrt k * (t0 + lam0) = Real.sqrt k * t0 + lam0 * Real.sqrt k := by ring
  have h2 : Real.sqrt k * (t0 + 2 * lam0) =
      Real.sqrt k * t0 + (lam0 * Real.sqrt k + lam0 * Real.sqrt k) := by ring
  rw [h1, h2]
  simp only [Real.exp_add, Real.exp_neg]
  have ha : Real.exp (Real.sqrt k * t0) ≠ 0 := Real.exp_ne_zero _
  have hb : Real.exp (lam0 * Real.sqrt k) ≠ 0 := Real.exp_ne_zero _
  field_simp
  ring

lemma coeff_det_ne_zero_of_nonCollinear {u : Fin 3 → ℝ → ℝ} (hu0 : ∀ t, u 0 t = 1)
    (t0 lam0 : ℝ) (a b : Fin 3 → ℝ) (z0 z1 z2 : ℂ)
    (hnc : NonCollinear z0 z1 z2)
    (h0 : z0 = parametricCurve u a b (t0 + (0 : ℕ) * lam0))
    (h1 : z1 = parametricCurve u a b (t0 + (1 : ℕ) * lam0))
    (h2 : z2 = parametricCurve u a b (t0 + (2 : ℕ) * lam0)) :
    a 1 * b 2 - a 2 * b 1 ≠ 0 := by
  intro hdet
  apply hnc
  rw [h0, h1, h2]
  simp only [parametricCurve, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, Fin.sum_univ_three, hu0]
  linear_combination ((u 1 (t0 + (1 : ℕ) * lam0) - u 1 (t0 + (0 : ℕ) * lam0)) *
      (u 2 (t0 + (2 : ℕ) * lam0) - u 2 (t0 + (0 : ℕ) * lam0)) -
    (u 1 (t0 + (2 : ℕ) * lam0) - u 1 (t0 + (0 : ℕ) * lam0)) *
      (u 2 (t0 + (1 : ℕ) * lam0) - u 2 (t0 + (0 : ℕ) * lam0))) * hdet

private lemma conic_ellipse_of_basisNeg (k : ℝ) (a b : Fin 3 → ℝ)
    (hd : a 1 * b 2 - a 2 * b 1 ≠ 0) :
    ∃ q : Conic, q.IsEllipse ∧
      ∀ t : ℝ, q.eval (parametricCurve (basisNeg k) a b t).re
        (parametricCurve (basisNeg k) a b t).im = 0 := by
  set d : ℝ := a 1 * b 2 - a 2 * b 1
  set A : ℝ := b 1 ^ 2 + b 2 ^ 2
  set B : ℝ := -2 * (a 1 * b 1 + a 2 * b 2)
  set C : ℝ := a 1 ^ 2 + a 2 ^ 2
  set D : ℝ := -2 * A * a 0 - B * b 0
  set E : ℝ := -B * a 0 - 2 * C * b 0
  set F : ℝ := A * a 0 ^ 2 + B * a 0 * b 0 + C * b 0 ^ 2 - d ^ 2
  refine ⟨⟨A, B, C, D, E, F⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hdisc : (⟨A, B, C, D, E, F⟩ : Conic).disc = -4 * d ^ 2 := by
      simp only [Conic.disc, A, B, C, d]
      ring
    rw [hdisc]
    have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    linarith
  · have hdet : (⟨A, B, C, D, E, F⟩ : Conic).det3 = -d ^ 4 := by
      simp only [Conic.det3, A, B, C, D, E, F, d]
      ring
    rw [hdet]
    exact neg_ne_zero.mpr (pow_ne_zero 4 hd)
  · have hdet : (⟨A, B, C, D, E, F⟩ : Conic).det3 = -d ^ 4 := by
      simp only [Conic.det3, A, B, C, D, E, F, d]
      ring
    have hAC : d ^ 2 ≤ A * C := by
      have h : A * C - d ^ 2 = (a 1 * b 1 + a 2 * b 2) ^ 2 := by
        simp only [A, C, d]
        ring
      linarith [sq_nonneg (a 1 * b 1 + a 2 * b 2)]
    have hA : 0 ≤ A := by simp only [A]; positivity
    have hC : 0 ≤ C := by simp only [C]; positivity
    have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    have hsum : 0 < A + C := by nlinarith
    have hd4 : 0 < d ^ 4 := by positivity
    rw [hdet]
    dsimp only
    nlinarith
  · intro t
    simp only [Conic.eval, parametricCurve, basisNeg, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im]
    have hcs : Real.cos (Real.sqrt (-k) * t) ^ 2 + Real.sin (Real.sqrt (-k) * t) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    calc
      A * (a 0 * 1 + a 1 * Real.cos (Real.sqrt (-k) * t) + a 2 * Real.sin (Real.sqrt (-k) * t) +
            ((b 0 * 1 + b 1 * Real.cos (Real.sqrt (-k) * t) +
              b 2 * Real.sin (Real.sqrt (-k) * t)) * 0 - 0 * 1)) ^ 2 +
          B * (a 0 * 1 + a 1 * Real.cos (Real.sqrt (-k) * t) + a 2 * Real.sin (Real.sqrt (-k) * t) +
            ((b 0 * 1 + b 1 * Real.cos (Real.sqrt (-k) * t) +
              b 2 * Real.sin (Real.sqrt (-k) * t)) * 0 - 0 * 1)) *
          (0 + ((b 0 * 1 + b 1 * Real.cos (Real.sqrt (-k) * t) +
            b 2 * Real.sin (Real.sqrt (-k) * t)) * 1 + 0 * 0)) +
          C * (0 + ((b 0 * 1 + b 1 * Real.cos (Real.sqrt (-k) * t) +
            b 2 * Real.sin (Real.sqrt (-k) * t)) * 1 + 0 * 0)) ^ 2 +
          D * (a 0 * 1 + a 1 * Real.cos (Real.sqrt (-k) * t) + a 2 * Real.sin (Real.sqrt (-k) * t) +
            ((b 0 * 1 + b 1 * Real.cos (Real.sqrt (-k) * t) +
              b 2 * Real.sin (Real.sqrt (-k) * t)) * 0 - 0 * 1)) +
          E * (0 + ((b 0 * 1 + b 1 * Real.cos (Real.sqrt (-k) * t) +
            b 2 * Real.sin (Real.sqrt (-k) * t)) * 1 + 0 * 0)) + F
        = d ^ 2 * (Real.cos (Real.sqrt (-k) * t) ^ 2 + Real.sin (Real.sqrt (-k) * t) ^ 2 - 1) := by
          simp only [A, B, C, D, E, F, d]
          ring
      _ = 0 := by rw [hcs]; ring

private lemma conic_parabola_of_basisZero (a b : Fin 3 → ℝ)
    (hd : a 1 * b 2 - a 2 * b 1 ≠ 0) :
    ∃ q : Conic, q.IsParabola ∧
      ∀ t : ℝ, q.eval (parametricCurve basisZero a b t).re
        (parametricCurve basisZero a b t).im = 0 := by
  set d := a 1 * b 2 - a 2 * b 1
  set c := a 2 * b 0 - b 2 * a 0
  let q : Conic :=
    { A := b 2 ^ 2
      B := -2 * a 2 * b 2
      C := a 2 ^ 2
      D := 2 * b 2 * c + d * b 1
      E := -2 * a 2 * c - d * a 1
      F := c ^ 2 + d * (a 1 * b 0 - b 1 * a 0) }
  refine ⟨q, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Conic.disc, q]
    ring
  · by_cases hb2 : b 2 = 0
    · right; right
      have ha2 : a 2 ≠ 0 := by
        intro ha2
        apply hd
        simp [d, ha2, hb2]
      exact pow_ne_zero 2 ha2
    · left
      exact pow_ne_zero 2 hb2
  · have hdet : q.det3 = -(d ^ 4) / 4 := by
      simp only [Conic.det3, q, c, d]
      ring
    rw [hdet]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 hd)) (by norm_num)
  · intro t
    simp only [parametricCurve, basisZero, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im,
      Conic.eval, q, c, d]
    ring

private lemma conic_hyperbola_of_basisPos (k : ℝ) (a b : Fin 3 → ℝ)
    (hd : a 1 * b 2 - a 2 * b 1 ≠ 0) :
    ∃ q : Conic, q.IsHyperbola ∧
      ∀ t : ℝ, q.eval (parametricCurve (basisPos k) a b t).re
        (parametricCurve (basisPos k) a b t).im = 0 := by
  let d := a 1 * b 2 - a 2 * b 1
  refine ⟨⟨-b 1 * b 2, a 1 * b 2 + a 2 * b 1, -a 1 * a 2,
    2 * b 1 * b 2 * a 0 - (a 1 * b 2 + a 2 * b 1) * b 0,
    -(a 1 * b 2 + a 2 * b 1) * a 0 + 2 * a 1 * a 2 * b 0,
    -b 1 * b 2 * a 0 ^ 2 + (a 1 * b 2 + a 2 * b 1) * a 0 * b 0 - a 1 * a 2 * b 0 ^ 2 - d ^ 2⟩,
    ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hdisc :
        (a 1 * b 2 + a 2 * b 1) ^ 2 - 4 * (-b 1 * b 2) * (-a 1 * a 2) = d ^ 2 := by
        dsimp [d]; ring
      change 0 < (a 1 * b 2 + a 2 * b 1) ^ 2 - 4 * (-b 1 * b 2) * (-a 1 * a 2)
      rw [hdisc]
      exact sq_pos_of_ne_zero hd
    · have hdet : Conic.det3 ⟨-b 1 * b 2, a 1 * b 2 + a 2 * b 1, -a 1 * a 2,
        2 * b 1 * b 2 * a 0 - (a 1 * b 2 + a 2 * b 1) * b 0,
        -(a 1 * b 2 + a 2 * b 1) * a 0 + 2 * a 1 * a 2 * b 0,
        -b 1 * b 2 * a 0 ^ 2 + (a 1 * b 2 + a 2 * b 1) * a 0 * b 0 - a 1 * a 2 * b 0 ^ 2 - d ^ 2⟩ =
        d ^ 4 / 4 := by
        simp only [Conic.det3, d]
        ring
      rw [hdet]
      exact div_ne_zero (pow_ne_zero 4 hd) (by norm_num)
  · intro t
    have hprod : Real.exp (Real.sqrt k * t) * Real.exp (-(Real.sqrt k * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simp only [Conic.eval, parametricCurve, Fin.sum_univ_three, basisPos, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_one, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add, d]
    linear_combination (a 1 * b 2 - a 2 * b 1) ^ 2 * hprod

lemma exists_neg_k_of_mu_lt_three {μ : ℝ} (hlo : -1 < μ) (hhi : μ < 3) :
    ∃ k : ℝ, k < 0 ∧ pompeiuMu k 1 = μ ∧ Real.sin (1 * Real.sqrt (-k)) ≠ 0 := by
  set c : ℝ := (μ - 1) / 2 with hc_def
  have hc_lo : -1 < c := by rw [hc_def]; linarith
  have hc_hi : c < 1 := by rw [hc_def]; linarith
  set θ : ℝ := Real.arccos c
  have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg c
  have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi c
  have hcos : Real.cos θ = c := Real.cos_arccos hc_lo.le hc_hi.le
  have hθ_pos : 0 < θ := by
    refine lt_of_le_of_ne hθ_nonneg (fun h => ?_)
    have : Real.cos θ = 1 := by rw [← h, Real.cos_zero]
    linarith
  refine ⟨-(θ ^ 2), by nlinarith, ?_, ?_⟩
  · rw [pompeiu_mu_neg (by nlinarith : -(θ ^ 2) < 0), neg_neg, Real.sqrt_sq hθ_nonneg, one_mul,
      hcos, hc_def]
    ring
  · rw [neg_neg, Real.sqrt_sq hθ_nonneg, one_mul,
      Real.sin_eq_sqrt_one_sub_cos_sq hθ_nonneg hθ_le_pi, hcos]
    exact ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))

lemma exists_pos_k_of_mu_gt_three {μ : ℝ} (hgt : 3 < μ) :
    ∃ k : ℝ, 0 < k ∧ pompeiuMu k 1 = μ := by
  have hdisc : 0 < (μ - 1) ^ 2 - 4 := by nlinarith
  set d := Real.sqrt ((μ - 1) ^ 2 - 4)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc
  have hd_sq : d ^ 2 = (μ - 1) ^ 2 - 4 := Real.sq_sqrt hdisc.le
  set u := ((μ - 1) + d) / 2
  have hu1 : 1 < u := by dsimp [u]; linarith
  have hu0 : 0 < u := by linarith
  set ω := Real.log u
  have hω : 0 < ω := Real.log_pos hu1
  have hω_exp : Real.exp ω = u := Real.exp_log hu0
  refine ⟨ω ^ 2, sq_pos_of_pos hω, ?_⟩
  rw [(pompeiu_mu_pos (sq_pos_of_pos hω) one_ne_zero).1, one_mul, Real.sqrt_sq hω.le,
    Real.exp_neg, hω_exp]
  have hu_ne : u ≠ 0 := hu0.ne'
  have hu_eq : u ^ 2 - (μ - 1) * u + 1 = 0 := by
    dsimp [u]
    linear_combination hd_sq / 4
  field_simp
  linear_combination hu_eq

/-- Pompeiu's Theorem (Application, Equation (7) of Angelesco 1923):
Given `μ > -1` and any sequence `z : ℕ → ℂ` with non-collinear initial points `z 0, z 1, z 2`
satisfying Pompeiu's recurrence `z_{p+3} - z_p = μ (z_{p+2} - z_{p+1})`:
- if `μ < 3`, all points `z m` lie on a nondegenerate ellipse;
- if `μ = 3`, all points `z m` lie on a nondegenerate parabola;
- if `μ > 3`, all points `z m` lie on a nondegenerate hyperbola. -/
public theorem pompeiu_theorem (μ : ℝ) (z : ℕ → ℂ) (hμ : -1 < μ)
    (hnc : NonCollinear (z 0) (z 1) (z 2))
    (hrec : ∀ p : ℕ, z (p + 3) - z p = (μ : ℂ) * (z (p + 2) - z (p + 1))) :
    (μ < 3 → ∃ q : Conic, q.IsEllipse ∧ ∀ m : ℕ, q.eval (z m).re (z m).im = 0) ∧
    (μ = 3 → ∃ q : Conic, q.IsParabola ∧ ∀ m : ℕ, q.eval (z m).re (z m).im = 0) ∧
    (3 < μ → ∃ q : Conic, q.IsHyperbola ∧ ∀ m : ℕ, q.eval (z m).re (z m).im = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hhi
    obtain ⟨k, hk, hmu, hsin⟩ := exists_neg_k_of_mu_lt_three hμ hhi
    have hcos : 1 - Real.cos (1 * Real.sqrt (-k)) ≠ 0 := by
      have h1 := pompeiu_mu_neg (lam0 := 1) hk
      linarith
    have hdet : (evalMatrix (basisNeg k) 0 1).det ≠ 0 := by
      rw [evalMatrix_det_basisNeg]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hsin) hcos
    obtain ⟨⟨a, b⟩, ⟨hinit, hcurve⟩, _⟩ :=
      exists_unique_curve_of_det_ne_zero (pompeiuRoots k) (basisNeg k)
        (fun j => (basisNeg_solves_ode hk j).1) (fun j => (basisNeg_solves_ode hk j).2)
        0 1 hdet (fun p : Fin 3 => z p)
    have hrec' : SatisfiesRecurrence (shiftPoly (pompeiuRoots k) 1) z := by
      rw [(pompeiu_shiftPoly_eq k 1).2, hmu]
      exact hrec
    have hz := hcurve z (fun _ => rfl) hrec'
    have hd : a 1 * b 2 - a 2 * b 1 ≠ 0 :=
      coeff_det_ne_zero_of_nonCollinear (u := basisNeg k) (fun _ => rfl) 0 1 a b
        (z 0) (z 1) (z 2) hnc (by simpa using hinit 0) (by simpa using hinit 1)
        (by simpa using hinit 2)
    obtain ⟨q, hq, heval⟩ := conic_ellipse_of_basisNeg k a b hd
    exact ⟨q, hq, fun m => by rw [hz m]; exact heval _⟩
  · intro hμ3
    have hdet : (evalMatrix basisZero 0 1).det ≠ 0 := by
      rw [evalMatrix_det_basisZero]
      norm_num
    obtain ⟨⟨a, b⟩, ⟨hinit, hcurve⟩, _⟩ :=
      exists_unique_curve_of_det_ne_zero (pompeiuRoots 0) basisZero
        (fun j => (basisZero_solves_ode j).1) (fun j => (basisZero_solves_ode j).2)
        0 1 hdet (fun p : Fin 3 => z p)
    have hrec' : SatisfiesRecurrence (shiftPoly (pompeiuRoots 0) 1) z := by
      rw [(pompeiu_shiftPoly_eq 0 1).2, pompeiu_mu_zero, ← hμ3]
      exact hrec
    have hz := hcurve z (fun _ => rfl) hrec'
    have hd : a 1 * b 2 - a 2 * b 1 ≠ 0 :=
      coeff_det_ne_zero_of_nonCollinear (u := basisZero) (fun _ => rfl) 0 1 a b
        (z 0) (z 1) (z 2) hnc (by simpa using hinit 0) (by simpa using hinit 1)
        (by simpa using hinit 2)
    obtain ⟨q, hq, heval⟩ := conic_parabola_of_basisZero a b hd
    exact ⟨q, hq, fun m => by rw [hz m]; exact heval _⟩
  · intro hgt
    obtain ⟨k, hk, hmu⟩ := exists_pos_k_of_mu_gt_three hgt
    have hdet : (evalMatrix (basisPos k) 0 1).det ≠ 0 := by
      rw [evalMatrix_det_basisPos]
      have hsqrt : 0 < 1 * Real.sqrt k := by positivity
      have hexp1 : Real.exp (-(1 * Real.sqrt k)) < Real.exp (1 * Real.sqrt k) :=
        Real.exp_lt_exp.mpr (by linarith)
      have ⟨hmu_eq, hmu_gt⟩ := pompeiu_mu_pos hk one_ne_zero
      exact mul_ne_zero (by linarith) (by linarith)
    obtain ⟨⟨a, b⟩, ⟨hinit, hcurve⟩, _⟩ :=
      exists_unique_curve_of_det_ne_zero (pompeiuRoots k) (basisPos k)
        (fun j => (basisPos_solves_ode hk j).1) (fun j => (basisPos_solves_ode hk j).2)
        0 1 hdet (fun p : Fin 3 => z p)
    have hrec' : SatisfiesRecurrence (shiftPoly (pompeiuRoots k) 1) z := by
      rw [(pompeiu_shiftPoly_eq k 1).2, hmu]
      exact hrec
    have hz := hcurve z (fun _ => rfl) hrec'
    have hd : a 1 * b 2 - a 2 * b 1 ≠ 0 :=
      coeff_det_ne_zero_of_nonCollinear (u := basisPos k) (fun _ => rfl) 0 1 a b
        (z 0) (z 1) (z 2) hnc (by simpa using hinit 0) (by simpa using hinit 1)
        (by simpa using hinit 2)
    obtain ⟨q, hq, heval⟩ := conic_hyperbola_of_basisPos k a b hd
    exact ⟨q, hq, fun m => by rw [hz m]; exact heval _⟩

/-- Pompeiu's Theorem in terms of `k` (Application, p. 238 of Angelesco 1923):
given `y''' - k y' = 0`, step `lam0 : ℝ`, and non-collinear initial points `z 0, z 1, z 2`
extending via the shift recurrence `SatisfiesRecurrence (shiftPoly (pompeiuRoots k) lam0) z`:
- if `k < 0`, `pompeiuMu k lam0 ≠ -1`, and `pompeiuMu k lam0 ≠ 3` (equivalently
  `lam0 * √(-k) ∉ π ℤ`), all `z m` lie on a nondegenerate real ellipse;
- if `k = 0`, all `z m` lie on a nondegenerate parabola;
- if `0 < k` and `lam0 ≠ 0`, all `z m` lie on a nondegenerate hyperbola. -/
public theorem pompeiu_curve_of_k (k lam0 : ℝ) (z : ℕ → ℂ)
    (hnc : NonCollinear (z 0) (z 1) (z 2))
    (hrec : SatisfiesRecurrence (shiftPoly (pompeiuRoots k) lam0) z) :
    (k < 0 → pompeiuMu k lam0 ≠ -1 → pompeiuMu k lam0 ≠ 3 →
      ∃ q : Conic, q.IsEllipse ∧ ∀ m : ℕ, q.eval (z m).re (z m).im = 0) ∧
    (k = 0 → ∃ q : Conic, q.IsParabola ∧ ∀ m : ℕ, q.eval (z m).re (z m).im = 0) ∧
    (0 < k → lam0 ≠ 0 → ∃ q : Conic, q.IsHyperbola ∧ ∀ m : ℕ, q.eval (z m).re (z m).im = 0) := by
  have hrec_mu :
      ∀ p : ℕ, z (p + 3) - z p = (pompeiuMu k lam0 : ℂ) * (z (p + 2) - z (p + 1)) :=
    (pompeiu_shiftPoly_eq k lam0).2 z |>.mp hrec
  refine ⟨?_, ?_, ?_⟩
  · intro hk hne1 hne3
    have hcos_neg := Real.neg_one_le_cos (lam0 * Real.sqrt (-k))
    have hcos_pos := Real.cos_le_one (lam0 * Real.sqrt (-k))
    have hmu := pompeiu_mu_neg (lam0 := lam0) hk
    have hlo : -1 < pompeiuMu k lam0 := lt_of_le_of_ne (by linarith) hne1.symm
    have hhi : pompeiuMu k lam0 < 3 := lt_of_le_of_ne (by linarith) hne3
    exact (pompeiu_theorem (pompeiuMu k lam0) z hlo hnc hrec_mu).1 hhi
  · intro hk0
    have hmu0 : pompeiuMu k lam0 = 3 := by rw [hk0, pompeiu_mu_zero]
    rw [hmu0] at hrec_mu
    exact (pompeiu_theorem 3 z (by norm_num) hnc hrec_mu).2.1 rfl
  · intro hk hlam
    have hgt : 3 < pompeiuMu k lam0 := (pompeiu_mu_pos hk hlam).2
    exact (pompeiu_theorem (pompeiuMu k lam0) z (by linarith) hnc hrec_mu).2.2 hgt

/-- Concrete recurrence sequence generator for Pompeiu's relation (7) from three initial points. -/
@[expose] def pompeiuSeq (μ : ℝ) (z0 z1 z2 : ℂ) : ℕ → ℂ
  | 0 => z0
  | 1 => z1
  | 2 => z2
  | p + 3 => pompeiuSeq μ z0 z1 z2 p +
      (μ : ℂ) * (pompeiuSeq μ z0 z1 z2 (p + 2) - pompeiuSeq μ z0 z1 z2 (p + 1))

/-- Non-vacuity witness: the three regimes of Pompeiu's Theorem (`μ = 1 < 3`, `μ = 3`, `μ = 4 > 3`)
are all nontrivially realized on the non-collinear initial points `(0, 1, i)`. -/
public theorem non_vacuity_pompeiu_examples :
    (∃ q : Conic, q.IsEllipse ∧
      ∀ m : ℕ, q.eval (pompeiuSeq 1 0 1 I m).re (pompeiuSeq 1 0 1 I m).im = 0) ∧
    (∃ q : Conic, q.IsParabola ∧
      ∀ m : ℕ, q.eval (pompeiuSeq 3 0 1 I m).re (pompeiuSeq 3 0 1 I m).im = 0) ∧
    (∃ q : Conic, q.IsHyperbola ∧
      ∀ m : ℕ, q.eval (pompeiuSeq 4 0 1 I m).re (pompeiuSeq 4 0 1 I m).im = 0) := by
  have hnc : ∀ μ : ℝ, NonCollinear (pompeiuSeq μ 0 1 I 0)
      (pompeiuSeq μ 0 1 I 1) (pompeiuSeq μ 0 1 I 2) := by
    intro μ
    simp [NonCollinear, pompeiuSeq]
  have hrec : ∀ μ : ℝ, ∀ p : ℕ,
      pompeiuSeq μ 0 1 I (p + 3) - pompeiuSeq μ 0 1 I p =
        (μ : ℂ) * (pompeiuSeq μ 0 1 I (p + 2) - pompeiuSeq μ 0 1 I (p + 1)) := by
    intro μ p
    simp [pompeiuSeq]
  refine ⟨?_, ?_, ?_⟩
  · exact (pompeiu_theorem 1 (pompeiuSeq 1 0 1 I) (by norm_num) (hnc 1) (hrec 1)).1 (by norm_num)
  · exact (pompeiu_theorem 3 (pompeiuSeq 3 0 1 I) (by norm_num) (hnc 3) (hrec 3)).2.1 rfl
  · exact (pompeiu_theorem 4 (pompeiuSeq 4 0 1 I) (by norm_num) (hnc 4) (hrec 4)).2.2 (by norm_num)

end Papers.angelesco_courbes_ensembles_discrets_1923
