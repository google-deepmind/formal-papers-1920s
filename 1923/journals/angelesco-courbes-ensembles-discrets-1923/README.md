# Détermination de certaines courbes par des ensembles discrets de points

> This formalization is of the published version of the paper (DOI `10.24033/bsmf.1038`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of A. Angelesco, *Détermination de certaines courbes par des ensembles discrets de points*, Bulletin de la Société Mathématique de France, tome 51 (1923), p. 236–238.

## Main Results

- `ode_implies_shift_recurrence` — Differential-to-shift recurrence identity (Equations (1)–(3), `main.tex:38-93`, pp. 236–237)
- `shift_coeffs_unique_of_distinct_exp` — Uniqueness of the shift coefficients `C_1, ..., C_n` from the exponential linear system (`main.tex:60-93`, p. 237)
- `real_ode_shiftPoly_real_coeffs` — Reality of the shift-recurrence coefficients for real constant-coefficient ODEs (`main.tex:48-93`, pp. 236–237)
- `real_basis_solves_ode` — Real particular solutions `t^m e^{α t} cos(β t)` and `t^m e^{α t} sin(β t)` of Equation (1) (`main.tex:99-100`, p. 237)
- `recurrence_points_on_curve` — Every recurrence point `z_m` lies on the interpolating parametric curve (Equations (4)–(6), `main.tex:99-141`, pp. 237–238)
- `exists_unique_curve_of_det_ne_zero` — Existence and uniqueness of the interpolating curve (Equations (4)–(6), `main.tex:99-141`, pp. 237–238)
- `pompeiu_shiftPoly_eq` — Shift polynomial and recurrence for `y''' - k y' = 0` (`main.tex:143-151`, p. 238)
- `pompeiu_ratio_eq` — Ratio form of Equation (7) (`main.tex:152-158`, p. 238)
- `pompeiu_theorem` — Pompeiu's conic classification in terms of `μ` (`main.tex:159-164`, p. 238)
- `pompeiu_curve_of_k` — Pompeiu's conic classification in terms of `k` (`main.tex:159-164`, p. 238)
- `non_vacuity_pompeiu_examples` — Non-vacuity witness realizing all three conic regimes (`μ = 1, 3, 4`) on `(0, 1, i)`

## Formalization Notes

Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.

- **Characteristic polynomial normalization (`main.tex:38-52`, pp. 236–237):** Equation (1) is normalized by dividing by the nonzero leading coefficient `A_0`, representing the differential operator via the monic characteristic polynomial `charPoly r = ∏ i, (X - C (r i))` acting on smooth (`ContDiff ℝ ⊤`) functions.
- **Distinct exponentials in the linear system (`main.tex:60-93`, p. 237):** `ode_implies_shift_recurrence` holds unconditionally for arbitrary (distinct or repeated) roots `r : Fin n → ℂ`. In `shift_coeffs_unique_of_distinct_exp`, uniqueness of the shift polynomial from the linear system `e^{n λ r_i} + C_1 e^{(n-1) λ r_i} + ... + C_n = 0` assumes `Function.Injective (fun i => Complex.exp ((lam : ℂ) * r i))`, which is the exact condition for invertibility of the Vandermonde system (distinctness of `r_i` alone does not prevent `e^{λ r_i} = e^{λ r_j}` when `λ = 0` or `λ (r_i - r_j) ∈ 2 π i ℤ`).
- **Invertibility of the interpolation system (`main.tex:99-108`, p. 237):** `exists_unique_curve_of_det_ne_zero` makes explicit the non-singularity hypothesis `(evalMatrix u t0 lam0).det ≠ 0` required for Equations (4) to uniquely determine `a_1, ..., a_n` and `b_1, ..., b_n` (for example, `λ_0 = 0` yields a singular matrix whenever `n ≥ 2`).
- **Domain and non-degeneracy hypotheses in Pompeiu's theorem (`main.tex:143-164`, p. 238):**
  - `pompeiu_ratio_eq` guards division in Equation (7) by `z (p + 2) ≠ z (p + 1)`.
  - `pompeiu_theorem` assumes `NonCollinear (z 0) (z 1) (z 2)` (collinear initial points remain on a single line, a degenerate conic) and `-1 < μ`. For real `k, λ`, the parameter `μ = 1 + e^{λ √k} + e^{-λ √k}` satisfies `μ ≥ -1` (since `μ = 1 + 2 cos(λ √(-k)) ∈ [-1, 3]` for `k < 0`, `μ = 3` for `k = 0`, and `μ ≥ 3` for `k > 0`). At the boundary `μ = -1` (where `λ √(-k) ∈ (2 ℤ + 1) π`), the characteristic polynomial `v^3 + v^2 - v - 1 = (v - 1)(v + 1)^2` has a repeated root `-1`, and `z_m` alternates along two parallel lines rather than lying on an ellipse; `pompeiu_curve_of_k` similarly requires `pompeiuMu k lam0 ∉ {-1, 3}` for `k < 0` and `lam0 ≠ 0` for `k > 0`.
  - `Conic.IsEllipse` requires `q.disc < 0 ∧ q.det3 ≠ 0 ∧ (q.A + q.C) * q.det3 < 0`, ensuring the conic is a genuine real nondegenerate ellipse rather than an empty/imaginary ellipse such as `x^2 + y^2 + 1 = 0`.
