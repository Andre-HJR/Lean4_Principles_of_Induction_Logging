/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# The Coulomb field is minus the gradient of the Coulomb potential

This file proves Eq. (1.59) of Kaufman & Dashevsky, *Principles of Induction
Logging*, Chapter 1: away from the charge, the electrostatic field of a
point charge is the negative gradient of its potential,

`E(x) = -∇U(x)`,   `U(x) = e / (4 π ε₀ |x - q|)`.

The proof is a direct computation with the chain rule.  The key auxiliary
result is the derivative of `y ↦ ‖y - q‖⁻¹`:

`∇_x ‖x - q‖⁻¹ = - (x - q) / ‖x - q‖³`.
-/

import Chapter1.Basic

noncomputable section
open scoped Real Gradient
open MeasureTheory intervalIntegral InnerProductSpace

namespace Chapter1

/-! ## Derivative of the inverse distance -/

/-- `y ↦ ‖y - q‖⁻¹` has Fréchet derivative `-(x - q)/‖x - q‖³` at `x ≠ q`,
written as the continuous linear functional `v ↦ -⟪(x - q)/‖x - q‖³, v⟫`. -/
lemma hasFDerivAt_inv_norm_sub (q : E3) {x : E3} (hx : x ≠ q) :
    HasFDerivAt (fun y : E3 => (‖y - q‖)⁻¹)
      (toDual ℝ E3 (-((‖x - q‖ ^ 3)⁻¹ • (x - q)))) x := by
  have hx' : x - q ≠ 0 := sub_ne_zero.mpr hx
  have hR_ne : ‖x - q‖ ≠ 0 := norm_ne_zero_iff.mpr hx'
  have hsq_ne : ‖x - q‖ ^ 2 ≠ 0 := pow_ne_zero 2 hR_ne
  have h3_ne : ‖x - q‖ ^ 3 ≠ 0 := pow_ne_zero 3 hR_ne
  -- `y ↦ y - q` has derivative the identity
  have hsub : HasFDerivAt (fun y : E3 => y - q) (ContinuousLinearMap.id ℝ E3) x := by
    have hfun : (fun y : E3 => y - q) = id - (fun _ : E3 => q) := by
      funext y; simp
    have hder : (ContinuousLinearMap.id ℝ E3 - 0 : E3 →L[ℝ] E3) = ContinuousLinearMap.id ℝ E3 :=
      sub_zero _
    have h := (hasFDerivAt_id (x := x) (𝕜 := ℝ) (E := E3)).sub
      (hasFDerivAt_const (x := x) (c := q))
    rw [← hfun, hder] at h
    exact h
  -- `y ↦ ‖y - q‖²` has derivative `v ↦ 2 ⟪x - q, v⟫`
  have hsq : HasFDerivAt (fun y : E3 => ‖y - q‖ ^ 2)
      (2 • (innerSL ℝ (x - q)).comp (ContinuousLinearMap.id ℝ E3)) x := by
    simpa using hsub.norm_sq
  -- `t ↦ √t` at `‖x - q‖²`
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt t)
      (1 / (2 * Real.sqrt (‖x - q‖ ^ 2))) (‖x - q‖ ^ 2) :=
    Real.hasDerivAt_sqrt hsq_ne
  have hnorm : HasFDerivAt (fun y : E3 => Real.sqrt (‖y - q‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖x - q‖ ^ 2))) •
        (2 • (innerSL ℝ (x - q)).comp (ContinuousLinearMap.id ℝ E3))) x :=
    hsqrt.comp_hasFDerivAt x hsq
  -- simplify `√(‖x - q‖²)` to `‖x - q‖`
  have hsqrt_eq : Real.sqrt (‖x - q‖ ^ 2) = ‖x - q‖ := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hsqrt_y : (fun y : E3 => Real.sqrt (‖y - q‖ ^ 2)) = fun y : E3 => ‖y - q‖ := by
    funext y
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hsqrt_y] at hnorm
  rw [hsqrt_eq] at hnorm
  -- `t ↦ t⁻¹` at `‖x - q‖`
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(‖x - q‖ ^ 2)⁻¹) (‖x - q‖) :=
    hasDerivAt_inv hR_ne
  have hinvnorm : HasFDerivAt (fun y : E3 => (‖y - q‖)⁻¹)
      ((-(‖x - q‖ ^ 2)⁻¹) • ((1 / (2 * ‖x - q‖)) •
        (2 • (innerSL ℝ (x - q)).comp (ContinuousLinearMap.id ℝ E3)))) x :=
    hinv.comp_hasFDerivAt x hnorm
  -- identify the resulting functional with `-⟪(x - q)/‖x - q‖³, ·⟫`
  have hf' : ((-(‖x - q‖ ^ 2)⁻¹) • ((1 / (2 * ‖x - q‖)) •
        (2 • (innerSL ℝ (x - q)).comp (ContinuousLinearMap.id ℝ E3))))
      = toDual ℝ E3 (-((‖x - q‖ ^ 3)⁻¹ • (x - q))) := by
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, toDual_apply_apply, innerSL_apply_apply,
      smul_eq_mul, inner_smul_left, inner_neg_left, starRingEnd_apply, star_trivial]
    field_simp [hR_ne, hsq_ne, h3_ne, two_ne_zero]
    ring
  rw [hf'] at hinvnorm
  exact hinvnorm

/-! ## The gradient of the Coulomb potential -/

/-- **Eq. (1.59)**: away from the charge, the Coulomb field is minus the
gradient of the Coulomb potential. -/
theorem hasGradientAt_coulombPotential (q : E3) (e : ℝ) {x : E3} (hx : x ≠ q) :
    HasGradientAt (coulombPotential q e) (-(coulombField q e x)) x := by
  -- derivative of `y ↦ (‖y - q‖)⁻¹`, scaled by `coulombK * e`
  have hscale : HasFDerivAt (fun y : E3 => (coulombK * e) * (‖y - q‖)⁻¹)
      ((coulombK * e) • toDual ℝ E3 (-((‖x - q‖ ^ 3)⁻¹ • (x - q)))) x := by
    have h := (hasFDerivAt_inv_norm_sub q hx).const_smul (coulombK * e)
    have hfun : ((coulombK * e) • (fun y : E3 => (‖y - q‖)⁻¹))
        = fun y : E3 => (coulombK * e) * (‖y - q‖)⁻¹ := by
      funext y
      simp [smul_eq_mul]
    rw [hfun] at h
    exact h
  -- rewrite the function as the Coulomb potential
  have hcongr : HasFDerivAt (coulombPotential q e)
      ((coulombK * e) • toDual ℝ E3 (-((‖x - q‖ ^ 3)⁻¹ • (x - q)))) x := by
    refine hscale.congr_of_eventuallyEq ?_
    filter_upwards with y
    simp [coulombPotential, dist_eq_norm, div_eq_mul_inv]
  -- identify the scaled functional with `-E(x)`
  have hf' : (coulombK * e) • toDual ℝ E3 (-((‖x - q‖ ^ 3)⁻¹ • (x - q)))
      = toDual ℝ E3 (-(coulombField q e x)) := by
    ext v
    simp only [smul_apply, toDual_apply_apply, inner_neg_left,
      inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul, coulombField, dist_eq_norm,
      div_eq_mul_inv]
    ring
  rw [hf'] at hcongr
  simpa using hcongr.hasGradientAt

/-- **Eq. (1.59)**, gradient form: `E(x) = -∇U(x)` for `x ≠ q`. -/
theorem coulombField_eq_neg_gradient (q : E3) (e : ℝ) {x : E3} (hx : x ≠ q) :
    coulombField q e x = - gradient (coulombPotential q e) x := by
  have h := (hasGradientAt_coulombPotential q e hx).hasFDerivAt
  -- `fderiv = toDual (-E)` and `gradient = toDual.symm fderiv`
  have hg : gradient (coulombPotential q e) x = -(coulombField q e x) := by
    rw [gradient, h.fderiv]
    simp
  rw [hg, neg_neg]

end Chapter1
