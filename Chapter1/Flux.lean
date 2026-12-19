/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Gauss's flux law for a point charge: the sphere computation

This file formalizes the model computation behind Eq. (1.31) of Kaufman &
Dashevsky, *Principles of Induction Logging*: the electric flux of a point
charge through a sphere centred at the charge.

The sphere of radius `R` centred at `q` is parametrised by spherical angles
`(θ, φ)`. For a point charge `e` at its centre,

* the flux density integrated over the sphere is
  `∫₀^π ∫₀^{2π} E(x(θ,φ)) · n(θ,φ) R² sin θ dφ dθ`;
* `E(x) · n · R² sin θ = k e sin θ`;
* `∫₀^π sin θ dθ = 2`, hence the total flux is `4π k e = e/ε₀`.
-/

import Chapter1.Electrostatics

noncomputable section
open scoped Real InnerProductSpace
open MeasureTheory intervalIntegral InnerProductSpace

namespace Chapter1

/-! ## Spherical parametrisation -/

/-- The radial unit vector `n(θ, φ)`. -/
noncomputable def sphereNormal (θ φ : ℝ) : E3 :=
  WithLp.toLp 2 ![
    Real.sin θ * Real.cos φ,
    Real.sin θ * Real.sin φ,
    Real.cos θ]

/-- Point of the sphere of radius `R` centred at `q`. -/
noncomputable def spherePoint (q : E3) (R θ φ : ℝ) : E3 :=
  q + R • sphereNormal θ φ

/-- The oriented area element `n R² sin θ` of the sphere. -/
noncomputable def sphereAreaVector (R θ φ : ℝ) : E3 :=
  (R ^ 2 * Real.sin θ) • sphereNormal θ φ

lemma sphereNormal_norm_sq (θ φ : ℝ) : ‖sphereNormal θ φ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [sphereNormal, PiLp.toLp_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring_nf
  have hθ := Real.sin_sq_add_cos_sq θ
  have hφ := Real.sin_sq_add_cos_sq φ
  linear_combination (Real.sin θ ^ 2) * hφ + hθ

lemma sphereNormal_norm (θ φ : ℝ) : ‖sphereNormal θ φ‖ = 1 := by
  have h := sphereNormal_norm_sq θ φ
  have hnon : 0 ≤ ‖sphereNormal θ φ‖ := norm_nonneg _
  have hfac : (‖sphereNormal θ φ‖ - 1) * (‖sphereNormal θ φ‖ + 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h1
  · linarith
  · linarith

lemma spherePoint_sub (q : E3) (R θ φ : ℝ) :
    spherePoint q R θ φ - q = R • sphereNormal θ φ := by
  unfold spherePoint
  abel

/-! ## Flux integrand -/

/-- The flux density of a field `E` through the sphere element at `(θ, φ)`. -/
noncomputable def sphereFluxIntegrand (E : E3 → E3) (q : E3) (R θ φ : ℝ) : ℝ :=
  inner ℝ (E (spherePoint q R θ φ)) (sphereAreaVector R θ φ)

/-- The total flux of `E` through the sphere of radius `R` centred at `q`. -/
noncomputable def sphereFlux (E : E3 → E3) (q : E3) (R : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    ∫ φ in (0 : ℝ)..(2 * Real.pi), sphereFluxIntegrand E q R θ φ

/-- On the sphere centred at the charge, the Coulomb field is purely radial
and has constant normal magnitude `k e / R²`. -/
lemma sphereFluxIntegrand_coulomb (q : E3) (e : ℝ) {R : ℝ} (hR : 0 < R) (θ φ : ℝ) :
    sphereFluxIntegrand (coulombField q e) q R θ φ
      = coulombK * e * Real.sin θ := by
  have hRne : R ≠ 0 := hR.ne'
  have hx : spherePoint q R θ φ - q = R • sphereNormal θ φ := spherePoint_sub q R θ φ
  have hdist : dist (spherePoint q R θ φ) q = R := by
    rw [dist_eq_norm, hx, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      sphereNormal_norm, mul_one]
  unfold sphereFluxIntegrand sphereAreaVector coulombField
  rw [hdist, hx, smul_smul]
  have hcoef : coulombK * e / R ^ 3 * R = coulombK * e / R ^ 2 := by
    field_simp [hRne]
  rw [hcoef]
  rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, sphereNormal_norm]
  simp only [starRingEnd_apply, star_trivial, one_pow, mul_one]
  field_simp [hRne]

/-! ## Integrating over the sphere -/

/-- `∫₀^π sin θ dθ = 2`. -/
lemma integral_sin_zero_pi : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ) = 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun y : ℝ => -Real.cos y) (Real.sin x) x := by
    intro x _
    have h := (Real.hasDerivAt_cos x).neg
    refine h.congr_deriv ?_
    simp
  have hint : IntervalIntegrable Real.sin volume (0 : ℝ) Real.pi :=
    Real.continuous_sin.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [Real.cos_pi, Real.cos_zero]
  norm_num

/-- **Eq. (1.31), sphere case:** the flux of the Coulomb field of a point
charge through a sphere centred at the charge is `e/ε₀`. -/
theorem sphereFlux_coulomb (q : E3) (e : ℝ) {R : ℝ} (hR : 0 < R) :
    sphereFlux (coulombField q e) q R = e / eps0 := by
  unfold sphereFlux
  have hstep : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          sphereFluxIntegrand (coulombField q e) q R θ φ)
        = 2 * Real.pi * (coulombK * e * Real.sin θ) := by
    intro θ
    simp_rw [fun φ => sphereFluxIntegrand_coulomb q e hR θ φ]
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
  simp_rw [hstep]
  have hpull : (∫ θ in (0 : ℝ)..Real.pi,
      2 * Real.pi * (coulombK * e * Real.sin θ))
      = 2 * Real.pi * (coulombK * e) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext θ
    ring
  rw [hpull, integral_sin_zero_pi]
  unfold coulombK
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heps : eps0 ≠ 0 := eps0_ne_zero
  field_simp [hpi, heps]
  ring

end Chapter1
