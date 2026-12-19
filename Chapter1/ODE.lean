/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Elementary linear ODEs of Chapter 1

Chapter 1 derives first-order linear differential equations for

* volume charge relaxation (Eqs. 1.148–1.158),
* surface charge relaxation (Eqs. 1.166–1.169),
* the current induced in a thin conducting ring (Eqs. 1.215–1.238).

This file proves the two elementary facts used in all three cases:

* `eq_exp_mul_of_hasDerivAt` — uniqueness for the homogeneous equation
  `y' = -a y`;
* `linear_ode_unique` and `hasDerivAt_linOdeSol` — uniqueness and the explicit
  solution `y(t) = y₀ e^{-t/τ} + e^{-t/τ} ∫₀ᵗ e^{s/τ} f(s) ds` of
  `y' + y/τ = f`.
-/

import Chapter1.Basic

noncomputable section
open scoped Real Interval Topology
open MeasureTheory intervalIntegral

namespace Chapter1

/-! ## The homogeneous equation `y' = -a y` -/

/-- The function `t ↦ y₀ exp(-a t)` solves `y' = -a y`. -/
lemma hasDerivAt_exp_neg_mul (a y₀ t : ℝ) :
    HasDerivAt (fun s : ℝ => y₀ * Real.exp (-a * s))
      (-a * (y₀ * Real.exp (-a * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ => -a * s) (-a) t := by
    simpa using ((hasDerivAt_id t).const_mul (-a))
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-a * s))
      (Real.exp (-a * t) * (-a)) t :=
    (Real.hasDerivAt_exp (-a * t)).comp t hlin
  have h := hexp.const_mul y₀
  refine h.congr_deriv ?_
  ring

/-- **Uniqueness for `y' = -a y`:** a solution is determined by its value at
`t = 0`. -/
theorem eq_exp_mul_of_hasDerivAt {y : ℝ → ℝ} {a y₀ : ℝ}
    (hy : ∀ t, HasDerivAt y (-a * y t) t) (h0 : y 0 = y₀) :
    ∀ t, y t = y₀ * Real.exp (-a * t) := by
  let g : ℝ → ℝ := fun t => y t * Real.exp (a * t)
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => a * s) a t := by
      simpa using ((hasDerivAt_id t).const_mul a)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (a * s))
        (Real.exp (a * t) * a) t :=
      (Real.hasDerivAt_exp (a * t)).comp t hlin
    have h := (hy t).mul hexp
    have heq : (-a * y t) * Real.exp (a * t) + y t * (Real.exp (a * t) * a) = 0 := by
      ring
    rw [heq] at h
    exact h
  have hconst : ∀ t, g t = g 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
      (fun t => (hg t).deriv) t 0
  intro t
  have hgt : y t * Real.exp (a * t) = y₀ := by
    have ht : g t = g 0 := hconst t
    dsimp [g] at ht
    have hg0 : y 0 * Real.exp (a * 0) = y₀ := by simpa using h0
    rwa [hg0] at ht
  have hexp : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
    rw [← Real.exp_add]
    have h : a * t + -a * t = 0 := by ring
    rw [h, Real.exp_zero]
  calc
    y t = y t * Real.exp (a * t) * Real.exp (-a * t) := by
      rw [mul_assoc, hexp, mul_one]
    _ = y₀ * Real.exp (-a * t) := by rw [hgt]

/-! ## The inhomogeneous equation `y' + y/τ = f` -/

/-- The explicit solution of `y' + y/τ = f` with `y(0) = y₀`. -/
noncomputable def linOdeSol (τ y₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  y₀ * Real.exp (-t / τ) + Real.exp (-t / τ) * ∫ s in (0 : ℝ)..t,
    Real.exp (s / τ) * f s

/-- The candidate `linOdeSol` satisfies `y' = f - y/τ`. -/
lemma hasDerivAt_linOdeSol {τ : ℝ} (hτ : τ ≠ 0) {f : ℝ → ℝ} (hf : Continuous f)
    (y₀ t : ℝ) :
    HasDerivAt (linOdeSol τ y₀ f)
      (f t - linOdeSol τ y₀ f t / τ) t := by
  have h1 : HasDerivAt (fun s : ℝ => y₀ * Real.exp (-s / τ))
      (y₀ * (Real.exp (-t / τ) * (-(1 / τ)))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -s / τ) (-(1 / τ)) t := by
      have h := ((hasDerivAt_id t).neg).div_const τ
      have heq : (-1 : ℝ) / τ = -(1 / τ) := by ring
      rwa [heq] at h
    exact ((Real.hasDerivAt_exp (-t / τ)).comp t hlin).const_mul y₀
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s / τ))
      (Real.exp (-t / τ) * (-(1 / τ))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -s / τ) (-(1 / τ)) t := by
      have h := ((hasDerivAt_id t).neg).div_const τ
      have heq : (-1 : ℝ) / τ = -(1 / τ) := by ring
      rwa [heq] at h
    exact (Real.hasDerivAt_exp (-t / τ)).comp t hlin
  have hcont : Continuous (fun s : ℝ => Real.exp (s / τ) * f s) :=
    (Real.continuous_exp.comp (continuous_id.div_const τ)).mul hf
  have hJ : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, Real.exp (s / τ) * f s)
      (Real.exp (t / τ) * f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have h3 := h2.mul hJ
  have hsum := h1.add h3
  unfold linOdeSol
  refine hsum.congr_deriv ?_
  have hmul : Real.exp (-t / τ) * (Real.exp (t / τ) * f t) = f t := by
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : -t / τ + t / τ = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rw [hmul]
  ring

/-- **Uniqueness for `y' + y/τ = f`:** two solutions with the same initial
value coincide. -/
theorem linear_ode_unique {τ : ℝ} (hτ : τ ≠ 0) {y₁ y₂ f : ℝ → ℝ}
    (h₁ : ∀ t, HasDerivAt y₁ (f t - y₁ t / τ) t)
    (h₂ : ∀ t, HasDerivAt y₂ (f t - y₂ t / τ) t)
    (h0 : y₁ 0 = y₂ 0) : ∀ t, y₁ t = y₂ t := by
  have hd : ∀ t, HasDerivAt (fun s => y₁ s - y₂ s)
      (-(1 / τ) * (y₁ t - y₂ t)) t := by
    intro t
    have h := (h₁ t).sub (h₂ t)
    have heq : (f t - y₁ t / τ) - (f t - y₂ t / τ) = -(1 / τ) * (y₁ t - y₂ t) := by
      field_simp [hτ]
      ring
    rwa [heq] at h
  have hsol := eq_exp_mul_of_hasDerivAt (y₀ := 0) hd (by simp [h0])
  intro t
  have ht : y₁ t - y₂ t = 0 := by simpa using hsol t
  exact sub_eq_zero.mp ht

/-- **General solution of `y' + y/τ = f`:** every solution with initial value
`y₀` is given by `linOdeSol`. -/
theorem eq_linOdeSol {τ : ℝ} (hτ : τ ≠ 0) {f y : ℝ → ℝ} (hf : Continuous f)
    (hy : ∀ t, HasDerivAt y (f t - y t / τ) t) (y₀ : ℝ) (h0 : y 0 = y₀) :
    ∀ t, y t = linOdeSol τ y₀ f t := by
  have h0' : y 0 = linOdeSol τ y₀ f 0 := by
    simp [h0, linOdeSol]
  exact linear_ode_unique hτ hy (fun t => hasDerivAt_linOdeSol hτ hf y₀ t) h0'

/-- **Homogeneous decay (Eqs. 1.150, 1.151, 1.158, 1.168):** if
`y' = -y/τ` and `y(0) = y₀`, then `y(t) = y₀ e^{-t/τ}`. -/
theorem eq_exp_of_relaxation {τ : ℝ} {y : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (-(1 / τ) * y t) t) (y₀ : ℝ) (h0 : y 0 = y₀) :
    ∀ t, y t = y₀ * Real.exp (-(1 / τ) * t) :=
  eq_exp_mul_of_hasDerivAt hy h0

end Chapter1
