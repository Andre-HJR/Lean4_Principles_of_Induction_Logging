/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Complex amplitudes, in-phase/quadrature components, amplitude and phase

This file formalizes the elementary complex-amplitude algebra of Section 1.6
of Kaufman & Dashevsky, *Principles of Induction Logging*
(Eqs. 1.262–1.265, 1.288–1.291, 1.300):

* `inPhase z = Re z`, `quadrature z = Im z`;
* Euler's formula `e^{iθ} = cos θ + i sin θ`;
* the decomposition `z = inPhase z + i · quadrature z`;
* the polar form `z = A (cos φ + i sin φ)` with `A = ‖z‖`, `φ = arg z`;
* `A² = (inPhase z)² + (quadrature z)²`.
-/

import Chapter1.Basic

noncomputable section
open scoped Real
open Complex

namespace Chapter1

/-- In-phase component `In M = Re M` (Eq. 1.288). -/
def inPhase (z : ℂ) : ℝ := z.re

/-- Quadrature component `Q M = Im M` (Eq. 1.288). -/
def quadrature (z : ℂ) : ℝ := z.im

/-- **Eq. (1.288):** a complex amplitude is the sum of its real (in-phase)
part and `i` times its imaginary (quadrature) part. -/
theorem complex_eq_inPhase_add_quadrature (z : ℂ) :
    z = (inPhase z : ℂ) + (quadrature z : ℂ) * Complex.I :=
  (Complex.re_add_im z).symm

/-- **Euler's formula** (Eq. 1.263). -/
theorem euler_formula (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I)
      = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I :=
  Complex.exp_ofReal_mul_I θ

/-- The real and imaginary parts of `e^{iθ}`. -/
theorem exp_mul_I_re (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
  rw [euler_formula]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem exp_mul_I_im (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
  rw [euler_formula]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- **Amplitude and phase** (Eq. 1.300): every complex amplitude `z` is
`‖z‖ (cos (arg z) + i sin (arg z))`. -/
theorem complex_eq_norm_mul_exp_arg (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp (((Complex.arg z : ℝ) : ℂ) * Complex.I) := by
  rw [euler_formula, Complex.ofReal_cos, Complex.ofReal_sin]
  exact (Complex.norm_mul_cos_add_sin_mul_I z).symm

/-- In-phase component from amplitude and phase. -/
theorem inPhase_eq_norm_mul_cos (z : ℂ) :
    inPhase z = ‖z‖ * Real.cos (Complex.arg z) :=
  (Complex.norm_mul_cos_arg z).symm

/-- Quadrature component from amplitude and phase. -/
theorem quadrature_eq_norm_mul_sin (z : ℂ) :
    quadrature z = ‖z‖ * Real.sin (Complex.arg z) :=
  (Complex.norm_mul_sin_arg z).symm

/-- **Eq. (1.288):** squared amplitude equals the sum of the squares of the
in-phase and quadrature components. -/
theorem norm_sq_eq_inPhase_sq_add_quadrature_sq (z : ℂ) :
    ‖z‖ ^ 2 = (inPhase z) ^ 2 + (quadrature z) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [inPhase, quadrature]
  ring

/-- `M₀ cos φ + i M₀ sin φ` has in-phase component `M₀ cos φ` and quadrature
component `M₀ sin φ` (Eq. 1.288). -/
theorem inPhase_phase_form (M₀ φ : ℝ) :
    inPhase ((M₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) = M₀ * Real.cos φ := by
  rw [euler_formula]
  simp [inPhase, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem quadrature_phase_form (M₀ φ : ℝ) :
    quadrature ((M₀ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) = M₀ * Real.sin φ := by
  rw [euler_formula]
  simp [quadrature, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

end Chapter1
