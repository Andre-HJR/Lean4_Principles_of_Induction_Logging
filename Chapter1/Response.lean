/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Duhamel's integral (Section 1.6, Eqs. 1.317–1.320)

For a linear time-invariant medium, the transient response to an arbitrary
primary field `H0` is the Duhamel convolution of `H0'` with the unit-step
response `A`:

`H(t) = ∫₀ᵗ H0'(τ) A(t - τ) dτ`   (Eq. 1.317).

This file defines `duhamelIntegral` and proves the integration-by-parts form
(Eq. 1.318).
-/

import Chapter1.ODE

noncomputable section
open scoped Real Interval Topology
open MeasureTheory intervalIntegral

namespace Chapter1

/-- **Eq. (1.317):** Duhamel's integral of a primary field `H0` with unit-step
response `A`. -/
noncomputable def duhamelIntegral (H0 A : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, deriv H0 τ * A (t - τ)

/-- **Eq. (1.318):** the second form of Duhamel's integral, obtained by
integration by parts. -/
theorem duhamel_integration_by_parts {H0 A : ℝ → ℝ} {t : ℝ}
    (hH : ∀ τ, HasDerivAt H0 (deriv H0 τ) τ) (hHc : Continuous (deriv H0))
    (hA : ∀ τ, HasDerivAt A (deriv A τ) τ) (hAc : Continuous (deriv A)) :
    duhamelIntegral H0 A t
      = H0 t * A 0 - H0 0 * A t
        + ∫ τ in (0 : ℝ)..t, H0 τ * deriv A (t - τ) := by
  let v : ℝ → ℝ := A ∘ fun τ => t - τ
  let v' : ℝ → ℝ := fun τ => -deriv A (t - τ)
  have hv_deriv : ∀ τ, HasDerivAt v (v' τ) τ := by
    intro τ
    have hneg : HasDerivAt (fun u : ℝ => -u) (-1) τ := hasDerivAt_neg' τ
    have hsub : HasDerivAt (fun s : ℝ => t - s) (-1) τ := by
      simpa [sub_eq_add_neg] using hneg.const_add t
    have h := (hA (t - τ)).comp τ hsub
    refine h.congr_deriv ?_
    dsimp [v']
    ring
  have hHdiff : Differentiable ℝ H0 := fun τ => (hH τ).differentiableAt
  have hHcont : Continuous H0 := hHdiff.continuous
  have hAdiff : Differentiable ℝ A := fun τ => (hA τ).differentiableAt
  have hAcont : Continuous A := hAdiff.continuous
  have hsub_cont : Continuous (fun τ : ℝ => t - τ) :=
    continuous_const.sub continuous_id
  have hv_cont : Continuous v := hAcont.comp hsub_cont
  have hv'cont : Continuous v' := (hAc.comp hsub_cont).neg
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := t)
    hHcont.continuousOn hv_cont.continuousOn
    (fun τ _ => hH τ)
    (fun τ _ => hv_deriv τ)
    (hHc.intervalIntegrable 0 t)
    (hv'cont.intervalIntegrable 0 t)
  have hcongr : (∫ x in (0 : ℝ)..t, H0 x * v' x)
      = - ∫ x in (0 : ℝ)..t, H0 x * deriv A (t - x) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    simp [v', mul_neg]
  rw [hcongr] at hparts
  have hvt : v t = A 0 := by simp [v]
  have hv0 : v 0 = A t := by simp [v]
  rw [hvt, hv0] at hparts
  simp [v] at hparts
  unfold duhamelIntegral
  linarith

end Chapter1
