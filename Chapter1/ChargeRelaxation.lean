/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Relaxation of volume and surface charges in a conducting medium

This file formalizes Section 1.3 of Kaufman & Dashevsky, *Principles of
Induction Logging* (Eqs. 1.148–1.169):

* `volume_charge_ode_time` — the differential equation
  `∂ρ/∂t = -(σ/ε₀) ρ - ∇σ · E` (Eq. 1.148);
* `volume_charge_decay` — in a uniform medium charges decay exponentially
  with time constant `τ₀ = ε₀/σ` (Eqs. 1.150, 1.151);
* `volume_charge_general_solution` — the general solution for a non-uniform
  medium (Eqs. 1.155, 1.156);
* `quasistationary_volume_charge` — neglecting `∂ρ/∂t` reproduces the static
  formula `ρ = -ε₀ (∇σ · E)/σ` (Eq. 1.162);
* `surface_charge_ode` and `surface_charge_decay` — the surface-charge
  relaxation equation and its quasistationary limit (Eqs. 1.166–1.169).
-/

import Chapter1.ODE
import Chapter1.Maxwell

noncomputable section
open scoped Real Interval Topology InnerProductSpace
open MeasureTheory intervalIntegral InnerProductSpace

namespace Chapter1

/-! ## Volume charge -/

/-- **Eq. (1.148):** the differential equation for the volume charge density
in a conductor. -/
theorem volume_charge_ode_time {σ : E3 → ℝ} {ρ : ℝ → E3 → ℝ} {E : ℝ → E3 → E3}
    {t : ℝ} {x : E3} (hσ : DifferentiableAt ℝ σ x) (hE : DifferentiableAt ℝ (E t) x)
    (hcons : timeDeriv ρ t x + div (fun y => σ y • E t y) x = 0)
    (hgauss : div (E t) x = ρ t x / eps0) :
    timeDeriv ρ t x = - (σ x / eps0) * ρ t x - inner ℝ (gradient σ x) (E t x) := by
  have h := div_smul hσ hE
  rw [h, hgauss] at hcons
  have heps : eps0 ≠ 0 := eps0_ne_zero
  field_simp [heps] at hcons ⊢
  ring_nf at hcons ⊢
  linarith

/-- The relaxation time `τ₀ = ε₀/σ = ρ_res ε₀` (Eq. 1.151). -/
noncomputable def relaxationTime (σ : ℝ) : ℝ := eps0 / σ

lemma relaxationTime_pos {σ : ℝ} (hσ : 0 < σ) : 0 < relaxationTime σ :=
  div_pos eps0_pos hσ

lemma relaxationTime_ne_zero {σ : ℝ} (hσ : 0 < σ) : relaxationTime σ ≠ 0 :=
  (relaxationTime_pos hσ).ne'

/-- In a uniform medium the volume charge satisfies `ρ' = -ρ/τ₀`. -/
theorem uniform_charge_ode {σ : E3 → ℝ} {ρ : ℝ → E3 → ℝ} {E : ℝ → E3 → E3}
    {t : ℝ} {x : E3} (hσ : DifferentiableAt ℝ σ x) (hE : DifferentiableAt ℝ (E t) x)
    (hσ0 : σ x ≠ 0)
    (hgrad : gradient σ x = 0)
    (hcons : timeDeriv ρ t x + div (fun y => σ y • E t y) x = 0)
    (hgauss : div (E t) x = ρ t x / eps0) :
    timeDeriv ρ t x = - (1 / relaxationTime (σ x)) * ρ t x := by
  have h := volume_charge_ode_time hσ hE hcons hgauss
  rw [hgrad] at h
  simp only [inner_zero_left, sub_zero] at h
  rw [h]
  unfold relaxationTime
  field_simp [hσ0]

/-- **Eqs. (1.150), (1.151):** in a uniform conductor a charge density decays
exponentially, `ρ(t) = ρ₀ e^{-t/τ₀}`. -/
theorem volume_charge_decay {σ₀ ρ₀ : ℝ} {ρ : ℝ → E3 → ℝ} {x : E3}
    (hσ₀ : 0 < σ₀)
    (hode : ∀ t, HasDerivAt (fun s => ρ s x)
      (-(1 / relaxationTime σ₀) * ρ t x) t)
    (h0 : ρ 0 x = ρ₀) :
    ∀ t, ρ t x = ρ₀ * Real.exp (-(1 / relaxationTime σ₀) * t) :=
  eq_exp_of_relaxation hode ρ₀ h0

/-- **Eqs. (1.155), (1.156):** the general solution of the volume-charge
equation in a non-uniform conductor. -/
theorem volume_charge_general_solution {σ : E3 → ℝ} {ρ : ℝ → E3 → ℝ}
    {E : ℝ → E3 → E3} {x : E3} (hτ : relaxationTime (σ x) ≠ 0)
    (hf : Continuous (fun s => inner ℝ (gradient σ x) (E s x)))
    (hode : ∀ t, HasDerivAt (fun s => ρ s x)
      (- inner ℝ (gradient σ x) (E t x) - ρ t x / relaxationTime (σ x)) t)
    (ρ₀ : ℝ) (h0 : ρ 0 x = ρ₀) :
    ∀ t, ρ t x = ρ₀ * Real.exp (-t / relaxationTime (σ x))
      + Real.exp (-t / relaxationTime (σ x)) *
          ∫ s in (0 : ℝ)..t, Real.exp (s / relaxationTime (σ x)) *
            (- inner ℝ (gradient σ x) (E s x)) := by
  have hf' : Continuous (fun s => - inner ℝ (gradient σ x) (E s x)) := hf.neg
  have h := eq_linOdeSol hτ hf' hode ρ₀ h0
  intro t
  simpa [linOdeSol] using h t

/-- **Eq. (1.162):** when the time derivative of the charge density is
negligible (quasistationary approximation), the volume charge is
`ρ = -ε₀ (∇σ · E)/σ`. -/
theorem quasistationary_volume_charge {σ : E3 → ℝ} {ρ : ℝ → E3 → ℝ}
    {E : ℝ → E3 → E3} {t : ℝ} {x : E3}
    (hσ : DifferentiableAt ℝ σ x) (hE : DifferentiableAt ℝ (E t) x)
    (hσ0 : σ x ≠ 0)
    (hcons : timeDeriv ρ t x + div (fun y => σ y • E t y) x = 0)
    (hgauss : div (E t) x = ρ t x / eps0)
    (hqs : timeDeriv ρ t x = 0) :
    ρ t x = - eps0 * inner ℝ (gradient σ x) (E t x) / σ x := by
  have h := volume_charge_ode_time hσ hE hcons hgauss
  rw [hqs] at h
  have heps : eps0 ≠ 0 := eps0_ne_zero
  field_simp [hσ0, heps] at h
  field_simp [hσ0]
  ring_nf at h ⊢
  linarith

/-! ## Surface charge -/

/-- The relaxation time of a surface charge at an interface,
`τ₀ₛ = 2 ε₀ / (σ₁ + σ₂) = ε₀/σ_av` (Eq. 1.167). -/
noncomputable def surfaceRelaxationTime (σ₁ σ₂ : ℝ) : ℝ :=
  2 * eps0 / (σ₁ + σ₂)

/-- **Eq. (1.166), algebraic content:** with the normal fields
`E₁ = E_av - Σ/(2ε₀)`, `E₂ = E_av + Σ/(2ε₀)`, the jump condition
`∂Σ/∂t = -(σ₂E₂ - σ₁E₁)` is equivalent to
`∂Σ/∂t = (σ₁ - σ₂) E_av - Σ/τ₀ₛ`. -/
theorem surface_charge_ode_algebra {σ₁ σ₂ Eav S : ℝ}
    (h : (σ₁ + σ₂) ≠ 0) :
    - (σ₂ * (Eav + S / (2 * eps0)) - σ₁ * (Eav - S / (2 * eps0)))
      = (σ₁ - σ₂) * Eav - S / surfaceRelaxationTime σ₁ σ₂ := by
  unfold surfaceRelaxationTime
  have heps : eps0 ≠ 0 := eps0_ne_zero
  field_simp [h, heps]
  ring

/-- Surface charges in a uniform interface decay exponentially with time
constant `τ₀ₛ` (Eq. 1.168). -/
theorem surface_charge_decay {τ₀ₛ S₀ : ℝ} {S : ℝ → ℝ} (hτ : τ₀ₛ ≠ 0)
    (hode : ∀ t, HasDerivAt S (-(1 / τ₀ₛ) * S t) t) (h0 : S 0 = S₀) :
    ∀ t, S t = S₀ * Real.exp (-(1 / τ₀ₛ) * t) :=
  eq_exp_of_relaxation hode S₀ h0

/-- **Eq. (1.169):** in the quasistationary approximation the surface charge
is tied to the instantaneous average normal field,
`Σ = τ₀ₛ (σ₁ - σ₂) E_av = 2 ε₀ (σ₁ - σ₂)/(σ₁ + σ₂) E_av`. -/
theorem quasistationary_surface_charge {σ₁ σ₂ Eav : ℝ} (h : σ₁ + σ₂ ≠ 0) :
    2 * eps0 * ((σ₁ - σ₂) / (σ₁ + σ₂)) * Eav
      = surfaceRelaxationTime σ₁ σ₂ * (σ₁ - σ₂) * Eav := by
  unfold surfaceRelaxationTime
  field_simp [h]

end Chapter1
