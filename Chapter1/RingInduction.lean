/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Induction in a thin conducting ring

This file formalizes the circuit model of a thin conducting ring in an
alternating primary magnetic field (Section 1.4.4, Eqs. 1.206–1.239):

* `RingEquation R L ψ' I` — the induced-current equation
  `I' + I/τ₀ = -(1/L) ψ'`, `τ₀ = L/R` (Eq. 1.215);
* `ring_current_solution` — the general solution (Eq. 1.216);
* `rampCurrentMid` and `ramp_current_mid` — current during the linear ramp
  (Eqs. 1.220–1.223);
* `ring_current_decay` — free exponential decay (Eqs. 1.218–1.219);
* `acCosCoef`, `acSinCoef`, `ringCurrentAC` and
  `ringEquation_ringCurrentAC` — the sinusoidal steady state with its
  in-phase and quadrature decomposition (Eqs. 1.232–1.238).
-/

import Chapter1.ODE

noncomputable section
open scoped Real Interval Topology
open MeasureTheory intervalIntegral

namespace Chapter1

/-! ## The ring equation and its general solution -/

/-- The differential equation of the induced current in a thin ring:
`I' + I/τ₀ = -(1/L) ψ'`, with `τ₀ = L/R` (Eq. 1.215). -/
def RingEquation (R L : ℝ) (ψ' I : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt I (-(ψ' t / L) - I t / (L / R)) t

/-- **Eq. (1.216):** the general solution of the ring equation. -/
theorem ring_current_solution {R L : ℝ} (hR : R ≠ 0) (hL : L ≠ 0)
    {ψ' I : ℝ → ℝ} (hψ : Continuous ψ') (hode : RingEquation R L ψ' I)
    (I₀ : ℝ) (h0 : I 0 = I₀) :
    ∀ t, I t = I₀ * Real.exp (-t / (L / R))
      + Real.exp (-t / (L / R)) *
          ∫ s in (0 : ℝ)..t, Real.exp (s / (L / R)) * (-(ψ' s / L)) := by
  have hτ : L / R ≠ 0 := div_ne_zero hL hR
  have hf : Continuous (fun s => -(ψ' s / L)) := (hψ.div_const L).neg
  have h := eq_linOdeSol hτ hf hode I₀ h0
  intro t
  simpa [linOdeSol] using h t

/-! ## Free decay -/

/-- **Eqs. (1.219), (1.229):** if the primary flux is constant after `t₀`,
the current decays exponentially with time constant `τ`. -/
theorem ring_current_decay {I : ℝ → ℝ} {τ t₀ I₀ : ℝ}
    (hode : ∀ t, HasDerivAt I (-(1 / τ) * I t) t)
    (h0 : I t₀ = I₀) :
    ∀ t, I t = I₀ * Real.exp (-(1 / τ) * (t - t₀)) := by
  let J : ℝ → ℝ := I ∘ fun u : ℝ => u + t₀
  have hJ : ∀ s, HasDerivAt J (-(1 / τ) * J s) s := by
    intro s
    have hshift : HasDerivAt (fun u : ℝ => u + t₀) 1 s := by
      simpa using (hasDerivAt_id s).add_const t₀
    have h := (hode (s + t₀)).comp s hshift
    refine h.congr_deriv ?_
    simp [J]
  have hJ0 : J 0 = I₀ := by simp [J, h0]
  have hsol := eq_exp_of_relaxation hJ I₀ hJ0
  intro t
  have ht := hsol (t - t₀)
  have harg : t - t₀ + t₀ = t := by ring
  simpa [J, harg] using ht

/-! ## Linear ramp excitation -/

/-- Linear ramp of the primary flux (Eq. 1.217): derivative `-ψ₀/tr` during
`0 < t < tr`, and zero outside. -/
noncomputable def rampFlux (ψ₀ tr t : ℝ) : ℝ :=
  if t ≤ 0 then ψ₀ else if t ≤ tr then ψ₀ * (1 - t / tr) else 0

/-- The current during the ramp, Eq. (1.221):
`I(t) = ψ₀/(R tr) (1 - e^{-t/τ₀})`. -/
noncomputable def rampCurrentMid (ψ₀ tr R L t : ℝ) : ℝ :=
  ψ₀ / (R * tr) * (1 - Real.exp (-(1 / (L / R)) * t))

lemma hasDerivAt_exp_neg_unit (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
  have h := hasDerivAt_exp_neg_mul a 1 t
  simpa using h

/-- `rampCurrentMid` satisfies the ring equation with constant forcing
`ψ' = -ψ₀/tr`. -/
theorem ringEquation_rampCurrentMid {ψ₀ tr R L : ℝ}
    (hR : R ≠ 0) (hL : L ≠ 0) (htr : tr ≠ 0) :
    RingEquation R L (fun _ : ℝ => -ψ₀ / tr) (rampCurrentMid ψ₀ tr R L) := by
  intro t
  have hτ : (L / R) ≠ 0 := div_ne_zero hL hR
  have hexp := hasDerivAt_exp_neg_unit (1 / (L / R)) t
  have h1 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(1 / (L / R)) * s))
      (0 - (-(1 / (L / R)) * Real.exp (-(1 / (L / R)) * t))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hexp
  have h2 := h1.const_mul (ψ₀ / (R * tr))
  unfold rampCurrentMid
  refine h2.congr_deriv ?_
  field_simp [hR, hL, htr, hτ]
  ring

/-- **Eq. (1.221):** with zero initial current, the current during the ramp is
`I(t) = ψ₀/(R tr) (1 - e^{-t/τ₀})`. -/
theorem ramp_current_mid {ψ₀ tr R L : ℝ}
    (hR : R ≠ 0) (hL : L ≠ 0) (htr : tr ≠ 0) {I : ℝ → ℝ}
    (hode : RingEquation R L (fun _ : ℝ => -ψ₀ / tr) I) (h0 : I 0 = 0) :
    ∀ t, I t = rampCurrentMid ψ₀ tr R L t := by
  have hτ : L / R ≠ 0 := div_ne_zero hL hR
  have h0' : I 0 = rampCurrentMid ψ₀ tr R L 0 := by
    simp [h0, rampCurrentMid]
  exact linear_ode_unique hτ hode (ringEquation_rampCurrentMid hR hL htr) h0'

/-! ## Sinusoidal steady state -/

/-- Coefficient of `cos(ωt)` in the steady-state ring current (Eq. 1.234). -/
noncomputable def acCosCoef (ψ₀ ω R L : ℝ) : ℝ :=
  -(ψ₀ * ω * R) / (R ^ 2 + ω ^ 2 * L ^ 2)

/-- Coefficient of `sin(ωt)` in the steady-state ring current (Eq. 1.234). -/
noncomputable def acSinCoef (ψ₀ ω R L : ℝ) : ℝ :=
  -(ψ₀ * ω ^ 2 * L) / (R ^ 2 + ω ^ 2 * L ^ 2)

/-- The steady-state induced current for primary flux `ψ₀ sin(ωt)`
(Eq. 1.235): `I = a cos(ωt) + b sin(ωt)`. -/
noncomputable def ringCurrentAC (ψ₀ ω R L t : ℝ) : ℝ :=
  acCosCoef ψ₀ ω R L * Real.cos (ω * t) + acSinCoef ψ₀ ω R L * Real.sin (ω * t)

/-- **Eqs. (1.233)–(1.235):** `ringCurrentAC` satisfies the ring equation for
the sinusoidal primary flux `ψ(t) = ψ₀ sin(ωt)` (so `ψ' = ψ₀ ω cos(ωt)`). -/
theorem ringEquation_ringCurrentAC {ψ₀ ω R L : ℝ}
    (hR : R ≠ 0) (hL : L ≠ 0) (hD : R ^ 2 + ω ^ 2 * L ^ 2 ≠ 0) :
    RingEquation R L (fun t => ψ₀ * ω * Real.cos (ω * t))
      (ringCurrentAC ψ₀ ω R L) := by
  intro t
  have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (ω * s))
      (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hlin
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (ω * s))
      (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hlin
  have h := (hcos.const_mul (acCosCoef ψ₀ ω R L)).add
    (hsin.const_mul (acSinCoef ψ₀ ω R L))
  unfold ringCurrentAC
  refine h.congr_deriv ?_
  have hτ : L / R ≠ 0 := div_ne_zero hL hR
  simp only [acCosCoef, acSinCoef]
  field_simp [hR, hL, hD, hτ]
  ring

/-- **Eqs. (1.236)–(1.238):** the steady-state current splits into its
in-phase and quadrature components. -/
theorem ringCurrentAC_decomposition (ψ₀ ω R L t : ℝ) :
    ringCurrentAC ψ₀ ω R L t
      = acSinCoef ψ₀ ω R L * Real.sin (ω * t)
        + acCosCoef ψ₀ ω R L * Real.cos (ω * t) := by
  unfold ringCurrentAC
  ring

/-- The square of the amplitude of the steady-state current (Eq. 1.238). -/
theorem ringCurrentAC_amplitude_sq {ψ₀ ω R L : ℝ} (hD : R ^ 2 + ω ^ 2 * L ^ 2 ≠ 0) :
    acCosCoef ψ₀ ω R L ^ 2 + acSinCoef ψ₀ ω R L ^ 2
      = (ψ₀ * ω) ^ 2 / (R ^ 2 + ω ^ 2 * L ^ 2) := by
  unfold acCosCoef acSinCoef
  field_simp [hD]

/-- The amplitude of the steady-state current:
`A = |ψ₀ ω| / sqrt(R² + ω² L²)` (Eq. 1.238). -/
theorem ringCurrentAC_amplitude {ψ₀ ω R L : ℝ} (hD : 0 < R ^ 2 + ω ^ 2 * L ^ 2) :
    Real.sqrt (acCosCoef ψ₀ ω R L ^ 2 + acSinCoef ψ₀ ω R L ^ 2)
      = |ψ₀ * ω| / Real.sqrt (R ^ 2 + ω ^ 2 * L ^ 2) := by
  have hDne : R ^ 2 + ω ^ 2 * L ^ 2 ≠ 0 := hD.ne'
  rw [ringCurrentAC_amplitude_sq hDne]
  rw [Real.sqrt_div (sq_nonneg (ψ₀ * ω))]
  rw [Real.sqrt_sq_eq_abs]

/-- At low frequencies the quadrature coefficient is proportional to `ω/R`
and the in-phase coefficient to `ω² L/R²` (Eq. 1.239 content). -/
theorem acCosCoef_eq_low (ψ₀ ω R L : ℝ) (hR : R ≠ 0) (hD : R ^ 2 + ω ^ 2 * L ^ 2 ≠ 0) :
    acCosCoef ψ₀ ω R L
      = -(ψ₀ * ω / R) * (R ^ 2 / (R ^ 2 + ω ^ 2 * L ^ 2)) := by
  unfold acCosCoef
  field_simp [hR, hD]

theorem acSinCoef_eq_low (ψ₀ ω R L : ℝ) (hR : R ≠ 0) (hD : R ^ 2 + ω ^ 2 * L ^ 2 ≠ 0) :
    acSinCoef ψ₀ ω R L
      = -(ψ₀ * ω ^ 2 * L / R ^ 2) * (R ^ 2 / (R ^ 2 + ω ^ 2 * L ^ 2)) := by
  unfold acSinCoef
  field_simp [hR, hD]

end Chapter1
