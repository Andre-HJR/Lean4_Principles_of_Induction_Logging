/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Compatibility of the Maxwell equations with charge conservation

Section 1.3 of Kaufman & Dashevsky, *Principles of Induction Logging* uses
`div (curl H) = 0` to motivate the displacement-current term in Ampère's law.
This file makes that argument precise in the field language of
`Chapter1.Maxwell`:

* `chargeConservation_of_ampereMaxwell` — Ampère–Maxwell plus Gauss's law
  implies charge conservation (Eq. 1.132), provided the spatial divergence
  commutes with the time derivative of the electric displacement;
* `timeDeriv_charge_eq_zero_of_ampereQuasistatic` — without displacement
  current, a quasistationary field can be compatible with charge conservation
  only when the volume charge is locally time-independent.  Thus a genuinely
  time-varying charge density forces the displacement-current term (T22).
-/

import Chapter1.Maxwell

noncomputable section
open scoped Real InnerProductSpace Gradient ContDiff Topology
open InnerProductSpace Filter

namespace Chapter1

/-- Spatial divergence commutes with the time derivative of an electric
displacement field.  This is the mixed-partial regularity assumption behind
the derivation of the displacement current in Eq. (1.173)–(1.177). -/
def DivTimeCommutes (D : ℝ → E3 → E3) : Prop :=
  ∀ t x, div (timeDeriv D t) x = timeDeriv (fun s y => div (D s) y) t x

/-- **Eq. (1.132) from Ampère–Maxwell:** if `curl H = j + ∂D/∂t`, `div D = ρ`,
`div (curl H) = 0`, and `div` commutes with `∂/∂t`, then
`∂ρ/∂t + div j = 0`. -/
theorem chargeConservation_of_ampereMaxwell (F : EMField)
    (hA : AmpereMaxwell F) (hG : GaussE F)
    (hH : ∀ t x, ContDiffAt ℝ 2 (F.H t) x)
    (hj : ∀ t x, DifferentiableAt ℝ (F.j t) x)
    (hDt : ∀ t x, DifferentiableAt ℝ (timeDeriv F.D t) x)
    (hmix : DivTimeCommutes F.D) :
    ChargeConservation F := by
  intro t x
  have hzero : div (curl (F.H t)) x = 0 := div_curl_eq_zero (hH t x)
  have hAeq : curl (F.H t) = F.j t + timeDeriv F.D t := funext (hA t)
  rw [hAeq] at hzero
  change div (fun y => F.j t y + timeDeriv F.D t y) x = 0 at hzero
  have hsplit : div (fun y => F.j t y + timeDeriv F.D t y) x
      = div (F.j t) x + div (timeDeriv F.D t) x := by
    exact div_add (hj t x) (hDt t x)
  have hD : div (timeDeriv F.D t) x = timeDeriv F.ρ t x := by
    rw [hmix t x]
    unfold timeDeriv
    congr 1
    funext s
    exact hG s x
  rw [hsplit, hD] at hzero
  linarith

/-- The local divergence form of the preceding result:
`div j = -∂ρ/∂t` (Eq. 1.132). -/
theorem div_j_eq_neg_timeDeriv_charge_of_ampereMaxwell (F : EMField)
    (hA : AmpereMaxwell F) (hG : GaussE F)
    (hH : ∀ t x, ContDiffAt ℝ 2 (F.H t) x)
    (hj : ∀ t x, DifferentiableAt ℝ (F.j t) x)
    (hDt : ∀ t x, DifferentiableAt ℝ (timeDeriv F.D t) x)
    (hmix : DivTimeCommutes F.D) (t : ℝ) (x : E3) :
    div (F.j t) x = - timeDeriv F.ρ t x := by
  have h := chargeConservation_of_ampereMaxwell F hA hG hH hj hDt hmix t x
  linarith

/-- **Necessity of the displacement current (T22):** for a quasistationary field
(`curl H = j`) satisfying charge conservation, the volume charge is locally
constant in time.  Hence a genuinely time-varying charge density can only be
described once `∂D/∂t` is restored in Ampère's law. -/
theorem timeDeriv_charge_eq_zero_of_ampereQuasistatic (F : EMField)
    (hA : AmpereQuasistatic F) (hC : ChargeConservation F)
    (hH : ∀ t x, ContDiffAt ℝ 2 (F.H t) x) (t : ℝ) (x : E3) :
    timeDeriv F.ρ t x = 0 := by
  have hj : div (F.j t) x = 0 :=
    div_j_eq_zero_of_ampereQuasistatic F hA hH t x
  have hc : timeDeriv F.ρ t x + div (F.j t) x = 0 := hC t x
  linarith

end Chapter1
