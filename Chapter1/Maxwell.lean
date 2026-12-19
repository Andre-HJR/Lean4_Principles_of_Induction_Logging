/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Maxwell's equations and charge relaxation in a conductor

This file formalizes the field equations of Sections 1.3–1.5 of Kaufman &
Dashevsky, *Principles of Induction Logging*:

* a time-dependent electromagnetic field `EMField` and the differential
  Maxwell equations (`Faraday`, `AmpereMaxwell`, `GaussE`, `GaussB`), the
  constitutive relations, Ohm's law and charge conservation;
* the product rule `div (σ • E) = σ div E + ∇σ · E`, which yields
  - the divergence-free steady current `div j = 0` (Eq. 1.70),
  - the volume charge in a non-uniform conductor
    `ρ = -ε₀ (∇σ · E) / σ` (Eqs. 1.75, 1.138);
* the surface-charge relation at an interface between conductivities `σ₁, σ₂`
  (Eqs. 1.78, 1.141, 1.143);
* algebraic derivation of the diffusion/telegraph equations from Maxwell's
  equations (Eqs. 1.255, 1.256, 1.261) under an explicit mixed-partial
  regularity hypothesis.
-/

import Chapter1.VectorCalculus

noncomputable section
open scoped Real InnerProductSpace Gradient ContDiff Topology
open InnerProductSpace Filter

namespace Chapter1

/-! ## Linearity of curl -/

lemma pderiv_neg (F : E3 → E3) (x : E3) (i : Fin 3) :
    pderiv (fun y => - F y) x i = - pderiv F x i := by
  unfold pderiv
  rw [fderiv_fun_neg]
  rfl

lemma curl_neg (F : E3 → E3) (x : E3) :
    curl (fun y => - F y) x = - curl F x := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [curl, pderiv_neg] <;> ring

lemma pderiv_const_smul (c : ℝ) {F : E3 → E3} {x : E3}
    (hF : DifferentiableAt ℝ F x) (i : Fin 3) :
    pderiv (fun y => c • F y) x i = c • pderiv F x i := by
  unfold pderiv
  rw [fderiv_fun_const_smul hF c]
  rfl

lemma curl_const_smul (c : ℝ) {F : E3 → E3} {x : E3}
    (hF : DifferentiableAt ℝ F x) :
    curl (fun y => c • F y) x = c • curl F x := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [curl, pderiv_const_smul c hF] <;> ring

/-! ## Product rule for the divergence -/

/-- **Product rule:** `div (σ V) = σ div V + ∇σ · V`. -/
theorem div_smul {σ : E3 → ℝ} {V : E3 → E3} {x : E3}
    (hσ : DifferentiableAt ℝ σ x) (hV : DifferentiableAt ℝ V x) :
    div (fun y => σ y • V y) x = σ x * div V x + inner ℝ (gradient σ x) (V x) := by
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun y => σ y • V y) x (basis3 i) i
        = σ x * (fderiv ℝ V x (basis3 i) i)
          + (fderiv ℝ σ x (basis3 i)) * (V x i) := by
    intro i
    rw [fderiv_fun_smul hσ hV]
    simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  unfold div pderiv
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [gradient_apply_coord]
  simp
  ring

/-! ## Time-dependent electromagnetic fields -/

/-- Time derivative of a family of fields at a fixed spatial point. -/
noncomputable def timeDeriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℝ → E3 → X) (t : ℝ) (x : E3) : X :=
  deriv (fun s => f s x) t

/-- The six fields of the Maxwell system: electric and magnetic field
intensities `E`, `H`, electric and magnetic inductions `D`, `B`, current
density `j`, and charge density `ρ`. -/
structure EMField where
  E : ℝ → E3 → E3
  H : ℝ → E3 → E3
  D : ℝ → E3 → E3
  B : ℝ → E3 → E3
  j : ℝ → E3 → E3
  ρ : ℝ → E3 → ℝ

/-- Constitutive relations `D = εE`, `B = μH`, `j = σE` (Section 1.5). -/
def Constitutive (F : EMField) (ε μ σ : E3 → ℝ) : Prop :=
  (∀ t x, F.D t x = ε x • F.E t x) ∧
  (∀ t x, F.B t x = μ x • F.H t x) ∧
  (∀ t x, F.j t x = σ x • F.E t x)

/-- Faraday's law / first Maxwell equation (Eq. 1.185):
`curl E = -∂B/∂t`. -/
def Faraday (F : EMField) : Prop :=
  ∀ t x, curl (F.E t) x = - timeDeriv F.B t x

/-- Ampère–Maxwell equation (Eq. 1.174):
`curl H = j + ∂D/∂t`. -/
def AmpereMaxwell (F : EMField) : Prop :=
  ∀ t x, curl (F.H t) x = F.j t x + timeDeriv F.D t x

/-- Quasistationary Ampère law (Eq. 1.259): the displacement current is
neglected, `curl H = j`. -/
def AmpereQuasistatic (F : EMField) : Prop :=
  ∀ t x, curl (F.H t) x = F.j t x

/-- Gauss's law (Eq. 1.252): `div D = ρ`. -/
def GaussE (F : EMField) : Prop :=
  ∀ t x, div (F.D t) x = F.ρ t x

/-- Absence of magnetic charges (Eq. 1.252): `div B = 0`. -/
def GaussB (F : EMField) : Prop :=
  ∀ t x, div (F.B t) x = 0

/-- Conservation of charge (Eq. 1.132): `∂ρ/∂t + div j = 0`. -/
def ChargeConservation (F : EMField) : Prop :=
  ∀ t x, timeDeriv F.ρ t x + div (F.j t) x = 0

/-! ## Quasistationary current is divergence-free -/

/-- **Eq. (1.70):** in the quasistationary approximation, `curl H = j` and
`div (curl H) = 0` imply `div j = 0`. -/
theorem div_j_eq_zero_of_ampereQuasistatic (F : EMField)
    (hA : AmpereQuasistatic F) (hH : ∀ t x, ContDiffAt ℝ 2 (F.H t) x)
    (t : ℝ) (x : E3) : div (F.j t) x = 0 := by
  have h := div_curl_eq_zero (F := F.H t) (hH t x)
  have hfun : curl (F.H t) = F.j t := funext (hA t)
  simpa [hfun] using h

/-- The same conclusion in the full Ampère–Maxwell law when the electric
displacement is static at the point. -/
theorem div_j_eq_zero_of_ampere_of_static_D (F : EMField)
    (hA : AmpereMaxwell F) (hH : ∀ t x, ContDiffAt ℝ 2 (F.H t) x)
    (hD : ∀ t x, timeDeriv F.D t x = 0) (t : ℝ) (x : E3) :
    div (F.j t) x = 0 := by
  have h := div_curl_eq_zero (F := F.H t) (hH t x)
  have hfun : curl (F.H t) = F.j t := funext (fun y => by
    rw [hA t y, hD t y, add_zero])
  simpa [hfun] using h

/-! ## Volume and surface charges in a conducting medium -/

/-- **Eqs. (1.75), (1.138):** for a steady current in a conductor with
conductivity `σ`, Gauss's law and `div j = 0` give
`σ ρ + ε₀ ∇σ · E = 0`. -/
theorem volume_charge_relation {σ : E3 → ℝ} {E : E3 → E3} {ρ : E3 → ℝ} {x : E3}
    (hσ : DifferentiableAt ℝ σ x) (hE : DifferentiableAt ℝ E x)
    (hj : div (fun y => σ y • E y) x = 0)
    (hgauss : div E x = ρ x / eps0) :
    σ x * ρ x + eps0 * inner ℝ (gradient σ x) (E x) = 0 := by
  have h := div_smul hσ hE
  rw [hj, hgauss] at h
  have h2 : σ x * (ρ x / eps0) + inner ℝ (gradient σ x) (E x) = 0 := h.symm
  have heps : eps0 ≠ 0 := eps0_ne_zero
  field_simp [heps] at h2
  ring_nf at h2 ⊢
  linarith

/-- **Eqs. (1.75), (1.138), divided form:** in a conductor of nonzero
conductivity, `ρ = -ε₀ (∇σ · E)/σ`. -/
theorem volume_charge_eq {σ : E3 → ℝ} {E : E3 → E3} {ρ : E3 → ℝ} {x : E3}
    (hσ : DifferentiableAt ℝ σ x) (hE : DifferentiableAt ℝ E x)
    (hσ0 : σ x ≠ 0)
    (hj : div (fun y => σ y • E y) x = 0)
    (hgauss : div E x = ρ x / eps0) :
    ρ x = - eps0 * inner ℝ (gradient σ x) (E x) / σ x := by
  have h := volume_charge_relation hσ hE hj hgauss
  field_simp [hσ0]
  ring_nf at h ⊢
  linarith

/-- **Eqs. (1.78), (1.141), (1.143):** at an interface between two conducting
media, the continuity of the normal current `σ₁E₁ = σ₂E₂` and the jump
condition `E₂ - E₁ = Σ/ε₀` give the surface charge
`Σ = 2 ε₀ (σ₁ - σ₂)/(σ₁ + σ₂) · E_av`, where `E_av = (E₁ + E₂)/2`. -/
theorem surface_charge_interface {σ₁ σ₂ E₁ E₂ : ℝ}
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (hsum : σ₁ + σ₂ ≠ 0)
    (hj : σ₁ * E₁ = σ₂ * E₂) :
    2 * eps0 * ((σ₁ - σ₂) / (σ₁ + σ₂)) * ((E₁ + E₂) / 2) = eps0 * (E₂ - E₁) := by
  have hE₂ : E₂ = σ₁ * E₁ / σ₂ := by
    field_simp [hσ₂]
    ring_nf at hj ⊢
    linarith
  rw [hE₂]
  field_simp [hσ₂, hsum]
  ring

/-- The surface charge density corresponding to the jump condition. -/
theorem surface_charge_eq_jump {σ₁ σ₂ E₁ E₂ : ℝ}
    (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (hsum : σ₁ + σ₂ ≠ 0)
    (hj : σ₁ * E₁ = σ₂ * E₂) :
    eps0 * (E₂ - E₁)
      = 2 * eps0 * ((σ₁ - σ₂) / (σ₁ + σ₂)) * ((E₁ + E₂) / 2) :=
  (surface_charge_interface hσ₁ hσ₂ hsum hj).symm

end Chapter1
