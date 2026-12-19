/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Telegraph, diffusion and wave equations

This file derives the field equations of Section 1.5 of Kaufman & Dashevsky,
*Principles of Induction Logging*, from the differential Maxwell equations,
the constitutive relations and the vector identity
`curl (curl F) = ∇(div F) - ΔF` of `Chapter1.VectorCalculus`:

* `telegraph_E`, `telegraph_H` — Eqs. (1.255)–(1.256) for a medium with
  spatially uniform `μ`, `ε`, `σ` in a charge-free/divergence-free region;
* `diffusion_E`, `diffusion_H` — Eq. (1.261) in the quasistationary
  approximation (neglected displacement current, or zero permittivity);
* `wave_E_vacuum`, `wave_H_vacuum` — the source-free homogeneous wave
  equation obtained when `σ = 0`;
* `laplace_E_of_static`, `laplace_H_of_static` — the static limit.

All regularity assumptions are explicit.  In particular, commuting the time
derivative with a spatial curl is isolated in the hypothesis
`TimeCurlCommutes` (or `TimeCurlCommutes` for the relevant field), and the
existence of the first and second time derivatives is recorded in
`TimeDifferentiable` and `TimeDerivDifferentiable`.  No mixed derivative is
assumed to commute silently.
-/

import Chapter1.Maxwell

noncomputable section
open scoped Real InnerProductSpace Gradient ContDiff Topology
open InnerProductSpace Filter

namespace Chapter1

/-! ## Second time derivative and regularity predicates -/

/-- The second time derivative of a family of fields at a fixed spatial point. -/
noncomputable def timeDeriv2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℝ → E3 → X) (t : ℝ) (x : E3) : X :=
  deriv (fun s => timeDeriv f s x) t

/-- **Mixed-derivative interchange hypothesis.**  The time derivative of the
field commutes with its spatial curl at every `(t, x)`. -/
def TimeCurlCommutes (f : ℝ → E3 → E3) : Prop :=
  ∀ t x, curl (fun y => timeDeriv f t y) x
    = timeDeriv (fun s y => curl (f s) y) t x

/-- The field family is differentiable in time at every `(t, x)`. -/
def TimeDifferentiable (f : ℝ → E3 → E3) : Prop :=
  ∀ t x, DifferentiableAt ℝ (fun s => f s x) t

/-- The time derivative of the field family is differentiable in time at
every `(t, x)`, so that the second time derivative exists. -/
def TimeDerivDifferentiable (f : ℝ → E3 → E3) : Prop :=
  ∀ t x, DifferentiableAt ℝ (fun s => timeDeriv f s x) t

/-- The time derivative of the field is spatially differentiable at every
`(t, x)`.  This is used when splitting the curl of a sum involving the
displacement current. -/
def TimeDerivSpaceDifferentiable (f : ℝ → E3 → E3) : Prop :=
  ∀ t x, DifferentiableAt ℝ (fun y => timeDeriv f t y) x

/-! ## Elementary linearity lemmas -/

/-- Pointwise constant scalar multiples are pulled out of `timeDeriv` without
an extra differentiability hypothesis (the scalar field is `ℝ`). -/
lemma timeDeriv_const_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : ℝ) (f : ℝ → E3 → X) (t : ℝ) (x : E3) :
    timeDeriv (fun s y => c • f s y) t x = c • timeDeriv f t x := by
  unfold timeDeriv
  exact deriv_fun_const_smul_field c (fun s => f s x)

/-- Pointwise constant scalar multiples are pulled out of `timeDeriv2`. -/
lemma timeDeriv2_const_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : ℝ) (f : ℝ → E3 → X) (t : ℝ) (x : E3) :
    timeDeriv2 (fun s y => c • f s y) t x = c • timeDeriv2 f t x := by
  unfold timeDeriv2
  rw [show (fun s => timeDeriv (fun u y => c • f u y) s x)
      = fun s => c • timeDeriv f s x from
    funext (fun s => timeDeriv_const_smul c f s x)]
  exact deriv_fun_const_smul_field c (fun s => timeDeriv f s x)

/-- Pointwise negation is pulled out of `timeDeriv`. -/
lemma timeDeriv_neg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℝ → E3 → X) (t : ℝ) (x : E3) :
    timeDeriv (fun s y => - f s y) t x = - timeDeriv f t x := by
  unfold timeDeriv
  exact deriv.neg

/-- Unconditional pointwise scalar-linearity of the partial derivative. -/
lemma pderiv_const_smul_field (c : ℝ) (F : E3 → E3) (x : E3) (i : Fin 3) :
    pderiv (fun y => c • F y) x i = c • pderiv F x i := by
  unfold pderiv
  change fderiv ℝ (c • F) x (basis3 i) = c • fderiv ℝ F x (basis3 i)
  rw [fderiv_const_smul_field (f := F) c]
  rfl

/-- Unconditional pointwise scalar-linearity of the curl. -/
lemma curl_const_smul_field (c : ℝ) (F : E3 → E3) (x : E3) :
    curl (fun y => c • F y) x = c • curl F x := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [curl, pderiv_const_smul_field c F x] <;> ring

/-- Unconditional pointwise scalar-linearity of the divergence. -/
lemma div_const_smul_field (c : ℝ) (F : E3 → E3) (x : E3) :
    div (fun y => c • F y) x = c * div F x := by
  unfold div
  have h : ∀ i : Fin 3,
      pderiv (fun y => c • F y) x i i = c * pderiv F x i i := by
    intro i
    rw [pderiv_const_smul_field]
    simp
  simp only [h, Finset.mul_sum]

/-- Additivity of partial derivatives at a point of differentiability. -/
lemma pderiv_add (F G : E3 → E3) {x : E3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (i : Fin 3) :
    pderiv (fun y => F y + G y) x i = pderiv F x i + pderiv G x i := by
  unfold pderiv
  rw [fderiv_fun_add hF hG]
  rfl

/-- Additivity of the curl at a point of differentiability of both fields. -/
lemma curl_add {F G : E3 → E3} {x : E3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    curl (fun y => F y + G y) x = curl F x + curl G x := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [curl, pderiv_add F G hF hG] <;> ring

/-! ## Relating the curl-free conditions to Gauss's laws -/

/-- In a medium with constant nonzero permittivity and zero free charge,
Gauss's law gives `div E = 0`. -/
lemma div_E_eq_zero_of_gaussE {F : EMField} {ε μ σ : ℝ}
    (hConst : Constitutive F (fun _ => ε) (fun _ => μ) (fun _ => σ))
    (hGauss : GaussE F) (hρ : ∀ t x, F.ρ t x = 0) (hε : ε ≠ 0) :
    ∀ t x, div (F.E t) x = 0 := by
  intro t x
  have hD : F.D t = fun y => ε • F.E t y :=
    funext (fun y => hConst.1 t y)
  have h := hGauss t x
  rw [hD, div_const_smul_field, hρ t x] at h
  exact (mul_eq_zero.mp h).resolve_left hε

/-- In a medium with constant nonzero permeability, Gauss's law for magnetism
gives `div H = 0`. -/
lemma div_H_eq_zero_of_gaussB {F : EMField} {ε μ σ : ℝ}
    (hConst : Constitutive F (fun _ => ε) (fun _ => μ) (fun _ => σ))
    (hGauss : GaussB F) (hμ : μ ≠ 0) :
    ∀ t x, div (F.H t) x = 0 := by
  intro t x
  have hB : F.B t = fun y => μ • F.H t y :=
    funext (fun y => hConst.2.1 t y)
  have h := hGauss t x
  rw [hB, div_const_smul_field] at h
  exact (mul_eq_zero.mp h).resolve_left hμ

/-! ## Telegraph equations (Eqs. 1.255–1.256) -/

/-- **Eq. (1.255):** in a medium with spatially uniform `μ`, `ε`, `σ` and
`div E = 0`, the electric field satisfies the telegraph equation
`ΔE = μσ ∂E/∂t + με ∂²E/∂t²`.

The interchange of `curl` and `∂/∂t` on `B` is the explicit hypothesis
`hComm`; the first and second time derivatives of `E` are explicitly assumed
to exist. -/
theorem telegraph_E (F : EMField) (μ ε σ : ℝ)
    (hConst : Constitutive F (fun _ => ε) (fun _ => μ) (fun _ => σ))
    (hFar : Faraday F) (hAmp : AmpereMaxwell F)
    (hdiv : ∀ t x, div (F.E t) x = 0)
    (hSmooth : ∀ t x, ContDiffAt ℝ 2 (F.E t) x)
    (hTime : TimeDifferentiable F.E)
    (hTime2 : TimeDerivDifferentiable F.E)
    (hComm : TimeCurlCommutes F.B)
    (t : ℝ) (x : E3) :
    Laplacian.laplacian (F.E t) x
      = (μ * σ) • timeDeriv F.E t x + (μ * ε) • timeDeriv2 F.E t x := by
  have hgrad : gradient (div (F.E t)) x = 0 := by
    have hfun : div (F.E t) = fun _ => 0 := funext (hdiv t)
    rw [hfun]
    simp
  have hcurlcurl : curl (curl (F.E t)) x
      = - Laplacian.laplacian (F.E t) x := by
    rw [curl_curl_eq_grad_div_sub_laplacian (hSmooth t x), hgrad, zero_sub]
  -- `curl (curl E) = -μ • ∂ₜ (curl H)`
  have hcc : curl (curl (F.E t)) x
      = - (μ • timeDeriv (fun s y => curl (F.H s) y) t x) := by
    have hFarFun : curl (F.E t) = fun y => - timeDeriv F.B t y :=
      funext (hFar t)
    have hBcurl_fun : (fun s y => curl (F.B s) y)
        = fun s y => μ • curl (F.H s) y := by
      funext s y
      have hB : F.B s = fun z => μ • F.H s z :=
        funext (fun z => hConst.2.1 s z)
      rw [hB]
      exact curl_const_smul_field μ (F.H s) y
    rw [hFarFun, curl_neg, hComm t x, hBcurl_fun, timeDeriv_const_smul]
  -- Spatially constant `D = εE` gives `∂ₜD = ε • ∂ₜE`.
  have hDderiv : ∀ s y, timeDeriv F.D s y = ε • timeDeriv F.E s y := by
    intro s y
    unfold timeDeriv
    have hD : (fun u => F.D u y) = fun u => ε • F.E u y :=
      funext (fun u => hConst.1 u y)
    rw [hD]
    exact deriv_fun_const_smul_field ε (fun u => F.E u y)
  -- `∂ₜ (curl H) = σ • ∂ₜE + ε • ∂ₜ²E`
  have hHcurlDeriv : timeDeriv (fun s y => curl (F.H s) y) t x
      = σ • timeDeriv F.E t x + ε • timeDeriv2 F.E t x := by
    unfold timeDeriv
    have hfun : (fun s => curl (F.H s) x)
        = fun s => F.j s x + timeDeriv F.D s x :=
      funext (fun s => hAmp s x)
    rw [hfun]
    have hsumfun : (fun s => F.j s x + timeDeriv F.D s x)
        = fun s => σ • F.E s x + ε • timeDeriv F.E s x := by
      funext s
      rw [hConst.2.2 s x, hDderiv s x]
    rw [hsumfun]
    have hf : DifferentiableAt ℝ (fun s => σ • F.E s x) t :=
      (hTime t x).const_smul σ
    have hg : DifferentiableAt ℝ (fun s => ε • timeDeriv F.E s x) t :=
      (hTime2 t x).const_smul ε
    rw [deriv_fun_add hf hg,
      deriv_fun_const_smul_field σ (fun s => F.E s x),
      deriv_fun_const_smul_field ε (fun s => timeDeriv F.E s x)]
    rfl
  have hccVal : curl (curl (F.E t)) x
      = - (μ • (σ • timeDeriv F.E t x + ε • timeDeriv2 F.E t x)) := by
    rw [hcc, hHcurlDeriv]
  have hneg : - Laplacian.laplacian (F.E t) x
      = - (μ • (σ • timeDeriv F.E t x + ε • timeDeriv2 F.E t x)) := by
    rw [← hcurlcurl, hccVal]
  have hpos : Laplacian.laplacian (F.E t) x
      = μ • (σ • timeDeriv F.E t x + ε • timeDeriv2 F.E t x) := by
    simpa only [neg_neg] using congrArg Neg.neg hneg
  rw [hpos, smul_add, smul_smul, smul_smul]

/-- **Eq. (1.256):** in a medium with spatially uniform `μ`, `ε`, `σ` and
`div H = 0`, the magnetic field satisfies the telegraph equation
`ΔH = μσ ∂H/∂t + με ∂²H/∂t²`.

The interchange of `curl` and `∂/∂t` on `E` is the explicit hypothesis
`hCommE`; spatial differentiability of `E` and of `∂ₜE` is needed to split
the curl of the Ampère–Maxwell current. -/
theorem telegraph_H (F : EMField) (μ ε σ : ℝ)
    (hConst : Constitutive F (fun _ => ε) (fun _ => μ) (fun _ => σ))
    (hFar : Faraday F) (hAmp : AmpereMaxwell F)
    (hdiv : ∀ t x, div (F.H t) x = 0)
    (hSmoothH : ∀ t x, ContDiffAt ℝ 2 (F.H t) x)
    (hSpaceE : ∀ t x, DifferentiableAt ℝ (F.E t) x)
    (hSpaceDtE : TimeDerivSpaceDifferentiable F.E)
    (hCommE : TimeCurlCommutes F.E)
    (t : ℝ) (x : E3) :
    Laplacian.laplacian (F.H t) x
      = (μ * σ) • timeDeriv F.H t x + (μ * ε) • timeDeriv2 F.H t x := by
  have hgrad : gradient (div (F.H t)) x = 0 := by
    have hfun : div (F.H t) = fun _ => 0 := funext (hdiv t)
    rw [hfun]
    simp
  have hcurlcurl : curl (curl (F.H t)) x
      = - Laplacian.laplacian (F.H t) x := by
    rw [curl_curl_eq_grad_div_sub_laplacian (hSmoothH t x), hgrad, zero_sub]
  have hDderiv : ∀ s y, timeDeriv F.D s y = ε • timeDeriv F.E s y := by
    intro s y
    unfold timeDeriv
    have hD : (fun u => F.D u y) = fun u => ε • F.E u y :=
      funext (fun u => hConst.1 u y)
    rw [hD]
    exact deriv_fun_const_smul_field ε (fun u => F.E u y)
  -- Ampère–Maxwell: `curl H = σE + ε ∂ₜE`
  have hcurlH : curl (F.H t)
      = fun y => σ • F.E t y + ε • timeDeriv F.E t y := by
    funext y
    rw [hAmp t y, hConst.2.2 t y, hDderiv t y]
  -- Faraday and `B = μH`: `curl E = -μ ∂ₜH`
  have hCurlE : ∀ s y, curl (F.E s) y = (-μ) • timeDeriv F.H s y := by
    intro s y
    have hBderiv : timeDeriv F.B s y = μ • timeDeriv F.H s y := by
      unfold timeDeriv
      have hB : (fun u => F.B u y) = fun u => μ • F.H u y :=
        funext (fun u => hConst.2.1 u y)
      rw [hB]
      exact deriv_fun_const_smul_field μ (fun u => F.H u y)
    rw [hFar s y, hBderiv, ← neg_smul]
  have hCurlE_fun : (fun s y => curl (F.E s) y)
      = fun s y => (-μ) • timeDeriv F.H s y :=
    funext (fun s => funext (hCurlE s))
  have hTimeCurlE : timeDeriv (fun s y => curl (F.E s) y) t x
      = (-μ) • timeDeriv2 F.H t x := by
    rw [hCurlE_fun]
    simpa [timeDeriv, timeDeriv2] using
      timeDeriv_const_smul (-μ) (fun s y => timeDeriv F.H s y) t x
  have hsplit : curl (fun y => σ • F.E t y + ε • timeDeriv F.E t y) x
      = curl (fun y => σ • F.E t y) x
        + curl (fun y => ε • timeDeriv F.E t y) x := by
    have hA : DifferentiableAt ℝ (fun y => σ • F.E t y) x :=
      (hSpaceE t x).const_smul σ
    have hB : DifferentiableAt ℝ (fun y => ε • timeDeriv F.E t y) x :=
      (hSpaceDtE t x).const_smul ε
    exact curl_add hA hB
  have hccVal : curl (curl (F.H t)) x
      = σ • ((-μ) • timeDeriv F.H t x)
        + ε • ((-μ) • timeDeriv2 F.H t x) := by
    rw [hcurlH, hsplit, curl_const_smul_field σ (F.E t) x,
      curl_const_smul_field ε (fun y => timeDeriv F.E t y) x,
      hCommE t x, hCurlE t x, hTimeCurlE]
  have hneg : - Laplacian.laplacian (F.H t) x
      = σ • ((-μ) • timeDeriv F.H t x)
        + ε • ((-μ) • timeDeriv2 F.H t x) := by
    rw [← hcurlcurl, hccVal]
  have hpos : Laplacian.laplacian (F.H t) x
      = - (σ • ((-μ) • timeDeriv F.H t x)
        + ε • ((-μ) • timeDeriv2 F.H t x)) := by
    simpa only [neg_neg] using congrArg Neg.neg hneg
  rw [hpos]
  ext i
  simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ## Quasistationary diffusion equations (Eq. 1.261) -/

/-- **Eq. (1.261), electric field:** in the quasistationary approximation
`curl H = j` (displacement current neglected), uniform `σ`, `μ` and `div E = 0`
give the diffusion equation `ΔE = μσ ∂E/∂t`. -/
theorem diffusion_E (F : EMField) (ε μ σ : ℝ)
    (hConst : Constitutive F (fun _ => ε) (fun _ => μ) (fun _ => σ))
    (hFar : Faraday F) (hAmp : AmpereQuasistatic F)
    (hdiv : ∀ t x, div (F.E t) x = 0)
    (hSmooth : ∀ t x, ContDiffAt ℝ 2 (F.E t) x)
    (hComm : TimeCurlCommutes F.B)
    (t : ℝ) (x : E3) :
    Laplacian.laplacian (F.E t) x = (μ * σ) • timeDeriv F.E t x := by
  have hgrad : gradient (div (F.E t)) x = 0 := by
    have hfun : div (F.E t) = fun _ => 0 := funext (hdiv t)
    rw [hfun]
    simp
  have hcurlcurl : curl (curl (F.E t)) x
      = - Laplacian.laplacian (F.E t) x := by
    rw [curl_curl_eq_grad_div_sub_laplacian (hSmooth t x), hgrad, zero_sub]
  have hFarFun : curl (F.E t) = fun y => - timeDeriv F.B t y :=
    funext (hFar t)
  have hBcurl_fun : (fun s y => curl (F.B s) y)
      = fun s y => (μ * σ) • F.E s y := by
    funext s y
    have hB : F.B s = fun z => μ • F.H s z :=
      funext (fun z => hConst.2.1 s z)
    have hj : F.j s = fun z => σ • F.E s z :=
      funext (fun z => hConst.2.2 s z)
    rw [hB, curl_const_smul_field μ (F.H s) y, hAmp s y, hj]
    change μ • (σ • F.E s y) = (μ * σ) • F.E s y
    rw [smul_smul]
  have htime : timeDeriv (fun s y => curl (F.B s) y) t x
      = (μ * σ) • timeDeriv F.E t x := by
    rw [hBcurl_fun]
    exact timeDeriv_const_smul (μ * σ) F.E t x
  have hccVal : curl (curl (F.E t)) x
      = - ((μ * σ) • timeDeriv F.E t x) := by
    rw [hFarFun, curl_neg, hComm t x, htime]
  have hneg : - Laplacian.laplacian (F.E t) x
      = - ((μ * σ) • timeDeriv F.E t x) := by
    rw [← hcurlcurl, hccVal]
  simpa only [neg_neg] using congrArg Neg.neg hneg

/-- **Eq. (1.261), magnetic field:** in the quasistationary approximation
`curl H = j`, uniform `σ`, `μ` and `div H = 0` give
`ΔH = μσ ∂H/∂t`. -/
theorem diffusion_H (F : EMField) (ε μ σ : ℝ)
    (hConst : Constitutive F (fun _ => ε) (fun _ => μ) (fun _ => σ))
    (hFar : Faraday F) (hAmp : AmpereQuasistatic F)
    (hdiv : ∀ t x, div (F.H t) x = 0)
    (hSmoothH : ∀ t x, ContDiffAt ℝ 2 (F.H t) x)
    (t : ℝ) (x : E3) :
    Laplacian.laplacian (F.H t) x = (μ * σ) • timeDeriv F.H t x := by
  have hgrad : gradient (div (F.H t)) x = 0 := by
    have hfun : div (F.H t) = fun _ => 0 := funext (hdiv t)
    rw [hfun]
    simp
  have hcurlcurl : curl (curl (F.H t)) x
      = - Laplacian.laplacian (F.H t) x := by
    rw [curl_curl_eq_grad_div_sub_laplacian (hSmoothH t x), hgrad, zero_sub]
  have hcurlH : curl (F.H t) = fun y => σ • F.E t y := by
    funext y
    rw [hAmp t y, hConst.2.2 t y]
  have hCurlE : ∀ y, curl (F.E t) y = (-μ) • timeDeriv F.H t y := by
    intro y
    have hBderiv : timeDeriv F.B t y = μ • timeDeriv F.H t y := by
      unfold timeDeriv
      have hB : (fun s => F.B s y) = fun s => μ • F.H s y :=
        funext (fun s => hConst.2.1 s y)
      rw [hB]
      exact deriv_fun_const_smul_field μ (fun s => F.H s y)
    rw [hFar t y, hBderiv, ← neg_smul]
  have hccVal : curl (curl (F.H t)) x
      = σ • ((-μ) • timeDeriv F.H t x) := by
    rw [hcurlH, curl_const_smul_field σ (F.E t) x, hCurlE x]
  have hneg : - Laplacian.laplacian (F.H t) x
      = σ • ((-μ) • timeDeriv F.H t x) := by
    rw [← hcurlcurl, hccVal]
  have hpos : Laplacian.laplacian (F.H t) x
      = - (σ • ((-μ) • timeDeriv F.H t x)) := by
    simpa only [neg_neg] using congrArg Neg.neg hneg
  rw [hpos]
  ext i
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ## Obtaining the quasistationary law from Ampère–Maxwell -/

/-- When the displacement current is static, `AmpereMaxwell` reduces to
`AmpereQuasistatic`. -/
lemma ampereQuasistatic_of_static_D (F : EMField)
    (hAmp : AmpereMaxwell F) (hD : ∀ t x, timeDeriv F.D t x = 0) :
    AmpereQuasistatic F := by
  intro t x
  rw [hAmp t x, hD t x, add_zero]

/-- When `ε = 0`, the displacement current vanishes and `AmpereMaxwell`
reduces to `AmpereQuasistatic`. -/
lemma ampereQuasistatic_of_zero_permittivity (F : EMField) (μ σ : ℝ)
    (hConst : Constitutive F (fun _ => 0) (fun _ => μ) (fun _ => σ))
    (hAmp : AmpereMaxwell F) : AmpereQuasistatic F := by
  apply ampereQuasistatic_of_static_D F hAmp
  intro t x
  unfold timeDeriv
  have hD : (fun s => F.D s x) = fun _ => (0 : E3) := by
    funext s
    rw [hConst.1 s x]
    simp
  rw [hD]
  simp

/-- Eq. (1.261) for `E` from full Ampère–Maxwell when the displacement current
is static. -/
theorem diffusion_E_of_static_D (F : EMField) (ε μ σ : ℝ)
    (hConst : Constitutive F (fun _ => ε) (fun _ => μ) (fun _ => σ))
    (hFar : Faraday F) (hAmp : AmpereMaxwell F)
    (hD : ∀ t x, timeDeriv F.D t x = 0)
    (hdiv : ∀ t x, div (F.E t) x = 0)
    (hSmooth : ∀ t x, ContDiffAt ℝ 2 (F.E t) x)
    (hComm : TimeCurlCommutes F.B)
    (t : ℝ) (x : E3) :
    Laplacian.laplacian (F.E t) x = (μ * σ) • timeDeriv F.E t x :=
  diffusion_E F ε μ σ hConst hFar (ampereQuasistatic_of_static_D F hAmp hD)
    hdiv hSmooth hComm t x

/-- Eq. (1.261) for `H` from full Ampère–Maxwell when the displacement current
is static. -/
theorem diffusion_H_of_static_D (F : EMField) (ε μ σ : ℝ)
    (hConst : Constitutive F (fun _ => ε) (fun _ => μ) (fun _ => σ))
    (hFar : Faraday F) (hAmp : AmpereMaxwell F)
    (hD : ∀ t x, timeDeriv F.D t x = 0)
    (hdiv : ∀ t x, div (F.H t) x = 0)
    (hSmoothH : ∀ t x, ContDiffAt ℝ 2 (F.H t) x)
    (t : ℝ) (x : E3) :
    Laplacian.laplacian (F.H t) x = (μ * σ) • timeDeriv F.H t x :=
  diffusion_H F ε μ σ hConst hFar (ampereQuasistatic_of_static_D F hAmp hD)
    hdiv hSmoothH t x

/-- Eq. (1.261) for `E` with `ε = 0` under full Ampère–Maxwell. -/
theorem diffusion_E_of_zero_permittivity (F : EMField) (μ σ : ℝ)
    (hConst : Constitutive F (fun _ => 0) (fun _ => μ) (fun _ => σ))
    (hFar : Faraday F) (hAmp : AmpereMaxwell F)
    (hdiv : ∀ t x, div (F.E t) x = 0)
    (hSmooth : ∀ t x, ContDiffAt ℝ 2 (F.E t) x)
    (hComm : TimeCurlCommutes F.B)
    (t : ℝ) (x : E3) :
    Laplacian.laplacian (F.E t) x = (μ * σ) • timeDeriv F.E t x :=
  diffusion_E F 0 μ σ hConst hFar
    (ampereQuasistatic_of_zero_permittivity F μ σ hConst hAmp)
    hdiv hSmooth hComm t x

/-- Eq. (1.261) for `H` with `ε = 0` under full Ampère–Maxwell. -/
theorem diffusion_H_of_zero_permittivity (F : EMField) (μ σ : ℝ)
    (hConst : Constitutive F (fun _ => 0) (fun _ => μ) (fun _ => σ))
    (hFar : Faraday F) (hAmp : AmpereMaxwell F)
    (hdiv : ∀ t x, div (F.H t) x = 0)
    (hSmoothH : ∀ t x, ContDiffAt ℝ 2 (F.H t) x)
    (t : ℝ) (x : E3) :
    Laplacian.laplacian (F.H t) x = (μ * σ) • timeDeriv F.H t x :=
  diffusion_H F 0 μ σ hConst hFar
    (ampereQuasistatic_of_zero_permittivity F μ σ hConst hAmp)
    hdiv hSmoothH t x

/-! ## Source-free wave equations and static limit -/

/-- The source-free homogeneous wave equation for `E` in a lossless medium
(`σ = 0`), obtained as the `σ = 0` case of Eq. (1.255). -/
theorem wave_E_vacuum (F : EMField) (μ ε : ℝ)
    (hConst : Constitutive F (fun _ => ε) (fun _ => μ) (fun _ => 0))
    (hFar : Faraday F) (hAmp : AmpereMaxwell F)
    (hdiv : ∀ t x, div (F.E t) x = 0)
    (hSmooth : ∀ t x, ContDiffAt ℝ 2 (F.E t) x)
    (hTime : TimeDifferentiable F.E)
    (hTime2 : TimeDerivDifferentiable F.E)
    (hComm : TimeCurlCommutes F.B)
    (t : ℝ) (x : E3) :
    Laplacian.laplacian (F.E t) x = (μ * ε) • timeDeriv2 F.E t x := by
  have h := telegraph_E F μ ε 0 hConst hFar hAmp hdiv hSmooth hTime hTime2
    hComm t x
  simpa using h

/-- The source-free homogeneous wave equation for `H` in a lossless medium
(`σ = 0`), obtained as the `σ = 0` case of Eq. (1.256). -/
theorem wave_H_vacuum (F : EMField) (μ ε : ℝ)
    (hConst : Constitutive F (fun _ => ε) (fun _ => μ) (fun _ => 0))
    (hFar : Faraday F) (hAmp : AmpereMaxwell F)
    (hdiv : ∀ t x, div (F.H t) x = 0)
    (hSmoothH : ∀ t x, ContDiffAt ℝ 2 (F.H t) x)
    (hSpaceE : ∀ t x, DifferentiableAt ℝ (F.E t) x)
    (hSpaceDtE : TimeDerivSpaceDifferentiable F.E)
    (hCommE : TimeCurlCommutes F.E)
    (t : ℝ) (x : E3) :
    Laplacian.laplacian (F.H t) x = (μ * ε) • timeDeriv2 F.H t x := by
  have h := telegraph_H F μ ε 0 hConst hFar hAmp hdiv hSmoothH hSpaceE
    hSpaceDtE hCommE t x
  simpa using h

/-- Static limit of the quasistationary electric-field diffusion equation:
if `∂ₜE = 0`, then `ΔE = 0`. -/
theorem laplace_E_of_static (F : EMField) (ε μ σ : ℝ)
    (hConst : Constitutive F (fun _ => ε) (fun _ => μ) (fun _ => σ))
    (hFar : Faraday F) (hAmp : AmpereQuasistatic F)
    (hdiv : ∀ t x, div (F.E t) x = 0)
    (hSmooth : ∀ t x, ContDiffAt ℝ 2 (F.E t) x)
    (hComm : TimeCurlCommutes F.B)
    (hstatic : ∀ t x, timeDeriv F.E t x = 0)
    (t : ℝ) (x : E3) :
    Laplacian.laplacian (F.E t) x = 0 := by
  rw [diffusion_E F ε μ σ hConst hFar hAmp hdiv hSmooth hComm t x,
    hstatic t x, smul_zero]

/-- Static limit of the quasistationary magnetic-field diffusion equation:
if `∂ₜH = 0`, then `ΔH = 0`. -/
theorem laplace_H_of_static (F : EMField) (ε μ σ : ℝ)
    (hConst : Constitutive F (fun _ => ε) (fun _ => μ) (fun _ => σ))
    (hFar : Faraday F) (hAmp : AmpereQuasistatic F)
    (hdiv : ∀ t x, div (F.H t) x = 0)
    (hSmoothH : ∀ t x, ContDiffAt ℝ 2 (F.H t) x)
    (hstatic : ∀ t x, timeDeriv F.H t x = 0)
    (t : ℝ) (x : E3) :
    Laplacian.laplacian (F.H t) x = 0 := by
  rw [diffusion_H F ε μ σ hConst hFar hAmp hdiv hSmoothH t x,
    hstatic t x, smul_zero]

end Chapter1
