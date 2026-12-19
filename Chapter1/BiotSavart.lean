/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Biot–Savart kernel and the vector potential

Section 1.2 of Kaufman & Dashevsky, *Principles of Induction Logging* derives
the magnetic field of a constant current from the Biot–Savart law (Eq. 1.80)

`H(a) = (1/4π) ∫ j(p) × (a - p) / |a - p|³ dV`

and shows that it is the curl of the vector potential (Eqs. 1.92–1.93)

`A(a) = (1/4π) ∫ j(p) / |a - p| dV`.

This file proves the pointwise identity behind this derivation for a single
current element `J` at `p`:

* `cross3` — the cross product on `E3`;
* `curl_vecPotKernel` : `curl_a (vecPotKernel J p a) = biotSavartKernel J p a`;
* as a corollary, away from the current element, the Biot–Savart field has
  zero divergence (`div_biotSavartKernel`).
-/

import Chapter1.VectorCalculus
import Chapter1.Gradient

noncomputable section
open scoped Real InnerProductSpace Gradient ContDiff Topology
open InnerProductSpace Filter

namespace Chapter1

/-! ## The cross product on `E3` -/

/-- The cross product in the standard Cartesian coordinates of `E3`. -/
noncomputable def cross3 (u v : E3) : E3 :=
  WithLp.toLp 2 ![
    u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

@[simp] lemma cross3_apply_zero (u v : E3) :
    (cross3 u v) 0 = u 1 * v 2 - u 2 * v 1 := rfl

@[simp] lemma cross3_apply_one (u v : E3) :
    (cross3 u v) 1 = u 2 * v 0 - u 0 * v 2 := rfl

@[simp] lemma cross3_apply_two (u v : E3) :
    (cross3 u v) 2 = u 0 * v 1 - u 1 * v 0 := rfl

lemma cross3_antisymm (u v : E3) : cross3 u v = - cross3 v u := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [cross3] <;> ring

lemma cross3_neg_left (u v : E3) : cross3 (-u) v = - cross3 u v := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [cross3] <;> ring

lemma cross3_smul_left (c : ℝ) (u v : E3) : cross3 (c • u) v = c • cross3 u v := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [cross3] <;> ring

lemma cross3_smul_right (c : ℝ) (u v : E3) : cross3 u (c • v) = c • cross3 u v := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [cross3] <;> ring

/-! ## Gradient of the inverse distance -/

/-- `∇ (1/|x - p|) = -(x - p)/|x - p|³` (Eqs. 1.86–1.87). -/
lemma gradient_inv_dist (p : E3) {x : E3} (hx : x ≠ p) :
    gradient (fun y : E3 => (‖y - p‖)⁻¹) x
      = -((‖x - p‖ ^ 3)⁻¹ • (x - p)) := by
  have h := hasFDerivAt_inv_norm_sub p hx
  rw [gradient, h.fderiv]
  simp

/-- Gradient of `c / |x - p|`. -/
lemma gradient_const_mul_inv_dist (p : E3) (c : ℝ) {x : E3} (hx : x ≠ p) :
    gradient (fun y : E3 => c * (‖y - p‖)⁻¹) x
      = c • (-((‖x - p‖ ^ 3)⁻¹ • (x - p))) := by
  have h := (hasFDerivAt_inv_norm_sub p hx).const_smul c
  have hfun : (c • fun y : E3 => (‖y - p‖)⁻¹)
      = fun y : E3 => c * (‖y - p‖)⁻¹ := by
    funext y; simp [smul_eq_mul]
  rw [hfun] at h
  rw [gradient, h.fderiv]
  simp [map_smul]

/-! ## Curl of `g(x) J` for a constant vector `J` -/

lemma pderiv_smul_const {g : E3 → ℝ} {J : E3} {x : E3}
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pderiv (fun y => g y • J) x i = fderiv ℝ g x (basis3 i) • J := by
  have h := (hg.hasFDerivAt).smul_const J
  unfold pderiv
  rw [h.fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

/-- `curl (g J) = ∇g × J` for a constant vector `J`. -/
lemma curl_smul_const {g : E3 → ℝ} {J : E3} {x : E3}
    (hg : DifferentiableAt ℝ g x) :
    curl (fun y => g y • J) x = cross3 (gradient g x) J := by
  apply PiLp.ext
  intro k
  fin_cases k
  · change (curl (fun y => g y • J) x) 0 = (cross3 (gradient g x) J) 0
    rw [curl_apply_zero, cross3_apply_zero]
    simp only [pderiv_smul_const hg]
    simp [gradient_apply_coord, smul_eq_mul]
  · change (curl (fun y => g y • J) x) 1 = (cross3 (gradient g x) J) 1
    rw [curl_apply_one, cross3_apply_one]
    simp only [pderiv_smul_const hg]
    simp [gradient_apply_coord, smul_eq_mul]
  · change (curl (fun y => g y • J) x) 2 = (cross3 (gradient g x) J) 2
    rw [curl_apply_two, cross3_apply_two]
    simp only [pderiv_smul_const hg]
    simp [gradient_apply_coord, smul_eq_mul]

/-! ## Vector-potential and Biot–Savart kernels -/

/-- Vector-potential kernel of a current element `J` at `p`, observed at `a`
(Eq. 1.93): `(1/4π) J / |a - p|`. -/
noncomputable def vecPotKernel (J p a : E3) : E3 :=
  ((4 * Real.pi)⁻¹ * (‖a - p‖)⁻¹) • J

/-- Biot–Savart kernel of a current element `J` at `p`, observed at `a`
(Eq. 1.80): `(1/4π) J × (a - p) / |a - p|³`. -/
noncomputable def biotSavartKernel (J p a : E3) : E3 :=
  ((4 * Real.pi)⁻¹ * (‖a - p‖ ^ 3)⁻¹) • cross3 J (a - p)

/-- **Eq. (1.92):** the Biot–Savart field of a current element is the curl of
its vector-potential kernel. -/
theorem curl_vecPotKernel (J p : E3) {x : E3} (hx : x ≠ p) :
    curl (fun a => vecPotKernel J p a) x = biotSavartKernel J p x := by
  have hx' : x - p ≠ 0 := sub_ne_zero.mpr hx
  have hr : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr hx'
  have hg : DifferentiableAt ℝ
      (fun a : E3 => (4 * Real.pi)⁻¹ * (‖a - p‖)⁻¹) x := by
    have h := (hasFDerivAt_inv_norm_sub p hx).const_smul (4 * Real.pi)⁻¹
    have hfun : ((4 * Real.pi)⁻¹ • fun y : E3 => (‖y - p‖)⁻¹)
        = fun y : E3 => (4 * Real.pi)⁻¹ * (‖y - p‖)⁻¹ := by
      funext y; simp [smul_eq_mul]
    rw [hfun] at h
    exact h.differentiableAt
  have hcurl : curl (fun a => vecPotKernel J p a) x
      = cross3 (gradient (fun a : E3 => (4 * Real.pi)⁻¹ * (‖a - p‖)⁻¹) x) J := by
    have h := curl_smul_const (g := fun a : E3 => (4 * Real.pi)⁻¹ * (‖a - p‖)⁻¹) (J := J) hg
    simpa [vecPotKernel] using h
  rw [hcurl, gradient_const_mul_inv_dist p (4 * Real.pi)⁻¹ hx]
  unfold biotSavartKernel
  simp only [cross3_neg_left, cross3_smul_left, cross3_antisymm (x - p) J,
    smul_neg, neg_smul, smul_smul, neg_neg]

/-- **Eq. (1.105)–(1.106) for a current element:** away from the current, the
Biot–Savart field has zero divergence. -/
theorem div_biotSavartKernel (J p : E3) {x : E3} (hx : x ≠ p)
    (hCurl : ContDiffAt ℝ 2 (fun a => vecPotKernel J p a) x) :
    div (biotSavartKernel J p) x = 0 := by
  have heq : biotSavartKernel J p =ᶠ[𝓝 x]
      curl (fun a => vecPotKernel J p a) := by
    filter_upwards [(isOpen_compl_singleton (x := p)).mem_nhds hx] with a ha
    exact (curl_vecPotKernel J p ha).symm
  have hfd : fderiv ℝ (biotSavartKernel J p) x
      = fderiv ℝ (curl (fun a => vecPotKernel J p a)) x := heq.fderiv_eq
  have hdiv : div (biotSavartKernel J p) x
      = div (curl (fun a => vecPotKernel J p a)) x := by
    simp only [div, pderiv, hfd]
  rw [hdiv]
  exact div_curl_eq_zero hCurl

end Chapter1
