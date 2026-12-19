/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Voltage, potential and path independence

This file formalizes Eq. (1.17) -- (1.19) of Kaufmann & Donadille,
*Principles of Dielectric Logging Theory*, Chapter 1.

The two central facts of electrostatics are:

* the voltage along a path is the curve integral of the field,
  `V(γ) = ∫_γ E · dl` (Eq. 1.18);
* if the field is the negative gradient of a potential, `E = -∇U`, then
  `V(γ) = U(a) - U(b)` (Eq. 1.19).  In particular the voltage depends only
  on the endpoints (path independence), and the circulation along a closed
  path vanishes.

The first statement is the definition `voltage`; the second is proved here
from the fundamental theorem of calculus applied to `t ↦ U(γ(t))`.
-/

import Chapter1.Basic
import Chapter1.Gradient

noncomputable section
open scoped Real Gradient Interval Topology
open MeasureTheory intervalIntegral Set InnerProductSpace

namespace Chapter1

/-! ## The curve integral depends only on the values of the form on the path -/

/-- If two 1-forms agree on the range of a path, their curve integrals agree. -/
theorem curveIntegral_congr_of_eqOn_range {ω ω' : E3 → E3 →L[ℝ] ℝ} {a b : E3}
    (γ : Path a b) (h : ∀ x ∈ Set.range γ.extend, ω x = ω' x) :
    curveIntegral ω γ = curveIntegral ω' γ := by
  have hfun : curveIntegralFun ω γ = curveIntegralFun ω' γ := by
    funext t
    rw [curveIntegralFun_def, curveIntegralFun_def]
    rw [h (γ.extend t) ⟨t, rfl⟩]
  rw [curveIntegral_def, curveIntegral_def, hfun]

/-! ## The fundamental theorem for the curve integral of a gradient -/

/-- **Eq. (1.19), integral form.**  If `U` is `C¹` around every point of the
range of a `C¹` path `γ`, then
`∫_γ ∇U · dl = U(b) - U(a)`.

(With `E = -∇U` this gives `∫_γ E · dl = U(a) - U(b)`.) -/
theorem curveIntegral_gradient (U : E3 → ℝ) {a b : E3} (γ : Path a b)
    (hγ : ContDiffOn ℝ 1 γ.extend (Set.Icc 0 1))
    (hU : ∀ x ∈ Set.range γ.extend, ContDiffAt ℝ 1 U x) :
    curveIntegral (fun x => toDual ℝ E3 (gradient U x)) γ = U b - U a := by
  -- rewrite the curve integral as an interval integral
  rw [curveIntegral_eq_intervalIntegral_deriv]
  -- the composed function `t ↦ U(γ(t))` is `C¹` on `[0, 1]`
  have hUrange : ContDiffOn ℝ 1 U (Set.range γ.extend) :=
    fun x hx => (hU x hx).contDiffWithinAt
  have hf : ContDiffOn ℝ 1 (fun t : ℝ => U (γ.extend t)) (Set.Icc 0 1) :=
    hUrange.comp hγ (fun t _ => ⟨t, rfl⟩)
  -- identify the integrands almost everywhere, then apply the fundamental
  -- theorem of calculus (the endpoints of `γ` are `a` and `b`)
  have hcongr :
      (∫ t in (0 : ℝ)..1, ((toDual ℝ E3) (gradient U (γ.extend t))) (deriv γ.extend t))
        = ∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => U (γ.extend s)) t := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1), ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hI : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hunique : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
      uniqueDiffOn_Icc_zero_one t htI
    -- chain rule, within the interval
    have hγ' : HasDerivWithinAt γ.extend (derivWithin γ.extend (Set.Icc (0 : ℝ) 1) t)
        (Set.Icc (0 : ℝ) 1) t :=
      (hγ.differentiableOn_one t htI).hasDerivWithinAt
    have hU' : HasFDerivAt U (fderiv ℝ U (γ.extend t)) (γ.extend t) :=
      ((hU (γ.extend t) ⟨t, rfl⟩).differentiableAt_one).hasFDerivAt
    have hchain : HasDerivWithinAt (fun s : ℝ => U (γ.extend s))
        (fderiv ℝ U (γ.extend t) (derivWithin γ.extend (Set.Icc (0 : ℝ) 1) t))
        (Set.Icc (0 : ℝ) 1) t :=
      HasFDerivAt.comp_hasDerivWithinAt t hU' hγ'
    have hderiv : derivWithin (fun s : ℝ => U (γ.extend s)) (Set.Icc (0 : ℝ) 1) t
        = fderiv ℝ U (γ.extend t) (derivWithin γ.extend (Set.Icc (0 : ℝ) 1) t) :=
      hchain.derivWithin hunique
    -- replace the two-sided derivatives by within-derivatives at interior points
    rw [← derivWithin_of_mem_nhds hI, ← derivWithin_of_mem_nhds hI, hderiv]
    -- identify `fderiv` with the inner product against the gradient
    rw [toDual_apply_apply]
    exact inner_gradient_left
  rw [hcongr, intervalIntegral.integral_deriv_of_contDiffOn_Icc hf zero_le_one,
    γ.extend_one, γ.extend_zero]

/-! ## Voltage and the potential -/

/-- **Eq. (1.18) and (1.19).**  If the field is `E = -∇U` along the path, then
the voltage equals the drop of the potential:
`V(γ) = U(a) - U(b)`. -/
theorem voltage_eq_potential_sub (U : E3 → ℝ) (E : E3 → E3) {a b : E3}
    (γ : Path a b) (hγ : ContDiffOn ℝ 1 γ.extend (Set.Icc 0 1))
    (hU : ∀ x ∈ Set.range γ.extend, ContDiffAt ℝ 1 U x)
    (hE : ∀ x ∈ Set.range γ.extend, E x = - gradient U x) :
    voltage E γ = U a - U b := by
  unfold voltage
  calc
    curveIntegral (fun x => toDual ℝ E3 (E x)) γ
        = curveIntegral (fun x => - toDual ℝ E3 (gradient U x)) γ := by
          apply curveIntegral_congr_of_eqOn_range
          rintro x ⟨t, rfl⟩
          rw [hE (γ.extend t) ⟨t, rfl⟩, map_neg]
    _ = - curveIntegral (fun x => toDual ℝ E3 (gradient U x)) γ := by
          rw [show (fun x => - toDual ℝ E3 (gradient U x))
              = -(fun x => toDual ℝ E3 (gradient U x)) from rfl]
          rw [curveIntegral_neg]
    _ = - (U b - U a) := by rw [curveIntegral_gradient U γ hγ hU]
    _ = U a - U b := by ring

/-- **Eq. (1.19), path independence.**  The voltage between two points of a
static field `E = -∇U` depends only on the endpoints. -/
theorem voltage_path_independent (U : E3 → ℝ) (E : E3 → E3) (hU : ∀ x, ContDiffAt ℝ 1 U x)
    (hE : ∀ x, E x = - gradient U x) {a b : E3} (γ₁ γ₂ : Path a b)
    (hγ₁ : ContDiffOn ℝ 1 γ₁.extend (Set.Icc 0 1))
    (hγ₂ : ContDiffOn ℝ 1 γ₂.extend (Set.Icc 0 1)) :
    voltage E γ₁ = voltage E γ₂ := by
  rw [voltage_eq_potential_sub U E γ₁ hγ₁ (fun x _ => hU x) (fun x _ => hE x),
    voltage_eq_potential_sub U E γ₂ hγ₂ (fun x _ => hU x) (fun x _ => hE x)]

/-- **Eq. (1.30) (circulation).**  The circulation of a static field
`E = -∇U` along a closed path vanishes. -/
theorem voltage_closed_path_zero (U : E3 → ℝ) (E : E3 → E3) (hU : ∀ x, ContDiffAt ℝ 1 U x)
    (hE : ∀ x, E x = - gradient U x) {a : E3} (γ : Path a a)
    (hγ : ContDiffOn ℝ 1 γ.extend (Set.Icc 0 1)) :
    voltage E γ = 0 := by
  rw [voltage_eq_potential_sub U E γ hγ (fun x _ => hU x) (fun x _ => hE x)]
  ring

/-! ## Application: the field of a point charge -/

/-- The Coulomb potential of a point charge is `C¹` at every point different
from the location of the charge. -/
lemma contDiffAt_coulombPotential (q : E3) (e : ℝ) {x : E3} (hx : x ≠ q) :
    ContDiffAt ℝ 1 (coulombPotential q e) x := by
  have hsub : ContDiffAt ℝ 1 (fun y : E3 => y - q) x := by
    simpa using (contDiffAt_id (x := x)).sub (contDiffAt_const (x := x) (c := q))
  have hne : x - q ≠ 0 := sub_ne_zero.mpr hx
  have hdist : ContDiffAt ℝ 1 (fun y : E3 => dist y q) x := by
    simpa [dist_eq_norm] using hsub.norm ℝ hne
  have hfrac : ContDiffAt ℝ 1 (fun y : E3 => coulombK * e / dist y q) x :=
    ContDiffAt.div (contDiffAt_const (x := x) (c := coulombK * e)) hdist
      (by simpa [dist_eq_norm] using hne)
  exact hfrac

/-- **Eq. (1.59) + (1.19).**  Along a `C¹` path that avoids the charge, the
voltage of the Coulomb field is the drop of the Coulomb potential. -/
theorem voltage_coulombField_eq_potential_sub (q : E3) (e : ℝ) {a b : E3}
    (γ : Path a b) (hγ : ContDiffOn ℝ 1 γ.extend (Set.Icc 0 1))
    (havoid : ∀ t, γ.extend t ≠ q) :
    voltage (coulombField q e) γ
      = coulombPotential q e a - coulombPotential q e b := by
  apply voltage_eq_potential_sub (coulombPotential q e) (coulombField q e) γ hγ
  · rintro x ⟨t, rfl⟩
    exact contDiffAt_coulombPotential q e (havoid t)
  · rintro x ⟨t, rfl⟩
    exact coulombField_eq_neg_gradient q e (havoid t)

/-- **Eq. (1.19) for a point charge**: the voltage is independent of the path
(from `a` to `b` avoiding the charge). -/
theorem voltage_coulombField_path_independent (q : E3) (e : ℝ) {a b : E3}
    (γ₁ γ₂ : Path a b) (hγ₁ : ContDiffOn ℝ 1 γ₁.extend (Set.Icc 0 1))
    (hγ₂ : ContDiffOn ℝ 1 γ₂.extend (Set.Icc 0 1))
    (h₁ : ∀ t, γ₁.extend t ≠ q) (h₂ : ∀ t, γ₂.extend t ≠ q) :
    voltage (coulombField q e) γ₁ = voltage (coulombField q e) γ₂ := by
  rw [voltage_coulombField_eq_potential_sub q e γ₁ hγ₁ h₁,
    voltage_coulombField_eq_potential_sub q e γ₂ hγ₂ h₂]

end Chapter1
