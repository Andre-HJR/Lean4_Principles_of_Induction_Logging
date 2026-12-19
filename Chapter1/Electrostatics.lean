/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Electrostatics of finite point-charge systems (Coulomb's law, superposition)

This file collects the consequences of Coulomb's law (Eqs. 1.4–1.9) for finite
systems of point charges: the inverse-square norm of the Coulomb field, the
force law, Newton's third law, superposition, `E = -∇U`, path independence of
the voltage and zero circulation.

The analytic core (`∇(1/|x - q|) = -(x - q)/|x - q|³`, the fundamental theorem
for curve integrals of gradients and the Coulomb potential) is in
`Chapter1.Gradient` and `Chapter1.Voltage`; this file adds the electrostatic
consequences and the finite-system statements.
-/

import Chapter1.Basic
import Chapter1.Gradient
import Chapter1.Voltage

noncomputable section
open scoped Real Gradient Interval Topology
open MeasureTheory intervalIntegral Set InnerProductSpace

namespace Chapter1

/-! ## Norm and direction of the Coulomb field -/

/-- The magnitude of the Coulomb field is inverse-square:
`|E(x)| = |k e| / |x - q|²` (Eq. 1.4 / 1.9). -/
theorem norm_coulombField (q : E3) (e : ℝ) {x : E3} (hx : x ≠ q) :
    ‖coulombField q e x‖ = |coulombK * e| / dist x q ^ 2 := by
  have hd : dist x q ≠ 0 := dist_ne_zero.mpr hx
  have hd' : ‖x - q‖ ≠ 0 := by simpa [dist_eq_norm] using hd
  unfold coulombField
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, dist_eq_norm]
  have hnorm : |‖x - q‖| = ‖x - q‖ := abs_of_nonneg (norm_nonneg _)
  rw [hnorm]
  field_simp [hd']

/-- The Coulomb field on the ray from `q` through `x`. -/
theorem coulombField_eq_smul_sub (q : E3) (e : ℝ) (x : E3) :
    coulombField q e x = (coulombK * e / dist x q ^ 3) • (x - q) := rfl

/-- Coulomb's force on a charge `e_a` at `a` due to a charge `e_q` at `q`
(Eq. 1.4). -/
noncomputable def coulombForce (q : E3) (e_q : ℝ) (a : E3) (e_a : ℝ) : E3 :=
  e_a • coulombField q e_q a

/-- **Action–reaction (Eq. 1.4):** the force of `q` on `a` is the negative of
the force of `a` on `q`. -/
theorem coulombForce_antisymm (q a : E3) (e_q e_a : ℝ) :
    coulombForce q e_q a e_a = - coulombForce a e_a q e_q := by
  unfold coulombForce coulombField
  rw [dist_comm q a]
  rw [show q - a = -(a - q) by abel]
  simp only [smul_neg, smul_smul, neg_neg]
  congr 1
  ring

/-! ## Superposition and the potential of a finite charge system -/

variable {ι : Type*}

/-- **Superposition with potential (Eqs. 1.51, 1.58):** away from the charges,
the field of a finite system of point charges is minus the gradient of the sum
of the Coulomb potentials. -/
theorem fieldOf_eq_neg_gradient_potential (s : Finset ι) (q : ι → E3) (e : ι → ℝ)
    {x : E3} (hx : ∀ i ∈ s, x ≠ q i) :
    fieldOf s q e x = - gradient (potentialOf s q e) x := by
  have hderiv : fderiv ℝ (potentialOf s q e) x
      = ∑ i ∈ s, fderiv ℝ (coulombPotential (q i) (e i)) x := by
    have hfun : potentialOf s q e
        = fun y => ∑ i ∈ s, coulombPotential (q i) (e i) y := rfl
    rw [hfun, fderiv_fun_sum (u := s)
      (A := fun i y => coulombPotential (q i) (e i) y)
      (fun i hi => (contDiffAt_coulombPotential (q i) (e i) (hx i hi)).differentiableAt
        (by norm_num))]
  have hgrad : gradient (potentialOf s q e) x
      = ∑ i ∈ s, gradient (coulombPotential (q i) (e i)) x := by
    unfold gradient
    rw [hderiv, map_sum]
  have hsingle : ∀ i ∈ s,
      gradient (coulombPotential (q i) (e i)) x = - coulombField (q i) (e i) x := by
    intro i hi
    have h := (hasGradientAt_coulombPotential (q i) (e i) (hx i hi)).hasFDerivAt
    have hsymm := (toDual ℝ E3).symm_apply_apply (- coulombField (q i) (e i) x)
    simpa [gradient, h.fderiv] using hsymm
  rw [hgrad, Finset.sum_congr rfl hsingle, Finset.sum_neg_distrib]
  simp [fieldOf, Finset.sum_neg_distrib]

/-- The potential of a finite system is `C¹` away from the charges. -/
theorem contDiffAt_potentialOf (s : Finset ι) (q : ι → E3) (e : ι → ℝ)
    {x : E3} (hx : ∀ i ∈ s, x ≠ q i) :
    ContDiffAt ℝ 1 (potentialOf s q e) x := by
  have hfun : potentialOf s q e
      = fun y => ∑ i ∈ s, coulombPotential (q i) (e i) y := rfl
  rw [hfun]
  exact ContDiffAt.sum (fun i hi => contDiffAt_coulombPotential (q i) (e i) (hx i hi))

/-- **Eq. (1.44) / (1.54) for a finite system:** along a path avoiding the
charges, the voltage is the drop of the potential. -/
theorem voltage_fieldOf_eq_potential_sub (s : Finset ι) (q : ι → E3) (e : ι → ℝ)
    {a b : E3} (γ : Path a b) (hγ : ContDiffOn ℝ 1 γ.extend (Set.Icc 0 1))
    (havoid : ∀ t, ∀ i ∈ s, γ.extend t ≠ q i) :
    voltage (fieldOf s q e) γ = potentialOf s q e a - potentialOf s q e b := by
  apply voltage_eq_potential_sub (potentialOf s q e) (fieldOf s q e) γ hγ
  · rintro x ⟨t, rfl⟩
    exact contDiffAt_potentialOf s q e (havoid t)
  · rintro x ⟨t, rfl⟩
    exact fieldOf_eq_neg_gradient_potential s q e (havoid t)

/-- **Eq. (1.44) for a finite system:** the voltage is path independent. -/
theorem voltage_fieldOf_path_independent (s : Finset ι) (q : ι → E3) (e : ι → ℝ)
    {a b : E3} (γ₁ γ₂ : Path a b)
    (hγ₁ : ContDiffOn ℝ 1 γ₁.extend (Set.Icc 0 1))
    (hγ₂ : ContDiffOn ℝ 1 γ₂.extend (Set.Icc 0 1))
    (h₁ : ∀ t, ∀ i ∈ s, γ₁.extend t ≠ q i)
    (h₂ : ∀ t, ∀ i ∈ s, γ₂.extend t ≠ q i) :
    voltage (fieldOf s q e) γ₁ = voltage (fieldOf s q e) γ₂ := by
  rw [voltage_fieldOf_eq_potential_sub s q e γ₁ hγ₁ h₁,
    voltage_fieldOf_eq_potential_sub s q e γ₂ hγ₂ h₂]

/-- **Eq. (1.46) for a finite system:** zero circulation around a closed path. -/
theorem voltage_fieldOf_closed_path_zero (s : Finset ι) (q : ι → E3) (e : ι → ℝ)
    {a : E3} (γ : Path a a) (hγ : ContDiffOn ℝ 1 γ.extend (Set.Icc 0 1))
    (havoid : ∀ t, ∀ i ∈ s, γ.extend t ≠ q i) :
    voltage (fieldOf s q e) γ = 0 := by
  rw [voltage_fieldOf_eq_potential_sub s q e γ hγ havoid]
  ring

/-! ## Superposition of fields -/

/-- Superposition is additive over disjoint subsets of charges. -/
theorem fieldOf_union' [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t)
    (q : ι → E3) (e : ι → ℝ) :
    fieldOf (s ∪ t) q e = fieldOf s q e + fieldOf t q e := by
  funext x
  simp [fieldOf, Finset.sum_union h]

/-- Superposition is additive for potentials over disjoint subsets. -/
theorem potentialOf_union' [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t)
    (q : ι → E3) (e : ι → ℝ) :
    potentialOf (s ∪ t) q e = potentialOf s q e + potentialOf t q e := by
  funext x
  simp [potentialOf, Finset.sum_union h]

end Chapter1
