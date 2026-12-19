/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Chapter 1: The electric field of static charges

Formal companion to `CHAPTER_1_Principles.md`.  This file introduces the basic
objects: the vacuum permittivity, the Coulomb constant, the Coulomb potential
and field of a point charge, finite charge systems, and the voltage along a path.

The definitions follow Kaufmann & Donadille, *Principles of Dielectric Logging
Theory*, Chapter 1 (Eq. 1.1 -- 1.18).
-/

import Mathlib

noncomputable section
open scoped Real
open MeasureTheory intervalIntegral InnerProductSpace

namespace Chapter1

/-! ## Space and constants -/

/-- Three-dimensional Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Vacuum permittivity in SI units: `ε₀ = 1 / (36 π) · 10⁻⁹  F·m⁻¹`.

Equivalently `1 / (36 π · 10⁹)`. -/
noncomputable def eps0 : ℝ := 1 / (36 * Real.pi * 10 ^ 9)

lemma eps0_pos : 0 < eps0 := by
  unfold eps0
  positivity

lemma eps0_ne_zero : eps0 ≠ 0 := eps0_pos.ne'

/-- Coulomb constant `k = 1 / (4 π ε₀)`. -/
noncomputable def coulombK : ℝ := 1 / (4 * Real.pi * eps0)

lemma coulombK_pos : 0 < coulombK := by
  unfold coulombK
  exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) eps0_pos)

lemma coulombK_ne_zero : coulombK ≠ 0 := coulombK_pos.ne'

/-! ## Point charge: potential and field -/

/-- Coulomb potential of a point charge `e` located at `q`, evaluated at `x`
(Eq. 1.47, 1.59):
`U(x) = e / (4 π ε₀ · |x - q|)`. -/
noncomputable def coulombPotential (q : E3) (e : ℝ) (x : E3) : ℝ :=
  coulombK * e / dist x q

/-- Coulomb electric field of a point charge `e` located at `q`, evaluated at
`x` (Eq. 1.9 with a point charge, Eq. 1.59):
`E(x) = e / (4 π ε₀) · (x - q) / |x - q|³`. -/
noncomputable def coulombField (q : E3) (e : ℝ) (x : E3) : E3 :=
  (coulombK * e / dist x q ^ 3) • (x - q)

/-! ## Finite systems of charges and the superposition principle -/

variable {ι : Type*}

/-- Electric field of a finite system of point charges `(q i, e i)`, `i ∈ s`.
This is the superposition principle (Eq. 1.6 / Eq. 1.9). -/
noncomputable def fieldOf (s : Finset ι) (q : ι → E3) (e : ι → ℝ) (x : E3) : E3 :=
  ∑ i ∈ s, coulombField (q i) (e i) x

/-- Potential of a finite system of point charges (Eq. 1.48). -/
noncomputable def potentialOf (s : Finset ι) (q : ι → E3) (e : ι → ℝ) (x : E3) : ℝ :=
  ∑ i ∈ s, coulombPotential (q i) (e i) x

/-- **Superposition (field).**  For disjoint finite charge sets, the field of the
union is the sum of the fields. -/
theorem fieldOf_union [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t)
    (q : ι → E3) (e : ι → ℝ) :
    fieldOf (s ∪ t) q e = fieldOf s q e + fieldOf t q e := by
  funext x
  simp [fieldOf, Finset.sum_union h]

/-- **Superposition (potential).** -/
theorem potentialOf_union [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t)
    (q : ι → E3) (e : ι → ℝ) :
    potentialOf (s ∪ t) q e = potentialOf s q e + potentialOf t q e := by
  funext x
  simp [potentialOf, Finset.sum_union h]

/-- A single charge is the singleton system. -/
theorem fieldOf_singleton (i : ι) (q : ι → E3) (e : ι → ℝ) :
    fieldOf {i} q e = coulombField (q i) (e i) := by
  funext x
  simp [fieldOf]

theorem potentialOf_singleton (i : ι) (q : ι → E3) (e : ι → ℝ) :
    potentialOf {i} q e = coulombPotential (q i) (e i) := by
  funext x
  simp [potentialOf]

/-- The empty system has zero field. -/
@[simp] theorem fieldOf_empty (q : ι → E3) (e : ι → ℝ) :
    fieldOf ∅ q e = 0 := by
  funext x
  simp [fieldOf]

/-- The empty system has zero potential. -/
@[simp] theorem potentialOf_empty (q : ι → E3) (e : ι → ℝ) :
    potentialOf ∅ q e = 0 := by
  funext x
  simp [potentialOf]

/-! ## Voltage along a path -/

/-- Voltage of a field `E` along a path `γ` from `a` to `b`:
`V = ∫_γ E · dl` (Eq. 1.18).  The 1-form `E · dl` is represented by the
continuous linear functional `toDual ℝ E3 (E x)`. -/
noncomputable def voltage (E : E3 → E3) {a b : E3} (γ : Path a b) : ℝ :=
  curveIntegral (fun x => toDual ℝ E3 (E x)) γ

end Chapter1
