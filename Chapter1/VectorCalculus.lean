/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Vector calculus on `E3`: gradient, divergence, curl, Laplacian

This file supplies the differential operators used throughout the formalization
of Chapter 1 of Kaufman & Dashevsky, *Principles of Induction Logging*:

* `pderiv F x i` — the directional derivative of a vector field `F` at `x`
  along the `i`-th standard basis vector;
* `div F x` — the divergence `∂₁F₁ + ∂₂F₂ + ∂₃F₃` (Eq. 1.37, 1.70, 1.106);
* `curl F x` — the curl of a vector field (Eq. 1.48, 1.110, 1.185);
* `D2 F x j i k` — second partial derivatives of the components of `F`;
* the classical identities, for `C²` fields:
  - `div_grad_eq_laplacian` : `div (∇f) = Δf`;
  - `curl_gradient_eq_zero` : `curl (∇f) = 0` (Eq. 1.48);
  - `div_curl_eq_zero` : `div (curl F) = 0` (Eq. 1.105–1.106);
  - `curl_curl_eq_grad_div_sub_laplacian` :
    `curl (curl F) = ∇(div F) - ΔF`
    (the vector identity used to derive Eqs. 1.255–1.256 and 1.273).
-/

import Chapter1.Basic

noncomputable section
open scoped Real InnerProductSpace Gradient ContDiff Topology
open InnerProductSpace Filter

namespace Chapter1

/-! ## The standard basis and coordinates -/

/-- The standard orthonormal basis of `E3`. -/
abbrev basis3 : Fin 3 → E3 := fun i => EuclideanSpace.basisFun (Fin 3) ℝ i

@[simp] lemma basis3_inner (i : Fin 3) (x : E3) : inner ℝ (basis3 i) x = x i := by
  rw [basis3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp

lemma coord_eq_inner (x : E3) (i : Fin 3) : x i = inner ℝ (basis3 i) x :=
  (basis3_inner i x).symm

lemma basis3_inner_basis3 (i j : Fin 3) :
    inner ℝ (basis3 i) (basis3 j) = if i = j then 1 else 0 := by
  rw [basis3_inner]
  simp [basis3, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

/-! ## First derivatives -/

/-- Directional derivative of `F : E3 → E3` at `x` along the `i`-th standard
basis vector. -/
noncomputable def pderiv (F : E3 → E3) (x : E3) (i : Fin 3) : E3 :=
  fderiv ℝ F x (basis3 i)

/-- The divergence `∂₁F₁ + ∂₂F₂ + ∂₃F₃` (Eqs. 1.37, 1.70, 1.106, 1.252). -/
noncomputable def div (F : E3 → E3) (x : E3) : ℝ :=
  ∑ i : Fin 3, pderiv F x i i

/-- The curl of a vector field in Cartesian coordinates (Eqs. 1.48, 1.110, 1.185). -/
noncomputable def curl (F : E3 → E3) (x : E3) : E3 :=
  WithLp.toLp 2 ![
    pderiv F x 1 2 - pderiv F x 2 1,
    pderiv F x 2 0 - pderiv F x 0 2,
    pderiv F x 0 1 - pderiv F x 1 0]

@[simp] lemma curl_apply_zero (F : E3 → E3) (x : E3) :
    (curl F x) 0 = pderiv F x 1 2 - pderiv F x 2 1 := rfl

@[simp] lemma curl_apply_one (F : E3 → E3) (x : E3) :
    (curl F x) 1 = pderiv F x 2 0 - pderiv F x 0 2 := rfl

@[simp] lemma curl_apply_two (F : E3 → E3) (x : E3) :
    (curl F x) 2 = pderiv F x 0 1 - pderiv F x 1 0 := rfl

/-- Coordinate form of the gradient: `(∇f)_i = ∂_i f`. -/
lemma gradient_apply_coord (f : E3 → ℝ) (x : E3) (i : Fin 3) :
    (gradient f x) i = fderiv ℝ f x (basis3 i) := by
  have h1 : (gradient f x) i = inner ℝ (gradient f x) (basis3 i) := by
    rw [real_inner_comm]
    exact (basis3_inner i (gradient f x)).symm
  rw [h1]
  change inner ℝ ((toDual ℝ E3).symm (fderiv ℝ f x)) (basis3 i) = _
  rw [toDual_symm_apply]

/-- Chain rule for a partial derivative along a coordinate projection. -/
lemma pderiv_eq_fderiv_coord (F : E3 → E3) {x : E3} (hF : DifferentiableAt ℝ F x)
    (i k : Fin 3) :
    pderiv F x i k = fderiv ℝ (fun y => F y k) x (basis3 i) := by
  have hcoord : HasFDerivAt (fun y => F y k)
      ((PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℝ) k).comp
        (fderiv ℝ F x)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (F x) k).comp x
      hF.hasFDerivAt
  rw [hcoord.fderiv]
  rfl

/-! ## Second derivatives -/

/-- Second partial derivatives of the components of `F`:
`D2 F x j i k = ∂_j ∂_i F_k(x)`. -/
noncomputable def D2 (F : E3 → E3) (x : E3) (j i : Fin 3) (k : Fin 3) : ℝ :=
  (fderiv ℝ (fderiv ℝ F) x (basis3 j) (basis3 i)) k

/-- First-order differentiability of the second partials of a `C²` field. -/
lemma hasFDerivAt_pderiv_coord {F : E3 → E3} {x : E3} (hF : ContDiffAt ℝ 2 F x)
    (i k : Fin 3) :
    HasFDerivAt (fun y => pderiv F y i k)
      ((PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℝ) k).comp
        ((ContinuousLinearMap.apply ℝ E3 (basis3 i)).comp
          (fderiv ℝ (fderiv ℝ F) x))) x := by
  have hFd : DifferentiableAt ℝ (fderiv ℝ F) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) x :=
      hF.fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    hFd.hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ F y (basis3 i))
      ((ContinuousLinearMap.apply ℝ E3 (basis3 i)).comp
        (fderiv ℝ (fderiv ℝ F) x)) x :=
    (ContinuousLinearMap.apply ℝ E3 (basis3 i)).hasFDerivAt.comp x hD
  exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ)
    (fderiv ℝ F x (basis3 i)) k).comp x h1

/-- Evaluating the derivative of `pderiv F · i k` gives `D2`. -/
lemma fderiv_pderiv_coord_apply {F : E3 → E3} {x : E3} (hF : ContDiffAt ℝ 2 F x)
    (j i k : Fin 3) :
    fderiv ℝ (fun y => pderiv F y i k) x (basis3 j) = D2 F x j i k := by
  rw [(hasFDerivAt_pderiv_coord hF i k).fderiv]
  rfl

/-- Symmetry of second partial derivatives (Schwarz/Clairaut). -/
lemma D2_symm {F : E3 → E3} {x : E3} (hF : ContDiffAt ℝ 2 F x)
    (j i k : Fin 3) : D2 F x j i k = D2 F x i j k := by
  have hs := (hF.isSymmSndFDerivAt (by simp)).eq (basis3 j) (basis3 i)
  exact congrArg (fun v : E3 => v k) hs

/-! ## Linearity of divergence -/

lemma div_add {F G : E3 → E3} {x : E3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    div (fun y => F y + G y) x = div F x + div G x := by
  unfold div pderiv
  have h : ∀ i : Fin 3,
      fderiv ℝ (fun y => F y + G y) x (basis3 i) i
        = fderiv ℝ F x (basis3 i) i + fderiv ℝ G x (basis3 i) i := by
    intro i
    rw [fderiv_fun_add hF hG]
    rfl
  simp only [h, Finset.sum_add_distrib]

lemma div_neg (F : E3 → E3) (x : E3) :
    div (fun y => - F y) x = - div F x := by
  unfold div pderiv
  have h : ∀ i : Fin 3,
      fderiv ℝ (fun y => - F y) x (basis3 i) i = -(fderiv ℝ F x (basis3 i) i) := by
    intro i
    rw [fderiv_fun_neg]
    rfl
  simp only [h, Finset.sum_neg_distrib]

lemma div_const_smul (c : ℝ) {F : E3 → E3} {x : E3} (hF : DifferentiableAt ℝ F x) :
    div (fun y => c • F y) x = c * div F x := by
  unfold div pderiv
  have h : ∀ i : Fin 3,
      fderiv ℝ (fun y => c • F y) x (basis3 i) i = c * (fderiv ℝ F x (basis3 i) i) := by
    intro i
    rw [fderiv_fun_const_smul hF c]
    rfl
  simp only [h, Finset.mul_sum]

/-! ## The Laplace operator -/

/-- The trace formula for the Laplacian of a vector field. -/
lemma laplacian_apply_coord (F : E3 → E3) (x : E3) (i : Fin 3) :
    (Laplacian.laplacian F x) i = ∑ j : Fin 3, D2 F x j j i := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis F
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, basis3, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

/-- Differentiability of `y ↦ ∇f(y)` for a `C²` scalar function. -/
lemma hasFDerivAt_gradient {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (fun y => gradient f y)
      (((toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ f) x)) x := by
  let L : StrongDual ℝ E3 →L[ℝ] E3 :=
    (toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hL : HasFDerivAt L L (fderiv ℝ f x) := L.hasFDerivAt
  have hfun : (fun y => gradient f y) = L ∘ (fun y => fderiv ℝ f y) := by
    funext y; rfl
  rw [hfun]
  exact hL.comp x hfd.hasFDerivAt

/-- Coordinate formula for the derivative of the gradient. -/
lemma fderiv_gradient_apply {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x)
    (j i : Fin 3) :
    (fderiv ℝ (fun y => gradient f y) x (basis3 j)) i
      = fderiv ℝ (fderiv ℝ f) x (basis3 j) (basis3 i) := by
  let L : StrongDual ℝ E3 →L[ℝ] E3 :=
    (toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h := hasFDerivAt_gradient (f := f) hf
  rw [h.fderiv]
  change (L (fderiv ℝ (fderiv ℝ f) x (basis3 j))) i = _
  rw [coord_eq_inner, real_inner_comm]
  change inner ℝ ((toDual ℝ E3).symm (fderiv ℝ (fderiv ℝ f) x (basis3 j))) (basis3 i) = _
  rw [toDual_symm_apply]

/-- Partial derivatives of the gradient of a scalar function. -/
lemma pderiv_gradient_coord {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x)
    (j i : Fin 3) :
    pderiv (fun y => gradient f y) x j i
      = fderiv ℝ (fderiv ℝ f) x (basis3 j) (basis3 i) :=
  fderiv_gradient_apply hf j i

/-- `div (∇f) = Δf` (Eqs. 1.59–1.61). -/
theorem div_grad_eq_laplacian {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    div (fun y => gradient f y) x = Laplacian.laplacian f x := by
  have hdiv : div (fun y => gradient f y) x
      = ∑ j : Fin 3, fderiv ℝ (fderiv ℝ f) x (basis3 j) (basis3 j) := by
    unfold div
    exact Finset.sum_congr rfl (fun j _ => pderiv_gradient_coord hf j j)
  rw [hdiv, laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, basis3, Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ## The curl-free identity `curl (∇f) = 0` -/

theorem curl_gradient_eq_zero {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    curl (fun y => gradient f y) x = 0 := by
  ext k
  fin_cases k
  · change (curl (fun y => gradient f y) x) 0 = (0 : E3) 0
    rw [curl_apply_zero, pderiv_gradient_coord hf, pderiv_gradient_coord hf]
    rw [(hf.isSymmSndFDerivAt (by simp)).eq (basis3 1) (basis3 2)]
    simp
  · change (curl (fun y => gradient f y) x) 1 = (0 : E3) 1
    rw [curl_apply_one, pderiv_gradient_coord hf, pderiv_gradient_coord hf]
    rw [(hf.isSymmSndFDerivAt (by simp)).eq (basis3 2) (basis3 0)]
    simp
  · change (curl (fun y => gradient f y) x) 2 = (0 : E3) 2
    rw [curl_apply_two, pderiv_gradient_coord hf, pderiv_gradient_coord hf]
    rw [(hf.isSymmSndFDerivAt (by simp)).eq (basis3 0) (basis3 1)]
    simp

/-! ## Divergence and curl of `C²` vector fields -/

/-- `curl F` is differentiable at a point where `F` is `C²`. -/
lemma differentiableAt_curl {F : E3 → E3} {x : E3} (hF : ContDiffAt ℝ 2 F x) :
    DifferentiableAt ℝ (curl F) x := by
  rw [differentiableAt_piLp]
  intro k
  fin_cases k
  · change DifferentiableAt ℝ (fun y => curl F y 0) x
    have hfun : (fun y => curl F y 0)
        = fun y => pderiv F y 1 2 - pderiv F y 2 1 := by
      funext y; simp
    rw [hfun]
    exact (hasFDerivAt_pderiv_coord hF 1 2).differentiableAt.sub
      (hasFDerivAt_pderiv_coord hF 2 1).differentiableAt
  · change DifferentiableAt ℝ (fun y => curl F y 1) x
    have hfun : (fun y => curl F y 1)
        = fun y => pderiv F y 2 0 - pderiv F y 0 2 := by
      funext y; simp
    rw [hfun]
    exact (hasFDerivAt_pderiv_coord hF 2 0).differentiableAt.sub
      (hasFDerivAt_pderiv_coord hF 0 2).differentiableAt
  · change DifferentiableAt ℝ (fun y => curl F y 2) x
    have hfun : (fun y => curl F y 2)
        = fun y => pderiv F y 0 1 - pderiv F y 1 0 := by
      funext y; simp
    rw [hfun]
    exact (hasFDerivAt_pderiv_coord hF 0 1).differentiableAt.sub
      (hasFDerivAt_pderiv_coord hF 1 0).differentiableAt

/-- The second-derivative table attached to `curl F`. -/
noncomputable def curlD2 (F : E3 → E3) (x : E3) (j : Fin 3) : Fin 3 → ℝ :=
  ![D2 F x j 1 2 - D2 F x j 2 1,
    D2 F x j 2 0 - D2 F x j 0 2,
    D2 F x j 0 1 - D2 F x j 1 0]

/-- Partial derivatives of the curl, in terms of second derivatives of `F`. -/
lemma pderiv_curl_coord {F : E3 → E3} {x : E3} (hF : ContDiffAt ℝ 2 F x)
    (j k : Fin 3) :
    pderiv (curl F) x j k = curlD2 F x j k := by
  rw [pderiv_eq_fderiv_coord (curl F) (differentiableAt_curl hF) j k]
  fin_cases k
  · change fderiv ℝ (fun y => curl F y 0) x (basis3 j) = curlD2 F x j 0
    have hfun : (fun y => curl F y 0)
        = fun y => pderiv F y 1 2 - pderiv F y 2 1 := by
      funext y; simp
    rw [hfun, fderiv_fun_sub (hasFDerivAt_pderiv_coord hF 1 2).differentiableAt
      (hasFDerivAt_pderiv_coord hF 2 1).differentiableAt]
    rw [ContinuousLinearMap.sub_apply, fderiv_pderiv_coord_apply hF j 1 2,
      fderiv_pderiv_coord_apply hF j 2 1]
    simp [curlD2]
  · change fderiv ℝ (fun y => curl F y 1) x (basis3 j) = curlD2 F x j 1
    have hfun : (fun y => curl F y 1)
        = fun y => pderiv F y 2 0 - pderiv F y 0 2 := by
      funext y; simp
    rw [hfun, fderiv_fun_sub (hasFDerivAt_pderiv_coord hF 2 0).differentiableAt
      (hasFDerivAt_pderiv_coord hF 0 2).differentiableAt]
    rw [ContinuousLinearMap.sub_apply, fderiv_pderiv_coord_apply hF j 2 0,
      fderiv_pderiv_coord_apply hF j 0 2]
    simp [curlD2]
  · change fderiv ℝ (fun y => curl F y 2) x (basis3 j) = curlD2 F x j 2
    have hfun : (fun y => curl F y 2)
        = fun y => pderiv F y 0 1 - pderiv F y 1 0 := by
      funext y; simp
    rw [hfun, fderiv_fun_sub (hasFDerivAt_pderiv_coord hF 0 1).differentiableAt
      (hasFDerivAt_pderiv_coord hF 1 0).differentiableAt]
    rw [ContinuousLinearMap.sub_apply, fderiv_pderiv_coord_apply hF j 0 1,
      fderiv_pderiv_coord_apply hF j 1 0]
    simp [curlD2]

/-- Coordinate formula for `∂_i (div F)`. -/
lemma fderiv_div_apply {F : E3 → E3} {x : E3} (hF : ContDiffAt ℝ 2 F x) (i : Fin 3) :
    fderiv ℝ (div F) x (basis3 i) = ∑ k : Fin 3, D2 F x i k k := by
  have hfun : div F = fun y => ∑ k : Fin 3, pderiv F y k k := rfl
  rw [hfun, fderiv_fun_sum]
  · rw [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact fderiv_pderiv_coord_apply hF i k k
  · intro k _
    exact (hasFDerivAt_pderiv_coord hF k k).differentiableAt

/-- **Eqs. (1.105)–(1.106):** the divergence of a curl vanishes. -/
theorem div_curl_eq_zero {F : E3 → E3} {x : E3} (hF : ContDiffAt ℝ 2 F x) :
    div (curl F) x = 0 := by
  unfold div
  rw [Fin.sum_univ_three]
  simp only [pderiv_curl_coord hF]
  simp only [curlD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 : D2 F x 0 1 2 = D2 F x 1 0 2 := D2_symm hF 0 1 2
  have h2 : D2 F x 0 2 1 = D2 F x 2 0 1 := D2_symm hF 0 2 1
  have h3 : D2 F x 1 2 0 = D2 F x 2 1 0 := D2_symm hF 1 2 0
  rw [h1, h2, h3]
  ring

/-- **The curl–curl identity:**
`curl (curl F) = ∇(div F) - Δ F` for a `C²` vector field. -/
theorem curl_curl_eq_grad_div_sub_laplacian {F : E3 → E3} {x : E3}
    (hF : ContDiffAt ℝ 2 F x) :
    curl (curl F) x = gradient (div F) x - Laplacian.laplacian F x := by
  ext i
  fin_cases i
  · change (curl (curl F) x) 0
      = (gradient (div F) x - Laplacian.laplacian F x) 0
    rw [curl_apply_zero]
    rw [pderiv_curl_coord hF, pderiv_curl_coord hF]
    simp only [curlD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [PiLp.sub_apply, gradient_apply_coord, fderiv_div_apply hF, laplacian_apply_coord]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hs1 : D2 F x 1 0 1 = D2 F x 0 1 1 := D2_symm hF 1 0 1
    have hs3 : D2 F x 2 0 2 = D2 F x 0 2 2 := D2_symm hF 2 0 2
    rw [hs1, hs3]
    ring
  · change (curl (curl F) x) 1
      = (gradient (div F) x - Laplacian.laplacian F x) 1
    rw [curl_apply_one]
    rw [pderiv_curl_coord hF, pderiv_curl_coord hF]
    simp only [curlD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [PiLp.sub_apply, gradient_apply_coord, fderiv_div_apply hF, laplacian_apply_coord]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hs1 : D2 F x 2 1 2 = D2 F x 1 2 2 := D2_symm hF 2 1 2
    have hs2 : D2 F x 0 1 0 = D2 F x 1 0 0 := D2_symm hF 0 1 0
    rw [hs1, hs2]
    ring
  · change (curl (curl F) x) 2
      = (gradient (div F) x - Laplacian.laplacian F x) 2
    rw [curl_apply_two]
    rw [pderiv_curl_coord hF, pderiv_curl_coord hF]
    simp only [curlD2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [PiLp.sub_apply, gradient_apply_coord, fderiv_div_apply hF, laplacian_apply_coord]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hs1 : D2 F x 0 2 0 = D2 F x 2 0 0 := D2_symm hF 0 2 0
    have hs2 : D2 F x 1 2 1 = D2 F x 2 1 1 := D2_symm hF 1 2 1
    rw [hs1, hs2]
    ring

end Chapter1
