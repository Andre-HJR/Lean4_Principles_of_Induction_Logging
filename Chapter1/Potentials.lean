/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Potentials and field equations (Sections 1.1, 1.2, 1.5)

This file records algebraic consequences of the potential representations:

* `divergence_neg_gradient_of_poisson` — if `U` solves Poisson's equation
  `ΔU = -ρ/ε₀`, then `E = -∇U` satisfies `div E = ρ/ε₀` (Eqs. 1.37, 1.59);
* `curl_curl_of_vector_potential` — if `H = curl A` with the Coulomb gauge
  `div A = 0` and `ΔA = -j`, then `curl H = j` (Eqs. 1.104, 1.110);
* `curl_curl_eq_neg_laplacian_of_div_zero` — in the Coulomb gauge `div A = 0`
  the curl–curl identity reduces to `curl (curl A) = -ΔA`.
-/

import Chapter1.VectorCalculus

noncomputable section
open scoped Real InnerProductSpace Gradient ContDiff Topology
open InnerProductSpace Filter

namespace Chapter1

/-- **Eqs. (1.37), (1.59):** if `U` solves Poisson's equation
`ΔU = -ρ/ε₀`, then `E = -∇U` satisfies `div E = ρ/ε₀`. -/
theorem divergence_neg_gradient_of_poisson {U : E3 → ℝ} {ρ : E3 → ℝ} {x : E3}
    (hU : ContDiffAt ℝ 2 U x)
    (hpois : Laplacian.laplacian U x = - ρ x / eps0) :
    div (fun y => - gradient U y) x = ρ x / eps0 := by
  have hneg : div (fun y => - gradient U y) x
      = - div (fun y => gradient U y) x := by
    simpa using div_neg (fun y => gradient U y) x
  rw [hneg, div_grad_eq_laplacian hU, hpois]
  ring

/-- **Eqs. (1.104), (1.110):** if `H = curl A` with `div A = 0` and
`ΔA = -j`, then `curl H = j`. -/
theorem curl_curl_of_vector_potential {A : E3 → E3} {j : E3 → E3} {x : E3}
    (hA : ContDiffAt ℝ 2 A x)
    (hdiv : ∀ y, div A y = 0)
    (hpois : Laplacian.laplacian A x = - j x) :
    curl (curl A) x = j x := by
  rw [curl_curl_eq_grad_div_sub_laplacian hA]
  have hg : gradient (div A) x = 0 := by
    have hfun : div A = fun _ => 0 := funext hdiv
    rw [hfun]
    simp
  rw [hg, hpois]
  simp

/-- In the Coulomb gauge `div A = 0`, the curl–curl identity reduces to
`curl (curl A) = -ΔA`. -/
theorem curl_curl_eq_neg_laplacian_of_div_zero {A : E3 → E3} {x : E3}
    (hA : ContDiffAt ℝ 2 A x) (hdiv : ∀ y, div A y = 0) :
    curl (curl A) x = - Laplacian.laplacian A x := by
  rw [curl_curl_eq_grad_div_sub_laplacian hA]
  have hg : gradient (div A) x = 0 := by
    have hfun : div A = fun _ => 0 := funext hdiv
    rw [hfun]
    simp
  rw [hg, zero_sub]

/-- A divergence-free field is harmonic iff it is curl-free and ... the
curl–curl identity gives `curl (curl F) = -ΔF`. -/
theorem curl_curl_eq_neg_laplacian_of_div_zero' {F : E3 → E3} {x : E3}
    (hF : ContDiffAt ℝ 2 F x) (hdiv : div F x = 0)
    (hgrad : gradient (div F) x = 0) :
    curl (curl F) x = - Laplacian.laplacian F x := by
  rw [curl_curl_eq_grad_div_sub_laplacian hF, hgrad, zero_sub]

end Chapter1
