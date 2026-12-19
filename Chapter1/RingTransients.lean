/-
Copyright (c) 2026 Andre-HJR.
Released under the MIT license as described in the file LICENSE.

# Transient currents in a thin conducting ring

This file completes the transient part of the ring-current analysis in
Section 1.4.4 (Eqs. 1.220–1.230), building on the ramp solution and
ring equation in `Chapter1.RingInduction`.

* `postRampCurrent` — the exponentially decaying current after a finite
  linear ramp has ended (Eq. 1.222);
* `rampCurrent` — the piecewise complete ramp response (Eq. 1.220);
* `ramp_energy_identity` — the integrated flux balance (Eqs. 1.226–1.227);
* `tendsto_rampCurrentMid_scaled` — the short-ramp scaling limit
  (Eq. 1.224);
* `tendsto_postRampCurrent_fixed` and
  `tendsto_postRampCurrent_fixed_exp` — the step-time limit
  (Eqs. 1.225, 1.228–1.229);
* `postRampCurrent_free_decay` — free post-ramp decay, from
  `ring_current_decay` (Eq. 1.229).
-/

import Chapter1.RingInduction

noncomputable section
open scoped Real Interval Topology
open MeasureTheory intervalIntegral Filter

namespace Chapter1

/-- The current after the ramp has ended, Eq. (1.222):
`I(t) = ψ₀/(R tr) (e^{tr/τ₀} - 1) e^{-t/τ₀}`, where `τ₀ = L/R`. -/
noncomputable def postRampCurrent (ψ₀ tr R L t : ℝ) : ℝ :=
  (ψ₀ / (R * tr)) * (Real.exp ((1 / (L / R)) * tr) - 1)
    * Real.exp (-(1 / (L / R)) * t)

/-- The complete piecewise ramp response: zero before the ramp, the
ramp formula during the ramp, and the decaying formula after it. -/
noncomputable def rampCurrent (ψ₀ tr R L t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ tr then rampCurrentMid ψ₀ tr R L t
  else postRampCurrent ψ₀ tr R L t

/-! ## Matching and continuity at the two ramp corners -/

/-- At the end of the ramp the two formulas agree (whatever the parameters). -/
lemma rampCurrentMid_at_tr_eq_postRampCurrent (ψ₀ tr R L : ℝ) :
    rampCurrentMid ψ₀ tr R L tr = postRampCurrent ψ₀ tr R L tr := by
  unfold rampCurrentMid postRampCurrent
  have harg : -(1 / (L / R)) * tr = -((1 / (L / R)) * tr) := by ring
  rw [harg, Real.exp_neg]
  have hne : Real.exp ((1 / (L / R)) * tr) ≠ 0 := Real.exp_ne_zero _
  have hfac : (Real.exp ((1 / (L / R)) * tr) - 1)
        * (Real.exp ((1 / (L / R)) * tr))⁻¹
      = 1 - (Real.exp ((1 / (L / R)) * tr))⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hne, one_mul]
  rw [mul_assoc, hfac]

/-- The piecewise ramp response is zero on `(-∞, 0]`. -/
lemma rampCurrent_eq_zero_of_nonpos {ψ₀ tr R L t : ℝ} (ht : t ≤ 0) :
    rampCurrent ψ₀ tr R L t = 0 := by
  simp [rampCurrent, ht]

/-- On `[0, tr]` the piecewise ramp response is `rampCurrentMid`. -/
lemma rampCurrent_eq_mid_of_nonneg_of_le {ψ₀ tr R L t : ℝ}
    (ht0 : 0 ≤ t) (htt : t ≤ tr) :
    rampCurrent ψ₀ tr R L t = rampCurrentMid ψ₀ tr R L t := by
  rcases ht0.eq_or_lt with rfl | hpos
  · simp [rampCurrent, rampCurrentMid]
  · simp [rampCurrent, not_le.mpr hpos, htt]

/-- On `[tr, ∞)` (when the ramp is nonnegative) the response is
`postRampCurrent`. -/
lemma rampCurrent_eq_post_of_le {ψ₀ tr R L t : ℝ}
    (htr : 0 ≤ tr) (htt : tr ≤ t) :
    rampCurrent ψ₀ tr R L t = postRampCurrent ψ₀ tr R L t := by
  by_cases ht0 : t ≤ 0
  · have htr0 : tr = 0 := le_antisymm (le_trans htt ht0) htr
    subst tr
    have ht_eq : t = 0 := le_antisymm ht0 htt
    subst t
    simp [rampCurrent, postRampCurrent]
  · by_cases hle : t ≤ tr
    · have hteq : t = tr := le_antisymm hle htt
      subst t
      simp only [rampCurrent, if_neg ht0, if_pos hle]
      exact rampCurrentMid_at_tr_eq_postRampCurrent ψ₀ tr R L
    · simp [rampCurrent, ht0, hle]

private lemma eq_of_mem_frontier_le {a x : ℝ}
    (hx : x ∈ frontier {y : ℝ | y ≤ a}) : x = a := by
  change x ∈ frontier (Set.Iic a) at hx
  rw [frontier_Iic] at hx
  simpa using hx

/-- The complete ramp response is continuous at the start of the ramp when
the ramp duration is nonnegative. -/
theorem continuousAt_rampCurrent_zero {ψ₀ tr R L : ℝ} (htr : 0 ≤ tr) :
    ContinuousAt (rampCurrent ψ₀ tr R L) 0 := by
  -- Put the three pieces into two nested `if`s, each with matching values
  -- on its frontier.
  have hmid : Continuous (rampCurrentMid ψ₀ tr R L) := by
    unfold rampCurrentMid
    fun_prop
  have hpost : Continuous (postRampCurrent ψ₀ tr R L) := by
    unfold postRampCurrent
    fun_prop
  have hinner : Continuous (fun t : ℝ =>
      if t ≤ tr then rampCurrentMid ψ₀ tr R L t
      else postRampCurrent ψ₀ tr R L t) := by
    apply Continuous.if
    · intro x hx
      have hx' : x = tr := eq_of_mem_frontier_le hx
      subst x
      exact rampCurrentMid_at_tr_eq_postRampCurrent ψ₀ tr R L
    · exact hmid
    · exact hpost
  have houter : Continuous (fun t : ℝ =>
      if t ≤ 0 then (0 : ℝ)
      else if t ≤ tr then rampCurrentMid ψ₀ tr R L t
      else postRampCurrent ψ₀ tr R L t) := by
    apply Continuous.if
    · intro x hx
      have hx' : x = 0 := eq_of_mem_frontier_le hx
      subst x
      simp [rampCurrentMid, htr]
    · exact continuous_const
    · exact hinner
  exact houter.continuousAt

/-- The complete ramp response is continuous at the end of the ramp. -/
theorem continuousAt_rampCurrent_tr {ψ₀ tr R L : ℝ} (htr : 0 ≤ tr) :
    ContinuousAt (rampCurrent ψ₀ tr R L) tr := by
  have hmid : Continuous (rampCurrentMid ψ₀ tr R L) := by
    unfold rampCurrentMid
    fun_prop
  have hpost : Continuous (postRampCurrent ψ₀ tr R L) := by
    unfold postRampCurrent
    fun_prop
  have hinner : Continuous (fun t : ℝ =>
      if t ≤ tr then rampCurrentMid ψ₀ tr R L t
      else postRampCurrent ψ₀ tr R L t) := by
    apply Continuous.if
    · intro x hx
      have hx' : x = tr := eq_of_mem_frontier_le hx
      subst x
      exact rampCurrentMid_at_tr_eq_postRampCurrent ψ₀ tr R L
    · exact hmid
    · exact hpost
  have houter : Continuous (fun t : ℝ =>
      if t ≤ 0 then (0 : ℝ)
      else if t ≤ tr then rampCurrentMid ψ₀ tr R L t
      else postRampCurrent ψ₀ tr R L t) := by
    apply Continuous.if
    · intro x hx
      have hx' : x = 0 := eq_of_mem_frontier_le hx
      subst x
      simp [rampCurrentMid, htr]
    · exact continuous_const
    · exact hinner
  exact houter.continuousAt

/-- The complete piecewise ramp response is continuous on all of `ℝ`
whenever `tr ≥ 0`. -/
theorem continuous_rampCurrent {ψ₀ tr R L : ℝ} (htr : 0 ≤ tr) :
    Continuous (rampCurrent ψ₀ tr R L) := by
  have hmid : Continuous (rampCurrentMid ψ₀ tr R L) := by
    unfold rampCurrentMid
    fun_prop
  have hpost : Continuous (postRampCurrent ψ₀ tr R L) := by
    unfold postRampCurrent
    fun_prop
  have hinner : Continuous (fun t : ℝ =>
      if t ≤ tr then rampCurrentMid ψ₀ tr R L t
      else postRampCurrent ψ₀ tr R L t) := by
    apply Continuous.if
    · intro x hx
      have hx' : x = tr := eq_of_mem_frontier_le hx
      subst x
      exact rampCurrentMid_at_tr_eq_postRampCurrent ψ₀ tr R L
    · exact hmid
    · exact hpost
  have houter : Continuous (fun t : ℝ =>
      if t ≤ 0 then (0 : ℝ)
      else if t ≤ tr then rampCurrentMid ψ₀ tr R L t
      else postRampCurrent ψ₀ tr R L t) := by
    apply Continuous.if
    · intro x hx
      have hx' : x = 0 := eq_of_mem_frontier_le hx
      subst x
      simp [rampCurrentMid, htr]
    · exact continuous_const
    · exact hinner
  exact houter

/-- Initial value of the complete ramp response: `I(0) = 0`. -/
theorem rampCurrent_zero (ψ₀ tr R L : ℝ) :
    rampCurrent ψ₀ tr R L 0 = 0 := by
  simp [rampCurrent]

/-- Value at the end of the ramp: `I(tr) = ψ₀/(R tr)(1 - e^{-tr/τ₀})`. -/
theorem rampCurrent_tr {ψ₀ tr R L : ℝ} (htr : 0 < tr) :
    rampCurrent ψ₀ tr R L tr = rampCurrentMid ψ₀ tr R L tr := by
  rw [rampCurrent_eq_mid_of_nonneg_of_le htr.le le_rfl]

/-! ## Derivatives on the three open intervals -/

/-- Before the ramp the current is identically zero. -/
theorem rampCurrent_hasDerivAt_of_neg {ψ₀ tr R L t : ℝ} (ht : t < 0) :
    HasDerivAt (rampCurrent ψ₀ tr R L) 0 t := by
  have hev : rampCurrent ψ₀ tr R L =ᶠ[𝓝 t] fun _ : ℝ => 0 := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact rampCurrent_eq_zero_of_nonpos hs.le
  exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- During the ramp the current satisfies the ring equation with constant
forcing `-ψ₀/tr`. -/
theorem rampCurrent_hasDerivAt_of_mid {ψ₀ tr R L t : ℝ}
    (hR : R ≠ 0) (hL : L ≠ 0) (htr : tr ≠ 0)
    (ht0 : 0 < t) (htt : t < tr) :
    HasDerivAt (rampCurrent ψ₀ tr R L)
      (-((-ψ₀ / tr) / L) - rampCurrent ψ₀ tr R L t / (L / R)) t := by
  have hev : rampCurrent ψ₀ tr R L =ᶠ[𝓝 t] rampCurrentMid ψ₀ tr R L := by
    filter_upwards [Ioo_mem_nhds ht0 htt] with s hs
    exact rampCurrent_eq_mid_of_nonneg_of_le hs.1.le hs.2.le
  have hval : rampCurrent ψ₀ tr R L t = rampCurrentMid ψ₀ tr R L t :=
    rampCurrent_eq_mid_of_nonneg_of_le ht0.le htt.le
  have hm := ringEquation_rampCurrentMid (ψ₀ := ψ₀) (tr := tr)
    (R := R) (L := L) hR hL htr t
  have hm' : HasDerivAt (rampCurrentMid ψ₀ tr R L)
      (-((-ψ₀ / tr) / L) - rampCurrent ψ₀ tr R L t / (L / R)) t := by
    simpa [hval] using hm
  exact hm'.congr_of_eventuallyEq hev

/-- After the ramp the current satisfies the homogeneous ring equation. -/
theorem rampCurrent_hasDerivAt_of_gt {ψ₀ tr R L t : ℝ}
    (htr : 0 < tr) (ht : tr < t) :
    HasDerivAt (rampCurrent ψ₀ tr R L)
      (-((0 : ℝ) / L) - rampCurrent ψ₀ tr R L t / (L / R)) t := by
  have hpostderiv : HasDerivAt (postRampCurrent ψ₀ tr R L)
      (-(1 / (L / R)) * postRampCurrent ψ₀ tr R L t) t := by
    unfold postRampCurrent
    have hlin : HasDerivAt (fun s : ℝ => -(1 / (L / R)) * s)
        (-(1 / (L / R))) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(1 / (L / R))))
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(1 / (L / R)) * s))
        (Real.exp (-(1 / (L / R)) * t) * (-(1 / (L / R)))) t :=
      (Real.hasDerivAt_exp (-(1 / (L / R)) * t)).comp t hlin
    have h := hexp.const_mul
      ((ψ₀ / (R * tr)) * (Real.exp ((1 / (L / R)) * tr) - 1))
    refine h.congr_deriv ?_
    ring
  have hev : rampCurrent ψ₀ tr R L =ᶠ[𝓝 t] postRampCurrent ψ₀ tr R L := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact rampCurrent_eq_post_of_le htr.le hs.le
  have hval : rampCurrent ψ₀ tr R L t = postRampCurrent ψ₀ tr R L t :=
    rampCurrent_eq_post_of_le htr.le ht.le
  have hpost' : HasDerivAt (postRampCurrent ψ₀ tr R L)
      (-((0 : ℝ) / L) - rampCurrent ψ₀ tr R L t / (L / R)) t := by
    rw [hval]
    refine hpostderiv.congr_deriv ?_
    ring
  exact hpost'.congr_of_eventuallyEq hev

/-- `postRampCurrent` satisfies the homogeneous ring equation globally. -/
theorem ringEquation_postRampCurrent_zero (ψ₀ tr R L : ℝ) :
    RingEquation R L (fun _ : ℝ => 0) (postRampCurrent ψ₀ tr R L) := by
  intro t
  unfold postRampCurrent
  have hlin : HasDerivAt (fun s : ℝ => -(1 / (L / R)) * s)
      (-(1 / (L / R))) t := by
    simpa using ((hasDerivAt_id t).const_mul (-(1 / (L / R))))
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(1 / (L / R)) * s))
      (Real.exp (-(1 / (L / R)) * t) * (-(1 / (L / R)))) t :=
    (Real.hasDerivAt_exp (-(1 / (L / R)) * t)).comp t hlin
  have h := hexp.const_mul
    ((ψ₀ / (R * tr)) * (Real.exp ((1 / (L / R)) * tr) - 1))
  refine h.congr_deriv ?_
  ring

/-- Free decay after the ramp, obtained from `ring_current_decay`:
for every `t`,
`I(t) = I(tr) e^{-(t-tr)/τ₀}`. -/
theorem postRampCurrent_free_decay (ψ₀ tr R L t : ℝ) :
    postRampCurrent ψ₀ tr R L t
      = postRampCurrent ψ₀ tr R L tr
          * Real.exp (-(1 / (L / R)) * (t - tr)) := by
  exact ring_current_decay (τ := L / R) (t₀ := tr) (I₀ := postRampCurrent ψ₀ tr R L tr)
    (fun s => by
      unfold postRampCurrent
      have hlin : HasDerivAt (fun u : ℝ => -(1 / (L / R)) * u)
          (-(1 / (L / R))) s := by
        simpa using ((hasDerivAt_id s).const_mul (-(1 / (L / R))))
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(1 / (L / R)) * u))
          (Real.exp (-(1 / (L / R)) * s) * (-(1 / (L / R)))) s :=
        (Real.hasDerivAt_exp (-(1 / (L / R)) * s)).comp s hlin
      have h := hexp.const_mul
        ((ψ₀ / (R * tr)) * (Real.exp ((1 / (L / R)) * tr) - 1))
      refine h.congr_deriv ?_
      ring)
    rfl t

/-! ## The integrated flux balance, Eqs. (1.226)–(1.227) -/

/-- Integral of `e^{-c t}` over `[a, b]` for `c ≠ 0`. -/
lemma integral_exp_neg_mul (c a b : ℝ) (hc : c ≠ 0) :
    ∫ t in a..b, Real.exp (-c * t)
      = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
  let F : ℝ → ℝ := fun t => -(1 / c) * Real.exp (-c * t)
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-c * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => -c * s) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul (-c))
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-c * s))
        (Real.exp (-c * t) * (-c)) t :=
      (Real.hasDerivAt_exp (-c * t)).comp t hlin
    have h := hexp.const_mul (-(1 / c))
    refine h.congr_deriv ?_
    field_simp [hc]
  have hcont : Continuous (fun t : ℝ => Real.exp (-c * t)) := by
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable a b)
  dsimp [F] at h
  rw [h]
  ring

/-- **Eqs. (1.226)–(1.227):** for the ramp current,
`R ∫₀^{tr} I(t) dt + L I(tr) = ψ₀`. -/
theorem ramp_energy_identity {ψ₀ tr R L : ℝ}
    (hR : R ≠ 0) (hL : L ≠ 0) (htr : tr ≠ 0) :
    R * (∫ t in (0 : ℝ)..tr, rampCurrentMid ψ₀ tr R L t)
      + L * rampCurrentMid ψ₀ tr R L tr = ψ₀ := by
  let c : ℝ := 1 / (L / R)
  have hτ : L / R ≠ 0 := div_ne_zero hL hR
  have hc : c ≠ 0 := by
    unfold c
    exact one_div_ne_zero hτ
  have hcR : c * (L / R) = 1 := by
    unfold c
    field_simp [hτ]
  have hI : ∫ t in (0 : ℝ)..tr, rampCurrentMid ψ₀ tr R L t
      = ψ₀ / (R * tr) * (tr - (1 - Real.exp (-c * tr)) / c) := by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) tr,
        rampCurrentMid ψ₀ tr R L t
          = ψ₀ / (R * tr) - ψ₀ / (R * tr) * Real.exp (-c * t) := by
      intro t _
      unfold rampCurrentMid
      rw [mul_sub, mul_one]
    rw [intervalIntegral.integral_congr hcongr]
    have hcont1 : Continuous (fun _ : ℝ => ψ₀ / (R * tr)) := continuous_const
    have hcont2 : Continuous (fun t : ℝ =>
        ψ₀ / (R * tr) * Real.exp (-c * t)) := by fun_prop
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 tr)
      (hcont2.intervalIntegrable 0 tr)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    rw [integral_exp_neg_mul c 0 tr hc]
    have h0 : Real.exp (-c * 0) = 1 := by simp
    rw [h0]
    simp only [smul_eq_mul, sub_zero]
    ring
  have hmid : rampCurrentMid ψ₀ tr R L tr
      = ψ₀ / (R * tr) * (1 - Real.exp (-c * tr)) := rfl
  have hcinv : c⁻¹ = L / R := (eq_inv_of_mul_eq_one_right hcR).symm
  have hdiv : (1 - Real.exp (-c * tr)) / c
      = (1 - Real.exp (-c * tr)) * (L / R) := by
    rw [div_eq_mul_inv, hcinv]
  rw [hI, hmid, hdiv]
  field_simp [hR, htr]
  all_goals ring

/-! ## Short-ramp scaling and step-time limits -/

/-- **Eq. (1.224):** normalized-time short-ramp limit.  For fixed normalized
time `x`, the current at `t = x tr` tends to `ψ₀ x / L` as `tr → 0⁺`. -/
theorem tendsto_rampCurrentMid_scaled {ψ₀ R L x : ℝ}
    (hR : R ≠ 0) (hL : L ≠ 0) :
    Tendsto (fun tr : ℝ => rampCurrentMid ψ₀ tr R L (x * tr))
      (𝓝[>] 0) (𝓝 (ψ₀ * x / L)) := by
  let c : ℝ := 1 / (L / R)
  let F : ℝ → ℝ := fun s => 1 - Real.exp (-(c * x) * s)
  have hlin : HasDerivAt (fun s : ℝ => -(c * x) * s) (-(c * x)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(c * x)))
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(c * x) * s))
      (Real.exp (-(c * x) * 0) * (-(c * x))) 0 :=
    (Real.hasDerivAt_exp (-(c * x) * 0)).comp 0 hlin
  have hF : HasDerivAt F (c * x) 0 := by
    have hsub : HasDerivAt (fun s : ℝ => (1 : ℝ) - Real.exp (-(c * x) * s))
        (0 - Real.exp (-(c * x) * 0) * (-(c * x))) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hexp
    have hderiv : 0 - Real.exp (-(c * x) * 0) * (-(c * x)) = c * x := by
      rw [show -(c * x) * 0 = 0 from mul_zero _, Real.exp_zero]
      ring
    exact hsub.congr_deriv hderiv
  have hslope := hF.tendsto_slope_zero_right
  have hmain : Tendsto (fun tr : ℝ => rampCurrentMid ψ₀ tr R L (x * tr))
      (𝓝[>] 0) (𝓝 ((ψ₀ / R) * (c * x))) := by
    have hmul := hslope.const_mul (ψ₀ / R)
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with tr htr
    have htrne : tr ≠ 0 := ne_of_gt htr
    unfold rampCurrentMid
    have harg : -(1 / (L / R)) * (x * tr) = -(c * x) * tr := by
      unfold c
      ring
    rw [harg]
    simp only [F, zero_add, mul_zero, Real.exp_zero, sub_self,
      smul_eq_mul]
    field_simp [htrne, hR]
    ring
  have hlim : (ψ₀ / R) * (c * x) = ψ₀ * x / L := by
    unfold c
    field_simp [hR, hL]
  rwa [hlim] at hmain

/-- **Eq. (1.224) at the end of the ramp:** `I(tr) → ψ₀/L` as `tr → 0⁺`. -/
theorem tendsto_rampCurrentMid_at_end {ψ₀ R L : ℝ}
    (hR : R ≠ 0) (hL : L ≠ 0) :
    Tendsto (fun tr : ℝ => rampCurrentMid ψ₀ tr R L tr)
      (𝓝[>] 0) (𝓝 (ψ₀ / L)) := by
  have h := tendsto_rampCurrentMid_scaled (ψ₀ := ψ₀) (R := R) (L := L) (x := 1) hR hL
  simpa using h

/-- Algebraic factorization of the post-ramp formula through the current at
the end of the ramp and the decay factor. -/
lemma postRampCurrent_eq_mid_tr_mul_exp (ψ₀ tr R L t : ℝ) :
    postRampCurrent ψ₀ tr R L t
      = (rampCurrentMid ψ₀ tr R L tr * Real.exp ((1 / (L / R)) * tr))
          * Real.exp (-(1 / (L / R)) * t) := by
  unfold postRampCurrent rampCurrentMid
  have harg : -(1 / (L / R)) * tr = -((1 / (L / R)) * tr) := by ring
  rw [harg, Real.exp_neg]
  have hne : Real.exp ((1 / (L / R)) * tr) ≠ 0 := Real.exp_ne_zero _
  have hfac : (1 - (Real.exp ((1 / (L / R)) * tr))⁻¹)
        * Real.exp ((1 / (L / R)) * tr)
      = Real.exp ((1 / (L / R)) * tr) - 1 := by
    rw [sub_mul, one_mul, inv_mul_cancel₀ hne]
  rw [← hfac]
  ring

/-- **Step-time limit (Eqs. 1.225, 1.228–1.229):** at any fixed time `t`
(in particular any fixed `t > 0`), the post-ramp current as a function of
the ramp duration `tr` tends to `(ψ₀/L) e^{-t/τ₀}` as `tr → 0⁺`. -/
theorem tendsto_postRampCurrent_fixed {ψ₀ R L t : ℝ}
    (hR : R ≠ 0) (hL : L ≠ 0) :
    Tendsto (fun tr : ℝ => postRampCurrent ψ₀ tr R L t)
      (𝓝[>] 0) (𝓝 ((ψ₀ / L) * Real.exp (-(1 / (L / R)) * t))) := by
  let c : ℝ := 1 / (L / R)
  have hmid := tendsto_rampCurrentMid_at_end (ψ₀ := ψ₀) (R := R) (L := L) hR hL
  have hexp_cont : Tendsto (fun tr : ℝ => Real.exp (c * tr)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun tr : ℝ => Real.exp (c * tr)) 0 := by
      fun_prop
    have h := hcont.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    simpa using h
  have hprod : Tendsto (fun tr : ℝ =>
      rampCurrentMid ψ₀ tr R L tr * Real.exp (c * tr))
      (𝓝[>] 0) (𝓝 ((ψ₀ / L) * 1)) := hmid.mul hexp_cont
  have hfin := hprod.mul_const (Real.exp (-(1 / (L / R)) * t))
  have hlim : (ψ₀ / L * 1) * Real.exp (-(1 / (L / R)) * t)
      = (ψ₀ / L) * Real.exp (-(1 / (L / R)) * t) := by ring
  rw [hlim] at hfin
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with tr _
  simpa [c] using (postRampCurrent_eq_mid_tr_mul_exp (ψ₀ := ψ₀) (tr := tr)
    (R := R) (L := L) (t := t)).symm

/-- The same step-time limit in the form of compact exponential decay. -/
theorem tendsto_postRampCurrent_fixed_exp {ψ₀ R L t : ℝ}
    (hR : R ≠ 0) (hL : L ≠ 0) :
    Tendsto (fun tr : ℝ => postRampCurrent ψ₀ tr R L t)
      (𝓝[>] 0) (𝓝 ((ψ₀ / L) * Real.exp (-t / (L / R)))) := by
  convert tendsto_postRampCurrent_fixed (ψ₀ := ψ₀) (R := R) (L := L) (t := t) hR hL using 2
  ring_nf

/-- After the ramp the current can also be written as its value at `tr`
times the free-decay exponential, for every `t`. -/
theorem postRampCurrent_free_decay_from_ramp (ψ₀ tr R L t : ℝ) :
    postRampCurrent ψ₀ tr R L t
      = rampCurrentMid ψ₀ tr R L tr
          * Real.exp (-(1 / (L / R)) * (t - tr)) := by
  rw [postRampCurrent_free_decay, ← rampCurrentMid_at_tr_eq_postRampCurrent]

/-- For a nonnegative ramp and `t ≥ tr`, the complete piecewise current is
the current at the end of the ramp followed by free decay. -/
theorem rampCurrent_eq_mid_tr_mul_exp_of_ge {ψ₀ tr R L t : ℝ}
    (htr : 0 ≤ tr) (ht : tr ≤ t) :
    rampCurrent ψ₀ tr R L t
      = rampCurrentMid ψ₀ tr R L tr
          * Real.exp (-(1 / (L / R)) * (t - tr)) := by
  rw [rampCurrent_eq_post_of_le htr ht, postRampCurrent_free_decay_from_ramp]

end Chapter1
