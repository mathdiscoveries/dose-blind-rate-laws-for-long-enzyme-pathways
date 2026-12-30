/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.RedChain
public import Mathlib.Analysis.Convex.Deriv

/-!
# Concave laws

Elementary facts on a law `f` of the class `F` that is concave on `[0, ∞)`: it lies below its tangent at `0`, and
`f(s u)/s` is nonincreasing in the dose `s`. If also `f''(0) < 0`, then on every bounded interval `f` lies above each
of its chords from `0` by a multiple of `u (w - u)`, and above a multiple of `1 - e^{-α u}`. The last two facts
replace the inequality `μ min(w, w²) ≤ f'(0) w - f(w)` in the proof of Lemma 11 of the written proof, and the smoothed
minimum of its Lemma 9.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem hasDerivAt_posPart_sq (x : ℝ) : HasDerivAt (fun x : ℝ => max 0 x ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_left h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]; norm_num
  · rw [max_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
      simp only [zero_add, max_self, smul_zero, sub_zero, one_mul, Real.norm_eq_abs, abs_pow, sq_abs]
      norm_num
      rcases le_total 0 h with hh | hh
      · rw [max_eq_right hh]
      · rw [max_eq_left hh]; norm_num; positivity
    · simpa using (Asymptotics.isLittleO_pow_id one_lt_two : (fun x : ℝ => x ^ 2) =o[𝓝 0] fun x => x)
  · rw [max_eq_right h.le]
    have := (hasDerivAt_id' x).fun_pow 2
    refine (this.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]

/-- The chord from `0` of a concave function that vanishes at `0`. -/
theorem chord_le {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ici 0) g) (h0 : g 0 = 0) {u w : ℝ} (hu : 0 ≤ u) (huw : u ≤ w)
    (hw : 0 < w) : u / w * g w ≤ g u := by
  have h1 := hg.2 (mem_Ici.2 hw.le) (mem_Ici.2 le_rfl) (div_nonneg hu hw.le) (sub_nonneg.2 ((div_le_one hw).2 huw))
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at h1
  rwa [div_mul_cancel₀ _ hw.ne'] at h1

namespace IsLaw

variable {f : ℝ → ℝ}

theorem hasDerivAt (hf : IsLaw f) {u : ℝ} (hu : 0 < u) : HasDerivAt f (derivWithin f (Ici 0) u) u :=
  (hf.hasDeriv hu.le).hasDerivAt (Ici_mem_nhds hu)

theorem hasDeriv₂ (hf : IsLaw f) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivWithinAt (derivWithin f (Ici 0)) (iteratedDerivWithin 2 f (Ici 0) u) (Ici 0) u := by
  have h1 : ContDiffOn ℝ 1 (derivWithin f (Ici 0)) (Ici 0) := hf.1.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have h2 := (h1.differentiableOn one_ne_zero u hu).hasDerivWithinAt
  rw [iteratedDerivWithin_succ]
  refine h2.congr_deriv (derivWithin_congr (fun v _ => ?_) ?_).symm <;> rw [iteratedDerivWithin_one]

theorem continuousOn_deriv₂ (hf : IsLaw f) : ContinuousOn (iteratedDerivWithin 2 f (Ici 0)) (Ici 0) :=
  hf.1.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ici 0)

theorem antitoneOn_deriv (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) : AntitoneOn (derivWithin f (Ici 0)) (Ici 0) :=
  hc.antitoneOn_derivWithin fun _ hu => (hf.hasDeriv hu).differentiableWithinAt

theorem curv0_nonpos (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) : curv0 f ≤ 0 := by
  rw [curv0, ← (hf.hasDeriv₂ le_rfl).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)]
  exact (hf.antitoneOn_deriv hc).derivWithin_nonpos

theorem le_slope_mul (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) {u : ℝ} (hu : 0 ≤ u) : f u ≤ slope0 f * u := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [hf.2.1, mul_zero]
  have h1 := hf.hasDeriv le_rfl
  have h2 := hc.slope_le_of_hasDerivWithinAt_Ioi (mem_Ici.2 le_rfl) (mem_Ici.2 hu.le) hu
    (h1.mono Ioi_subset_Ici_self)
  rw [slope_def_field, hf.2.1, sub_zero, sub_zero, div_le_iff₀ hu] at h2
  exact h2

/-- The dose monotonicity of the chain, for the law in units of the dose. -/
theorem div_anti (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) {s s' u : ℝ} (hu : 0 ≤ u) (hs : 0 < s) (h : s ≤ s') :
    f (s' * u) / s' ≤ f (s * u) / s := by
  have hs' := hs.trans_le h
  rcases hu.eq_or_lt with rfl | hu
  · simp [hf.2.1]
  have h1 := chord_le hc hf.2.1 (by positivity) (mul_le_mul_of_nonneg_right h hu.le) (by positivity : 0 < s' * u)
  rw [mul_div_mul_right _ _ hu.ne'] at h1
  rw [le_div_iff₀ hs]
  exact (le_of_eq (by ring)).trans h1

theorem slope0_pos (hf : IsLaw f) : 0 < slope0 f := hf.2.2 0 le_rfl

/-- On `[0, w]` with `w` bounded, a concave law with `f''(0) < 0` lies above its chord by a multiple of `u (w - u)`.
-/
theorem exists_defect (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) (h2 : curv0 f < 0) {wb : ℝ} (hwb : 0 < wb) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ w, 0 < w → w ≤ wb → ∀ u, 0 ≤ u → u ≤ w → u / w * f w + ν * (u * (w - u)) ≤ f u := by
  set d := derivWithin f (Ici 0) with hd
  set dd := iteratedDerivWithin 2 f (Ici 0) with hdd
  set m := -(curv0 f) / 2 with hm
  have hm0 : 0 < m := by linarith
  obtain ⟨δ, hδ, hδb, hcurv⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ wb ∧ ∀ u, 0 ≤ u → u ≤ δ → dd u ≤ -m := by
    have h3 : ∀ᶠ u in 𝓝[≥] (0 : ℝ), dd u < -m :=
      (hf.continuousOn_deriv₂ 0 self_mem_Ici).eventually_lt_const (show curv0 f < -m by linarith)
    obtain ⟨r, hr, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
    refine ⟨min (r / 2) wb, by positivity, min_le_right _ _, fun u hu hu' => le_of_lt (h4 ⟨?_, hu⟩)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu]
    linarith [hu'.trans (min_le_left _ _)]
  -- the law plus a convex function is still concave
  set q : ℝ → ℝ := fun u => u ^ 2 - max 0 (u - δ) ^ 2 with hq
  have dq : ∀ u, HasDerivAt q (2 * (u - max 0 (u - δ))) u := fun u => by
    have h3 := (hasDerivAt_posPart_sq (u - δ)).comp (h₂ := fun x : ℝ => max 0 x ^ 2) (h := fun u => u - δ) u
      ((hasDerivAt_id' u).sub_const δ)
    exact (((hasDerivAt_id' u).fun_pow 2).fun_sub h3).congr_deriv (by push_cast; ring)
  have hanti : AntitoneOn (fun u => d u + m / 2 * (2 * (u - max 0 (u - δ)))) (Ici 0) := by
    have a1 : AntitoneOn (fun u => d u + m * u) (Icc 0 δ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 δ) (fun u hu => ?_) (fun u hu => ?_) fun u hu => ?_
      · exact ((hf.hasDeriv₂ hu.1).continuousWithinAt.mono Icc_subset_Ici_self).add
          (continuous_const.mul continuous_id).continuousWithinAt
      · rw [interior_Icc] at hu
        exact (((hf.hasDeriv₂ hu.1.le).hasDerivAt (Ici_mem_nhds hu.1)).fun_add
          ((hasDerivAt_id' u).const_mul m)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hu
        rw [(((hf.hasDeriv₂ hu.1.le).hasDerivAt (Ici_mem_nhds hu.1)).fun_add ((hasDerivAt_id' u).const_mul m)).deriv]
        linarith [hcurv u hu.1.le hu.2.le]
    have a2 := hf.antitoneOn_deriv hc
    intro u hu v hv huv
    rw [mem_Ici] at hu hv
    simp only
    rcases le_total v δ with h3 | h3
    · have := a1 ⟨hu, huv.trans h3⟩ ⟨hv, h3⟩ huv
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]; simp only at this; linarith
    · rw [max_eq_right (by linarith : 0 ≤ v - δ)]
      rcases le_total u δ with h4 | h4
      · have h5 := a1 ⟨hu, h4⟩ ⟨hδ.le, le_rfl⟩ h4
        have h6 := a2 (mem_Ici.2 hδ.le) (mem_Ici.2 hv) h3
        rw [max_eq_left (by linarith)]; simp only at h5; linarith
      · have h6 := a2 (mem_Ici.2 hu) (mem_Ici.2 hv) huv
        rw [max_eq_right (by linarith)]; linarith
  have hconc : ConcaveOn ℝ (Ici 0) fun u => f u + m / 2 * q u := by
    have hder : ∀ u, 0 < u → HasDerivAt (fun u => f u + m / 2 * q u) (d u + m / 2 * (2 * (u - max 0 (u - δ)))) u :=
      fun u hu => (hf.hasDerivAt hu).fun_add ((dq u).const_mul (m / 2))
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (fun u hu => ?_) (fun u hu => ?_) ?_
    · exact (hf.hasDeriv hu).continuousWithinAt.add ((dq u).continuousAt.continuousWithinAt.const_mul (m / 2))
    · rw [interior_Ici] at hu; exact (hder u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro u hu v hv huv
      rw [(hder u hu).deriv, (hder v hv).deriv]
      exact hanti (mem_Ici.2 (le_of_lt hu)) (mem_Ici.2 (le_of_lt hv)) huv
  set κ := (δ / wb) ^ 2 with hκ
  have hr1 : δ / wb ≤ 1 := (div_le_one hwb).2 hδb
  have hr0 : 0 < δ / wb := by positivity
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := pow_le_one₀ hr0.le hr1
  refine ⟨m / 2 * κ, by positivity, fun w hw hwb u hu huw => ?_⟩
  have hκw : κ * w ≤ δ := by
    have h3 : κ * wb = δ / wb * δ := by rw [hκ]; field_simp
    have h4 := mul_le_mul_of_nonneg_left hwb hκ0.le
    have h5 := mul_le_mul_of_nonneg_right hr1 hδ.le
    linarith
  have hκw2 : κ * w ^ 2 ≤ δ ^ 2 := by
    have h3 : κ * wb ^ 2 = δ ^ 2 := by rw [hκ]; field_simp
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hwb 2) hκ0.le
    linarith
  have key := chord_le hconc (by simp only [hq, hf.2.1]; rw [max_eq_left (by linarith)]; norm_num) hu huw hw
  have hqq : κ * (u * (w - u)) ≤ u / w * q w - q u := by
    have h3 : 0 ≤ w - u := sub_nonneg.2 huw
    have e : u / w * q w - q u = (u * q w - w * q u) / w := by field_simp
    rw [e, le_div_iff₀ hw]
    simp only [hq]
    rcases le_total w δ with h4 | h4
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg hu h3) hw.le]
    · rw [max_eq_right (by linarith : 0 ≤ w - δ)]
      rcases le_total u δ with h5 | h5
      · rw [max_eq_left (by linarith)]
        have h6 := mul_le_mul_of_nonneg_right hκw h3
        have h7 := mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h4)
        have h8 : κ * w * (w - u) ≤ 2 * δ * w - δ ^ 2 - u * w := by nlinarith
        have h9 := mul_le_mul_of_nonneg_left h8 hu
        nlinarith
      · rw [max_eq_right (by linarith)]
        have h6 : κ * (u * w) ≤ δ ^ 2 := by
          refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ0.le) hκw2
          nlinarith
        have h7 := mul_le_mul_of_nonneg_right h6 h3
        nlinarith
  have h9 := mul_le_mul_of_nonneg_left hqq (half_pos hm0).le
  rw [mul_add] at key
  linarith

theorem hasDerivAt_exp_neg_mul (α u : ℝ) :
    HasDerivAt (fun u => Real.exp (-(α * u))) (-(α * Real.exp (-(α * u)))) u := by
  have h : HasDerivAt (fun u : ℝ => -(α * u)) (-α) u := by simpa using ((hasDerivAt_id' u).const_mul α).fun_neg
  exact h.exp.congr_deriv (by ring)

theorem exp_chord {α u w : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) (huw : u ≤ w) (hw : 0 < w) :
    1 - Real.exp (-(α * u)) ≤ u / w * (1 - Real.exp (-(α * w))) + α ^ 2 / 2 * (u * (w - u)) := by
  have hc : ConcaveOn ℝ (Ici 0) fun u => -(1 - Real.exp (-(α * u)) + α ^ 2 / 2 * u ^ 2) := by
    have h1 : ∀ u, HasDerivAt (fun u => -(1 - Real.exp (-(α * u)) + α ^ 2 / 2 * u ^ 2))
        (-(α * Real.exp (-(α * u)) + α ^ 2 * u)) u := fun u =>
      ((((hasDerivAt_exp_neg_mul α u).const_sub 1).fun_add
        (((hasDerivAt_id' u).fun_pow 2).const_mul (α ^ 2 / 2))).fun_neg).congr_deriv (by push_cast; ring)
    have h2 : ∀ u, HasDerivAt (fun u => -(α * Real.exp (-(α * u)) + α ^ 2 * u))
        (-(α ^ 2 * (1 - Real.exp (-(α * u))))) u := fun u =>
      (((hasDerivAt_exp_neg_mul α u).const_mul α).fun_add ((hasDerivAt_id' u).const_mul (α ^ 2))).fun_neg.congr_deriv
        (by ring)
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (fun u _ => (h1 u).continuousAt.continuousWithinAt)
      (fun u _ => (h1 u).differentiableAt.differentiableWithinAt) ?_
    rw [show deriv (fun u => -(1 - Real.exp (-(α * u)) + α ^ 2 / 2 * u ^ 2)) = _ from funext fun u => (h1 u).deriv]
    refine AntitoneOn.mono ?_ interior_subset
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun u _ => (h2 u).continuousAt.continuousWithinAt)
      (fun u _ => (h2 u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici] at hu
    rw [(h2 u).deriv]
    have : Real.exp (-(α * u)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mul_nonneg hα (le_of_lt hu)])
    have := mul_nonneg (sq_nonneg α) (sub_nonneg.2 this)
    linarith
  have h := chord_le hc (by simp) hu huw hw
  have e : u / w * (α ^ 2 / 2 * w ^ 2) = α ^ 2 / 2 * (u * w) := by field_simp
  linarith

/-- On `[0, w]` with `w` bounded, a concave law with `f''(0) < 0` lies above the multiple of `1 - e^{-α u}` with the
same value at `w`, for a rate `α` that does not depend on `w`. -/
theorem exists_exp_le (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) (h2 : curv0 f < 0) {wb : ℝ} (hwb : 0 < wb) :
    ∃ α : ℝ, 0 < α ∧ ∀ w, 0 < w → w ≤ wb → ∀ u, 0 ≤ u → u ≤ w →
      f w / (1 - Real.exp (-(α * w))) * (1 - Real.exp (-(α * u))) ≤ f u := by
  obtain ⟨ν, hν, hdef⟩ := hf.exists_defect hc h2 hwb
  have hs := hf.slope0_pos
  refine ⟨min 1 (2 * ν / (slope0 f * (1 + wb))), by positivity, ?_⟩
  set α := min 1 (2 * ν / (slope0 f * (1 + wb))) with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ 1 := min_le_left _ _
  have hαμ : slope0 f * α * (1 + wb) ≤ 2 * ν := by
    have := min_le_right 1 (2 * ν / (slope0 f * (1 + wb)))
    rw [← hα, le_div_iff₀ (by positivity)] at this
    linarith
  intro w hw hwwb u hu0 huw
  have hden : α * w / (1 + α * w) ≤ 1 - Real.exp (-(α * w)) := by
    have h1 : Real.exp (-(α * w)) ≤ 1 / (1 + α * w) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (α * w)])
    have h2 : α * w / (1 + α * w) = 1 - 1 / (1 + α * w) := by field_simp; ring
    linarith
  have hden0 : 0 < 1 - Real.exp (-(α * w)) := lt_of_lt_of_le (by positivity) hden
  set G := f w / (1 - Real.exp (-(α * w))) with hG
  have hG0 : 0 ≤ G := div_nonneg (hf.nonneg hw.le) hden0.le
  have hGα : G * α ^ 2 ≤ 2 * ν := by
    have h1 : G ≤ slope0 f * w / (α * w / (1 + α * w)) :=
      div_le_div₀ (by positivity) (hf.le_slope_mul hc hw.le) (by positivity) hden
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg α)
    have h3 : slope0 f * w / (α * w / (1 + α * w)) * α ^ 2 = slope0 f * α * (1 + α * w) := by field_simp
    have h4 : α * w ≤ wb := by nlinarith
    have h5 : slope0 f * α * (1 + α * w) ≤ slope0 f * α * (1 + wb) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h3 := mul_le_mul_of_nonneg_left (exp_chord hα0.le hu0 huw hw) hG0
  have h4 := hdef w hw hwwb u hu0 huw
  have h5 : G * (1 - Real.exp (-(α * w))) = f w := div_mul_cancel₀ _ hden0.ne'
  have h6 := mul_le_mul_of_nonneg_right hGα (mul_nonneg hu0 (sub_nonneg.2 huw))
  have h7 : G * (u / w * (1 - Real.exp (-(α * w))) + α ^ 2 / 2 * (u * (w - u))) =
      u / w * (G * (1 - Real.exp (-(α * w)))) + G * α ^ 2 * (u * (w - u)) / 2 := by ring
  rw [h7, h5] at h3
  linarith

end IsLaw

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
