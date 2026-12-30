/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Normal
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.LinearCombination

/-!
# The normal density, tails and the function `h`

The density `φ` of the standard normal law, the derivative of `Φ`, tail bounds, and the two functions
`h(v) = φ(v)/Φ(-v)` and `μ(v) = φ(v)/(Φ(v) Φ(-v))`. The function `h` is the one in Part I of the written proof.
-/

@[expose] public section

open Filter Topology Set MeasureTheory ProbabilityTheory

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The standard normal density `φ`. -/
noncomputable def phi (x : ℝ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))

theorem phi_eq_pdf (x : ℝ) : phi x = gaussianPDFReal 0 1 x := by
  simp [phi, gaussianPDFReal, neg_div]

theorem phi_pos (x : ℝ) : 0 < phi x := by
  have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  exact mul_pos (inv_pos.2 this) (Real.exp_pos _)

theorem phi_neg (x : ℝ) : phi (-x) = phi x := by rw [phi, phi, neg_sq]

theorem phi_sub (z h : ℝ) : phi (z - h) = phi z * Real.exp (z * h - h ^ 2 / 2) := by
  rw [phi, phi, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have h2 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-(2 * x / 2)) x := by
    simpa using ((hasDerivAt_pow 2 x).div_const 2).fun_neg
  have h1 := (h2.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h1.congr_deriv ?_
  rw [phi]; ring

theorem continuous_phi : Continuous phi := by
  unfold phi; fun_prop

theorem Phi_sub (a b : ℝ) (hab : a ≤ b) : Phi b - Phi a = ∫ x in a..b, phi x := by
  have h1 : Phi b - Phi a = (gaussianReal 0 1).real (Ioc a b) := by
    rw [Phi, Phi, cdf_eq_real, cdf_eq_real, ← Iic_union_Ioc_eq_Iic hab,
      measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, add_sub_cancel_left]
  rw [h1, intervalIntegral.integral_of_le hab, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
  simp only [phi_eq_pdf]

theorem hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have h1 : ∀ y ∈ Ioi (x - 1), Phi y = Phi (x - 1) + ∫ t in (x - 1)..y, phi t := fun y hy => by
    rw [← Phi_sub _ _ (le_of_lt hy)]; ring
  have h2 : HasDerivAt (fun y => Phi (x - 1) + ∫ t in (x - 1)..y, phi t) (phi x) x :=
    (intervalIntegral.integral_hasDerivAt_right (continuous_phi.intervalIntegrable _ _)
      continuous_phi.aestronglyMeasurable.stronglyMeasurableAtFilter continuous_phi.continuousAt).const_add _
  exact h2.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds (by linarith)) h1)

theorem hasDerivAt_Phi_neg (x : ℝ) : HasDerivAt (fun x => Phi (-x)) (-phi x) x := by
  have h := (hasDerivAt_Phi (-x)).comp x (hasDerivAt_neg x)
  refine h.congr_deriv ?_
  rw [phi_neg]; ring

theorem continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Phi x).continuousAt

theorem tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) := tendsto_cdf_atTop _

theorem tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) := tendsto_cdf_atBot _

/-! ## Tails -/

/-- A shift of the argument of `Φ` costs an exponential factor. It is used where two normal profiles are told apart. -/
theorem Phi_sub_le (z : ℝ) {h : ℝ} (hh : 0 ≤ h) : Phi (z - h) ≤ Real.exp (z * h - h ^ 2 / 2) * Phi z := by
  have hd : ∀ x, HasDerivAt (fun x => Real.exp (x * h - h ^ 2 / 2) * Phi x - Phi (x - h))
      (h * Real.exp (x * h - h ^ 2 / 2) * Phi x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x * h - h ^ 2 / 2) h x := by
      simpa using ((hasDerivAt_id x).mul_const h).sub_const (h ^ 2 / 2)
    have h2 : HasDerivAt (fun x => Phi (x - h)) (phi (x - h)) x := by
      exact (hasDerivAt_Phi (x - h)).comp_sub_const x h
    refine ((h1.exp.mul (hasDerivAt_Phi x)).sub h2).congr_deriv ?_
    rw [phi_sub]; ring
  have hm : Monotone (fun x => Real.exp (x * h - h ^ 2 / 2) * Phi x - Phi (x - h)) :=
    monotone_of_hasDerivAt_nonneg hd fun x =>
      mul_nonneg (mul_nonneg hh (Real.exp_pos _).le) (Phi_nonneg x)
  have hl : Tendsto (fun x => Real.exp (x * h - h ^ 2 / 2) * Phi x - Phi (x - h)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x => Phi (x - h)) atBot (𝓝 0) :=
      tendsto_Phi_atBot.comp (tendsto_atBot_add_const_right _ (-h) tendsto_id)
    have h2 : Tendsto (fun x => Real.exp (x * h - h ^ 2 / 2) * Phi x) atBot (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (Phi_nonneg x)) ?_
        tendsto_Phi_atBot
      filter_upwards [eventually_le_atBot 0] with x hx
      have h3 : Real.exp (x * h - h ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg (neg_nonneg.2 hx) hh, sq_nonneg h])
      exact mul_le_of_le_one_left (Phi_nonneg x) h3
    simpa using h2.sub h1
  have := hm.le_of_tendsto hl z
  linarith

theorem Phi_neg_le_exp {v : ℝ} (hv : 0 ≤ v) : Phi (-v) ≤ 1 / 2 * Real.exp (-(v ^ 2 / 2)) := by
  have h := Phi_sub_le 0 hv
  rw [Phi_zero, zero_sub, zero_mul, zero_sub] at h
  linarith

theorem phi_le_Phi_neg {v : ℝ} (hv : 0 ≤ v) : phi (v + 1) ≤ Phi (-v) := by
  have h1 : Phi (-v) - Phi (-v - 1) = ∫ x in (-v - 1)..(-v), phi x := Phi_sub _ _ (by linarith)
  have h2 : ∫ x in (-v - 1)..(-v), phi (v + 1) ≤ ∫ x in (-v - 1)..(-v), phi x := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (continuous_phi.intervalIntegrable _ _) fun x hx => ?_
    have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_pos.2 this).le
    nlinarith [hx.1, hx.2]
  rw [intervalIntegral.integral_const] at h2
  have h3 := Phi_nonneg (-v - 1)
  have h4 : (-v - (-v - 1)) • phi (v + 1) = phi (v + 1) := by
    rw [smul_eq_mul]; ring
  rw [h4] at h2
  linarith

theorem tendsto_mul_phi_atTop : Tendsto (fun w => w * phi w) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => y ^ 1 * Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := h1.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 / 2))
  rw [mul_zero] at h2
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 0] with y hy
    exact mul_nonneg hy (phi_pos y).le
  · filter_upwards [eventually_ge_atTop 0] with y hy
    have h4 : Real.exp (-(y ^ 2 / 2)) ≤ Real.exp (1 / 2) * Real.exp (-y) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (y - 1)])
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hy (inv_pos.2 hs).le)
    rw [phi]
    linarith

theorem tendsto_phi_atTop : Tendsto phi atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun x => (phi_pos x).le) ?_ tendsto_mul_phi_atTop
  filter_upwards [eventually_ge_atTop 1] with y hy
  nlinarith [phi_pos y]

theorem tendsto_Phi_neg_atTop : Tendsto (fun w => Phi (-w)) atTop (𝓝 0) :=
  tendsto_Phi_atBot.comp tendsto_neg_atTop_atBot

theorem pos_of_strictAnti {g : ℝ → ℝ} (h : StrictAnti g) (hl : Tendsto g atTop (𝓝 0)) (w : ℝ) : 0 < g w :=
  (h.antitone.le_of_tendsto hl (w + 1)).trans_lt (h (by linarith))

/-- The lower bound for `h`, `h(w) > w`. -/
theorem mul_Phi_neg_lt (w : ℝ) : w * Phi (-w) < phi w := by
  have hd : ∀ x, HasDerivAt (fun x => phi x - x * Phi (-x)) (-Phi (-x)) x := fun x => by
    refine ((hasDerivAt_phi x).sub ((hasDerivAt_id x).mul (hasDerivAt_Phi_neg x))).congr_deriv ?_
    simp only [id]; ring
  have ha : StrictAnti fun x => phi x - x * Phi (-x) :=
    strictAnti_of_hasDerivAt_neg hd fun x => neg_neg_of_pos (Phi_pos _)
  have hw : Tendsto (fun x => x * Phi (-x)) atTop (𝓝 0) := by
    have h0 := (tendsto_mul_phi_atTop.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).const_mul 2
    rw [mul_zero] at h0
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop 0] with x hx
      exact mul_nonneg hx (Phi_nonneg _)
    · filter_upwards [eventually_ge_atTop 2] with x hx
      have h1 : Phi (-x) ≤ phi (x - 1) := by
        have h2 := Phi_neg_le_exp (by linarith : 0 ≤ x)
        have h3 := phi_sub x 1
        have h4 : phi x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := rfl
        have h5 : 1 ≤ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (x * 1 - 1 ^ 2 / 2)) := by
          have h6 : Real.sqrt (2 * Real.pi) ≤ 3 := by
            rw [Real.sqrt_le_left (by norm_num)]
            nlinarith [Real.pi_lt_d2]
          have h7 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
          have h8 : (3 : ℝ) / 2 ≤ Real.exp (x * 1 - 1 ^ 2 / 2) := by
            have := Real.add_one_le_exp (x * 1 - 1 ^ 2 / 2)
            linarith
          rw [inv_mul_eq_div, ← mul_div_assoc, le_div_iff₀ h7]
          linarith
        rw [h3, h4]
        have h9 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-(x ^ 2 / 2))).le
        linarith
      simp only [Function.comp, id]
      have h2 := (phi_pos (x + -1)).le
      have h3 : phi (x - 1) = phi (x + -1) := by rw [sub_eq_add_neg]
      rw [h3] at h1
      nlinarith [Phi_nonneg (-x)]
  have hl : Tendsto (fun x => phi x - x * Phi (-x)) atTop (𝓝 0) := by
    simpa using tendsto_phi_atTop.sub hw
  have := pos_of_strictAnti ha hl w
  linarith

/-- The upper bound for `h` that the next two theorems need, in a form that holds for all `w`. -/
theorem mul_phi_lt (w : ℝ) : w * phi w < (1 + w ^ 2) * Phi (-w) := by
  have hd : ∀ x, HasDerivAt (fun x => (1 + x ^ 2) * Phi (-x) - x * phi x) (2 * (x * Phi (-x) - phi x)) x :=
    fun x => by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add 1
      refine ((h1.mul (hasDerivAt_Phi_neg x)).sub ((hasDerivAt_id x).mul (hasDerivAt_phi x))).congr_deriv ?_
      simp only [id]; ring
  have ha : StrictAnti fun x => (1 + x ^ 2) * Phi (-x) - x * phi x :=
    strictAnti_of_hasDerivAt_neg hd fun x => by linarith [mul_Phi_neg_lt x]
  have h2 : Tendsto (fun x => x ^ 2 * Phi (-x)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun x => mul_nonneg (sq_nonneg x) (Phi_nonneg _)) ?_
      tendsto_mul_phi_atTop
    filter_upwards [eventually_ge_atTop 0] with x hx
    nlinarith [mul_Phi_neg_lt x]
  have hl : Tendsto (fun x => (1 + x ^ 2) * Phi (-x) - x * phi x) atTop (𝓝 0) := by
    have := (tendsto_Phi_neg_atTop.add h2).sub tendsto_mul_phi_atTop
    simp only [add_zero, sub_zero] at this
    refine this.congr fun x => ?_
    ring
  have := pos_of_strictAnti ha hl w
  linarith

/-- A sharper tail bound. It gives `haz_mul_sub_lt`. -/
theorem phi_sq_lt (w : ℝ) : phi w ^ 2 < Phi (-w) ^ 2 + w * phi w * Phi (-w) := by
  have hd : ∀ x, HasDerivAt (fun x => Phi (-x) ^ 2 + x * phi x * Phi (-x) - phi x ^ 2)
      (-(phi x * ((1 + x ^ 2) * Phi (-x) - x * phi x))) x := fun x => by
    have h1 := (hasDerivAt_Phi_neg x).pow 2
    have h2 := ((hasDerivAt_id x).mul (hasDerivAt_phi x)).mul (hasDerivAt_Phi_neg x)
    refine ((h1.add h2).sub ((hasDerivAt_phi x).pow 2)).congr_deriv ?_
    simp only [id, Pi.mul_apply]; push_cast; ring
  have ha : StrictAnti fun x => Phi (-x) ^ 2 + x * phi x * Phi (-x) - phi x ^ 2 :=
    strictAnti_of_hasDerivAt_neg hd fun x =>
      neg_neg_of_pos (mul_pos (phi_pos x) (by linarith [mul_phi_lt x]))
  have hl : Tendsto (fun x => Phi (-x) ^ 2 + x * phi x * Phi (-x) - phi x ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_Phi_neg_atTop.pow 2).add (tendsto_mul_phi_atTop.mul tendsto_Phi_neg_atTop)).sub
      (tendsto_phi_atTop.pow 2)
  have := pos_of_strictAnti ha hl w
  linarith

/-! ## The functions `h` and `μ` -/

/-- `h(v) = φ(v) / Φ(-v)`. -/
noncomputable def haz (v : ℝ) : ℝ := phi v / Phi (-v)

/-- `μ(v) = φ(v) / (Φ(v) Φ(-v))`. -/
noncomputable def mu (v : ℝ) : ℝ := phi v / (Phi v * Phi (-v))

theorem haz_pos (v : ℝ) : 0 < haz v := div_pos (phi_pos v) (Phi_pos _)

theorem mu_pos (v : ℝ) : 0 < mu v := div_pos (phi_pos v) (mul_pos (Phi_pos _) (Phi_pos _))

theorem lt_haz (v : ℝ) : v < haz v := (lt_div_iff₀ (Phi_pos _)).2 (mul_Phi_neg_lt v)

theorem mul_haz_lt (v : ℝ) : v * haz v < 1 + v ^ 2 := by
  rw [haz, ← mul_div_assoc, div_lt_iff₀ (Phi_pos _)]
  exact mul_phi_lt v

theorem haz_mul_sub_lt (v : ℝ) : haz v * (haz v - v) < 1 := by
  have hP := Phi_pos (-v)
  have h : haz v * (haz v - v) = (phi v ^ 2 - v * phi v * Phi (-v)) / Phi (-v) ^ 2 := by
    rw [haz]; field_simp
  rw [h, div_lt_one (by positivity)]
  linarith [phi_sq_lt v]

theorem hasDerivAt_haz (v : ℝ) : HasDerivAt haz (haz v * (haz v - v)) v := by
  refine ((hasDerivAt_phi v).div (hasDerivAt_Phi_neg v) (Phi_pos _).ne').congr_deriv ?_
  have := (Phi_pos (-v)).ne'
  rw [haz]; field_simp; ring

theorem mu_eq (v : ℝ) : mu v = haz v / Phi v := by
  have := (Phi_pos (-v)).ne'
  have := (Phi_pos v).ne'
  rw [mu, haz]; field_simp

theorem mu_eq_add (v : ℝ) : mu v = phi v / Phi v + phi v / Phi (-v) := by
  have h1 := (Phi_pos (-v)).ne'
  have h2 := (Phi_pos v).ne'
  have h3 := Phi_neg v
  rw [mu]; field_simp
  rw [h3]; ring

theorem mu_neg (v : ℝ) : mu (-v) = mu v := by
  rw [mu, mu, phi_neg, neg_neg, mul_comm]

/-- Strict decrease of `h(y)/y` for `y > 0`, which stands for the fact `(h(y)/y)' < 0` before (1.1) of the written
proof. -/
theorem haz_div_strictAntiOn : StrictAntiOn (fun v => haz v / v) (Ioi 0) := by
  have hd : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt (fun v => haz v / v)
      ((haz v * (haz v - v) * v - haz v * 1) / v ^ 2) v := fun v hv =>
    (hasDerivAt_haz v).div (hasDerivAt_id v) (ne_of_gt hv)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun v hv => (hd v hv).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro v hv
  rw [(hd v hv).deriv]
  have hv' : 0 < v := hv
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h1 := mul_haz_lt v
  nlinarith [haz_pos v]

/-- Strict decrease of `μ(v)/v` for `v > 0`, needed for the entropy bounds in `Kappa.lean`. -/
theorem mu_div_strictAntiOn : StrictAntiOn (fun v => mu v / v) (Ioi 0) := by
  intro a ha b hb hab
  have h1 := haz_div_strictAntiOn ha hb hab
  dsimp only at h1 ⊢
  have e : ∀ v, mu v / v = haz v / v / Phi v := fun v => by rw [mu_eq]; ring
  rw [e, e]
  have hb' : 0 < haz b / b := div_pos (haz_pos b) hb
  calc haz b / b / Phi b < haz a / a / Phi b := div_lt_div_of_pos_right h1 (Phi_pos b)
    _ ≤ haz a / a / Phi a :=
      div_le_div_of_nonneg_left (hb'.trans h1).le (Phi_pos a) (Phi_strictMono hab).le

theorem haz_mul_le {s v : ℝ} (hs : 1 ≤ s) (hv : 0 < v) : haz (s * v) ≤ s * haz v := by
  have hsv : 0 < s * v := by positivity
  have h := haz_div_strictAntiOn.antitoneOn hv hsv (le_mul_of_one_le_left hv.le hs)
  rw [div_le_div_iff₀ hsv hv] at h
  have : haz (s * v) * v ≤ s * haz v * v := by linarith
  exact le_of_mul_le_mul_right this hv

theorem haz_mul_lt {s v : ℝ} (hs : 1 < s) (hv : 0 < v) : haz (s * v) < s * haz v := by
  have hsv : 0 < s * v := by positivity
  have h := haz_div_strictAntiOn hv hsv (lt_mul_of_one_lt_left hv hs)
  rw [div_lt_div_iff₀ hsv hv] at h
  have : haz (s * v) * v < s * haz v * v := by linarith
  exact lt_of_mul_lt_mul_right this hv.le

theorem mu_mul_le {s v : ℝ} (hs : 1 ≤ s) (hv : 0 < v) : mu (s * v) ≤ s * mu v := by
  have hsv : 0 < s * v := by positivity
  have h := mu_div_strictAntiOn.antitoneOn hv hsv (le_mul_of_one_le_left hv.le hs)
  rw [div_le_div_iff₀ hsv hv] at h
  have : mu (s * v) * v ≤ s * mu v * v := by linarith
  exact le_of_mul_le_mul_right this hv

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
