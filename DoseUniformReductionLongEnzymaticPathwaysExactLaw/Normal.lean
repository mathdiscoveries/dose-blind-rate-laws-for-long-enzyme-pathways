/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Defs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The functions `Φ` and `P`

Elementary facts about the standard normal distribution function `Φ`, and about `P(z, q)` for `q > 0`: it lies in
`(0, 1]`, it is strictly increasing in `z`, and it is nondecreasing in `q` with a bound on its growth.
-/

@[expose] public section

open Filter Topology Set MeasureTheory ProbabilityTheory

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem Phi_nonneg (z : ℝ) : 0 ≤ Phi z := cdf_nonneg _ z

theorem Phi_le_one (z : ℝ) : Phi z ≤ 1 := cdf_le_one _ z

theorem Phi_neg (z : ℝ) : Phi (-z) = 1 - Phi z := by
  have hn : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h1 : Phi (-z) = (gaussianReal 0 1).real (Ici z) := by
    have h2 : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    rw [Phi, cdf_eq_real, ← h2, map_measureReal_apply (by fun_prop) measurableSet_Iic, h2]
    congr 1
    ext x; simp
  have h3 : (gaussianReal 0 1).real (Ici z) = 1 - (gaussianReal 0 1).real (Iio z) := by
    rw [← probReal_compl_eq_one_sub measurableSet_Iio, compl_Iio]
  have h4 : (gaussianReal 0 1).real (Iio z) = Phi z := by
    rw [Phi, cdf_eq_real]
    exact measureReal_congr Iio_ae_eq_Iic
  rw [h1, h3, h4]

theorem Phi_zero : Phi 0 = 1 / 2 := by
  have h := Phi_neg 0
  rw [neg_zero] at h
  linarith

theorem Phi_strictMono : StrictMono Phi := by
  intro a b hab
  have h1 : Phi b - Phi a = (gaussianReal 0 1).real (Ioc a b) := by
    rw [Phi, Phi, cdf_eq_real, cdf_eq_real, ← Iic_union_Ioc_eq_Iic hab.le,
      measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, add_sub_cancel_left]
  have h2 : (gaussianReal 0 1).real (Ioc a b) ≠ 0 := by
    intro h
    have h3 : gaussianReal 0 1 (Ioc a b) = 0 := (measureReal_eq_zero_iff).1 h
    have h4 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h3
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h4
    linarith
  have h5 := lt_of_le_of_ne measureReal_nonneg (Ne.symm h2)
  linarith

theorem Phi_pos (z : ℝ) : 0 < Phi z := (Phi_nonneg (z - 1)).trans_lt (Phi_strictMono (by linarith))

theorem Phi_lt_one (z : ℝ) : Phi z < 1 := (Phi_strictMono (by linarith : z < z + 1)).trans_le (Phi_le_one _)

/-! ## The function `P` -/

/-- The argument of the logarithm in `P`, written with `Φ(z)` only. -/
noncomputable def mix (z q : ℝ) : ℝ := 1 + (Real.exp q - 1) * Phi z

theorem mix_eq (z q : ℝ) : Phi (-z) + Real.exp q * Phi z = mix z q := by
  rw [Phi_neg, mix]; ring

theorem mix_pos (z q : ℝ) : 0 < mix z q := by
  rw [← mix_eq]
  exact add_pos (Phi_pos _) (mul_pos (Real.exp_pos q) (Phi_pos z))

theorem one_lt_mix (z : ℝ) {q : ℝ} (hq : 0 < q) : 1 < mix z q := by
  have h1 : 1 < Real.exp q := Real.one_lt_exp_iff.2 hq
  have := mul_pos (sub_pos.2 h1) (Phi_pos z)
  rw [mix]; linarith

theorem mix_le_exp (z : ℝ) {q : ℝ} (hq : 0 < q) : mix z q ≤ Real.exp q := by
  have h1 : 1 < Real.exp q := Real.one_lt_exp_iff.2 hq
  have := mul_le_mul_of_nonneg_left (Phi_le_one z) (sub_pos.2 h1).le
  rw [mix]; linarith

theorem P_of_pos (z : ℝ) {q : ℝ} (hq : 0 < q) : P z q = Real.log (mix z q) / q := by
  rw [P, ite_eq_right hq.ne', mix_eq]; ring

theorem P_pos (z : ℝ) {q : ℝ} (hq : 0 < q) : 0 < P z q := by
  rw [P_of_pos z hq]
  exact div_pos (Real.log_pos (one_lt_mix z hq)) hq

theorem P_le_one (z : ℝ) {q : ℝ} (hq : 0 < q) : P z q ≤ 1 := by
  rw [P_of_pos z hq, div_le_one hq, Real.log_le_iff_le_exp (one_pos.trans (one_lt_mix z hq))]
  exact mix_le_exp z hq

theorem P_strictMono_left {q : ℝ} (hq : 0 < q) : StrictMono fun z => P z q := by
  intro a b hab
  have h1 : 1 < Real.exp q := Real.one_lt_exp_iff.2 hq
  have h2 : mix a q < mix b q := by
    have := mul_lt_mul_of_pos_left (Phi_strictMono hab) (sub_pos.2 h1)
    rw [mix, mix]; linarith
  simp only [P_of_pos _ hq]
  exact div_lt_div_of_pos_right (Real.log_lt_log (one_pos.trans (one_lt_mix a hq)) h2) hq

/-- A weak form, for positive second arguments, of the monotonicity in `q`. It is the power mean inequality.
-/
theorem P_mono_right (z : ℝ) {q q' : ℝ} (hq : 0 < q) (h : q ≤ q') : P z q ≤ P z q' := by
  have hq' : 0 < q' := hq.trans_le h
  have h1 := (convexOn_rpow ((one_le_div hq).2 h)).2 (mem_Ici.2 zero_le_one)
    (mem_Ici.2 (Real.exp_pos q).le) (sub_nonneg.2 (Phi_le_one z)) (Phi_nonneg z) (by ring)
  simp only [smul_eq_mul] at h1
  have h2 : Real.exp q ^ (q' / q) = Real.exp q' := by
    rw [← Real.exp_mul]; congr 1; field_simp
  have e1 : (1 - Phi z) * 1 + Phi z * Real.exp q = mix z q := by rw [mix]; ring
  have e2 : (1 - Phi z) * 1 + Phi z * Real.exp q' = mix z q' := by rw [mix]; ring
  rw [Real.one_rpow, h2, e1, e2] at h1
  have h0 : 0 < mix z q := one_pos.trans (one_lt_mix z hq)
  have h3 := Real.log_le_log (Real.rpow_pos_of_pos h0 _) h1
  rw [Real.log_rpow h0] at h3
  rw [P_of_pos z hq, P_of_pos z hq', le_div_iff₀ hq']
  calc Real.log (mix z q) / q * q' = q' / q * Real.log (mix z q) := by ring
    _ ≤ _ := h3

/-- The bound on the growth of `q P(z, q)`, which gives the continuity of `gapSup` in `l`. -/
theorem mul_P_le (z : ℝ) {q q' : ℝ} (hq : 0 < q) (h : q ≤ q') :
    q' * P z q' ≤ q * P z q + (q' - q) := by
  have hq' : 0 < q' := hq.trans_le h
  have h0 : 0 < mix z q := one_pos.trans (one_lt_mix z hq)
  have h1 : mix z q' ≤ mix z q * Real.exp (q' - q) := by
    have h2 : Real.exp q' = Real.exp q * Real.exp (q' - q) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : 1 ≤ Real.exp (q' - q) := Real.one_le_exp (sub_nonneg.2 h)
    have h4 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 (Phi_le_one z))
    rw [mix, mix, h2]
    nlinarith
  have h5 := Real.log_le_log (one_pos.trans (one_lt_mix z hq')) h1
  rw [Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
  rw [P_of_pos z hq, P_of_pos z hq', mul_div_cancel₀ _ hq.ne', mul_div_cancel₀ _ hq'.ne']
  exact h5

theorem P_sub_le (z : ℝ) {q q' : ℝ} (hq : 0 < q) (h : q ≤ q') : P z q' - P z q ≤ 1 - q / q' := by
  have hq' : 0 < q' := hq.trans_le h
  have h1 := mul_P_le z hq h
  have h2 : 0 ≤ (q' - q) * P z q := mul_nonneg (sub_nonneg.2 h) (P_pos z hq).le
  have h3 : (1 - q / q') * q' = q' - q := by field_simp
  refine le_of_mul_le_mul_right ?_ hq'
  rw [h3]
  linarith

theorem half_le_P_zero {q : ℝ} (hq : 0 < q) : 1 / 2 ≤ P 0 q := by
  have h1 : mix 0 q = (1 + Real.exp q) / 2 := by rw [mix, Phi_zero]; ring
  have h2 : Real.exp (q / 2) ≤ mix 0 q := by
    have h3 : Real.exp q = Real.exp (q / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h1, h3]
    nlinarith [sq_nonneg (Real.exp (q / 2) - 1)]
  rw [P_of_pos 0 hq, le_div_iff₀ hq]
  have h4 := Real.log_le_log (Real.exp_pos _) h2
  rw [Real.log_exp] at h4
  linarith

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
