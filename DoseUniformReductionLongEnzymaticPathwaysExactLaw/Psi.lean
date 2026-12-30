/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.RedChain
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Normal
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Exponential

/-!
# The exponential change of variable

`psi β u = ∫₀^u e^{-β s} ds`, in closed form. In the variables `psi β` both models are linear up to small terms. The
module has the difference rule, the Taylor bound of order three at `0`, the inverse in terms of `P`, and the
comparison of a law of the class `F` with a multiple of `psi β`.
-/

@[expose] public section

open Set Filter Topology Asymptotics

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

open Classical in
/-- `psi β u = (1 - e^{-β u}) / β` for `β ≠ 0`, and `psi 0 u = u`. -/
noncomputable def psi (β u : ℝ) : ℝ := if β = 0 then u else (1 - Real.exp (-(β * u))) / β

theorem psi_zero_left (u : ℝ) : psi 0 u = u := by simp [psi]

theorem psi_of_ne {β : ℝ} (h : β ≠ 0) (u : ℝ) : psi β u = (1 - Real.exp (-(β * u))) / β := by simp [psi, h]

theorem psi_zero (β : ℝ) : psi β 0 = 0 := by
  rcases eq_or_ne β 0 with rfl | h
  · exact psi_zero_left 0
  · simp [psi_of_ne h]

theorem hasDerivAt_psi (β u : ℝ) : HasDerivAt (psi β) (Real.exp (-(β * u))) u := by
  rcases eq_or_ne β 0 with rfl | h
  · have : psi 0 = fun u => u := funext psi_zero_left
    rw [this]; exact (hasDerivAt_id' u).congr_deriv (by simp)
  · have e : psi β = fun u => (1 - Real.exp (-(β * u))) / β := funext (psi_of_ne h)
    rw [e]
    have h1 : HasDerivAt (fun u : ℝ => -(β * u)) (-β) u := by simpa using ((hasDerivAt_id u).const_mul β).fun_neg
    refine ((h1.exp.const_sub 1).div_const β).congr_deriv ?_
    field_simp

theorem psi_sub (β a b : ℝ) : psi β a - psi β b = Real.exp (-(β * b)) * psi β (a - b) := by
  rcases eq_or_ne β 0 with rfl | h
  · simp [psi_zero_left]
  · rw [psi_of_ne h, psi_of_ne h, psi_of_ne h, ← sub_div, ← mul_div_assoc, mul_sub, ← Real.exp_add]
    congr 1
    rw [show -(β * b) + -(β * (a - b)) = -(β * a) by ring]; ring

theorem psi_strictMono (β : ℝ) : StrictMono (psi β) :=
  strictMono_of_deriv_pos fun u => by rw [(hasDerivAt_psi β u).deriv]; exact Real.exp_pos _

theorem continuous_psi (β : ℝ) : Continuous (psi β) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_psi β u).continuousAt

theorem psi_nonneg {β u : ℝ} (hu : 0 ≤ u) : 0 ≤ psi β u := by
  rw [← psi_zero β]; exact (psi_strictMono β).monotone hu

theorem psi_pos {β u : ℝ} (hu : 0 < u) : 0 < psi β u := by
  rw [← psi_zero β]; exact psi_strictMono β hu

theorem abs_exp_sub_le (y : ℝ) : |Real.exp y - (1 + y + y ^ 2 / 2)| ≤ |y| ^ 3 * Real.exp |y| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) 3
  have e : Complex.exp y - ∑ m ∈ Finset.range 3, (y : ℂ) ^ m / m.factorial =
      ((Real.exp y - (1 + y + y ^ 2 / 2) : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rwa [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h

/-- The Taylor bound at `0`. -/
theorem psi_taylor (β U : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, |u| ≤ U → |u - psi β u - β * u ^ 2 / 2| ≤ K * |u| ^ 3 := by
  refine ⟨β ^ 2 * Real.exp (|β| * U), by positivity, fun u hu => ?_⟩
  rcases eq_or_ne β 0 with rfl | h
  · simp [psi_zero_left]
  · have h1 := abs_exp_sub_le (-(β * u))
    have e : u - psi β u - β * u ^ 2 / 2 = (Real.exp (-(β * u)) - (1 + -(β * u) + (-(β * u)) ^ 2 / 2)) / β := by
      rw [psi_of_ne h]; field_simp; ring
    rw [e, abs_div, div_le_iff₀ (abs_pos.2 h)]
    refine h1.trans ?_
    rw [abs_neg, abs_mul, mul_pow]
    have h2 : Real.exp (|β| * |u|) ≤ Real.exp (|β| * U) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu (abs_nonneg β))
    have h3 : |β| ^ 3 = β ^ 2 * |β| := by rw [pow_succ, sq_abs]
    calc |β| ^ 3 * |u| ^ 3 * Real.exp (|β| * |u|) ≤ |β| ^ 3 * |u| ^ 3 * Real.exp (|β| * U) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [h3]; ring

theorem P_of_ne (z : ℝ) {q : ℝ} (hq : q ≠ 0) : P z q = Real.log (mix z q) / q := by
  rw [P, ite_eq_right hq, mix_eq]; ring

/-- `P` undoes the change of variable. -/
theorem psi_P (β z : ℝ) {S0 : ℝ} (hS0 : 0 < S0) : psi β (S0 * P z (-(β * S0))) = psi β S0 * Phi z := by
  rcases eq_or_ne β 0 with rfl | h
  · simp [psi_zero_left, P]
  · have hq : -(β * S0) ≠ 0 := neg_ne_zero.2 (mul_ne_zero h hS0.ne')
    rw [psi_of_ne h, psi_of_ne h, P_of_ne z hq]
    have e : -(β * (S0 * (Real.log (mix z (-(β * S0))) / -(β * S0)))) = Real.log (mix z (-(β * S0))) := by
      field_simp
    rw [e, Real.exp_log (mix_pos _ _), mix]
    ring

namespace IsLaw

variable {f : ℝ → ℝ}

/-- A law agrees with `f'(0) psi β`, for `β = -f''(0) / f'(0)`, up to the second order. -/
theorem sub_psi_le (hf : IsLaw f) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc 0 U, |f x - slope0 f * psi (-(curv0 f / slope0 f)) x| ≤ ε * x ^ 2 + K * x ^ 4 := by
  have hc : 0 < slope0 f := hf.2.2 0 le_rfl
  set c := slope0 f with hcd
  set β := -(curv0 f / c) with hβ
  have hcβ : c * β = -curv0 f := by rw [hβ]; field_simp
  have ht := taylor_isLittleO (n := 2) (convex_Ici (0 : ℝ)) (Set.self_mem_Ici (a := (0 : ℝ))) (by exact_mod_cast hf.1)
  have hev : ∀ x, taylorWithinEval f 2 (Ici 0) 0 x = c * x + curv0 f * x ^ 2 / 2 := fun x => by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, hf.2.1, zero_add, iteratedDerivWithin_one,
      hcd, slope0, curv0]
    norm_num
    ring
  obtain ⟨K1, hK1, hpsi⟩ := psi_taylor β U
  have h1 := (isLittleO_iff.1 ht) (half_pos hε)
  rw [eventually_iff, Metric.mem_nhdsWithin_iff] at h1
  obtain ⟨d, hd, hd'⟩ := h1
  set d1 := min (d / 2) (ε / (2 * (c * K1 + 1))) with hd1
  have hd1p : 0 < d1 := lt_min (by positivity) (by positivity)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 U)
    (f := fun x => f x - c * psi β x)
    ((hf.1.continuousOn.mono Icc_subset_Ici_self).sub ((continuous_psi β).const_mul c).continuousOn)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (left_mem_Icc.2 hU.le))
  refine ⟨B / d1 ^ 4, by positivity, fun x hx => ?_⟩
  rcases le_total x d1 with h | h
  · have h2 : x ∈ Metric.ball (0 : ℝ) d ∩ Ici 0 := by
      refine ⟨?_, hx.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      linarith [h.trans (min_le_left _ _)]
    have h3 := hd' h2
    simp only [mem_ofPred_eq, hev, sub_zero, Real.norm_eq_abs] at h3
    rw [abs_of_nonneg (sq_nonneg x)] at h3
    have h4 := hpsi x (by rw [abs_of_nonneg hx.1]; exact hx.2)
    rw [abs_of_nonneg hx.1] at h4
    have h5 : c * K1 * x ≤ ε / 2 := by
      have h6 : x ≤ ε / (2 * (c * K1 + 1)) := h.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h6
      nlinarith [hx.1]
    have h7 : c * (K1 * x ^ 3) ≤ ε / 2 * x ^ 2 := by
      have := mul_le_mul_of_nonneg_right h5 (sq_nonneg x)
      linarith
    have e : f x - c * psi β x = (f x - (c * x + curv0 f * x ^ 2 / 2)) + c * (x - psi β x - β * x ^ 2 / 2) := by
      linear_combination (x ^ 2 / 2) * hcβ
    have h8 : 0 ≤ B / d1 ^ 4 * x ^ 4 := by positivity
    have h9 := mul_le_mul_of_nonneg_left h4 hc.le
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul c, abs_of_pos hc]
    linarith
  · have h2 := hB x hx
    rw [Real.norm_eq_abs] at h2
    have h3 : B ≤ B / d1 ^ 4 * x ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd1p.le h 4) hB0
    have : 0 ≤ ε * x ^ 2 := by positivity
    linarith

end IsLaw

/-- `∫₀^s g`, with `g` continued to the left by its value at `0`. -/
noncomputable def prim (g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, g (max u 0)

theorem hasDerivAt_prim {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (prim g) (g s) s := by
  have hc : Continuous fun u : ℝ => g (max u 0) :=
    hg.comp_continuous (continuous_id.max continuous_const) fun u => le_max_right _ _
  have := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rwa [max_eq_left hs] at this

theorem prim_zero (g : ℝ → ℝ) : prim g 0 = 0 := intervalIntegral.integral_same

/-- Two primitives are ordered as their integrands. -/
theorem prim_le {g G G' : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) (h0 : 0 ≤ G 0) (hd : ∀ s, 0 ≤ s → HasDerivAt G (G' s) s)
    {U : ℝ} (h : ∀ s ∈ Icc 0 U, g s ≤ G' s) {s : ℝ} (hs : s ∈ Icc 0 U) : prim g s ≤ G s := by
  have hm : MonotoneOn (fun s => G s - prim g s) (Icc 0 U) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 U)
      (fun x hx => ((hd x hx.1).fun_sub (hasDerivAt_prim hg hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => ((hd x (interior_subset hx).1).fun_sub
        (hasDerivAt_prim hg (interior_subset hx).1)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    rw [((hd x hx'.1).fun_sub (hasDerivAt_prim hg hx'.1)).deriv]
    exact sub_nonneg.2 (h x hx')
  have := hm (left_mem_Icc.2 (hs.1.trans hs.2)) hs hs.1
  simp only [prim_zero] at this
  linarith

theorem le_prim {g G G' : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) (h0 : G 0 ≤ 0) (hd : ∀ s, 0 ≤ s → HasDerivAt G (G' s) s)
    {U : ℝ} (h : ∀ s ∈ Icc 0 U, G' s ≤ g s) {s : ℝ} (hs : s ∈ Icc 0 U) : G s ≤ prim g s := by
  have hm : MonotoneOn (fun s => prim g s - G s) (Icc 0 U) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 U)
      (fun x hx => ((hasDerivAt_prim hg hx.1).fun_sub (hd x hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => ((hasDerivAt_prim hg (interior_subset hx).1).fun_sub
        (hd x (interior_subset hx).1)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    rw [((hasDerivAt_prim hg hx'.1).fun_sub (hd x hx'.1)).deriv]
    exact sub_nonneg.2 (h x hx')
  have := hm (left_mem_Icc.2 (hs.1.trans hs.2)) hs hs.1
  simp only [prim_zero] at this
  linarith

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
