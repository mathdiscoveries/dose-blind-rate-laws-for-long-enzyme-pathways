/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Entropy
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The function `κ` and lower bounds for relative entropies

`kap v = kl (1/2) (Φ(-v)) = -(1/2) log(4 Φ(v) Φ(-v))`. The product `4 Φ(v) Φ(-v)` is written as an average of
`exp(-v² Z)` with `Z = (1 + x²)/2` for `x` between `0` and `1`, with weight `(4/π)/(1 + x²)`. Pointwise bounds and the
tangent line of the exponential function then give lower bounds for `kap`. The last section proves `ell' = mu` and
`ell v > v mu(v)/2` for `v > 0`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory intervalIntegral

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The weight `(4/π)/(1 + x²)` on `[0, 1]`. -/
noncomputable def wgt (x : ℝ) : ℝ := 4 / Real.pi * (1 / (1 + x ^ 2))

/-- The exponent `v² (1 + x²)/2`. -/
noncomputable def expo (v x : ℝ) : ℝ := v ^ 2 * (1 + x ^ 2) / 2

theorem wgt_pos (x : ℝ) : 0 < wgt x := by unfold wgt; positivity

theorem continuous_wgt : Continuous wgt := by
  unfold wgt
  exact continuous_const.mul (continuous_const.div (by fun_prop) fun x => by positivity)

theorem integral_wgt : ∫ x in (0 : ℝ)..1, wgt x = 1 := by
  unfold wgt
  rw [intervalIntegral.integral_const_mul, integral_one_div_one_add_sq, Real.arctan_one, Real.arctan_zero]
  field_simp
  ring

theorem wgt_mul_expo (v x : ℝ) : wgt x * expo v x = 2 * v ^ 2 / Real.pi := by
  have : (1 + x ^ 2) ≠ 0 := by positivity
  rw [wgt, expo]; field_simp; ring

theorem sqrt_two_pi_mul_phi (v : ℝ) : Real.sqrt (2 * Real.pi) * phi v = Real.exp (-(v ^ 2 / 2)) := by
  have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [phi, ← mul_assoc, mul_inv_cancel₀ this.ne', one_mul]

theorem integral_exp_scaled (v : ℝ) :
    v * ∫ x in (0 : ℝ)..1, Real.exp (-expo v x) = 2 * Real.pi * phi v * (Phi v - 1 / 2) := by
  have h1 : ∀ x, Real.exp (-expo v x) = Real.exp (-(v ^ 2 / 2)) * Real.sqrt (2 * Real.pi) * phi (v * x) := fun x => by
    rw [mul_assoc, sqrt_two_pi_mul_phi, ← Real.exp_add]
    congr 1; rw [expo]; ring
  have h2 : ∫ x in (0 : ℝ)..v, phi x = Phi v - 1 / 2 := by
    rcases le_total 0 v with hv | hv
    · rw [← Phi_sub 0 v hv, Phi_zero]
    · rw [intervalIntegral.integral_symm, ← Phi_sub v 0 hv, Phi_zero]; ring
  have h3 : v * ∫ x in (0 : ℝ)..1, phi (v * x) = Phi v - 1 / 2 := by
    rw [intervalIntegral.mul_integral_comp_mul_left, mul_zero, mul_one, h2]
  have hs : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := Real.mul_self_sqrt (by positivity)
  simp only [h1]
  rw [intervalIntegral.integral_const_mul, ← sqrt_two_pi_mul_phi]
  calc v * (Real.sqrt (2 * Real.pi) * phi v * Real.sqrt (2 * Real.pi) * ∫ x in (0 : ℝ)..1, phi (v * x))
      = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * phi v * (v * ∫ x in (0 : ℝ)..1, phi (v * x)) := by ring
    _ = _ := by rw [hs, h3]

theorem hasDerivAt_avg (v : ℝ) : HasDerivAt (fun v => ∫ x in (0 : ℝ)..1, wgt x * Real.exp (-expo v x))
    (∫ x in (0 : ℝ)..1, -(4 / Real.pi) * v * Real.exp (-expo v x)) v := by
  have hd : ∀ x u : ℝ, HasDerivAt (fun u => wgt x * Real.exp (-expo u x))
      (-(4 / Real.pi) * u * Real.exp (-expo u x)) u := fun x u => by
    have h1 : HasDerivAt (fun u => -expo u x) (-(2 * u * (1 + x ^ 2) / 2)) u := by
      unfold expo
      simpa using (((hasDerivAt_pow 2 u).mul_const (1 + x ^ 2)).div_const 2).fun_neg
    refine (h1.exp.const_mul (wgt x)).congr_deriv ?_
    have : (1 + x ^ 2) ≠ 0 := by positivity
    rw [wgt]; field_simp
  have hcont : ∀ u, Continuous fun x => wgt x * Real.exp (-expo u x) := fun u =>
    continuous_wgt.mul (by unfold expo; fun_prop)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball v 1)
    (bound := fun _ => 4 / Real.pi * (|v| + 1)) (Metric.ball_mem_nhds v one_pos)
    (F' := fun u x => -(4 / Real.pi) * u * Real.exp (-expo u x))
    (μ := volume) (Eventually.of_forall fun u => (hcont u).aestronglyMeasurable) ((hcont v).intervalIntegrable _ _)
    ?_ ?_ intervalIntegrable_const ?_).2
  · exact Continuous.aestronglyMeasurable (by unfold expo; fun_prop)
  · refine Eventually.of_forall fun x _ u hu => ?_
    have h1 : |u| ≤ |v| + 1 := by
      have h2 : |u - v| < 1 := by simpa [Real.dist_eq] using hu
      have h3 := abs_sub_abs_le_abs_sub u v
      linarith
    have h2 : Real.exp (-expo u x) ≤ 1 := Real.exp_le_one_iff.2 (by unfold expo; simp; positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < 4 / Real.pi)]
    have h4 : 0 ≤ 4 / Real.pi * |u| := by positivity
    calc 4 / Real.pi * |u| * Real.exp (-expo u x) ≤ 4 / Real.pi * |u| * 1 := mul_le_mul_of_nonneg_left h2 h4
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · exact Eventually.of_forall fun x _ u _ => hd x u

/-- The product `4 Φ(v) Φ(-v)` as an average of exponentials. -/
theorem four_Phi_mul (v : ℝ) : 4 * Phi v * Phi (-v) = ∫ x in (0 : ℝ)..1, wgt x * Real.exp (-expo v x) := by
  have hd : ∀ u, HasDerivAt (fun u => 4 * Phi u * Phi (-u) - ∫ x in (0 : ℝ)..1, wgt x * Real.exp (-expo u x)) 0 u :=
    fun u => by
      refine ((((hasDerivAt_Phi u).const_mul 4).mul (hasDerivAt_Phi_neg u)).sub (hasDerivAt_avg u)).congr_deriv ?_
      have h1 := integral_exp_scaled u
      simp only [mul_assoc] at h1 ⊢
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, Phi_neg]
      field_simp
      ring
  have h := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) v 0
  have h0 : ∫ x in (0 : ℝ)..1, wgt x * Real.exp (-expo 0 x) = 1 := by
    have : ∀ x, wgt x * Real.exp (-expo 0 x) = wgt x := fun x => by simp [expo]
    simp only [this]; exact integral_wgt
  rw [neg_zero, h0, Phi_zero] at h
  linarith

/-- `κ(v) = -(1/2) log(4 Φ(v) Φ(-v))`. -/
noncomputable def kap (v : ℝ) : ℝ := -(1 / 2) * Real.log (4 * Phi v * Phi (-v))

theorem prod_pos (v : ℝ) : 0 < 4 * Phi v * Phi (-v) := mul_pos (mul_pos four_pos (Phi_pos v)) (Phi_pos _)

theorem kl_half (v : ℝ) : kl (1 / 2) (Phi (-v)) = kap v := by
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h1 := (Phi_pos v).ne'
  have h2 := (Phi_pos (-v)).ne'
  have h3 : 1 - Phi (-v) = Phi v := by rw [Phi_neg]; ring
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [kl_eq (Phi_mem _), kap, e, h3, Real.log_mul (by positivity) h2, Real.log_mul (by norm_num) h1, h4,
    one_div, Real.log_inv]
  ring

theorem continuous_exp_expo (v : ℝ) : Continuous fun x => Real.exp (-expo v x) := by unfold expo; fun_prop

theorem kap_mul_ge (v : ℝ) {n : ℝ} (hn : 1 ≤ n) : kap v + (n - 1) * v ^ 2 / 4 ≤ kap (Real.sqrt n * v) := by
  have h1 : 4 * Phi (Real.sqrt n * v) * Phi (-(Real.sqrt n * v)) ≤
      Real.exp (-((n - 1) * v ^ 2 / 2)) * (4 * Phi v * Phi (-v)) := by
    rw [four_Phi_mul, four_Phi_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_wgt.mul (continuous_exp_expo _)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_wgt.mul (continuous_exp_expo _))).intervalIntegrable _ _) fun x _ => ?_
    have h2 : Real.exp (-expo (Real.sqrt n * v) x) ≤
        Real.exp (-((n - 1) * v ^ 2 / 2)) * Real.exp (-expo v x) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [expo, expo, mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hn) (sq_nonneg v)) (sq_nonneg x)]
    have := mul_le_mul_of_nonneg_left h2 (wgt_pos x).le
    linarith
  have h3 := Real.log_le_log (prod_pos _) h1
  rw [Real.log_mul (Real.exp_pos _).ne' (prod_pos v).ne', Real.log_exp] at h3
  rw [kap, kap]
  linarith

theorem kap_ge (v : ℝ) : v ^ 2 / 4 ≤ kap v := by
  have h1 : 4 * Phi v * Phi (-v) ≤ Real.exp (-(v ^ 2 / 2)) := by
    rw [four_Phi_mul]
    calc ∫ x in (0 : ℝ)..1, wgt x * Real.exp (-expo v x)
        ≤ ∫ x in (0 : ℝ)..1, wgt x * Real.exp (-(v ^ 2 / 2)) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((continuous_wgt.mul (continuous_exp_expo _)).intervalIntegrable _ _)
            ((continuous_wgt.mul continuous_const).intervalIntegrable _ _) fun x _ => ?_
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (wgt_pos x).le
          rw [expo]; nlinarith [mul_nonneg (sq_nonneg v) (sq_nonneg x)]
      _ = _ := by rw [intervalIntegral.integral_mul_const, integral_wgt, one_mul]
  have h3 := Real.log_le_log (prod_pos v) h1
  rw [Real.log_exp] at h3
  rw [kap]; linarith

theorem kap_le (v : ℝ) : kap v ≤ v ^ 2 / Real.pi := by
  have h1 : Real.exp (-(2 * v ^ 2 / Real.pi)) ≤ 4 * Phi v * Phi (-v) := by
    rw [four_Phi_mul]
    set y := 2 * v ^ 2 / Real.pi with hy
    have c1 : Continuous fun x => Real.exp (-y) * (1 + y) * wgt x := continuous_const.mul continuous_wgt
    calc Real.exp (-y) = ∫ x in (0 : ℝ)..1, (Real.exp (-y) * (1 + y) * wgt x - Real.exp (-y) * y) := by
          rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _)
            intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_wgt,
            intervalIntegral.integral_const]
          simp only [smul_eq_mul]; ring
      _ ≤ _ := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((c1.sub continuous_const).intervalIntegrable _ _)
            ((continuous_wgt.mul (continuous_exp_expo _)).intervalIntegrable _ _) fun x _ => ?_
          have h2 := Real.add_one_le_exp (-expo v x + y)
          rw [Real.exp_add] at h2
          have h3 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
          have h4 : Real.exp (-y) * (1 + y - expo v x) ≤ Real.exp (-expo v x) := by
            calc Real.exp (-y) * (1 + y - expo v x) ≤ Real.exp (-y) * (Real.exp (-expo v x) * Real.exp y) :=
                  mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
              _ = Real.exp (-expo v x) * (Real.exp (-y) * Real.exp y) := by ring
              _ = _ := by rw [h3, mul_one]
          have h5 := mul_le_mul_of_nonneg_left h4 (wgt_pos x).le
          have h6 := wgt_mul_expo v x
          rw [← hy] at h6
          calc _ = wgt x * (Real.exp (-y) * (1 + y - expo v x)) := by rw [← h6]; ring
            _ ≤ _ := h5
  have h3 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h3
  rw [kap]
  have : 2 * v ^ 2 / Real.pi = 2 * (v ^ 2 / Real.pi) := by ring
  linarith

theorem kap_pos {v : ℝ} (hv : 0 < v) : 0 < kap v := lt_of_lt_of_le (by positivity) (kap_ge v)

/-- The factor by which `κ` grows. -/
theorem kap_mul_ge' (v : ℝ) {n : ℝ} (hn : 1 ≤ n) :
    kap v * (1 + (n - 1) * (Real.pi / 4)) ≤ kap (Real.sqrt n * v) := by
  have h1 := kap_mul_ge v hn
  have h2 := kap_le v
  rw [le_div_iff₀ Real.pi_pos] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hn)]

/-- The step which says that `κ(v)/v²` decreases, in the form in which `kl_gt` needs it. -/
theorem kap_gt {v : ℝ} (hv : 0 < v) : v / 2 * mu v * (1 / 2 - Phi (-v)) < kap v := by
  set m := 4 * Phi v * Phi (-v) with hm
  have hm0 : 0 < m := prod_pos v
  set y := v * mu v * (1 / 2 - Phi (-v)) with hy
  have e1 : ∫ x in (0 : ℝ)..1, wgt x * expo v x * Real.exp (-expo v x) = y * m := by
    simp only [wgt_mul_expo]
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_exp_scaled v
    have h2 : mu v * (Phi v * Phi (-v)) = phi v := by
      rw [mu, div_mul_cancel₀ _ (mul_pos (Phi_pos _) (Phi_pos _)).ne']
    have h3 : 1 / 2 - Phi (-v) = Phi v - 1 / 2 := by rw [Phi_neg]; ring
    calc 2 * v ^ 2 / Real.pi * ∫ x in (0 : ℝ)..1, Real.exp (-expo v x)
        = 2 * v / Real.pi * (v * ∫ x in (0 : ℝ)..1, Real.exp (-expo v x)) := by ring
      _ = 4 * v * phi v * (Phi v - 1 / 2) := by rw [h1]; field_simp; ring
      _ = _ := by rw [hy, hm, h3, ← h2]; ring
  have e2 : ∫ x in (0 : ℝ)..1, wgt x * Real.exp (-expo v x) = m := (four_Phi_mul v).symm
  have key : Real.exp y * m < 1 := by
    have c1 : Continuous fun x => wgt x * expo v x * Real.exp (-expo v x) := by
      simp only [wgt_mul_expo]; exact continuous_const.mul (continuous_exp_expo v)
    have c2 : Continuous fun x => wgt x * Real.exp (-expo v x) := continuous_wgt.mul (continuous_exp_expo v)
    have c3 : Continuous fun x => (1 - y) * (wgt x * Real.exp (-expo v x)) := continuous_const.mul c2
    have c4 : Continuous fun x => Real.exp y * ((1 - y) * (wgt x * Real.exp (-expo v x)) +
        wgt x * expo v x * Real.exp (-expo v x)) := continuous_const.mul (c3.add c1)
    have hint : ∫ x in (0 : ℝ)..1, Real.exp y * ((1 - y) * (wgt x * Real.exp (-expo v x)) +
        wgt x * expo v x * Real.exp (-expo v x)) = Real.exp y * m := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (c3.intervalIntegrable _ _) (c1.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, e1, e2]
      ring
    have hpt : ∀ x, Real.exp y * ((1 - y) * (wgt x * Real.exp (-expo v x)) +
        wgt x * expo v x * Real.exp (-expo v x)) =
        wgt x * (Real.exp (-(expo v x - y)) * (expo v x - y + 1)) := fun x => by
      have : Real.exp (-(expo v x - y)) = Real.exp y * Real.exp (-expo v x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    have hle : ∀ d : ℝ, Real.exp (-d) * (d + 1) ≤ 1 := fun d => by
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (Real.exp_pos (-d)).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    have hlt : ∀ d : ℝ, d ≠ 0 → Real.exp (-d) * (d + 1) < 1 := fun d hd => by
      have h1 := mul_lt_mul_of_pos_left (Real.add_one_lt_exp hd) (Real.exp_pos (-d))
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    rw [← hint]
    refine lt_of_lt_of_eq ?_ integral_wgt
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      c4.continuousOn continuous_wgt.continuousOn
      (fun x _ => ?_) ?_
    · rw [hpt]
      exact mul_le_of_le_one_right (wgt_pos x).le (hle _)
    · have h01 : expo v 0 ≠ expo v 1 := by
        rw [expo, expo]; intro h; nlinarith [sq_pos_of_pos hv]
      by_cases h : expo v 0 - y = 0
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [hpt]
        exact mul_lt_of_lt_one_right (wgt_pos _) (hlt _ fun h' => h01 (by linarith))
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [hpt]
        exact mul_lt_of_lt_one_right (wgt_pos _) (hlt _ h)
  have h1 := Real.log_lt_log (by positivity) key
  rw [Real.log_mul (Real.exp_pos _).ne' hm0.ne', Real.log_exp, Real.log_one] at h1
  have h2 : kap v = -(1 / 2) * Real.log m := rfl
  rw [h2]
  have h3 : v / 2 * mu v * (1 / 2 - Phi (-v)) = y / 2 := by rw [hy]; ring
  linarith

/-! ## The log-odds of the normal tails -/

/-- `ℓ(v) = log(Φ(v)/Φ(-v))`. -/
noncomputable def ell (v : ℝ) : ℝ := Real.log (Phi v) - Real.log (Phi (-v))

theorem hasDerivAt_log_Phi (z : ℝ) : HasDerivAt (fun z => Real.log (Phi z)) (phi z / Phi z) z :=
  (hasDerivAt_Phi z).log (Phi_pos z).ne'

theorem hasDerivAt_log_Phi_neg (z : ℝ) : HasDerivAt (fun z => Real.log (Phi (-z))) (-(phi z / Phi (-z))) z := by
  refine ((hasDerivAt_Phi_neg z).log (Phi_pos _).ne').congr_deriv ?_
  ring

theorem hasDerivAt_ell (v : ℝ) : HasDerivAt ell (mu v) v := by
  refine ((hasDerivAt_log_Phi v).sub (hasDerivAt_log_Phi_neg v)).congr_deriv ?_
  rw [mu_eq_add]; ring

theorem hasDerivAt_mu (v : ℝ) : HasDerivAt mu (mu v * (phi v / Phi (-v) - phi v / Phi v - v)) v := by
  have h1 := (Phi_pos v).ne'
  have h2 := (Phi_pos (-v)).ne'
  refine ((hasDerivAt_phi v).div ((hasDerivAt_Phi v).mul (hasDerivAt_Phi_neg v)) (mul_ne_zero h1 h2)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [mu]; field_simp; ring

/-- The bound for `ell` that `NoBalance.lean` needs. -/
theorem ell_gt {v : ℝ} (hv : 0 < v) : v / 2 * mu v < ell v := by
  have hd : ∀ x, HasDerivAt (fun x => ell x - x / 2 * mu x)
      (mu x / 2 * (1 + x ^ 2 + x * (phi x / Phi x) - x * (phi x / Phi (-x)))) x := fun x => by
    refine ((hasDerivAt_ell x).sub (((hasDerivAt_id x).div_const 2).mul (hasDerivAt_mu x))).congr_deriv ?_
    simp only [id]; ring
  have hm : StrictMonoOn (fun x => ell x - x / 2 * mu x) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro x hx
    rw [(hd x).deriv]
    have h1 := mul_haz_lt x
    rw [haz] at h1
    have h2 : 0 < x * (phi x / Phi x) := mul_pos hx (div_pos (phi_pos x) (Phi_pos x))
    exact mul_pos (half_pos (mu_pos x)) (by linarith)
  have h := hm self_mem_Ici (mem_Ici.2 hv.le) hv
  have h0 : ell 0 = 0 := by rw [ell, neg_zero]; ring
  dsimp only at h
  rw [h0] at h
  linarith

theorem kl_decomp (p v : ℝ) :
    kl p (Phi (-v)) = kap v + (p - 1 / 2) * ell v + kl p (1 / 2) := by
  have h3 : 1 - Phi (-v) = Phi v := by rw [Phi_neg]; ring
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [← kl_half, kl_eq (Phi_mem _), kl_eq (Phi_mem _), kl_eq ⟨by norm_num, by norm_num⟩, h3, e, ell]
  ring

/-- The entropy bound that `NoBalance.lean` needs. -/
theorem kl_gt {p v : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (hv : 0 < v) :
    v / 2 * mu v * (p - Phi (-v)) < kl p (Phi (-v)) := by
  have h1 := kap_gt hv
  have h2 := mul_le_mul_of_nonneg_left (ell_gt hv).le (sub_nonneg.2 hp)
  have h3 := kl_nonneg (p := p) (a := 1 / 2) ⟨by linarith, hp1⟩ ⟨by norm_num, by norm_num⟩
  rw [kl_decomp]
  nlinarith

/-- The derivative of `z ↦ kl p (Phi z)` with respect to `z`. -/
theorem hasDerivAt_kl_Phi (p z : ℝ) : HasDerivAt (fun z => kl p (Phi z)) (-(p - Phi z) * mu z) z := by
  have e : (fun z => kl p (Phi z)) = fun z => (p * Real.log p + (1 - p) * Real.log (1 - p)) -
      p * Real.log (Phi z) - (1 - p) * Real.log (Phi (-z)) := by
    funext z; rw [kl_eq (Phi_mem z), Phi_neg]
  rw [e]
  refine ((((hasDerivAt_log_Phi z).const_mul p).const_sub _).sub
    ((hasDerivAt_log_Phi_neg z).const_mul (1 - p))).congr_deriv ?_
  have h1 := (Phi_pos z).ne'
  have h2 := (Phi_pos (-z)).ne'
  have h3 := Phi_neg z
  rw [mu]; field_simp
  rw [h3]; ring

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
