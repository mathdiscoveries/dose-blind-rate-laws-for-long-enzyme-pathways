/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.ErrSup
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A lower bound on `δ`

For `n > 1` this file proves `n (1 - δ(n))³ ≤ 1 + (n - 1) π/4`, from values of the normal density. It is
used in `NoBalance.lean`.
-/

@[expose] public section

open Filter Topology Set

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem phi_ge {x c : ℝ} (hx : x ^ 2 / 2 ≤ 256) (h : 2.5067 * c ≤ (1 - x ^ 2 / 2 / 256) ^ 256) :
    c ≤ phi x := by
  have h1 : Real.sqrt (2 * Real.pi) ≤ 2.5067 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_d4]
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h2 := Real.one_sub_div_pow_le_exp_neg (n := 256) (t := x ^ 2 / 2) (by exact_mod_cast hx)
  rw [← sqrt_two_pi_mul_phi x] at h2
  have h3 := mul_le_mul_of_nonneg_right h1 (phi_pos x).le
  exact le_of_mul_le_mul_left (h.trans (le_trans (by exact_mod_cast h2) h3)) (by norm_num)

theorem phi_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : phi y ≤ phi x := by
  rw [phi, phi]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith

theorem mul_phi_le_Phi_sub {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : (b - a) * phi b ≤ Phi b - Phi a := by
  rw [Phi_sub _ _ h]
  have h4 : ∫ _x in a..b, phi b ≤ ∫ x in a..b, phi x := by
    refine intervalIntegral.integral_mono_on h (continuous_const.intervalIntegrable _ _)
      (continuous_phi.intervalIntegrable _ _) fun x hx => phi_anti (ha.trans hx.1) hx.2
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h4

/-- The bound on `δ(n)` that `no_balance` uses. -/
theorem one_sub_delta_pow_le {n : ℝ} (hn : 1 < n) :
    n * (1 - delta n) ^ 3 ≤ 1 + (n - 1) * (Real.pi / 4) := by
  have hpi : (0.7853 : ℝ) ≤ Real.pi / 4 := by linarith [Real.pi_gt_d4]
  have hd1 := delta_le_half hn.le
  suffices h : ∃ e : ℝ, e ≤ delta n ∧ n * (1 - e) ^ 3 ≤ 1 + (n - 1) * (0.7853 : ℝ) by
    obtain ⟨e, h1, h2⟩ := h
    have h3 : (1 - delta n) ^ 3 ≤ (1 - e) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ n)
    have h5 := mul_le_mul_of_nonneg_left hpi (by linarith : 0 ≤ n - 1)
    linarith
  have hs1 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by linarith)
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have hle : Phi (Real.sqrt n) - Phi 1 ≤ delta n := by
    have := le_delta hn.le (Real.sqrt n)
    rwa [div_self (by linarith : Real.sqrt n ≠ 0)] at this
  set s := Real.sqrt n with hs
  have p12 : (0.193 : ℝ) ≤ phi 1.2 := phi_ge (by norm_num) (by norm_num)
  have p125 : (0.182 : ℝ) ≤ phi 1.25 := phi_ge (by norm_num) (by norm_num)
  have p15 : (0.129 : ℝ) ≤ phi 1.5 := phi_ge (by norm_num) (by norm_num)
  have hsmall : ∀ c : ℝ, 0 ≤ c → c ≤ phi s → c * (s - 1) ≤ delta n := fun c hc h => by
    have h1 := mul_phi_le_Phi_sub zero_le_one hs1.le
    have h2 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ s - 1)
    linarith
  have hred : ∀ c : ℝ, 0 ≤ c → 0.2147 * (s + 1) ≤ s * s * (3 * c - 3 * c ^ 2 * (s - 1)) →
      n * (1 - c * (s - 1)) ^ 3 ≤ 1 + (n - 1) * 0.7853 := fun c hc h => by
    have h1 : 0 ≤ n * (c * (s - 1)) ^ 3 :=
      mul_nonneg (by linarith) (pow_nonneg (mul_nonneg hc (by linarith)) 3)
    have h2 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ s - 1)
    have h3 : n * (1 - c * (s - 1)) ^ 3 = n - s * s * (3 * c - 3 * c ^ 2 * (s - 1)) * (s - 1) -
        n * (c * (s - 1)) ^ 3 := by rw [hsn]; ring
    have h4 : 0.2147 * (s + 1) * (s - 1) = 0.2147 * (n - 1) := by rw [← hsn]; ring
    rw [h3]; linarith
  rcases le_or_gt s 1.2 with h | h
  · refine ⟨_, hsmall 0.193 (by norm_num) (p12.trans (phi_anti (by linarith) h)), hred _ (by norm_num) ?_⟩
    nlinarith
  rcases le_or_gt s 1.5 with h' | h'
  · refine ⟨_, hsmall 0.129 (by norm_num) (p15.trans (phi_anti (by linarith) h')), hred _ (by norm_num) ?_⟩
    nlinarith
  · refine ⟨0.07775, ?_, ?_⟩
    · have h1 := mul_phi_le_Phi_sub (a := 1) (b := 1.25) (by norm_num) (by norm_num)
      have h2 := mul_phi_le_Phi_sub (a := 1.25) (b := 1.5) (by norm_num) (by norm_num)
      have h3 : Phi 1.5 ≤ Phi s := Phi_strictMono.monotone h'.le
      linarith
    · norm_num; linarith

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
