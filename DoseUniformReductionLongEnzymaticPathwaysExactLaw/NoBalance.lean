/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.DeltaBound
public import Mathlib.Analysis.Convex.Deriv

/-!
# The case that does not occur

Let `1 < l < n` and `δ(n) < 1 - 1/l ≤ M`. Suppose that `M` is the maximum of `P(z, R) - P(z/√n, l R/n)` over real `z`
and `R > 0`, and that it is attained at a point with `z < 0`. Put `a = Φ(z/√n)` and `b = Φ(z)`. Then the two tilted
probabilities `p + M` and `p` at this point satisfy `p > a` and `l kl(p + M | b) = n kl(p | a)`. Under these
hypotheses the theorem `no_balance` excludes `p + M < 1/2`. This is the last case in the proof of
`eventually_gapSup_lt`.
-/

@[expose] public section

open Filter Topology Set

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem hasDerivAt_kl_left {a p : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun p => kl p a) (Real.log p - Real.log (1 - p) - (Real.log a - Real.log (1 - a))) p := by
  have h1 : HasDerivAt (fun p => p * Real.log p + (1 - p) * Real.log (1 - p))
      ((1 * Real.log p + p * (1 / p)) + ((-1) * Real.log (1 - p) + (1 - p) * ((-1) / (1 - p)))) p := by
    have h2 : HasDerivAt (fun p : ℝ => 1 - p) (-1) p := by simpa using (hasDerivAt_id p).const_sub 1
    exact ((hasDerivAt_id p).mul ((hasDerivAt_id p).log hp.1.ne')).add
      (h2.mul (h2.log (sub_pos.2 hp.2).ne'))
  have h3 : HasDerivAt (fun p => (p * Real.log p + (1 - p) * Real.log (1 - p)) - p * Real.log a -
      (1 - p) * Real.log (1 - a)) _ p :=
    (h1.sub ((hasDerivAt_id p).mul_const (Real.log a))).sub
      (((hasDerivAt_id p).const_sub 1).mul_const (Real.log (1 - a)))
  have h4 : HasDerivAt (fun p => kl p a) _ p :=
    h3.congr_of_eventuallyEq (Eventually.of_forall fun x => kl_eq (p := x) ha)
  refine h4.congr_deriv ?_
  have h5 : 1 - p ≠ 0 := (sub_pos.2 hp.2).ne'
  have h6 := hp.1.ne'
  field_simp
  ring

/-- Convexity of `kl` in its first argument, on the segment from `a` to `1/2`. -/
theorem kl_le_segment {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (h : a < 1 / 2 - M) :
    kl (1 / 2 - M) a ≤ (1 - 2 * M) * kl (1 / 2) a := by
  have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hsub : ∀ x ∈ Icc a (1 / 2 : ℝ), x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨ha.trans_le hx.1, by linarith [hx.2]⟩
  have hconv : ConvexOn ℝ (Icc a (1 / 2)) (fun p => kl p a) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun x hx => (hasDerivAt_kl_left ha1 (hsub x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hasDerivAt_kl_left ha1 (hsub x (interior_subset hx))).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy hxy
    have hx := hsub x (interior_subset hx)
    have hy := hsub y (interior_subset hy)
    rw [(hasDerivAt_kl_left ha1 hx).deriv, (hasDerivAt_kl_left ha1 hy).deriv]
    have h1 := Real.log_le_log hx.1 hxy
    have h2 := Real.log_le_log (sub_pos.2 hy.2) (by linarith : 1 - y ≤ 1 - x)
    linarith
  have hd : 0 < 1 / 2 - a := by linarith
  set θ := (1 / 2 - M - a) / (1 / 2 - a) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
  have hθ1 : θ ≤ 1 - 2 * M := by
    rw [hθ, div_le_iff₀ hd]; nlinarith
  have h1 := hconv.2 (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith : a ≤ 1 / 2))
    (sub_nonneg.2 (by linarith : θ ≤ 1)) hθ0 (sub_add_cancel 1 θ)
  simp only [smul_eq_mul, kl_self, mul_zero, zero_add] at h1
  have e : (1 - θ) * a + θ * (1 / 2) = 1 / 2 - M := by
    have h3 : θ * (1 / 2 - a) = 1 / 2 - M - a := div_mul_cancel₀ _ hd.ne'
    linarith
  rw [e] at h1
  have h2 := kl_nonneg (p := 1 / 2) (a := a) ⟨by norm_num, by norm_num⟩ ha1
  exact h1.trans (mul_le_mul_of_nonneg_right hθ1 h2)

/-- The case `p + M < 1/2` of the module header, needed for the strict monotonicity of `W`. -/
theorem no_balance {n l M v p : ℝ} (hv : 0 < v) (hn : 1 < n) (hl : 1 < l) (hln : l < n)
    (hld : 1 < l * (1 - delta n)) (hM : 1 - 1 / l ≤ M) (hp : Phi (-v) < p) (hp1 : p + M < 1 / 2) :
    l * kl (p + M) (Phi (-(Real.sqrt n * v))) ≠ n * kl p (Phi (-v)) := by
  have hl0 : 0 < l := by linarith
  have hn0 : 0 < n := by linarith
  have hs1 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by linarith)
  have hM0 : 0 < M := by
    have : 1 / l < 1 := (div_lt_one hl0).2 hl
    linarith
  set a := Phi (-v) with ha
  set b := Phi (-(Real.sqrt n * v)) with hb
  have ham : a ∈ Ioo (0 : ℝ) 1 := Phi_mem _
  have hbm : b ∈ Ioo (0 : ℝ) 1 := Phi_mem _
  have hba : b < a := Phi_strictMono (by nlinarith)
  set F : ℝ → ℝ := fun p => l * kl (p + M) b - n * kl p a with hF
  have hI : ∀ x ∈ Icc a (1 / 2 - M), x ∈ Ioo (0 : ℝ) 1 ∧ x + M ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨⟨ham.1.trans_le hx.1, by linarith [hx.2]⟩, ⟨by linarith [ham.1, hx.1], by linarith [hx.2]⟩⟩
  have hder : ∀ x ∈ Icc a (1 / 2 - M), HasDerivAt F
      (l * (Real.log (x + M) - Real.log (1 - (x + M)) - (Real.log b - Real.log (1 - b))) -
        n * (Real.log x - Real.log (1 - x) - (Real.log a - Real.log (1 - a)))) x := fun x hx => by
    have h1 := (hasDerivAt_kl_left hbm (hI x hx).2).comp_add_const x M
    exact (h1.const_mul l).sub ((hasDerivAt_kl_left ham (hI x hx).1).const_mul n)
  have hconc : ConcaveOn ℝ (Icc a (1 / 2 - M)) F := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    have hder2 : ∀ x ∈ Icc a (1 / 2 - M), HasDerivAt (fun x =>
        l * (Real.log (x + M) - Real.log (1 - (x + M)) - (Real.log b - Real.log (1 - b))) -
        n * (Real.log x - Real.log (1 - x) - (Real.log a - Real.log (1 - a))))
        (l * (1 / (x + M) - (-1) / (1 - (x + M))) - n * (1 / x - (-1) / (1 - x))) x := fun x hx => by
      have h0 := hI x hx
      have h1 : HasDerivAt (fun x => x + M) 1 x := (hasDerivAt_id x).add_const M
      have h2 : HasDerivAt (fun x => 1 - (x + M)) (-1) x := h1.const_sub 1
      have h3 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id x).const_sub 1
      exact (((h1.log h0.2.1.ne').sub (h2.log (sub_pos.2 h0.2.2).ne')).sub_const _ |>.const_mul l).sub
        ((((hasDerivAt_id x).log h0.1.1.ne').sub (h3.log (sub_pos.2 h0.1.2).ne')).sub_const _ |>.const_mul n)
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a (1 / 2 - M))
      (fun x hx => (hder2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx := interior_subset hx
        rw [(hder2 x hx).deriv]
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hI x hx
        have h5 : 0 < 1 - x := sub_pos.2 h2
        have h6 : 0 < 1 - (x + M) := sub_pos.2 h4
        have e1 : 1 / (x + M) - (-1) / (1 - (x + M)) = 1 / ((x + M) * (1 - (x + M))) := by field_simp; ring
        have e2 : 1 / x - (-1) / (1 - x) = 1 / (x * (1 - x)) := by field_simp; ring
        rw [e1, e2]
        have h7 : 1 / ((x + M) * (1 - (x + M))) ≤ 1 / (x * (1 - x)) := by
          refine one_div_le_one_div_of_le (mul_pos h1 h5) ?_
          nlinarith [hx.2]
        have h8 : 0 < 1 / (x * (1 - x)) := by positivity
        have h9 := mul_le_mul_of_nonneg_left h7 hl0.le
        have h10 := mul_le_mul_of_nonneg_right hln.le h8.le
        linarith)
    intro x hx y hy hxy
    rw [(hder x (interior_subset hx)).deriv, (hder y (interior_subset hy)).deriv]
    exact hanti (interior_subset hx) (interior_subset hy) hxy
  have hab : a < 1 / 2 - M := by linarith
  have hFa : 0 < F a := by
    simp only [hF, kl_self, mul_zero, sub_zero]
    exact mul_pos hl0 (kl_pos ⟨by linarith [ham.1], by linarith⟩ hbm (by linarith))
  have hFe : 0 < F (1 / 2 - M) := by
    simp only [hF, sub_add_cancel]
    rw [ha, hb, kl_half]
    have h1 := kl_le_segment ham.1 hM0.le hab
    rw [ha, kl_half] at h1
    have hk := kap_pos hv
    have h2 := kap_mul_ge' v hn.le
    have h3 := one_sub_delta_pow_le hn
    have hd1 : 0 < 1 - delta n := by linarith [delta_le_half hn.le]
    set d := 1 - delta n
    -- `n (2/l - 1) < l (1 + (n-1) π/4)`
    have h4 : n * (1 - 2 * M) < l * (1 + (n - 1) * (Real.pi / 4)) := by
      have h5 : 1 / l < d := by rw [div_lt_iff₀ hl0]; linarith
      have h6 : 1 - 2 * M ≤ 2 * (1 / l) - 1 := by linarith
      have h7 : 2 * (1 / l) - 1 ≤ (1 / l) ^ 2 := by nlinarith [sq_nonneg (1 / l - 1)]
      have h8 : (1 / l) ^ 2 = l * (1 / l) ^ 3 := by field_simp
      have h9 : (1 / l) ^ 3 < d ^ 3 := pow_lt_pow_left₀ h5 (by positivity) (by norm_num)
      calc n * (1 - 2 * M) ≤ n * (l * (1 / l) ^ 3) :=
            mul_le_mul_of_nonneg_left (by linarith) hn0.le
        _ < n * (l * d ^ 3) := by gcongr
        _ = l * (n * d ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hl0.le
    have h5 := mul_lt_mul_of_pos_right h4 hk
    have h6 := mul_le_mul_of_nonneg_left h2 hl0.le
    have h7 := mul_le_mul_of_nonneg_left h1 hn0.le
    linarith
  have hFp : 0 < F p := by
    have hpm : p ∈ segment ℝ a (1 / 2 - M) := by
      rw [segment_eq_Icc hab.le]; exact ⟨hp.le, by linarith⟩
    exact (lt_min hFa hFe).trans_le
      (hconc.ge_on_segment (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hpm)
  intro h
  have : F p = 0 := by simp only [hF]; linarith
  linarith

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
