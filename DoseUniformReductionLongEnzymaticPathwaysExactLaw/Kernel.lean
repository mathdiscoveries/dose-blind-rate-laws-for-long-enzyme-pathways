/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.WShape

/-!
# The kernel theorem

Part (0). The bounds and the equation for `λ_x` come from the earlier modules. This module adds the supremum of
`P(z/√x, l R/x) - P(z, R)` for all `l ≥ λ_0(x)`, and the fixed-dose error for a law with `f''(0) ≥ 0`, where the
relative curvature `l` is at most `0`.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem one_lt_lam0 {x : ℝ} (hx : 1 < x) : 1 < lam0 x := by
  have h1 := delta_pos hx
  have h2 := delta_le_half hx.le
  rw [lam0, lt_div_iff₀ (by linarith)]; linarith

/-- Inequality (1.1) of the written proof, without the statement that it is strict for `z > 0`, which is `haz_mul_lt`.
-/
theorem haz_le_sqrt_mul {x : ℝ} (hx : 1 ≤ x) (z : ℝ) : haz z ≤ Real.sqrt x * haz (z / Real.sqrt x) := by
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.2 hx
  have hs0 : 0 < Real.sqrt x := one_pos.trans_le hs
  rcases le_or_gt z 0 with h | h
  · have hm : Monotone haz := monotone_of_hasDerivAt_nonneg hasDerivAt_haz fun v =>
      mul_nonneg (haz_pos v).le (sub_nonneg.2 (lt_haz v).le)
    have h1 : z ≤ z / Real.sqrt x := by rw [le_div_iff₀ hs0]; nlinarith
    exact (hm h1).trans (le_mul_of_one_le_left (haz_pos _).le hs)
  · have h1 := haz_mul_le hs (div_pos h hs0)
    rwa [mul_div_cancel₀ _ hs0.ne'] at h1

/-- Lemma 6 of the written proof. -/
theorem W_lt_gapSup {x l : ℝ} (hx : 1 < x) (h : l < lam x) : W x < gapSup x l := by
  have hx0 : 0 < x := one_pos.trans hx
  obtain ⟨z, R, hR, hz⟩ := exists_gapSup_eq hx (one_lt_lam hx) (by
    rw [gapSup_lam hx, ← W_of_one_lt hx]; exact delta_lt_W hx)
  rw [gapSup_lam hx, ← W_of_one_lt hx, gap] at hz
  have h1 : P z R - P (z / Real.sqrt x) (l * R / x) ≤ gapSup x l :=
    le_csSup ⟨1, by rintro _ ⟨R, z, _, rfl⟩; linarith [P_lt_one z R, P_pos' (z / Real.sqrt x) (l * R / x)]⟩
      ⟨R, z, hR, rfl⟩
  have h2 : l * R / x < lam x * R / x := by gcongr
  have h3 := P_strictMono_right (z / Real.sqrt x) h2
  linarith

/-- The upper bound in Lemma 4 of the written proof. For `l ≤ x` it is the entropy argument with the parameter `l`.
For `l > x` it follows from the case `l = x` by the monotonicity step of that proof. -/
theorem kernel_upper {x l : ℝ} (hx : 1 < x) (hl : lam0 x ≤ l) (z : ℝ) {R : ℝ} (hR : 0 < R) :
    P (z / Real.sqrt x) (l * R / x) - P z R ≤ 1 - 1 / l := by
  have hx0 : 0 < x := one_pos.trans hx
  have hl1 : 1 < l := (one_lt_lam0 hx).trans_le hl
  have hl0 : 0 < l := one_pos.trans hl1
  have hd : delta x ≤ 1 - 1 / l := by
    have h2 := delta_le_half hx.le
    have h3 := one_div_le_one_div_of_le (one_pos.trans (one_lt_lam0 hx)) hl
    rw [lam0, one_div_one_div] at h3
    linarith
  rcases le_or_gt l x with h | h
  · exact undershoot_le hx hl1 h (fun z => (le_delta hx.le z).trans hd) z hR
  · have h1 := undershoot_le hx hx le_rfl (fun z => (le_delta hx.le z).trans (delta_lt hx).le) z hR
    rw [mul_div_cancel_left₀ _ hx0.ne'] at h1
    have hq : R ≤ l * R / x := by rw [le_div_iff₀ hx0]; nlinarith
    have h2 := mul_P_le (z / Real.sqrt x) hR hq
    have h3 : l * P (z / Real.sqrt x) (l * R / x) ≤ x * P (z / Real.sqrt x) R + (l - x) := by
      have e : l * P (z / Real.sqrt x) (l * R / x) = x / R * (l * R / x * P (z / Real.sqrt x) (l * R / x)) := by
        field_simp
      have e' : x * P (z / Real.sqrt x) R + (l - x) = x / R * (R * P (z / Real.sqrt x) R + (l * R / x - R)) := by
        field_simp
      rw [e, e']; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : x * P (z / Real.sqrt x) R ≤ x * P z R + (x - 1) := by
      have := mul_le_mul_of_nonneg_left h1 hx0.le
      rw [mul_sub, mul_sub, mul_one, mul_one_div_cancel hx0.ne'] at this
      linarith
    have h5 := mul_le_mul_of_nonneg_right h.le (P_pos z hR).le
    have h6 : l * (P (z / Real.sqrt x) (l * R / x) - P z R) ≤ l * (1 - 1 / l) := by
      rw [mul_sub, mul_sub, mul_one, mul_one_div_cancel hl0.ne']; linarith
    exact le_of_mul_le_mul_left h6 hl0

/-- Part (0). Let `x > 1`. Then `0 < D_0(x) < 1`. The equation that defines `λ_x` has exactly one solution in
`(1, ∞)`, and `lam x` is this solution. It satisfies `λ_x > λ_0(x)`, and `W(x) > D_0(x)`. For every `l ≥ λ_0(x)` the
supremum of `P(z/√x, l R/x) - P(z, R)` over all `R > 0` and all real `z` is `1 - 1/l`. -/
theorem kernel_theorem (x : ℝ) (hx : 1 < x) :
    (0 < delta x ∧ delta x < 1) ∧ (∃! l, IsLam x l) ∧ IsLam x (lam x) ∧ lam0 x < lam x ∧ delta x < W x ∧
    ∀ l : ℝ, lam0 x ≤ l →
      IsLUB {d | ∃ R z : ℝ, 0 < R ∧ d = P (z / Real.sqrt x) (l * R / x) - P z R} (1 - 1 / l) := by
  have h1 := delta_pos hx
  have h2 := delta_le_half hx.le
  have h3 := delta_lt_W hx
  refine ⟨⟨h1, by linarith⟩, existsUnique_isLam hx, isLam_lam hx, ?_, h3, fun l hl => ⟨?_, fun b hb => ?_⟩⟩
  · have hl := one_pos.trans (one_lt_lam hx)
    rw [W_of_one_lt hx] at h3
    rw [lam0, div_lt_iff₀ (by linarith)]
    have := mul_lt_mul_of_pos_left h3 hl
    rw [mul_sub, mul_one, mul_one_div_cancel hl.ne'] at this
    linarith
  · rintro _ ⟨R, z, hR, rfl⟩
    exact kernel_upper hx hl z hR
  · refine le_of_forall_pos_lt_add fun e he => ?_
    obtain ⟨z, R, hR, h⟩ := exists_undershoot (one_pos.trans hx) ((one_pos.trans (one_lt_lam0 hx)).trans_le hl) he
    linarith [hb ⟨R, z, hR, rfl⟩]

/-- The second half of (1.4) in the written proof, for every `x > 0`. The large-`R` limit is replaced by pairs `z, R`
that come close to the bound. -/
theorem exists_overshoot {x g : ℝ} (hx : 0 < x) (hg : 0 < g) {e : ℝ} (he : 0 < e) :
    ∃ z R : ℝ, 0 < R ∧ 1 - g - e < P z R - P (z / Real.sqrt x) (g * R / x) := by
  obtain ⟨z, R, hR, h⟩ := exists_undershoot (one_div_pos.2 hx) (one_div_pos.2 hg) he
  refine ⟨z / Real.sqrt (1 / x), 1 / g * R / (1 / x), by positivity, ?_⟩
  have e1 : z / Real.sqrt (1 / x) / Real.sqrt x = z := by
    have := (Real.sqrt_pos.2 hx).ne'
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp
  have e2 : g * (1 / g * R / (1 / x)) / x = R := by field_simp
  rw [e1, e2]
  rwa [one_div_one_div] at h

/-- The case `γ ≤ 0` of Proposition B0 of the written proof. -/
theorem errSup_of_nonpos {x g : ℝ} (hx : 0 < x) (hg : g ≤ 0) : errSup x g = 1 := by
  refine le_antisymm (errSup_le_one x g) (le_of_forall_pos_lt_add fun e he => ?_)
  obtain ⟨z, R, hR, h⟩ := exists_overshoot hx (half_pos he) (half_pos he)
  have h1 := le_errSup x g hR z
  have h2 : P (z / Real.sqrt x) (g * R / x) ≤ P (z / Real.sqrt x) (e / 2 * R / x) := by
    have hq : 0 < e / 2 * R / x := by positivity
    have h3 := (Phi_lt_P (z / Real.sqrt x) hq).le
    rcases hg.eq_or_lt with rfl | hg
    · rw [zero_mul, zero_div, P_zero_right]; exact h3
    · refine le_trans ?_ h3
      have hq' : 0 < -(g * R / x) := by rw [← neg_div, ← neg_mul]; have := neg_pos.2 hg; positivity
      have h4 := Phi_lt_P (-(z / Real.sqrt x)) hq'
      rw [Phi_neg] at h4
      rw [← neg_neg (g * R / x), P_neg]; linarith
  linarith [le_abs_self (P z R - P (z / Real.sqrt x) (g * R / x))]

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
