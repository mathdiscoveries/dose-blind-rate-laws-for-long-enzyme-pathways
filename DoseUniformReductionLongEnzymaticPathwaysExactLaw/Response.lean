/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Constants
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The large-dose responses

For `θ > 1/c` the numbers `θ f_tQ(w) - w` for `w ≥ 0` have a finite and positive supremum `a(θ)`, because `f_tQ` is
bounded and `f_tQ'(0) = c`. For a law `f` with `f'(0) = ρ c` the supremum `b_f(θ)` is positive when it is finite.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

variable {k : Kin} {f : ℝ → ℝ} {ρ θ : ℝ}

/-- The bound `f_tQ(u) ≤ k_cat E`. -/
theorem fTQ_le (k : Kin) (u : ℝ) : k.fTQ u ≤ k.kcat * k.E := by
  have h1 := k.KM_pos; have h2 := k.E_pos; have hkc := k.kcat_pos
  have h : u + k.KM - k.E ≤ Real.sqrt ((k.E + k.KM + u) ^ 2 - 4 * k.E * u) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : 0 < k.E * k.KM := by positivity
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ k.kcat / 2)
  rw [Kin.fTQ]
  linarith

theorem respSet_zero_mem (hf : f 0 = 0) (ρ θ : ℝ) : (0 : ℝ) ∈ respSet f ρ θ := ⟨0, le_rfl, by simp [hf]⟩

theorem bddAbove_respSet_fTQ (k : Kin) (hθ : 0 ≤ θ) : BddAbove (respSet k.fTQ 1 θ) := by
  refine ⟨θ * (k.kcat * k.E), ?_⟩
  rintro y ⟨w, hw, rfl⟩
  have := mul_le_mul_of_nonneg_left (fTQ_le k (w / 1)) hθ
  linarith

/-- The response set has a positive member, because the slope of `θ f(w/ρ) - w` at `w = 0` is `θ c - 1 > 0`. -/
theorem exists_pos_mem_respSet (hρ : 0 < ρ) (hθ : 1 / k.c < θ) (hf : IsLaw f) (hs : slope0 f = ρ * k.c) :
    ∃ y ∈ respSet f ρ θ, 0 < y := by
  have hc := k.c_pos
  have hθ0 : 0 < θ := (by positivity : 0 < 1 / k.c).trans hθ
  have hd : HasDerivWithinAt f (ρ * k.c) (Ici 0) 0 := by
    rw [← hs]
    exact ((hf.1.differentiableOn (by norm_num)) 0 self_mem_Ici).hasDerivWithinAt
  have ht : Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (𝓝 (ρ * k.c)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1 (hd.mono Ioi_subset_Ici_self)
  have hlt : ρ / θ < ρ * k.c := by
    rw [div_lt_iff₀ hθ0, mul_assoc]
    rw [div_lt_iff₀ hc] at hθ
    nlinarith
  obtain ⟨u, h1, h2⟩ := ((ht.eventually (lt_mem_nhds hlt)).and self_mem_nhdsWithin).exists
  have hu : 0 < u := h2
  rw [slope_def_field, hf.2.1, sub_zero, sub_zero, div_lt_div_iff₀ hθ0 hu] at h1
  refine ⟨θ * f (ρ * u / ρ) - ρ * u, ⟨ρ * u, by positivity, rfl⟩, ?_⟩
  rw [mul_div_cancel_left₀ _ hρ.ne']
  linarith

theorem bResp_pos (hρ : 0 < ρ) (hθ : 1 / k.c < θ) (hf : IsLaw f) (hs : slope0 f = ρ * k.c)
    (hb : BddAbove (respSet f ρ θ)) : 0 < bResp f ρ θ := by
  obtain ⟨y, hy, h0⟩ := exists_pos_mem_respSet hρ hθ hf hs
  exact h0.trans_le (le_csSup hb hy)

theorem theta_pos (hθ : 1 / k.c < θ) : 0 < θ := (one_div_pos.2 k.c_pos).trans hθ

theorem aResp_pos (hθ : 1 / k.c < θ) : 0 < aResp k θ :=
  bResp_pos one_pos hθ k.isLaw_fTQ.1 (by rw [k.isLaw_fTQ.2.1, one_mul]) (bddAbove_respSet_fTQ k (theta_pos hθ).le)

/-- The large-dose responses, for all kinetic constants. For `θ > 1/c` the number `a(θ)` is a finite least upper bound
and positive. If also `ρ > 0` and `f` is a law of the class `F` with `f'(0) = ρ c`, then `b_f(θ)` is positive whenever
it is finite, and the large-dose mismatch lies in `[0, 1]`. -/
theorem responses_well_defined (k : Kin) (θ : ℝ) (hθ : 1 / k.c < θ) :
    IsLUB (respSet k.fTQ 1 θ) (aResp k θ) ∧ 0 < aResp k θ ∧
    ∀ (ρ : ℝ) (f : ℝ → ℝ), 0 < ρ → IsLaw f → slope0 f = ρ * k.c →
      (BddAbove (respSet f ρ θ) → IsLUB (respSet f ρ θ) (bResp f ρ θ) ∧ 0 < bResp f ρ θ) ∧
      respGap k f ρ θ ∈ Icc (0 : ℝ) 1 := by
  have ha := aResp_pos hθ
  refine ⟨isLUB_csSup ⟨0, respSet_zero_mem k.isLaw_fTQ.1.2.1 1 θ⟩ (bddAbove_respSet_fTQ k (theta_pos hθ).le), ha,
    fun ρ f hρ hf hs => ⟨fun hb => ⟨isLUB_csSup ⟨0, respSet_zero_mem hf.2.1 ρ θ⟩ hb, bResp_pos hρ hθ hf hs hb⟩, ?_⟩⟩
  by_cases hb : BddAbove (respSet f ρ θ)
  · have h := bResp_pos hρ hθ hf hs hb
    rw [respGap, ite_eq_left hb]
    have h1 : 0 < max (aResp k θ) (bResp f ρ θ) := lt_max_of_lt_left ha
    have h2 : 0 ≤ min (aResp k θ) (bResp f ρ θ) := (lt_min ha h).le
    exact ⟨sub_nonneg.2 ((div_le_one h1).2 min_le_max), sub_le_self _ (div_nonneg h2 h1.le)⟩
  · rw [respGap, ite_eq_right hb]
    exact ⟨zero_le_one, le_rfl⟩

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
