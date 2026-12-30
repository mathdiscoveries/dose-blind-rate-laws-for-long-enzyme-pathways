/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.UniformError

/-!
# Uniform exactness forces the law

The "only if" half of part (1), Part VII of the written proof. Steps 1 and 2 there, the stage density and the slope,
hold already at one dose (`density_of_tendsto_zero`). This module has Step 3, `f(u) ≤ f_tQ(r² u)`, and Step 4,
equality.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- A form of `nonpos_of_deriv'` with the sign condition only before the time `t`. -/
theorem nonpos_of_deriv_before {u u' : ℝ → ℝ} (h0 : u 0 ≤ 0) (hd : ∀ s, 0 ≤ s → HasDerivAt u (u' s) s) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ s, 0 ≤ s → s < t → 0 < u s → u' s ≤ 0) : u t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  have hB : ∀ x, HasDerivAt (fun x : ℝ => e / (1 + t) * (1 + x)) (e / (1 + t)) x := fun x => by
    simpa using ((hasDerivAt_id x).const_add 1).const_mul (e / (1 + t))
  have he' : 0 < e / (1 + t) := by positivity
  have h1 := image_le_of_deriv_right_lt_deriv_boundary (f := u) (f' := u') (a := 0) (b := t)
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt) (fun x hx => (hd x hx.1).hasDerivWithinAt)
    (B := fun x => e / (1 + t) * (1 + x)) (by simp only [add_zero, mul_one]; linarith) hB (fun x hx hux => by
      refine lt_of_le_of_lt (h x hx.1 hx.2 ?_) he'
      rw [hux]
      have := hx.1
      positivity) (right_mem_Icc.2 ht)
  have h2 : e / (1 + t) * (1 + t) = e := by field_simp
  linarith

/-- The linear profile `f(u) s - u i` is a lower test function up to the time at which `f(u) s` reaches the dose. This
is the use of Lemma 7(b) in Step 3 of Part VII of the written proof. -/
theorem RedChain.affine_le {f : ℝ → ℝ} (hf : IsLaw f) {S0 : ℝ} {M : ℕ → ℝ → ℝ} (h : RedChain f S0 M) {u : ℝ} (hu : 0 ≤ u)
    (n : ℕ) : ∀ t, 0 ≤ t → f u * t ≤ S0 → f u * t - n * u ≤ M n t := by
  have hfu := hf.nonneg hu
  induction n with
  | zero => intro t _ h1; rw [h.zero]; simpa using h1
  | succ n ih =>
    intro t ht h1
    refine sub_nonpos.1 (nonpos_of_deriv_before (u := fun s => f u * s - (n + 1 : ℕ) * u - M (n + 1) s)
      (u' := fun s => f u - f (M n s - M (n + 1) s)) ?_ (fun s hs => ?_) ht fun s hs hst hpos => ?_)
    · rw [h.init, mul_zero]
      have : 0 ≤ ((n + 1 : ℕ) : ℝ) * u := by positivity
      linarith
    · exact ((((hasDerivAt_id' s).const_mul (f u)).sub_const _).fun_sub (h.d n s hs)).congr_deriv (by ring)
    · have h2 := ih s hs ((mul_le_mul_of_nonneg_left hst.le hfu).trans h1)
      push_cast at hpos
      have h3 : u ≤ M n s - M (n + 1) s := by linarith
      exact sub_nonpos.2 (hf.strictMonoOn.monotoneOn (mem_Ici.2 hu) (mem_Ici.2 (hu.trans h3)) h3)

/-- The law `f_tQ` lies strictly below its tangent at `w0`, except at `w0`. -/
theorem fTQ_lt_tangent (k : Kin) {w0 w : ℝ} (h0 : 0 ≤ w0) (hw : 0 ≤ w) (hne : w ≠ w0) :
    k.fTQ w < k.fTQ w0 + k.dTQ w0 * (w - w0) := by
  have hc := strictConcaveOn_fTQ k
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := hc.lt_slope_of_hasDerivAt (mem_Ici.2 hw) (mem_Ici.2 h0) h (k.hasDerivAt_fTQ w0)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 h)] at h1
    linarith
  · have h1 := hc.slope_lt_of_hasDerivAt (mem_Ici.2 h0) (mem_Ici.2 hw) h (k.hasDerivAt_fTQ w0)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 h)] at h1
    linarith

theorem fTQ_le_tangent (k : Kin) {w0 w : ℝ} (h0 : 0 ≤ w0) (hw : 0 ≤ w) :
    k.fTQ w ≤ k.fTQ w0 + k.dTQ w0 * (w - w0) := by
  rcases eq_or_ne w w0 with rfl | hne
  · simp
  · exact (fTQ_lt_tangent k h0 hw hne).le

variable {k : Kin} {f : ℝ → ℝ} {N : ℕ → ℕ}

/-- Step 3 of Part VII of the written proof. -/
theorem le_fTQ_of_exact (hN : IsPlan N) (hf : IsLaw f) (hd : HasDensity N k.rsq)
    (h : Tendsto (fun L => worstErr k f L (N L)) atTop (𝓝 0)) {u : ℝ} (hu : 0 ≤ u) : f u ≤ k.fTQ (k.rsq * u) := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [hf.2.1, mul_zero, k.fTQ_zero]
  by_contra hlt
  rw [not_le] at hlt
  have hr : 0 < k.rsq := one_pos.trans k.one_lt_rsq
  set p := k.rsq * u with hp
  have hp0 : 0 < p := by positivity
  have hF := k.fTQ_nonneg hp0.le
  have hfu : 0 < f u := hF.trans_lt hlt
  have hdp := k.dTQ_pos p
  set θ := 1 / k.dTQ p with hθ
  have hθ0 : 0 < θ := one_div_pos.2 hdp
  have hθd : θ * k.dTQ p = 1 := one_div_mul_cancel hdp.ne'
  set g := (f u - k.fTQ p) / f u with hg
  have hg0 : 0 < g := div_pos (sub_pos.2 hlt) hfu
  have hgf : g * f u = f u - k.fTQ p := div_mul_cancel₀ _ hfu.ne'
  obtain ⟨K, hK, hl⟩ := exists_large_full k (by positivity : 0 < g / 8)
  have hδ : 0 < g / 8 * f u * θ / u := by positivity
  obtain ⟨L, c1, c2, c3, c4, c5⟩ := ((h.eventually_lt_const (by positivity : 0 < g / 2)).and
    ((hd.tendsto_div.eventually_le_const (by linarith : k.rsq < k.rsq + g / 8 * f u * θ / u)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop K).and ((eventually_ge_atTop 1).and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < f u * θ)).eventually_ge_atTop K))))).exists
  have hL : (0 : ℝ) < L := by exact_mod_cast c4
  have ht : 0 ≤ θ * L := by positivity
  set S := f u * (θ * L) with hS
  have hS0 : 0 < S := by positivity
  obtain ⟨B, hB⟩ := prodS_spec k hS0.le
  have hM := prodR_spec hf hS0.le
  have e1 := (le_err hf hS0 hB hM c4 (hN L c4) ht).trans (err_le_worstErr hf c4 (hN L c4) hS0)
  have e2 := (abs_le.1 (hl L c3 S (by linarith) _ ht)).2
  have e3 : front k.fTQ L (θ * L) ≤ L * (θ * k.fTQ p - p) := by
    refine csSup_le ⟨_, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    have a1 := mul_le_mul_of_nonneg_left (fTQ_le_tangent k hp0.le hw) ht
    have a2 : θ * L * (k.fTQ p + k.dTQ p * (w - p)) = θ * L * k.fTQ p + θ * k.dTQ p * (L * (w - p)) := by ring
    rw [a2, hθd] at a1
    linarith
  have e4 := hM.affine_le hf hu.le (N L) _ ht le_rfl
  have e5 : (N L : ℝ) * u ≤ L * p + g / 8 * S := by
    rw [div_le_iff₀ hL] at c2
    have a1 := mul_le_mul_of_nonneg_right c2 hu.le
    have a2 : (k.rsq + g / 8 * f u * θ / u) * L * u = L * p + g / 8 * S := by rw [hp, hS]; field_simp
    linarith
  have e6 := min_le_right S (front k.fTQ L (θ * L))
  have e7 : g * S = S - θ * L * k.fTQ p := by rw [hS]; linear_combination θ * L * hgf
  rw [← sub_div, abs_div, abs_of_pos hS0, div_le_iff₀ hS0, abs_sub_comm] at e1
  have e8 := (le_abs_self _).trans e1
  have e9 := mul_lt_mul_of_pos_right c1 hS0
  have e10 := mul_pos hg0 hS0
  linarith

/-- The strict loss in Step 4 of Part VII of the written proof, which uses it with `ρ = r²`. Let `f(u) ≤ f_tQ(ρ u)`
for all `u ≥ 0`, with strict inequality at `u0 > 0`, and let `θ = 1/f_tQ'(ρ u0)`. Then the terms of `b_f(θ)` stay
below `a(θ)` by a fixed amount, also for a slightly smaller stage density. -/
theorem exists_strict_loss (hf : IsLaw f) {ρ : ℝ} (hρ : 0 < ρ) (hle : ∀ u, 0 ≤ u → f u ≤ k.fTQ (ρ * u)) {u0 : ℝ} (hu0 : 0 < u0)
    (hlt : f u0 < k.fTQ (ρ * u0)) {θ : ℝ} (hθ0 : 0 < θ) (hθd : θ * k.dTQ (ρ * u0) = 1) :
    ∃ η e : ℝ, 0 < η ∧ 0 < e ∧ e < 1 ∧ ∀ u, 0 ≤ u → θ * f u - ρ * (1 - e) * u ≤ θ * k.fTQ (ρ * u0) - ρ * u0 - η := by
  set a := θ * k.fTQ (ρ * u0) - ρ * u0 with ha
  have hV0 : 0 < k.kcat * k.E := mul_pos k.kcat_pos k.E_pos
  set V := k.kcat * k.E with hV
  have hfV : ∀ u, 0 ≤ u → f u ≤ V := fun u hu => (hle u hu).trans (fTQ_le k _)
  have hterm : ∀ u, 0 ≤ u → θ * f u - ρ * u < a := fun u hu => by
    rcases eq_or_ne u u0 with rfl | hne
    · have := mul_lt_mul_of_pos_left hlt hθ0; linarith
    · have h1 := mul_le_mul_of_nonneg_left (hle u hu) hθ0.le
      have h2 := mul_lt_mul_of_pos_left (fTQ_lt_tangent k (w0 := ρ * u0) (by positivity) (by positivity : 0 ≤ ρ * u)
        (fun h => hne (mul_left_cancel₀ hρ.ne' h))) hθ0
      have h3 : θ * (k.fTQ (ρ * u0) + k.dTQ (ρ * u0) * (ρ * u - ρ * u0)) =
        θ * k.fTQ (ρ * u0) + θ * k.dTQ (ρ * u0) * (ρ * u - ρ * u0) := by ring
      rw [h3, hθd] at h2
      linarith
  have hU : 0 ≤ 2 * θ * V / ρ := by positivity
  obtain ⟨u1, hu1, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc 0 (2 * θ * V / ρ)) ⟨0, left_mem_Icc.2 hU⟩
    (f := fun u => θ * f u - ρ * u) ((continuousOn_const.mul (hf.1.continuousOn.mono Icc_subset_Ici_self)).sub
      (continuousOn_const.mul continuousOn_id))
  set b := θ * f u1 - ρ * u1 with hb
  have hba : b < a := hterm u1 hu1.1
  have hb0 : 0 ≤ b := by
    have h : θ * f 0 - ρ * 0 ≤ b := hmax (left_mem_Icc.2 hU)
    rwa [hf.2.1, mul_zero, mul_zero, sub_zero] at h
  refine ⟨(a - b) / 2, min (1 / 2) ((a - b) / 2 / (2 * θ * V)), by linarith, by
    have := sub_pos.2 hba; positivity, (min_le_left _ _).trans_lt (by norm_num), fun u hu => ?_⟩
  set e := min (1 / 2) ((a - b) / 2 / (2 * θ * V)) with he
  have he0 : 0 < e := by have := sub_pos.2 hba; positivity
  have he1 : e ≤ 1 / 2 := min_le_left _ _
  have he2 : e * (2 * θ * V) ≤ (a - b) / 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  rcases le_or_gt u (2 * θ * V / ρ) with h | h
  · have h1 : θ * f u - ρ * u ≤ b := hmax ⟨hu, h⟩
    rw [le_div_iff₀ hρ] at h
    have h2 := mul_le_mul_of_nonneg_left h he0.le
    linarith
  · rw [div_lt_iff₀ hρ] at h
    have h1 := mul_le_mul_of_nonneg_left (hfV u hu) hθ0.le
    have h2 := mul_le_mul_of_nonneg_right he1 (mul_nonneg hρ.le hu)
    linarith

/-- Step 4 of Part VII of the written proof. -/
theorem eq_fTQ_of_exact (hN : IsPlan N) (hf : IsLaw f) (hd : HasDensity N k.rsq)
    (h : Tendsto (fun L => worstErr k f L (N L)) atTop (𝓝 0)) {u : ℝ} (hu : 0 ≤ u) : f u = k.fTQ (k.rsq * u) := by
  have hle : ∀ u, 0 ≤ u → f u ≤ k.fTQ (k.rsq * u) := fun u hu => le_fTQ_of_exact hN hf hd h hu
  rcases hu.eq_or_lt with rfl | hu
  · rw [hf.2.1, mul_zero, k.fTQ_zero]
  refine le_antisymm (hle u hu.le) (not_lt.1 fun hlt => ?_)
  have hr : 0 < k.rsq := one_pos.trans k.one_lt_rsq
  have hdp := k.dTQ_pos (k.rsq * u)
  set θ := 1 / k.dTQ (k.rsq * u) with hθ
  have hθ0 : 0 < θ := one_div_pos.2 hdp
  obtain ⟨η, e, hη, he, he1, hloss⟩ := exists_strict_loss hf hr hle hu hlt hθ0 (one_div_mul_cancel hdp.ne')
  set a := θ * k.fTQ (k.rsq * u) - k.rsq * u with ha
  have haη : η ≤ a := by have := hloss 0 le_rfl; rw [hf.2.1] at this; linarith
  have ha0 : 0 < a := hη.trans_le haη
  obtain ⟨K, hK, hl⟩ := exists_large_full k (by positivity : 0 < η / (4 * a))
  have hexp : Tendsto (fun L => Real.exp (-(N L * (e / 2) ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((hd.tendsto_atTop hr).atTop_mul_const (by positivity : 0 < (e / 2) ^ 2)).atTop_div_const two_pos)
  obtain ⟨L, c1, c2, c3, c4, c5, c6⟩ := ((h.eventually_lt_const (by positivity : 0 < η / (4 * a))).and
    ((hd.tendsto_div.eventually_const_le (by nlinarith : k.rsq * (1 - e / 2) < k.rsq)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop K).and ((eventually_ge_atTop 1).and
    (((tendsto_natCast_atTop_atTop.const_mul_atTop ha0).eventually_ge_atTop K).and
    (hexp.eventually_le_const (by positivity : 0 < η / (4 * a)))))))).exists
  have hL : (0 : ℝ) < L := by exact_mod_cast c4
  have ht : 0 ≤ θ * L := by positivity
  set S := a * (L : ℝ) with hS
  have hS0 : 0 < S := by positivity
  obtain ⟨B, hB⟩ := prodS_spec k hS0.le
  have hM := prodR_spec hf hS0.le
  have e1 := (le_err hf hS0 hB hM c4 (hN L c4) ht).trans (err_le_worstErr hf c4 (hN L c4) hS0)
  have e2 := (abs_le.1 (hl L c3 S c5 _ ht)).1
  have e3 : S ≤ front k.fTQ L (θ * L) := by
    refine le_trans (le_of_eq ?_) (le_front k.fTQ_bdd hL.le ht (by positivity : 0 ≤ k.rsq * u))
    rw [hS, ha]; ring
  rw [min_eq_left e3] at e2
  have e4 := (hM.obeys hf (N L)).le_of_mul_le hS0.le (a := (a - η) / θ) (κ := k.rsq * (1 - e) / θ) (e := e / 2)
    (div_nonneg (sub_nonneg.2 haη) hθ0.le) (div_nonneg (mul_nonneg hr.le (by linarith)) hθ0.le) (by positivity)
    (fun v hv => by
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hθ0]; linarith [hloss v hv]) ht (by
      rw [le_div_iff₀ hL] at c2
      have a1 : k.rsq * (1 - e) / θ * (θ * L) = k.rsq * (1 - e) * L := by field_simp
      have a2 := mul_le_mul_of_nonneg_left c2 (by linarith : 0 ≤ 1 - e / 2)
      have a3 : 0 ≤ k.rsq * L * (e / 2) ^ 2 := by positivity
      rw [a1]; linarith)
  have e5 : (a - η) / θ * (θ * L) = S - η / a * S := by rw [hS]; field_simp
  rw [e5] at e4
  have e6 := mul_le_mul_of_nonneg_left c6 hS0.le
  rw [← sub_div, abs_div, abs_of_pos hS0, div_le_iff₀ hS0] at e1
  have e8 := (le_abs_self _).trans e1
  have e9 := mul_lt_mul_of_pos_right c1 hS0
  have e10 : η / (4 * a) * S = η / a * S / 4 := by field_simp
  have e11 : 0 < η / a * S := by positivity
  rw [mul_comm S (η / (4 * a))] at e6
  rw [e10] at e2 e6 e9
  linarith

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
