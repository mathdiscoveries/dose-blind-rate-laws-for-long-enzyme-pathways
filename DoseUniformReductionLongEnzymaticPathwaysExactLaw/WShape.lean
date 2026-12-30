/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Increase

/-!
# The shape of `W`

`W` is strictly increasing on `[1, ∞)`, tends to `1/2` at infinity, and `δ(x) < W(x) < 1/2` and `λ_x < min(2, x)` for
`x > 1`. Hence for `x > 0` the number `best x` is the only minimiser of `errSup x` over all real numbers. The first
sentence is collected in `lam_exists_unique` and `W_shape`. The minimiser is given by `W_lt_errSup_all` and
`errSup_eq_W_iff`.
-/

@[expose] public section

open Filter Topology Set

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The local form of strict monotonicity. -/
theorem W_lt_of_lam_lt {n m : ℝ} (hm : 1 < m) (h : lam m < n) (hnm : n < m) : W n < W m := by
  have hl := one_lt_lam hm
  have hl0 := one_pos.trans hl
  have hn : 1 < n := hl.trans h
  have hn0 : 0 < n := by linarith
  have hlem : ∀ x, lam m < x → x < m → 1 - 1 / lam m ≤ gapSup x (lam m) →
      ∃ x', x < x' ∧ x' < m ∧ gapSup x (lam m) < gapSup x' (lam m) := fun x hx hxm hA => by
    have hd : delta x < 1 - 1 / lam m := by
      rw [← W_of_one_lt hm]
      exact (delta_mono (hl.trans hx).le hxm.le).trans_lt (delta_lt_W hm)
    have h1 := (eventually_gapSup_lt hl hx hd hA).and (Ioo_mem_nhdsGT hxm)
    obtain ⟨x', h2, h3⟩ := h1.exists
    exact ⟨x', h3.1, h3.2, h2⟩
  have key : gapSup n (lam m) < 1 - 1 / lam m := by
    by_contra hc
    have hc := not_lt.1 hc
    have hcont : ContinuousOn (fun x => gapSup x (lam m)) (Icc n m) :=
      (continuousOn_gapSup_left hl0).mono fun x hx => hn0.trans_le hx.1
    obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hnm.le) hcont
    set M := gapSup x0 (lam m) with hM
    have hMn : gapSup n (lam m) ≤ M := hmax (left_mem_Icc.2 hnm.le)
    -- the largest maximum point
    have hK : IsCompact (Icc n m ∩ {x | M ≤ gapSup x (lam m)}) := by
      have := hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := M))
      exact isCompact_Icc.of_isClosed_subset this inter_subset_left
    obtain ⟨x1, ⟨hx1, hx1M⟩, hx1g⟩ := hK.exists_isGreatest ⟨x0, hx0, le_refl M⟩
    rcases hx1.2.eq_or_lt with h1 | h1
    · have h2 : M ≤ gapSup n (lam m) := by
        refine le_trans (hx1M : M ≤ gapSup x1 (lam m)) ?_
        rw [h1, gapSup_lam hm]; exact hc
      obtain ⟨x', h3, h4, h5⟩ := hlem n h hnm hc
      have h6 : gapSup x' (lam m) ≤ M := hmax ⟨h3.le, h4.le⟩
      linarith
    · obtain ⟨x', h3, h4, h5⟩ := hlem x1 (h.trans_le hx1.1) h1 (hc.trans (hMn.trans hx1M))
      have h6 : M ≤ gapSup x' (lam m) := le_trans (hx1M : M ≤ gapSup x1 (lam m)) h5.le
      exact absurd (hx1g ⟨⟨hx1.1.trans h3.le, h4.le⟩, h6⟩) (not_le.2 h3)
  have h1 : lam n < lam m := by
    refine lt_of_le_of_ne (not_lt.1 fun h2 => ?_) fun h2 => ?_
    · exact absurd ((lt_lam_iff hn hl0).1 h2) (not_lt.2 key.le)
    · rw [← h2, gapSup_lam hn] at key
      exact lt_irrefl _ key
  rw [W_of_one_lt hn, W_of_one_lt hm]
  exact one_sub_inv_strictMonoOn (one_pos.trans (one_lt_lam hn)) hl0 h1

theorem W_pos {n : ℝ} (hn : 1 < n) : 0 < W n := (delta_pos hn).trans (delta_lt_W hn)

theorem strictMonoOn_W : StrictMonoOn W (Ici 1) := by
  have key : ∀ n m : ℝ, 1 < n → n < m → W n < W m := fun n m hn hnm => by
    have hcont : ContinuousOn W (Icc n m) := continuousOn_W.mono fun x hx => by
      have := hx.1
      exact (by linarith : (0 : ℝ) < x)
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hnm.le) hcont
    have hxn : x = n := by
      by_contra hne
      have h1 : n < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
      obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt h1 (lam_lt_self (hn.trans h1)))
      have h2 := W_lt_of_lam_lt (hn.trans h1) ((le_max_right _ _).trans_lt hy1) hy2
      have h3 : W x ≤ W y := hmin ⟨((le_max_left _ _).trans_lt hy1).le, hy2.le.trans hx.2⟩
      linarith
    rw [hxn] at hmin
    have hm := hn.trans hnm
    obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hnm (lam_lt_self hm))
    have h2 := W_lt_of_lam_lt hm ((le_max_right _ _).trans_lt hy1) hy2
    have h3 : W n ≤ W y := hmin ⟨((le_max_left _ _).trans_lt hy1).le, hy2.le⟩
    linarith
  intro n (hn : 1 ≤ n) m _ hnm
  rcases hn.eq_or_lt with rfl | hn
  · rw [W_one]; exact W_pos hnm
  · exact key n m hn hnm

theorem W_lt_half {n : ℝ} (hn : 1 < n) : W n < 1 / 2 := by
  have h1 : W n < W (n + 1) := strictMonoOn_W hn.le (by linarith : (1 : ℝ) ≤ n + 1) (by linarith)
  have hn1 : 1 < n + 1 := by linarith
  have h2 : 1 / 2 ≤ 1 / lam (n + 1) := one_div_le_one_div_of_le (one_pos.trans (one_lt_lam hn1)) (lam_le_two hn1)
  rw [W_of_one_lt hn1] at h1
  linarith

theorem lam_lt_two {n : ℝ} (hn : 1 < n) : lam n < 2 := by
  have h := W_lt_half hn
  have h0 := one_pos.trans (one_lt_lam hn)
  rw [W_of_one_lt hn] at h
  exact (one_div_lt_one_div two_pos h0).1 (by linarith)

theorem W_lt_half' {x : ℝ} (hx : 0 < x) : W x < 1 / 2 := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · rw [← W_inv hx]; exact W_lt_half (one_lt_one_div' hx h)
  · rw [W_one]; norm_num
  · exact W_lt_half h

theorem tendsto_W : Tendsto W atTop (𝓝 (1 / 2)) := by
  -- `δ(n) ≥ Φ(n^{1/4}) - Φ(n^{-1/4})`
  have hs : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have hs2 : Tendsto (fun x => Real.sqrt (Real.sqrt x)) atTop atTop := hs.comp hs
  have h1 : Tendsto (fun x => Phi (Real.sqrt (Real.sqrt x)) - Phi (Real.sqrt (Real.sqrt x))⁻¹) atTop
      (𝓝 (1 - Phi 0)) :=
    (tendsto_Phi_atTop.comp hs2).sub ((continuous_Phi.tendsto 0).comp (tendsto_inv_atTop_zero.comp hs2))
  rw [Phi_zero, (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2)] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    have h2 := le_delta hx.le (Real.sqrt (Real.sqrt x))
    have h3 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
    have e : Real.sqrt (Real.sqrt x) / Real.sqrt x = (Real.sqrt (Real.sqrt x))⁻¹ := by
      nth_rewrite 2 [← Real.mul_self_sqrt (Real.sqrt_nonneg x)]
      field_simp
    rw [e] at h2
    exact h2.trans (delta_lt_W hx).le
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact (W_lt_half hx).le

/-- The minimiser of `errSup x` over all real numbers. -/
theorem W_lt_errSup_all {x l : ℝ} (hx : 0 < x) (h : l ≠ best x) : W x < errSup x l := by
  rcases lt_or_ge 0 l with hl | hl
  · exact W_lt_errSup_of_pos hx hl h
  refine (W_lt_half' hx).trans_le ?_
  have hlim : Tendsto (fun R => 1 - Real.log 2 / R - 1 / 2) atTop (𝓝 (1 - 0 - 1 / 2)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).sub tendsto_const_nhds
  rw [(by norm_num : (1 : ℝ) - 0 - 1 / 2 = 1 / 2)] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have h1 := one_sub_P_zero_le hR
  have h2 := (le_abs_self _).trans (le_errSup x l hR 0)
  rw [zero_div] at h2
  have h3 : P 0 (l * R / x) ≤ 1 / 2 := by
    rw [← Phi_zero, ← P_zero_right]
    refine (P_strictMono_right 0).monotone ?_
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hl hR.le) hx.le
  linarith

theorem errSup_eq_W_iff {x l : ℝ} (hx : 0 < x) : errSup x l = W x ↔ l = best x := by
  constructor
  · intro h
    by_contra hc
    exact (W_lt_errSup_all hx hc).ne' h
  · rintro rfl
    exact errSup_best hx

/-- The equation for `λ_x`. For every `x > 1` it has exactly one solution in `(1, ∞)`. This solution is
`lam x`, and `1 < λ_x < min(2, x)`. -/
theorem lam_exists_unique (x : ℝ) (hx : 1 < x) :
    (∃! l, IsLam x l) ∧ IsLam x (lam x) ∧ 1 < lam x ∧ lam x < min 2 x :=
  ⟨existsUnique_isLam hx, isLam_lam hx, one_lt_lam hx, lt_min (lam_lt_two hx) (lam_lt_self hx)⟩

/-- `W` is continuous on `(0, ∞)` and strictly increasing on `[1, ∞)`, `W(1) = 0` and `W(x) → 1/2` as
`x → ∞`. Moreover `W(x) = W(1/x)` for `x > 0`, `δ(x) < W(x) < 1/2` for `x > 1`, and `W(x y) ≤ W(x) + W(y)` for
`x, y > 0`. -/
theorem W_shape :
    ContinuousOn W (Ioi 0) ∧ StrictMonoOn W (Ici 1) ∧ W 1 = 0 ∧ Tendsto W atTop (𝓝 (1 / 2)) ∧
    (∀ x : ℝ, 0 < x → W (1 / x) = W x) ∧
    (∀ x : ℝ, 1 < x → delta x < W x ∧ W x < 1 / 2) ∧
    ∀ x y : ℝ, 0 < x → 0 < y → W (x * y) ≤ W x + W y :=
  ⟨continuousOn_W, strictMonoOn_W, W_one, tendsto_W, fun _ => W_inv, fun _ hx => ⟨delta_lt_W hx, W_lt_half hx⟩,
    fun _ _ => W_mul_le⟩

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
