/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Overshoot

/-!
# The supremum is a maximum

For `n > 1`, `l > 1` and `gapSup n l > δ(n)` the supremum `gapSup n l` is attained at some `z` and `R > 0`. This is
the attainment step in the proof of Lemma 6 of the written proof.
-/

@[expose] public section

open Filter Topology Set

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The difference `P(z, R) - P(z/√n, l R/n)`. -/
noncomputable def gap (n l z R : ℝ) : ℝ := P z R - P (z / Real.sqrt n) (l * R / n)

theorem neg_log_two_le_entropy {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    -Real.log 2 ≤ p * Real.log p + (1 - p) * Real.log (1 - p) := by
  have h := kl_nonneg (p := p) (a := 1 / 2) ⟨hp.1.le, hp.2.le⟩ ⟨by norm_num, by norm_num⟩
  rw [kl_eq ⟨by norm_num, by norm_num⟩] at h
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have e2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [e, e2] at h
  linarith

theorem entropy_nonpos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    p * Real.log p + (1 - p) * Real.log (1 - p) ≤ 0 := by
  have h1 := mul_nonneg hp.1.le (neg_nonneg.2 (Real.log_nonpos hp.1.le hp.2.le))
  have h2 := mul_nonneg (sub_pos.2 hp.2).le
    (neg_nonneg.2 (Real.log_nonpos (sub_pos.2 hp.2).le (by linarith [hp.1] : 1 - p ≤ 1)))
  linarith

/-- The estimate for negative `z` that keeps a maximising sequence bounded. -/
theorem mul_gap_le_of_neg {n l : ℝ} (hn : 1 < n) (hl : 1 < l) {z R : ℝ} (hz : z < 0) (hR : 0 < R) :
    R * gap n l z R ≤ n / 2 * (1 / (l - 1) + 2 * Real.log (Real.sqrt (2 * Real.pi)) / l) +
      (n / l + 1) * Real.log 2 := by
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have hs1 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by linarith)
  have hs0 : 0 < Real.sqrt n := by linarith
  set v := -(z / Real.sqrt n) with hv
  have hv0 : 0 < v := by rw [hv]; have := div_neg_of_neg_of_pos hz hs0; linarith
  have hy : z / Real.sqrt n = -v := by rw [hv]; ring
  have hzv : z = -(Real.sqrt n * v) := by rw [hv]; field_simp
  have hq : 0 < l * R / n := by positivity
  set q := l * R / n with hqd
  have hRq : R = n / l * q := by rw [hqd]; field_simp
  set t := tilt z R with ht
  have ht1 := tilt_mem z R
  have hJ := log_mix_tilt z R
  rw [← ht] at hJ ht1
  have h1 := mul_le_mul_of_nonneg_left (log_mix_ge (-v) q (p := t) ⟨ht1.1.le, ht1.2.le⟩)
    (by positivity : 0 ≤ n / l)
  rw [mul_sub, ← mul_assoc, ← hRq] at h1
  have e : R * gap n l z R = Real.log (mix z R) - n / l * Real.log (mix (-v) q) := by
    rw [gap, hy, ← hqd, mul_sub, mul_P _ hR.ne', ← mul_P _ hq.ne', ← mul_assoc, ← hRq]
  have ha2 : Phi (-v) < 1 / 2 := by rw [← Phi_zero]; exact Phi_strictMono (by linarith)
  have hka : kl t (Phi (-v)) ≤ t * ((v + 1) ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi))) + Real.log 2 := by
    rw [kl_eq (Phi_mem _)]
    have h2 := mul_le_mul_of_nonneg_left (log_Phi_neg_ge hv0.le) ht1.1.le
    have h3 : -Real.log 2 ≤ Real.log (1 - Phi (-v)) := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by positivity) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_pos.2 ht1.2).le
    have h5 := entropy_nonpos ht1
    have h6 := mul_nonneg ht1.1.le (Real.log_nonneg one_le_two)
    linarith
  have hkb : t * (n * v ^ 2 / 2) - Real.log 2 ≤ kl t (Phi z) := by
    rw [kl_eq (Phi_mem _)]
    have h2 := log_Phi_neg_le (by positivity : 0 ≤ Real.sqrt n * v)
    rw [← hzv, mul_pow, Real.sq_sqrt hn0.le] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 ht1.1.le
    have h4 := mul_nonneg (sub_pos.2 ht1.2).le
      (neg_nonneg.2 (Real.log_nonpos (sub_pos.2 (Phi_mem z).2).le (by linarith [(Phi_mem z).1] : 1 - Phi z ≤ 1)))
    have h5 := neg_log_two_le_entropy ht1
    linarith
  have hB : n / l * ((v + 1) ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi))) - n * v ^ 2 / 2 ≤
      n / 2 * (1 / (l - 1) + 2 * Real.log (Real.sqrt (2 * Real.pi)) / l) := by
    have h2 : (v + 1) ^ 2 / l ≤ v ^ 2 + 1 / (l - 1) := by
      have hl1 : 0 < l - 1 := by linarith
      rw [div_le_iff₀ hl0]
      have h3 : (v ^ 2 + 1 / (l - 1)) * l - (v + 1) ^ 2 = ((l - 1) * v - 1) ^ 2 / (l - 1) := by
        field_simp; ring
      have := div_nonneg (sq_nonneg ((l - 1) * v - 1)) hl1.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ n / 2)
    have h5 : n / l * ((v + 1) ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi))) =
        n / 2 * ((v + 1) ^ 2 / l) + n / 2 * (2 * Real.log (Real.sqrt (2 * Real.pi)) / l) := by
      field_simp
    rw [h5]; linarith
  have hB0 : 0 ≤ n / 2 * (1 / (l - 1) + 2 * Real.log (Real.sqrt (2 * Real.pi)) / l) := by
    have := log_sqrt_two_pi_nonneg
    have hl1 : 0 < l - 1 := by linarith
    positivity
  have h6 := mul_le_mul_of_nonneg_left hB ht1.1.le
  have h7 := mul_le_mul_of_nonneg_right ht1.2.le hB0
  have h8 := mul_le_mul_of_nonneg_left hka (by positivity : 0 ≤ n / l)
  rw [e, hJ]
  linarith

theorem one_sub_P_zero_le {q : ℝ} (hq : 0 < q) : 1 - P 0 q ≤ Real.log 2 / q := by
  rw [P_of_pos _ hq, sub_le_iff_le_add, ← add_div, le_div_iff₀ hq, one_mul]
  have h1 : Real.exp q / 2 ≤ mix 0 q := by rw [mix, Phi_zero]; linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_div (Real.exp_pos q).ne' two_ne_zero, Real.log_exp] at h2
  linarith

/-- For fixed `n` and `l` the difference is at most a constant over `R`. -/
theorem exists_gap_le_div {n l : ℝ} (hn : 1 < n) (hl : 1 < l) :
    ∃ K : ℝ, 0 < K ∧ ∀ z R : ℝ, 0 < R → gap n l z R ≤ K / R := by
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K1 := n / 2 * (1 / (l - 1) + 2 * Real.log (Real.sqrt (2 * Real.pi)) / l) + (n / l + 1) * Real.log 2 with hK1
  have hK0 : 0 < K1 := by
    have := log_sqrt_two_pi_nonneg
    have hl1 : 0 < l - 1 := by linarith
    positivity
  refine ⟨K1 + n * Real.log 2 / l, by positivity, fun z R hR => ?_⟩
  rw [le_div_iff₀ hR]
  rcases lt_or_ge z 0 with hz | hz
  · have := mul_gap_le_of_neg hn hl hz hR
    have h2 : 0 < n * Real.log 2 / l := by positivity
    linarith
  · have hq : 0 < l * R / n := by positivity
    have h1 := (P_strictMono_left hq).monotone (div_nonneg hz (Real.sqrt_nonneg n))
    have h2 := one_sub_P_zero_le hq
    have h3 : gap n l z R ≤ Real.log 2 / (l * R / n) := by
      rw [gap]; linarith [P_le_one z hR]
    have h4 := mul_le_mul_of_nonneg_right h3 hR.le
    have h5 : Real.log 2 / (l * R / n) * R = n * Real.log 2 / l := by field_simp
    linarith

theorem continuousAt_gap {n l : ℝ} (hn : 0 < n) (hl : 0 < l) (z : ℝ) {R : ℝ} (hR : 0 < R) :
    ContinuousAt (fun x : ℝ × ℝ => gap n l x.1 x.2) (z, R) := by
  have h2 : ContinuousAt (fun x : ℝ × ℝ => (x.1 / Real.sqrt n, l * x.2 / n)) (z, R) := by fun_prop
  have h3 : ContinuousAt (fun x : ℝ × ℝ => P x.1 x.2) (z / Real.sqrt n, l * R / n) :=
    continuousAt_P _ (by positivity)
  have h4 : ContinuousAt (fun x : ℝ × ℝ => P (x.1 / Real.sqrt n) (l * x.2 / n)) (z, R) :=
    ContinuousAt.comp (g := fun x : ℝ × ℝ => P x.1 x.2)
      (f := fun x : ℝ × ℝ => (x.1 / Real.sqrt n, l * x.2 / n)) h3 h2
  exact (continuousAt_P z hR).sub h4

/-- The attainment step in the proof of Lemma 6 of the written proof. -/
theorem exists_gapSup_eq {n l : ℝ} (hn : 1 < n) (hl : 1 < l) (h : delta n < gapSup n l) :
    ∃ z R : ℝ, 0 < R ∧ gap n l z R = gapSup n l := by
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  set M := gapSup n l with hM
  obtain ⟨m, hm1, hm2⟩ := exists_between h
  have hm0 : 0 < m := (delta_nonneg hn.le).trans_lt hm1
  obtain ⟨K, hK, hKb⟩ := exists_gap_le_div hn hl
  -- the three regions
  set r := min 1 (m - delta n) with hr
  have hr0 : 0 < r := lt_min one_pos (by linarith)
  set R1 := max (K / m) r with hR1
  have hR1r : r ≤ R1 := le_max_right _ _
  have hR10 : 0 < R1 := hr0.trans_le hR1r
  have hsmall : ∀ z R, 0 < R → R < r → gap n l z R ≤ m := fun z R hR hRr => by
    have h1 := P_le_add z hR (hRr.le.trans (min_le_left _ _))
    have h2 := Phi_lt_P (z / Real.sqrt n) (by positivity : 0 < l * R / n)
    have h3 := le_delta hn.le z
    have h4 := hRr.trans_le (min_le_right _ _)
    rw [gap]; linarith
  have hlarge : ∀ z R, R1 < R → gap n l z R ≤ m := fun z R hR => by
    have hR0 := hR10.trans hR
    refine (hKb z R hR0).trans ?_
    rw [div_le_iff₀ hR0]
    have := (le_max_left (K / m) r).trans hR.le
    rw [div_le_iff₀ hm0] at this
    linarith
  obtain ⟨Z1, hZ1⟩ : ∃ Z1, ∀ z, z < Z1 → P z R1 ≤ m := by
    have h1 : Tendsto (fun z => P z R1) atBot (𝓝 (Real.log (1 + (Real.exp R1 - 1) * 0) / R1)) := by
      have h2 : Tendsto (fun z => 1 + (Real.exp R1 - 1) * Phi z) atBot (𝓝 (1 + (Real.exp R1 - 1) * 0)) :=
        tendsto_const_nhds.add (tendsto_Phi_atBot.const_mul _)
      refine ((h2.log (by norm_num)).div_const R1).congr fun z => ?_
      rw [P_of_pos _ hR10, mix]
    rw [mul_zero, add_zero, Real.log_one, zero_div] at h1
    obtain ⟨Z1, hZ⟩ := eventually_atBot.1 (h1.eventually (gt_mem_nhds hm0))
    exact ⟨Z1, fun z hz => (hZ z hz.le).le⟩
  obtain ⟨Z2, hZ2⟩ : ∃ Z2, ∀ z, Z2 < z → 1 - Phi (z / Real.sqrt n) ≤ m := by
    have h1 : Tendsto (fun z => 1 - Phi (z / Real.sqrt n)) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (tendsto_Phi_atTop.comp (tendsto_id.atTop_div_const hs0))
    rw [sub_self] at h1
    obtain ⟨Z2, hZ⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hm0))
    exact ⟨Z2, fun z hz => (hZ z hz.le).le⟩
  have hout : ∀ z R, 0 < R → (z, R) ∉ Icc Z1 Z2 ×ˢ Icc r R1 → gap n l z R ≤ m := fun z R hR hzR => by
    by_cases h1 : R < r
    · exact hsmall z R hR h1
    by_cases h2 : R1 < R
    · exact hlarge z R h2
    have h1 := not_lt.1 h1
    have h2 := not_lt.1 h2
    by_cases h3 : z < Z1
    · have h4 := P_mono_right z hR h2
      have h5 := P_pos (z / Real.sqrt n) (by positivity : 0 < l * R / n)
      rw [gap]; linarith [hZ1 z h3]
    by_cases h4 : Z2 < z
    · have h5 := Phi_lt_P (z / Real.sqrt n) (by positivity : 0 < l * R / n)
      rw [gap]; linarith [hZ2 z h4, P_le_one z hR]
    exact absurd ⟨⟨not_lt.1 h3, not_lt.1 h4⟩, h1, h2⟩ hzR
  obtain ⟨d, ⟨R0, z0, hR0, rfl⟩, hd⟩ := exists_lt_of_lt_csSup (gapSet_nonempty n l) hm2
  have hmem : (z0, R0) ∈ Icc Z1 Z2 ×ˢ Icc r R1 := by
    by_contra hc
    exact absurd (hout z0 R0 hR0 hc) (not_le.2 hd)
  obtain ⟨⟨z, R⟩, hx, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨_, hmem⟩
    (fun x (hx : x ∈ Icc Z1 Z2 ×ˢ Icc r R1) =>
      (continuousAt_gap hn0 hl0 x.1 (hr0.trans_le hx.2.1)).continuousWithinAt)
  have hR : 0 < R := hr0.trans_le hx.2.1
  refine ⟨z, R, hR, le_antisymm (le_gapSup hn0 hl0 hR z) (csSup_le (gapSet_nonempty n l) ?_)⟩
  rintro d ⟨R', z', hR', rfl⟩
  have h0 : m < gap n l z R := lt_of_lt_of_le hd (hmax hmem)
  by_cases hc : (z', R') ∈ Icc Z1 Z2 ×ˢ Icc r R1
  · exact hmax hc
  · exact (hout z' R' hR' hc).trans h0.le

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
