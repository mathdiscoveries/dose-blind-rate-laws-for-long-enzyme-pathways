/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Undershoot
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.Compact

/-!
# The equation for `λ_n`

For `n > 1` this file proves `δ(n) ≤ A(n, l)` for `l > 0`, `A(n, 2) ≤ 1/2` and `A(n, n) < 1 - 1/n`, where
`A(n, l) = gapSup n l` is the supremum in the equation for `λ_n`. Hence that equation has exactly one solution in
`(1, ∞)`. The solution is `lam n`, with `lam n < n` and `lam n ≤ 2`. Moreover `δ(n) < W(n)`. This is Lemma 1 and
Lemma 2 of the written proof.
-/

@[expose] public section

open Filter Topology Set

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-! ## The function `δ` -/

theorem Phi_sub_div_le {n : ℝ} (hn : 1 ≤ n) (z : ℝ) : Phi z - Phi (z / Real.sqrt n) ≤ 1 / 2 := by
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 hn
  rcases le_total 0 z with hz | hz
  · have h1 : Phi 0 ≤ Phi (z / Real.sqrt n) := Phi_strictMono.monotone (by positivity)
    rw [Phi_zero] at h1
    linarith [Phi_le_one z]
  · have h1 : Phi z ≤ Phi (z / Real.sqrt n) := by
      refine Phi_strictMono.monotone ?_
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith

theorem delta_bddAbove {n : ℝ} (hn : 1 ≤ n) : BddAbove {d | ∃ z : ℝ, d = Phi z - Phi (z / Real.sqrt n)} := by
  refine ⟨1 / 2, ?_⟩
  rintro d ⟨z, rfl⟩
  exact Phi_sub_div_le hn z

theorem le_delta {n : ℝ} (hn : 1 ≤ n) (z : ℝ) : Phi z - Phi (z / Real.sqrt n) ≤ delta n :=
  le_csSup (delta_bddAbove hn) ⟨z, rfl⟩

theorem delta_le {n M : ℝ} (h : ∀ z, Phi z - Phi (z / Real.sqrt n) ≤ M) : delta n ≤ M := by
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro d ⟨z, rfl⟩
  exact h z

theorem delta_le_half {n : ℝ} (hn : 1 ≤ n) : delta n ≤ 1 / 2 := delta_le (Phi_sub_div_le hn)

theorem delta_nonneg {n : ℝ} (hn : 1 ≤ n) : 0 ≤ delta n := by simpa using le_delta hn 0

theorem delta_pos {n : ℝ} (hn : 1 < n) : 0 < delta n := by
  have hs1 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by linarith)
  have h : Phi (1 / Real.sqrt n) < Phi 1 := Phi_strictMono ((div_lt_one (by linarith)).2 hs1)
  linarith [le_delta hn.le 1]

theorem delta_mono {n m : ℝ} (hn : 1 ≤ n) (h : n ≤ m) : delta n ≤ delta m := by
  have hs0 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 hn
  refine delta_le fun z => ?_
  rcases le_total 0 z with hz | hz
  · refine le_trans ?_ (le_delta (hn.trans h) z)
    have : Phi (z / Real.sqrt m) ≤ Phi (z / Real.sqrt n) := by
      refine Phi_strictMono.monotone (div_le_div_of_nonneg_left hz (by linarith) (Real.sqrt_le_sqrt h))
    linarith
  · have h1 : Phi z ≤ Phi (z / Real.sqrt n) := by
      refine Phi_strictMono.monotone ?_
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith [delta_nonneg (hn.trans h)]

/-- The supremum in `δ(n)` is a maximum. -/
theorem exists_delta_eq {n : ℝ} (hn : 1 < n) :
    ∃ y : ℝ, 0 < y ∧ delta n = Phi (Real.sqrt n * y) - Phi y ∧
      Real.sqrt n * phi (Real.sqrt n * y) = phi y := by
  have hs1 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by linarith)
  set s := Real.sqrt n with hs
  have hs0 : 0 < s := by linarith
  have hc : Continuous fun y => Phi (s * y) - Phi y := by
    have := continuous_Phi
    fun_prop
  have h1 : 0 < Phi (s * 1) - Phi 1 := sub_pos.2 (Phi_strictMono (by linarith))
  have htop : Tendsto (fun y => Phi (s * y) - Phi y) atTop (𝓝 (1 - 1)) :=
    (tendsto_Phi_atTop.comp (tendsto_id.const_mul_atTop hs0)).sub tendsto_Phi_atTop
  have hbot : Tendsto (fun y => Phi (s * y) - Phi y) atBot (𝓝 (0 - 0)) :=
    (tendsto_Phi_atBot.comp (tendsto_id.const_mul_atBot hs0)).sub tendsto_Phi_atBot
  rw [sub_self] at htop hbot
  obtain ⟨y, hy⟩ := hc.exists_forall_ge' 1 (by
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    exact ⟨(hbot.eventually (gt_mem_nhds h1)).mono fun _ h => h.le,
      (htop.eventually (gt_mem_nhds h1)).mono fun _ h => h.le⟩)
  have hy0 : 0 < y := by
    by_contra h0
    have h2 : Phi (s * y) ≤ Phi y := Phi_strictMono.monotone (by nlinarith)
    linarith [hy 1]
  refine ⟨y, hy0, le_antisymm (delta_le fun z => ?_) ?_, ?_⟩
  · have := hy (z / s)
    rwa [mul_div_cancel₀ _ hs0.ne'] at this
  · have := le_delta hn.le (s * y)
    rwa [← hs, mul_div_cancel_left₀ _ hs0.ne'] at this
  · have hd : HasDerivAt (fun y => Phi (s * y) - Phi y) (phi (s * y) * (s * 1) - phi y) y :=
      ((hasDerivAt_Phi (s * y)).comp y ((hasDerivAt_id y).const_mul s)).sub (hasDerivAt_Phi y)
    have hmax : IsLocalMax (fun y => Phi (s * y) - Phi y) y := Eventually.of_forall hy
    have := hmax.hasDerivAt_eq_zero hd
    linarith

/-! ## Bounds on the supremum -/

theorem delta_le_gapSup {n l : ℝ} (hn : 1 < n) (hl : 0 < l) : delta n ≤ gapSup n l := by
  have hn0 : 0 < n := by linarith
  refine delta_le fun z => ?_
  have h1 : Tendsto (fun R => l * R / n) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun R : ℝ => l * R / n) (𝓝 0) (𝓝 (l * 0 / n)) :=
        (tendsto_id.const_mul l).div_const n
      rw [mul_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with R hR
      have : 0 < R := hR
      exact (by positivity : 0 < l * R / n)
  have h2 := (tendsto_P_zero z).sub ((tendsto_P_zero (z / Real.sqrt n)).comp h1)
  refine le_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact le_gapSup hn0 hl hR z

theorem delta_lt_gapSup {n l : ℝ} (hn : 1 < n) (hl : 0 < l) (hld : l * (1 - delta n) ≤ 1) : delta n < gapSup n l := by
  have hn0 : 0 < n := by linarith
  have hs1 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by linarith)
  obtain ⟨y, hy, hd, hc⟩ := exists_delta_eq hn
  set s := Real.sqrt n with hs
  have hsn : s * s = n := Real.mul_self_sqrt (by linarith)
  have h1 : Phi (-y) < n * Phi (-(s * y)) := by
    have h := haz_mul_lt hs1 hy
    have hp := phi_pos (s * y)
    rw [haz, haz, ← hc, ← mul_div_assoc, ← mul_assoc, hsn, div_lt_div_iff₀ (Phi_pos _) (Phi_pos _)] at h
    exact lt_of_mul_lt_mul_left (by linarith) hp.le
  have h1' : l * Phi y ≤ Phi (s * y) := by
    rw [hd] at hld
    have ha := Phi_pos y
    have hab : Phi y < Phi (s * y) := Phi_strictMono (by nlinarith)
    have hb := Phi_lt_one (s * y)
    have h2 : l * (1 - (Phi (s * y) - Phi y)) * Phi (s * y) ≤ 1 * Phi (s * y) :=
      mul_le_mul_of_nonneg_right hld (by linarith)
    have h3 : 0 ≤ l * ((Phi (s * y) - Phi y) * (1 - Phi (s * y))) :=
      mul_nonneg hl.le (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have hlim : Tendsto (fun R => l * R / n) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun R : ℝ => l * R / n) (𝓝 0) (𝓝 (l * 0 / n)) :=
        (tendsto_id.const_mul l).div_const n
      rw [mul_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with R hR
      have : 0 < R := hR
      exact (by positivity : 0 < l * R / n)
  have h2 := (tendsto_P_slope (s * y)).sub (((tendsto_P_slope y).comp hlim).const_mul (l / n))
  have h3 : 0 < Phi (s * y) * Phi (-(s * y)) / 2 - l / n * (Phi y * Phi (-y) / 2) := by
    have h4 : l * Phi y * Phi (-y) < Phi (s * y) * (n * Phi (-(s * y))) :=
      mul_lt_mul' h1' h1 (Phi_pos _).le (Phi_pos _)
    have h5 : l / n * (Phi y * Phi (-y) / 2) = l * Phi y * Phi (-y) / n / 2 := by ring
    have h6 : l * Phi y * Phi (-y) / n < Phi (s * y) * Phi (-(s * y)) := by
      rw [div_lt_iff₀ hn0]; linarith
    rw [h5]; linarith
  obtain ⟨R, hR, hR0⟩ := ((h2.eventually (lt_mem_nhds h3)).and self_mem_nhdsWithin).exists
  have hR0 : 0 < R := hR0
  have h6 := le_gapSup hn0 hl hR0 (s * y)
  rw [← hs, mul_div_cancel_left₀ _ (by linarith : s ≠ 0)] at h6
  refine lt_of_lt_of_le ?_ h6
  rw [hd]
  have h7 : l / n * ((P y (l * R / n) - Phi y) / (l * R / n)) = (P y (l * R / n) - Phi y) / R := by
    field_simp
  simp only [Function.comp_apply] at hR
  rw [h7, ← sub_div] at hR
  have := (div_pos_iff_of_pos_right hR0).1 hR
  linarith

/-- The bound at `l = 2`. -/
theorem gapSup_two_le {n : ℝ} (hn : 1 < n) : gapSup n 2 ≤ 1 / 2 := by
  have hn0 : 0 < n := by linarith
  have hs1 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by linarith)
  have hs0 : 0 < Real.sqrt n := by linarith
  refine csSup_le (gapSet_nonempty n 2) ?_
  rintro d ⟨R, z, hR, rfl⟩
  have hq : 0 < 2 * R / n := by positivity
  rcases le_or_gt 0 z with hz | hz
  · have h1 := (P_strictMono_left hq).monotone (div_nonneg hz (Real.sqrt_nonneg n))
    have h2 := half_le_P_zero hq
    linarith [P_le_one z hR]
  · set v := -(z / Real.sqrt n) with hv
    have hv0 : 0 < v := by rw [hv]; have := div_neg_of_neg_of_pos hz hs0; linarith
    have hy : z / Real.sqrt n = -v := by rw [hv]; ring
    have hzv : z = -(Real.sqrt n * v) := by rw [hv]; field_simp
    set q := 2 * R / n with hqd
    have hRq : R = n / 2 * q := by rw [hqd]; field_simp
    set t := tilt z R with ht
    have ht1 := tilt_mem z R
    have hJ := log_mix_tilt z R
    rw [← ht] at hJ ht1
    have ha := Phi_mem (-v)
    have ha2 : Phi (-v) < 1 / 2 := by rw [← Phi_zero]; exact Phi_strictMono (by linarith)
    have hb2 : Phi z < 1 / 2 := by rw [← Phi_zero]; exact Phi_strictMono hz
    have hK := kl_nonneg ⟨ht1.1.le, ht1.2.le⟩ (Phi_mem z)
    have key : Real.log (mix z R) - n / 2 * Real.log (mix (-v) q) ≤ R * (1 / 2) := by
      rcases le_total (t - 1 / 2) (Phi (-v)) with h | h
      · have h1 := log_mix_ge (-v) q (p := Phi (-v)) ⟨ha.1.le, ha.2.le⟩
        rw [kl_self, sub_zero] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ n / 2)
        rw [← mul_assoc, ← hRq] at h2
        have h3 := mul_le_mul_of_nonneg_left h hR.le
        rw [hJ]; linarith
      · have h1 := log_mix_ge (-v) q (p := t - 1 / 2) ⟨ha.1.le.trans h, by linarith [ht1.2]⟩
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ n / 2)
        rw [mul_sub, ← mul_assoc, ← hRq] at h2
        have h3 : kl (t - 1 / 2) (Phi (-v)) ≤ v ^ 2 / Real.pi :=
          (kl_mono ha.1 h (by linarith [ht1.2] : t - 1 / 2 ≤ 1 / 2) (by norm_num)).trans
            ((kl_half v).le.trans (kap_le v))
        have h4 : n * v ^ 2 / 4 ≤ kl t (Phi z) := by
          have h5 := kl_mono (Phi_mem z).1 hb2.le (by linarith [ha.1] : 1 / 2 ≤ t) ht1.2.le
          rw [hzv, kl_half, ← hzv] at h5
          have h6 := kap_ge (Real.sqrt n * v)
          rw [mul_pow, Real.sq_sqrt hn0.le] at h6
          linarith
        have h5 : n / 2 * (v ^ 2 / Real.pi) ≤ n * v ^ 2 / 4 := by
          have h7 : v ^ 2 / Real.pi ≤ v ^ 2 / 2 :=
            div_le_div_of_nonneg_left (by positivity) two_pos (by linarith [Real.pi_gt_three])
          have := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ n / 2)
          linarith
        have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ n / 2)
        rw [hJ]; linarith
    rw [← mul_P _ hq.ne', ← mul_P _ hR.ne', ← mul_assoc, ← hRq, ← mul_sub] at key
    rw [hy]
    exact le_of_mul_le_mul_left key hR

theorem two_mul_exp_sub_one_le {R : ℝ} (hR : 0 ≤ R) : 2 * (Real.exp R - 1) ≤ R * (Real.exp R + 1) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * (Real.exp x + 1) - 2 * (Real.exp x - 1))
      (1 * (Real.exp x + 1) + x * Real.exp x - 2 * Real.exp x) x := fun x =>
    ((hasDerivAt_id x).mul ((Real.hasDerivAt_exp x).add_const 1)).sub
      (((Real.hasDerivAt_exp x).sub_const 1).const_mul 2)
  have hm := monotone_of_hasDerivAt_nonneg hd fun x => by
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    show (0 : ℝ) ≤ _
    linarith
  have := hm hR
  simp only [zero_mul, Real.exp_zero] at this
  linarith

/-- The step from `P` to `Φ` in the bound of `gapSup n n`. -/
theorem P_sub_P_le {y z R : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (hR : 0 < R) : P z R - P y R ≤ Phi z - Phi y := by
  have h1 : 1 / 2 ≤ Phi y := by rw [← Phi_zero]; exact Phi_strictMono.monotone hy
  have h2 : Phi y ≤ Phi z := Phi_strictMono.monotone hyz
  have he : 1 < Real.exp R := Real.one_lt_exp_iff.2 hR
  have h3 := two_mul_exp_sub_one_le hR.le
  have hm := mix_pos y R
  rw [P_of_pos _ hR, P_of_pos _ hR, ← sub_div, div_le_iff₀ hR, ← Real.log_div (mix_pos z R).ne' hm.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (mix_pos z R) hm)).trans ?_
  rw [div_sub_one hm.ne', div_le_iff₀ hm, mix, mix]
  have h4 : Real.exp R - 1 ≤ R * (1 + (Real.exp R - 1) * Phi y) := by
    have h5 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hR.le (sub_nonneg.2 he.le))
    linarith
  have := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h2)
  linarith

theorem mul_phi_le {y : ℝ} : y * phi y ≤ 3 / 10 := by
  have h1 : (2.5 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [Real.pi_gt_d2]
  have h2 := sqrt_two_pi_mul_phi y
  have h3 := Real.add_one_le_exp (y ^ 2 / 2)
  have h4 : Real.exp (y ^ 2 / 2) * Real.exp (-(y ^ 2 / 2)) = 1 := by rw [← Real.exp_add]; simp
  have h5 : y * Real.exp (-(y ^ 2 / 2)) ≤ 3 / 4 := by
    have h6 : y ≤ 3 / 4 * Real.exp (y ^ 2 / 2) := by nlinarith [sq_nonneg (y - 4 / 3)]
    have := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-(y ^ 2 / 2))).le
    linarith
  have hp := phi_pos y
  rcases le_total y 0 with h | h
  · nlinarith
  · have h6 := mul_le_mul_of_nonneg_right h1 (mul_nonneg h hp.le)
    have h7 : Real.sqrt (2 * Real.pi) * (y * phi y) = y * Real.exp (-(y ^ 2 / 2)) := by rw [← h2]; ring
    linarith

theorem delta_lt {n : ℝ} (hn : 1 < n) : delta n < 1 - 1 / n := by
  have hs1 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by linarith)
  obtain ⟨y, hy, hd, -⟩ := exists_delta_eq hn
  set s := Real.sqrt n with hs
  have hsn : s * s = n := Real.mul_self_sqrt (by linarith)
  have h1 : 1 - 1 / n = (s - 1) * ((s + 1) / (s * s)) := by rw [← hsn]; field_simp; ring
  rcases le_or_gt s 2 with h2 | h2
  · have h3 : Phi (s * y) - Phi y ≤ (s * y - y) * phi y := by
      rw [Phi_sub _ _ (by nlinarith)]
      have h4 : ∫ x in y..(s * y), phi x ≤ ∫ _x in y..(s * y), phi y := by
        refine intervalIntegral.integral_mono_on (by nlinarith) (continuous_phi.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun x hx => ?_
        rw [phi, phi]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [hx.1]
      rwa [intervalIntegral.integral_const, smul_eq_mul] at h4
    rw [hd, h1]
    have h5 := mul_phi_le (y := y)
    have h6 : 3 / 10 < (s + 1) / (s * s) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    calc _ ≤ (s - 1) * (y * phi y) := by linarith
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (by linarith)
  · have h3 := delta_le_half hn.le
    have h4 : (4 : ℝ) < n := by nlinarith
    have h5 : 1 / n < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) h4
    linarith

/-- The bound at `l = n`. -/
theorem gapSup_self_lt {n : ℝ} (hn : 1 < n) : gapSup n n < 1 - 1 / n := by
  have hn0 : 0 < n := by linarith
  have hs1 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by linarith)
  refine lt_of_le_of_lt (csSup_le (gapSet_nonempty n n) ?_) (delta_lt hn)
  rintro d ⟨R, z, hR, rfl⟩
  rw [mul_div_cancel_left₀ _ hn0.ne']
  rcases le_total 0 z with hz | hz
  · exact (P_sub_P_le (by positivity) (div_le_self hz hs1.le) hR).trans (le_delta hn.le z)
  · have h1 : z ≤ z / Real.sqrt n := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h2 := (P_strictMono_left hR).monotone h1
    linarith [delta_nonneg hn.le]

/-! ## Existence and uniqueness -/

theorem one_sub_inv_strictMonoOn : StrictMonoOn (fun l : ℝ => 1 - 1 / l) (Ioi 0) := fun a ha b _ hab => by
  have := one_div_lt_one_div_of_lt (ha : (0 : ℝ) < a) hab
  show 1 - 1 / a < 1 - 1 / b
  linarith

theorem continuousOn_gapSup' {n : ℝ} (hn : 0 < n) : ContinuousOn (gapSup n) (Ici 1) := by
  have key : ∀ a ∈ Ici (1 : ℝ), ∀ b ∈ Ici (1 : ℝ), a ≤ b → |gapSup n a - gapSup n b| ≤ |a - b| := by
    intro a ha b hb hab
    have ha : (1 : ℝ) ≤ a := ha
    have hb : (1 : ℝ) ≤ b := hb
    have ha0 : 0 < a := one_pos.trans_le ha
    have hb0 : 0 < b := ha0.trans_le hab
    have h1 := gapSup_anti hn ha0 hab
    have h2 := gapSup_le_add hn ha0 hab
    have h3 : 1 - a / b ≤ b - a := by
      rw [one_sub_div hb0.ne', div_le_iff₀ hb0]
      nlinarith
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total a b with h | h
  · exact key a ha b hb h
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact key b hb a ha h

theorem exists_isLam {n : ℝ} (hn : 1 < n) : ∃ l, IsLam n l ∧ l < n := by
  have hn0 : 0 < n := by linarith
  have hc : ContinuousOn (fun l => gapSup n l - (1 - 1 / l)) (Icc 1 n) := by
    refine ((continuousOn_gapSup' hn0).mono Icc_subset_Ici_self).sub (continuousOn_const.sub ?_)
    exact continuousOn_const.div continuousOn_id fun l hl => (one_pos.trans_le hl.1).ne'
  have h1 := (delta_pos hn).trans_le (delta_le_gapSup hn one_pos)
  have h2 := gapSup_self_lt hn
  obtain ⟨l, hl, h0⟩ := intermediate_value_Icc' hn.le hc
    (⟨by linarith, by norm_num; exact h1.le⟩ :
      (0 : ℝ) ∈ Icc (gapSup n n - (1 - 1 / n)) (gapSup n 1 - (1 - 1 / 1)))
  dsimp only at h0
  refine ⟨l, (isLam_iff n l).2 ⟨lt_of_le_of_ne hl.1 ?_, by linarith⟩, lt_of_le_of_ne hl.2 ?_⟩
  · rintro rfl
    norm_num at h0
    linarith
  · rintro rfl
    linarith

theorem isLam_unique {n l l' : ℝ} (hn : 1 < n) (h : IsLam n l) (h' : IsLam n l') : l = l' := by
  have hn0 : 0 < n := by linarith
  have key : ∀ a b, IsLam n a → IsLam n b → ¬ a < b := by
    intro a b ha hb hab
    rw [isLam_iff] at ha hb
    have ha0 : 0 < a := one_pos.trans ha.1
    have h1 := gapSup_anti hn0 ha0 hab.le
    have h2 : 1 - 1 / a < 1 - 1 / b := one_sub_inv_strictMonoOn ha0 (ha0.trans hab : (0 : ℝ) < b) hab
    linarith [ha.2, hb.2]
  exact le_antisymm (not_lt.1 (key _ _ h' h)) (not_lt.1 (key _ _ h h'))

theorem isLam_lam {n : ℝ} (hn : 1 < n) : IsLam n (lam n) := by
  have h : ∃ l, IsLam n l := let ⟨l, h, _⟩ := exists_isLam hn; ⟨l, h⟩
  rw [lam, dite_eq_left h]
  exact h.choose_spec

theorem existsUnique_isLam {n : ℝ} (hn : 1 < n) : ∃! l, IsLam n l :=
  ⟨lam n, isLam_lam hn, fun _ h => isLam_unique hn h (isLam_lam hn)⟩

theorem one_lt_lam {n : ℝ} (hn : 1 < n) : 1 < lam n := (isLam_lam hn).1

theorem gapSup_lam {n : ℝ} (hn : 1 < n) : gapSup n (lam n) = 1 - 1 / lam n := ((isLam_iff n _).1 (isLam_lam hn)).2

theorem lam_lt_self {n : ℝ} (hn : 1 < n) : lam n < n := by
  obtain ⟨l, h, h1⟩ := exists_isLam hn
  rwa [isLam_unique hn (isLam_lam hn) h]

/-- For `n > 1`, `λ_n` compared with any positive number, by the values of the supremum. -/
theorem lt_lam_iff {n l : ℝ} (hn : 1 < n) (hl : 0 < l) : l < lam n ↔ 1 - 1 / l < gapSup n l := by
  have hn0 : 0 < n := by linarith
  have h0 : 0 < lam n := one_pos.trans (one_lt_lam hn)
  have hA := gapSup_lam hn
  constructor
  · intro h
    have h1 := gapSup_anti hn0 hl h.le
    have h2 : 1 - 1 / l < 1 - 1 / lam n := one_sub_inv_strictMonoOn hl h0 h
    linarith
  · intro h
    by_contra hc
    have hc := not_lt.1 hc
    have h1 := gapSup_anti hn0 h0 hc
    have h2 : 1 - 1 / lam n ≤ 1 - 1 / l := one_sub_inv_strictMonoOn.monotoneOn h0 hl hc
    linarith

theorem lam_le_two {n : ℝ} (hn : 1 < n) : lam n ≤ 2 := by
  by_contra h
  have h1 := (lt_lam_iff hn two_pos).1 (not_le.1 h)
  have := gapSup_two_le hn
  linarith

theorem W_of_one_lt {n : ℝ} (hn : 1 < n) : W n = 1 - 1 / lam n := by
  rw [W, ite_eq_right hn.ne', ite_eq_left hn]

/-- The second form of Lemma 2 of the written proof. -/
theorem delta_lt_W {n : ℝ} (hn : 1 < n) : delta n < W n := by
  have hd := delta_le_half hn.le
  have hp := delta_pos hn
  have h1 : 0 < 1 - delta n := by linarith
  have h2 := delta_lt_gapSup hn (one_div_pos.2 h1) (one_div_mul_cancel h1.ne').le
  have h3 := (lt_lam_iff hn (one_div_pos.2 h1)).2 (by rw [one_div_one_div]; linarith)
  have h4 : 1 - 1 / (1 / (1 - delta n)) < 1 - 1 / lam n :=
    one_sub_inv_strictMonoOn (one_div_pos.2 h1) (one_pos.trans (one_lt_lam hn)) h3
  rw [one_div_one_div] at h4
  rw [W_of_one_lt hn]; linarith

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
