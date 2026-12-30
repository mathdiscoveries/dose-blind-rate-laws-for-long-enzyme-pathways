/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Kappa
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Solvable
public import Mathlib.Topology.Algebra.Order.Field

/-!
# The undershoot

For `n > 1` and `l > 1` the differences `P(z/√n, l R/n) - P(z, R)` over real `z` and `R > 0` have a supremum of at
least `1 - 1/l`. If moreover `l ≤ n` and `Φ(z) - Φ(z/√n) ≤ 1 - 1/l` for all real `z`, they never exceed `1 - 1/l`.
This is a part of Lemma 4 of the written proof.
-/

@[expose] public section

open Filter Topology Set

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem hasDerivAt_kl_neg (p : ℝ) {s : ℝ} (x : ℝ) :
    HasDerivAt (fun x => kl p (Phi (-(s * x)))) (s * ((p - Phi (-(s * x))) * mu (s * x))) x := by
  have h1 : HasDerivAt (fun x => -(s * x)) (-s) x := by simpa using ((hasDerivAt_id x).const_mul s).fun_neg
  refine ((hasDerivAt_kl_Phi p (-(s * x))).comp x h1).congr_deriv ?_
  rw [mu_neg]; ring

theorem kl_mono {a p p' : ℝ} (ha : 0 < a) (h : a ≤ p) (h' : p ≤ p') (h1 : p' ≤ 1) : kl p a ≤ kl p' a := by
  rcases h'.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hp : 0 < p := ha.trans_le h
  have hp1 : p < 1 := hlt.trans_le h1
  have ha1 : a < 1 := h.trans_lt hp1
  have e : kl p' a = kl p a + (p' - p) * ((Real.log p - Real.log a) + (Real.log (1 - a) - Real.log (1 - p))) +
      kl p' p := by
    rw [kl_eq ⟨ha, ha1⟩, kl_eq ⟨ha, ha1⟩, kl_eq ⟨hp, hp1⟩]; ring
  have h2 := kl_nonneg (p := p') (a := p) ⟨by linarith, h1⟩ ⟨hp, hp1⟩
  have h3 := Real.log_le_log ha h
  have h4 := Real.log_le_log (sub_pos.2 hp1) (by linarith : 1 - p ≤ 1 - a)
  have h5 := mul_nonneg (sub_nonneg.2 h') (by linarith :
    0 ≤ (Real.log p - Real.log a) + (Real.log (1 - a) - Real.log (1 - p)))
  linarith

/-- The sign of the derivative in the proof of `kl_undershoot`. -/
theorem undershoot_slope {n l p x : ℝ} (hn : 1 < n) (hl : 1 < l) (hx : 0 < x)
    (hd : ∀ z, Phi z - Phi (z / Real.sqrt n) ≤ 1 - 1 / l) (hp : Phi (-(Real.sqrt n * x)) ≤ p) (hp1 : p ≤ 1 / l) :
    0 ≤ n * ((p + (1 - 1 / l) - Phi (-x)) * mu x) -
      l * (Real.sqrt n * ((p - Phi (-(Real.sqrt n * x))) * mu (Real.sqrt n * x))) := by
  set s := Real.sqrt n with hs
  have hs1 : 1 < s := Real.lt_sqrt_of_sq_lt (by linarith)
  have hsn : s * s = n := Real.mul_self_sqrt (by linarith)
  set a := Phi (-x) with ha
  set b := Phi (-(s * x)) with hb
  have hl0 : 0 < l := by linarith
  set W0 := 1 - 1 / l with hW
  have hab : a - b ≤ W0 := by
    have h := hd (s * x)
    rw [mul_div_cancel_left₀ _ (by linarith : s ≠ 0)] at h
    rw [ha, hb, Phi_neg, Phi_neg]; linarith
  have hG1 : 0 ≤ n * ((1 - a) * mu x) - l * (s * ((1 / l - b) * mu (s * x))) := by
    have h1 : (1 - a) * mu x = haz x := by
      have : 1 - a = Phi x := by rw [ha, Phi_neg]; ring
      rw [this, mu_eq, mul_div_cancel₀ _ (Phi_pos x).ne']
    have h2 : (1 - b) * mu (s * x) = haz (s * x) := by
      have : 1 - b = Phi (s * x) := by rw [hb, Phi_neg]; ring
      rw [this, mu_eq, mul_div_cancel₀ _ (Phi_pos _).ne']
    have h3 : l * (1 / l - b) ≤ 1 - b := by
      have : l * (1 / l - b) = 1 - l * b := by field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_right hl.le (Phi_pos (-(s * x))).le
      linarith
    have h4 := haz_mul_le hs1.le hx
    have h5 := mul_le_mul_of_nonneg_right h3 (mu_pos (s * x)).le
    rw [h2] at h5
    have h6 := mul_le_mul_of_nonneg_left (h5.trans h4) (by linarith : 0 ≤ s)
    rw [h1, ← hsn]
    linarith
  have hG0 : 0 ≤ n * ((b + W0 - a) * mu x) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (mu_pos x).le)
  have e1 : (1 : ℝ) - a = 1 / l + W0 - a := by rw [hW]; ring
  rw [e1] at hG1
  rcases hp1.eq_or_lt with h | h
  · rw [h]; exact hG1
  · have hbl : 0 < 1 / l - b := by linarith
    refine (mul_nonneg_iff_of_pos_left hbl).1 ?_
    have h7 := mul_nonneg (sub_nonneg.2 hp1) hG0
    have h8 := mul_nonneg (sub_nonneg.2 hp) hG1
    have : (1 / l - b) * (n * ((p + W0 - a) * mu x) - l * (s * ((p - b) * mu (s * x)))) =
        (1 / l - p) * (n * ((b + W0 - a) * mu x)) +
          (p - b) * (n * ((1 / l + W0 - a) * mu x) - l * (s * ((1 / l - b) * mu (s * x)))) := by ring
    rw [this]
    linarith

/-- Lemma 3 of the written proof for `y = √n v > 0`, with `l` in place of `λ_0` and `1 - 1/l` in place of `D_0`. -/
theorem kl_undershoot {n l p v : ℝ} (hn : 1 < n) (hl : 1 < l) (hln : l ≤ n) (hv : 0 < v)
    (hd : ∀ z, Phi z - Phi (z / Real.sqrt n) ≤ 1 - 1 / l) (hp : Phi (-(Real.sqrt n * v)) ≤ p) (hp1 : p ≤ 1 / l) :
    l * kl p (Phi (-(Real.sqrt n * v))) ≤ n * kl (p + (1 - 1 / l)) (Phi (-v)) := by
  set s := Real.sqrt n with hs
  have hs1 : 1 < s := Real.lt_sqrt_of_sq_lt (by linarith)
  have hp0 : 0 < p := (Phi_pos _).trans_le hp
  have hl0 : 0 < l := by linarith
  have hl1 : 1 / l < 1 := (div_lt_one hl0).2 hl
  have hmem : p + (1 - 1 / l) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hder : ∀ x, HasDerivAt (fun x => n * kl (p + (1 - 1 / l)) (Phi (-x)) - l * kl p (Phi (-(s * x))))
      (n * ((p + (1 - 1 / l) - Phi (-x)) * mu x) - l * (s * ((p - Phi (-(s * x))) * mu (s * x)))) x := fun x => by
    have h1 := hasDerivAt_kl_neg (p + (1 - 1 / l)) (s := 1) x
    simp only [one_mul] at h1
    exact (h1.const_mul n).sub ((hasDerivAt_kl_neg p x).const_mul l)
  -- a starting point where the function is nonnegative
  obtain ⟨v0, h0, h0v, hpv, hF⟩ : ∃ v0, 0 ≤ v0 ∧ v0 ≤ v ∧ Phi (-(s * v0)) ≤ p ∧
      0 ≤ n * kl (p + (1 - 1 / l)) (Phi (-v0)) - l * kl p (Phi (-(s * v0))) := by
    rcases le_total (1 / 2) p with h | h
    · refine ⟨0, le_rfl, hv.le, by simpa [Phi_zero] using h, ?_⟩
      have h1 := kl_mono (a := 1 / 2) (p := p) (p' := p + (1 - 1 / l)) (by norm_num) h (by linarith) (by linarith)
      have h2 := kl_nonneg (p := p) (a := 1 / 2) ⟨hp0.le, by linarith⟩ ⟨by norm_num, by norm_num⟩
      simp only [mul_zero, neg_zero, Phi_zero]
      nlinarith
    · have hc : ContinuousOn (fun x => Phi (-(s * x))) (Icc 0 v) := by
        have := continuous_Phi
        fun_prop
      obtain ⟨v0, hv0, h1⟩ := intermediate_value_Icc' hv.le hc
        (⟨hp, by simpa [Phi_zero] using h⟩ : p ∈ Icc (Phi (-(s * v))) (Phi (-(s * 0))))
      refine ⟨v0, hv0.1, hv0.2, h1.le, ?_⟩
      dsimp only at h1
      rw [h1, kl_self, mul_zero, sub_zero]
      exact mul_nonneg (by linarith) (kl_nonneg hmem (Phi_mem _))
  have hm : MonotoneOn (fun x => n * kl (p + (1 - 1 / l)) (Phi (-x)) - l * kl p (Phi (-(s * x)))) (Icc v0 v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc v0 v) (fun x _ => (hder x).continuousAt.continuousWithinAt)
      (fun x _ => (hder x).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    rw [(hder x).deriv]
    refine undershoot_slope hn hl (h0.trans_lt hx.1) hd (le_trans (Phi_strictMono.monotone ?_) hpv) hp1
    have := mul_le_mul_of_nonneg_left hx.1.le (by linarith : 0 ≤ s)
    linarith
  have := hm (left_mem_Icc.2 h0v) (right_mem_Icc.2 h0v) h0v
  dsimp only at this
  linarith

/-- The upper bound of Lemma 4 of the written proof for `l ≤ n`. -/
theorem undershoot_le {n l : ℝ} (hn : 1 < n) (hl : 1 < l) (hln : l ≤ n)
    (hd : ∀ z, Phi z - Phi (z / Real.sqrt n) ≤ 1 - 1 / l) (z : ℝ) {R : ℝ} (hR : 0 < R) :
    P (z / Real.sqrt n) (l * R / n) - P z R ≤ 1 - 1 / l := by
  have hs1 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by linarith)
  have hs0 : 0 < Real.sqrt n := by linarith
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have hl1 : 1 / l < 1 := (div_lt_one hl0).2 hl
  have hq : 0 < l * R / n := by positivity
  rcases le_or_gt 0 z with hz | hz
  · have h1 : z / Real.sqrt n ≤ z := div_le_self hz hs1.le
    have h2 := (P_strictMono_left hq).monotone h1
    have h3 : l * R / n ≤ l * R := div_le_self (by positivity) hn.le
    have h4 := P_mono_right z hq h3
    have h5 := P_sub_le z hR (by nlinarith : R ≤ l * R)
    have h6 : R / (l * R) = 1 / l := by field_simp
    rw [h6] at h5
    linarith
  · set v := -(z / Real.sqrt n) with hv
    have hv0 : 0 < v := by rw [hv]; have := div_neg_of_neg_of_pos hz hs0; linarith
    have hy : z / Real.sqrt n = -v := by rw [hv]; ring
    have hzv : z = -(Real.sqrt n * v) := by rw [hv]; field_simp
    set q := l * R / n with hqd
    set t := tilt (-v) q with ht
    have ht1 := tilt_mem (-v) q
    have hJ := log_mix_tilt (-v) q
    rw [← ht] at hJ ht1
    have hRq : R = n / l * q := by rw [hqd]; field_simp
    have key : n / l * Real.log (mix (-v) q) - Real.log (mix z R) ≤ R * (1 - 1 / l) := by
      have hb := Phi_mem z
      rcases le_total (Phi z) (t - (1 - 1 / l)) with h | h
      · have h1 := log_mix_ge z R (p := t - (1 - 1 / l)) ⟨hb.1.le.trans h, by linarith [ht1.2]⟩
        have h2 := kl_undershoot (p := t - (1 - 1 / l)) hn hl hln hv0 hd (by rw [← hzv]; exact h)
          (by linarith [ht1.2])
        rw [← hzv, sub_add_cancel] at h2
        have h3 : kl (t - (1 - 1 / l)) (Phi z) ≤ n / l * kl t (Phi (-v)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hl0]; linarith
        rw [hJ, mul_sub, ← mul_assoc, ← hRq]
        linarith
      · have h1 := log_mix_ge z R (p := Phi z) ⟨hb.1.le, hb.2.le⟩
        rw [kl_self, sub_zero] at h1
        have h2 := mul_nonneg (div_pos hn0 hl0).le (kl_nonneg ⟨ht1.1.le, ht1.2.le⟩ (Phi_mem (-v)))
        have h3 := mul_le_mul_of_nonneg_left h hR.le
        rw [hJ, mul_sub, ← mul_assoc, ← hRq]
        linarith
    rw [← mul_P _ hq.ne', ← mul_P _ hR.ne', ← mul_assoc, ← hRq, ← mul_sub] at key
    rw [hy]
    exact le_of_mul_le_mul_left key hR

theorem log_sqrt_two_pi_nonneg : 0 ≤ Real.log (Real.sqrt (2 * Real.pi)) := by
  refine Real.log_nonneg (Real.one_le_sqrt.2 ?_)
  linarith [Real.pi_gt_three]

theorem log_phi (x : ℝ) : Real.log (phi x) = -(x ^ 2 / 2) - Real.log (Real.sqrt (2 * Real.pi)) := by
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [phi, Real.log_mul (inv_pos.2 hs).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_inv]; ring

theorem log_Phi_neg_ge {v : ℝ} (hv : 0 ≤ v) :
    -((v + 1) ^ 2 / 2) - Real.log (Real.sqrt (2 * Real.pi)) ≤ Real.log (Phi (-v)) := by
  rw [← log_phi]
  exact Real.log_le_log (phi_pos _) (phi_le_Phi_neg hv)

theorem log_Phi_neg_le {v : ℝ} (hv : 0 ≤ v) : Real.log (Phi (-v)) ≤ -(v ^ 2 / 2) := by
  have h := Phi_neg_le_exp hv
  have h1 : Phi (-v) ≤ Real.exp (-(v ^ 2 / 2)) := by linarith [Real.exp_pos (-(v ^ 2 / 2))]
  have := Real.log_le_log (Phi_pos _) h1
  rwa [Real.log_exp] at this

/-- The part of (1.4) of the written proof that Lemma 4 needs, for the first of its two differences: one pair `z, R`
for each tolerance `e > 0`, in place of a bound for all large `R`. -/
theorem exists_undershoot {n l : ℝ} (hn : 0 < n) (hl : 0 < l) {e : ℝ} (he : 0 < e) :
    ∃ z R : ℝ, 0 < R ∧ 1 - 1 / l - e < P (z / Real.sqrt n) (l * R / n) - P z R := by
  set c := Real.log (Real.sqrt (2 * Real.pi)) with hc
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hinv : Tendsto (fun v : ℝ => v⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun v : ℝ => 1 - ((1 + v⁻¹) ^ 2 / l + 2 * c / l * v⁻¹ ^ 2) - 2 / n * v⁻¹ ^ 2) atTop
      (𝓝 (1 - ((1 + 0) ^ 2 / l + 2 * c / l * 0 ^ 2) - 2 / n * 0 ^ 2)) :=
    (tendsto_const_nhds.sub ((((tendsto_const_nhds.add hinv).pow 2).div_const l).add
      ((hinv.pow 2).const_mul _))).sub ((hinv.pow 2).const_mul _)
  have h2 : (1 : ℝ) - 1 / l - e < 1 - ((1 + 0) ^ 2 / l + 2 * c / l * 0 ^ 2) - 2 / n * 0 ^ 2 := by
    norm_num; linarith
  obtain ⟨v, hv, hv1⟩ := ((h1.eventually (lt_mem_nhds h2)).and (eventually_ge_atTop 1)).exists
  have hv0 : 0 < v := by linarith
  refine ⟨-(Real.sqrt n * v), n * v ^ 2 / 2, by positivity, hv.trans_le ?_⟩
  have e1 : -(Real.sqrt n * v) / Real.sqrt n = -v := by field_simp
  have e2 : l * (n * v ^ 2 / 2) / n = l * v ^ 2 / 2 := by field_simp
  rw [e1, e2]
  have hq : 0 < l * v ^ 2 / 2 := by positivity
  have hR : 0 < n * v ^ 2 / 2 := by positivity
  have h3 : 1 - ((1 + v⁻¹) ^ 2 / l + 2 * c / l * v⁻¹ ^ 2) ≤ P (-v) (l * v ^ 2 / 2) := by
    rw [P_of_pos _ hq, le_div_iff₀ hq]
    have h4 : Real.exp (l * v ^ 2 / 2) * Phi (-v) ≤ mix (-v) (l * v ^ 2 / 2) := by
      rw [← mix_eq]; linarith [Phi_pos (- -v)]
    have h5 := Real.log_le_log (mul_pos (Real.exp_pos _) (Phi_pos _)) h4
    rw [Real.log_mul (Real.exp_pos _).ne' (Phi_pos _).ne', Real.log_exp] at h5
    have h6 := log_Phi_neg_ge hv0.le
    have h7 : (1 - ((1 + v⁻¹) ^ 2 / l + 2 * c / l * v⁻¹ ^ 2)) * (l * v ^ 2 / 2) =
        l * v ^ 2 / 2 - (v + 1) ^ 2 / 2 - c := by field_simp; ring
    rw [h7]; linarith
  have h8 : P (-(Real.sqrt n * v)) (n * v ^ 2 / 2) ≤ 2 / n * v⁻¹ ^ 2 := by
    have h9 := Phi_neg_le_exp (by positivity : 0 ≤ Real.sqrt n * v)
    have h10 : (Real.sqrt n * v) ^ 2 / 2 = n * v ^ 2 / 2 := by rw [mul_pow, Real.sq_sqrt hn.le]
    rw [h10] at h9
    have h11 : Real.exp (n * v ^ 2 / 2) * Real.exp (-(n * v ^ 2 / 2)) = 1 := by rw [← Real.exp_add]; simp
    have h12 := mul_le_mul_of_nonneg_left h9 (Real.exp_pos (n * v ^ 2 / 2)).le
    have h13 := Real.log_le_sub_one_of_pos (mix_pos (-(Real.sqrt n * v)) (n * v ^ 2 / 2))
    have h14 : mix (-(Real.sqrt n * v)) (n * v ^ 2 / 2) - 1 ≤ 1 := by
      rw [mix]; nlinarith [Phi_pos (-(Real.sqrt n * v))]
    rw [P_of_pos _ hR, div_le_iff₀ hR]
    have h15 : 2 / n * v⁻¹ ^ 2 * (n * v ^ 2 / 2) = 1 := by field_simp
    rw [h15]; linarith
  linarith

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
