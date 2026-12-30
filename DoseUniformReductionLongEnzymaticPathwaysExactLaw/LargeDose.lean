/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.LargeUpper

/-!
# Large doses

Lemma 9, Lemma 11 and Proposition B of the written proof, for every `Y` with `Obeys g S0 n Y` and a concave bounded
law `g` with `g''(0) < 0`, hence for the chain and for the pathway. For `0 < w ≤ wb` a smoothed minimum of the dose
and of the travelling linear profile `t g(w) - i w` is a subsolution, for the comparison law
`g(w) (1 - e^(-α u)) / (1 - e^(-α w))`, which lies below `g` on `[0, w]`.
For all `D` and `ε > 0`, all large doses `S0` and all large `m`, the
bound `min(S0, front g m' t) ≤ min(S0, front g m t) + ε S0` holds for `m' ≥ m - D √m` and `t ≥ 0`. Together these
facts place `Y t` within `ε S0` of `min(S0, front g m t)` for all large doses, all large `n`, all `m` close to `n` and
all times `t ≥ 0`.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The replacement of Lemma 9 of the written proof. The loss `log 2 / α` depends on the bound `wb` for `w` and on the
law. It does not grow with `t`, so the bound on `p² t'` in Lemma 11 is not needed. -/
theorem exists_lower {f : ℝ → ℝ} (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) (h2 : curv0 f < 0) {wb : ℝ} (hwb : 0 < wb) :
    ∃ α : ℝ, 0 < α ∧ ∀ (S0 : ℝ) (n : ℕ) (Y : ℝ → ℝ), Obeys f S0 n Y →
      ∀ w, 0 < w → w ≤ wb → ∀ t, 0 ≤ t → min S0 (t * f w - n * w) - Real.log 2 / α ≤ Y t := by
  obtain ⟨α, hα, hcmp⟩ := hf.exists_exp_le hc h2 hwb
  refine ⟨α, hα, fun S0 n Y hY w hw hwwb t ht => ?_⟩
  set g := f w with hg
  have hg0 : 0 ≤ g := hf.nonneg hw.le
  set e0 := Real.exp (-(α * S0)) with he0
  have he0p : 0 < e0 := Real.exp_pos _
  set x : ℕ → ℝ → ℝ := fun i t => Real.exp (-(α * (t * g - i * w))) with hx
  have hxp : ∀ i t, 0 < x i t := fun i t => Real.exp_pos _
  have hxs : ∀ i t, x (i + 1) t = Real.exp (α * w) * x i t := fun i t => by
    simp only [hx]; rw [← Real.exp_add]; congr 1; push_cast; ring
  have hew : 1 ≤ Real.exp (α * w) := Real.one_le_exp (by positivity)
  have hmono : ∀ i t, x i t ≤ x (i + 1) t := fun i t => by
    rw [hxs]; exact le_mul_of_one_le_left (hxp i t).le hew
  have hdx : ∀ i t, HasDerivAt (x i) (-(α * g) * x i t) t := fun i t => by
    have h : HasDerivAt (fun t : ℝ => -(α * (t * g - i * w))) (-(α * g)) t := by
      simpa using ((((hasDerivAt_id' t).mul_const g).sub_const (i * w)).const_mul α).fun_neg
    exact h.exp.congr_deriv (by simp only [hx]; ring)
  have hsum : ∀ i t, 0 < e0 + x i t := fun i t => add_pos he0p (hxp i t)
  set Z : ℕ → ℝ → ℝ := fun i t => -(α⁻¹ * Real.log (e0 + x i t)) with hZ
  set Z' : ℕ → ℝ → ℝ := fun i t => x i t / (e0 + x i t) * g with hZ'
  have hexpu : ∀ i t, Real.exp (-(α * (Z i t - Z (i + 1) t))) = (e0 + x i t) / (e0 + x (i + 1) t) := fun i t => by
    have : -(α * (Z i t - Z (i + 1) t)) = Real.log (e0 + x i t) - Real.log (e0 + x (i + 1) t) := by
      simp only [hZ]; field_simp; ring
    rw [this, Real.exp_sub, Real.exp_log (hsum _ _), Real.exp_log (hsum _ _)]
  have hu0 : ∀ i t, Z (i + 1) t ≤ Z i t := fun i t => by
    simp only [hZ]
    have := Real.log_le_log (hsum i t) (by linarith [hmono i t] : e0 + x i t ≤ e0 + x (i + 1) t)
    have := mul_le_mul_of_nonneg_left this (inv_pos.2 hα).le
    linarith
  have huw : ∀ i t, Z i t - Z (i + 1) t ≤ w := fun i t => by
    have h1 : e0 + x (i + 1) t ≤ Real.exp (α * w) * (e0 + x i t) := by
      rw [hxs, mul_add]; linarith [le_mul_of_one_le_left he0p.le hew]
    have h2 := Real.log_le_log (hsum (i + 1) t) h1
    rw [Real.log_mul (Real.exp_pos _).ne' (hsum i t).ne', Real.log_exp] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hα).le
    rw [mul_add, inv_mul_cancel_left₀ hα.ne'] at h3
    simp only [hZ]; linarith
  have hfrac : ∀ a b : ℝ, 0 < a → a ≤ b → a / (e0 + a) ≤ b / (e0 + b) := fun a b ha hab => by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have key := hY.sub Z Z' (fun i t _ => by
      have h := (((hdx i t).const_add e0).log (hsum i t).ne').const_mul α⁻¹ |>.fun_neg
      refine h.congr_deriv ?_
      simp only [hZ']
      have := (hsum i t).ne'
      field_simp)
    (fun t _ => by
      have h1 := Real.log_le_log he0p (by linarith [hxp 0 t] : e0 ≤ e0 + x 0 t)
      rw [he0, Real.log_exp, ← he0] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hα).le
      rw [mul_neg, inv_mul_cancel_left₀ hα.ne'] at h2
      simp only [hZ]; linarith)
    (fun i => by
      have h1 : 1 ≤ e0 + x i 0 := by
        have : 1 ≤ x i 0 := Real.one_le_exp (by
          have : 0 ≤ α * (i * w) := by positivity
          linarith)
        linarith
      have := mul_nonneg (inv_pos.2 hα).le (Real.log_nonneg h1)
      simp only [hZ]; linarith)
    (fun i t _ => hu0 i t)
    (fun i t _ => mul_le_mul_of_nonneg_right (hfrac _ _ (hxp i t) (hmono i t)) hg0)
    (fun i t _ => by
      refine le_trans (le_of_eq ?_) (hcmp w hw hwwb _ (sub_nonneg.2 (hu0 i t)) (huw i t))
      rw [hexpu]
      have h1 : 0 < 1 - Real.exp (-(α * w)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [mul_pos hα hw]))
      have h2 : x i t = Real.exp (-(α * w)) * x (i + 1) t := by
        rw [hxs, ← mul_assoc, ← Real.exp_add]; simp
      have h3 := (hsum (i + 1) t).ne'
      simp only [hZ']
      rw [h2]
      field_simp
      ring) t ht
  refine le_trans ?_ key
  set m := min S0 (t * g - n * w) with hm
  have h1 : e0 + x n t ≤ 2 * Real.exp (-(α * m)) := by
    have h2 : e0 ≤ Real.exp (-(α * m)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _) hα.le))
    have h3 : x n t ≤ Real.exp (-(α * m)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right _ _) hα.le))
    linarith
  have h2 := Real.log_le_log (hsum n t) h1
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hα).le
  rw [mul_add, mul_neg, inv_mul_cancel_left₀ hα.ne'] at h3
  simp only [hZ]
  rw [div_eq_inv_mul]; linarith

/-- For a bounded law and large `w`, the term of the front at `w` is at most slightly larger than the term at a fixed
`wb`. This is the case `w > w_b` in the proof of Lemma 11 of the written proof. -/
theorem exists_scale {f : ℝ → ℝ} (hf : IsLaw f) {V : ℝ} (hV : ∀ u, 0 ≤ u → f u ≤ V) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ wb w1 : ℝ, 0 < wb ∧ wb ≤ w1 ∧ ∀ t n n' w : ℝ, 0 ≤ t → 0 ≤ n → n ≤ 2 * n' → w1 < w → 0 ≤ t * f w - n' * w →
      (1 - 2 * ε) * (t * f w) ≤ t * f wb - n * wb := by
  obtain ⟨wb, hwb, hb⟩ : ∃ wb : ℝ, 0 < wb ∧ ∀ u, 0 ≤ u → (1 - ε) * f u ≤ f wb := by
    have hne : (f '' Ici 0).Nonempty := ⟨f 1, 1, mem_Ici.2 zero_le_one, rfl⟩
    have hbd : BddAbove (f '' Ici 0) := ⟨V, by rintro _ ⟨u, hu, rfl⟩; exact hV u hu⟩
    have h1 : 0 < f 1 := by
      have := hf.strictMonoOn (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
      rwa [hf.2.1] at this
    have h2 : f 1 ≤ sSup (f '' Ici 0) := le_csSup hbd ⟨1, mem_Ici.2 zero_le_one, rfl⟩
    have h3 : (1 - ε) * sSup (f '' Ici 0) < sSup (f '' Ici 0) := by nlinarith
    obtain ⟨_, ⟨w, hw, rfl⟩, h4⟩ := exists_lt_of_lt_csSup hne h3
    refine ⟨max w 1, by positivity, fun u hu => ?_⟩
    have h5 := mul_le_mul_of_nonneg_left (le_csSup hbd ⟨u, hu, rfl⟩) (sub_nonneg.2 hε1)
    have h6 := hf.strictMonoOn.monotoneOn hw (mem_Ici.2 (le_trans hw (le_max_left w 1))) (le_max_left w 1)
    linarith
  have hw1 : wb ≤ 2 * wb / ε := by rw [le_div_iff₀ hε]; nlinarith
  refine ⟨wb, 2 * wb / ε, hwb, hw1, fun t n n' w ht hn hnn hw h => ?_⟩
  rw [div_lt_iff₀ hε] at hw
  have hw0 : 0 ≤ w := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left (hb w hw0) ht
  have hn' : 0 ≤ n' := by linarith
  have h2 : n * wb ≤ ε * (n' * w) := by
    have h3 := mul_le_mul_of_nonneg_right hnn hwb.le
    have h4 := mul_le_mul_of_nonneg_left hw.le hn'
    linarith
  have h3 := mul_le_mul_of_nonneg_left (sub_nonneg.1 h) hε.le
  linarith

/-- The case `w ≤ w_1` of Lemma 11 of the written proof, for `s = min(S0, t f(w) - m' w)`, the term of the front
at `m'` cut at the dose. If `s > 0`, the point `w` is halved as long as the term stays at least `s`. The chord bound gives
`t v² = O(S0)` for the last such point `v`. -/
theorem exists_perturb_bounded {f : ℝ → ℝ} (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) (h2 : curv0 f < 0) {V : ℝ}
    (hV : ∀ u, 0 ≤ u → f u ≤ V) {w1 D ε : ℝ} (hw1 : 0 < w1) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧
    ∀ S0 m m' t w : ℝ, K ≤ S0 → 0 ≤ m → m ≤ 2 * m' → m - D * Real.sqrt m ≤ m' → 0 ≤ t → 0 < w → w ≤ w1 →
      min S0 (t * f w - m' * w) ≤ front f m t + ε * S0 := by
  obtain ⟨ν, hν, hdef⟩ := hf.exists_defect hc h2 hw1
  have hs0 := hf.slope0_pos
  refine ⟨max 1 (4 * slope0 f * D ^ 2 / (ν * ε ^ 2)), by positivity, fun S0 m m' t w hS hm hmm hmD ht hw hww => ?_⟩
  have hS1 : 0 < S0 := one_pos.trans_le ((le_max_left _ _).trans hS)
  have hm' : 0 ≤ m' := by linarith
  have hF := front_nonneg hV hf.2.1 hm ht
  set s := min S0 (t * f w - m' * w) with hs
  rcases le_or_gt s 0 with h0 | h0
  · have : 0 ≤ ε * S0 := by positivity
    linarith
  -- halve `w` as long as the term stays above `s`
  have hlim : Tendsto (fun j : ℕ => t * (slope0 f * w) * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul
      (t * (slope0 f * w))
  have hex : ∃ j : ℕ, t * f (w * (1 / 2) ^ j) - m' * (w * (1 / 2) ^ j) < s := by
    obtain ⟨j, hj⟩ := (hlim.eventually_lt_const h0).exists
    refine ⟨j, lt_of_le_of_lt ?_ hj⟩
    have hp : 0 ≤ w * (1 / 2 : ℝ) ^ j := by positivity
    have h3 := mul_le_mul_of_nonneg_left (hf.le_slope_mul hc hp) ht
    have h4 := mul_nonneg hm' hp
    linarith
  classical
  obtain ⟨j, hj, hjm⟩ : ∃ j : ℕ, t * f (w * (1 / 2) ^ (j + 1)) - m' * (w * (1 / 2) ^ (j + 1)) < s ∧
      s ≤ t * f (w * (1 / 2) ^ j) - m' * (w * (1 / 2) ^ j) := by
    have h3 := Nat.find_spec hex
    have h4 : Nat.find hex ≠ 0 := fun h => by
      rw [h, pow_zero, mul_one] at h3
      exact absurd h3 (not_lt.2 (min_le_right _ _))
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h4
    refine ⟨j, by rw [hj] at h3; exact h3, not_lt.1 (Nat.find_min hex (by omega))⟩
  set v := w * (1 / 2 : ℝ) ^ j with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ w1 := (mul_le_of_le_one_right hw.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hww
  have e : w * (1 / 2 : ℝ) ^ (j + 1) = v / 2 := by rw [hv, pow_succ]; ring
  rw [e] at hj
  have h3 := mul_le_mul_of_nonneg_left (hdef v hv0 hv1 (v / 2) (by positivity) (by linarith)) ht
  have e2 : v / 2 / v = 1 / 2 := by field_simp
  rw [e2] at h3
  have h4 : t * v ^ 2 * ν ≤ 2 * S0 := by
    have := min_le_left S0 (t * f w - m' * w)
    linarith
  -- the loss `D √m v`
  have h5 : m * v ^ 2 ≤ 2 * slope0 f * (t * v ^ 2) := by
    have h6 := mul_le_mul_of_nonneg_left (hf.le_slope_mul hc hv0.le) ht
    have h7 : m' * v ≤ t * (slope0 f * v) := by linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hv0.le
    have h9 := mul_le_mul_of_nonneg_right hmm (sq_nonneg v)
    linarith
  have h6 : D * Real.sqrt m * v ≤ ε * S0 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have h7 : (D * Real.sqrt m * v) ^ 2 = D ^ 2 * (m * v ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hm]; ring
    have h8 := (le_max_right _ _).trans hS
    rw [div_le_iff₀ (by positivity)] at h8
    have h9 : ν * (D ^ 2 * (m * v ^ 2)) ≤ ν * (ε * S0) ^ 2 := by
      have a1 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hν.le (sq_nonneg D))
      have a2 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * slope0 f * D ^ 2)
      have a3 := mul_le_mul_of_nonneg_right h8 hS1.le
      linarith
    rw [h7]; exact le_of_mul_le_mul_left h9 hν
  have h7 := le_front hV hm ht hv0.le
  have h8 := mul_le_mul_of_nonneg_right hmD hv0.le
  linarith

/-- The last statement of Proposition B of the written proof, in one direction: for large `m` and `S0`, lowering the
stage number `m` by at most `D √m` raises `min(S0, front f m t)` by at most `ε S0`. -/
theorem exists_perturb {f : ℝ → ℝ} (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) (h2 : curv0 f < 0) {V : ℝ}
    (hV : ∀ u, 0 ≤ u → f u ≤ V) {D ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧
    ∀ S0 m m' t : ℝ, K ≤ S0 → K ≤ m → m - D * Real.sqrt m ≤ m' → 0 ≤ t →
      min S0 (front f m' t) ≤ min S0 (front f m t) + ε * S0 := by
  set e := min (ε / 2) (1 / 2) with he
  have he0 : 0 < e := by positivity
  obtain ⟨wb, w1, hwb, hw1, hsc⟩ := exists_scale hf hV he0 ((min_le_right _ _).trans (by norm_num))
  obtain ⟨K, hK, hp⟩ := exists_perturb_bounded hf hc h2 hV (hwb.trans_le hw1) hε
  refine ⟨max K (4 * D ^ 2), lt_max_of_lt_left hK, fun S0 m m' t hS hm hmD ht => ?_⟩
  have hS0 : 0 < S0 := hK.trans_le ((le_max_left _ _).trans hS)
  have hm0 : 0 < m := hK.trans_le ((le_max_left _ _).trans hm)
  have hmm : m ≤ 2 * m' := by
    have h3 : 2 * D ≤ Real.sqrt m := Real.le_sqrt_of_sq_le (by linarith [(le_max_right K _).trans hm])
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg m)
    rw [Real.mul_self_sqrt hm0.le] at h4
    linarith
  have hF := front_nonneg hV hf.2.1 hm0.le ht
  have hεS : 0 ≤ ε * S0 := by positivity
  refine le_trans ?_ (min_add_add_right S0 _ _).le
  refine le_min ((min_le_left _ _).trans (by linarith)) (min_front_le fun w hw => ?_)
  rcases hw.eq_or_lt with rfl | hw
  · rw [hf.2.1, mul_zero, mul_zero, sub_zero]
    exact (min_le_right _ _).trans (by positivity)
  rcases le_or_gt w w1 with h | h
  · exact hp S0 m m' t w ((le_max_left _ _).trans hS) hm0.le hmm hmD ht hw h
  rcases le_or_gt (t * f w - m' * w) 0 with h0 | h0
  · exact ((min_le_right _ _).trans h0).trans (by positivity)
  have h3 := hsc t m m' w ht hm0.le hmm h h0.le
  have h4 := le_front hV hm0.le ht hwb.le
  have h5 : min S0 (t * f w - m' * w) ≤ t * f w := (min_le_right _ _).trans (by
    have : 0 ≤ m' * w := mul_nonneg (by linarith) hw.le
    linarith)
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)] : 0 ≤ 1 - 2 * e)
  have h7 := mul_le_mul_of_nonneg_left (min_le_left S0 (t * f w - m' * w)) he0.le
  have h8 := mul_le_mul_of_nonneg_right (min_le_left (ε / 2) (1 / 2 : ℝ)) hS0.le
  linarith

/-- The lower bound in Proposition B of the written proof. -/
theorem exists_lower_front {f : ℝ → ℝ} (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) (h2 : curv0 f < 0) {V : ℝ}
    (hV : ∀ u, 0 ≤ u → f u ≤ V) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ S0, K ≤ S0 → ∀ (n : ℕ) (Y : ℝ → ℝ),
    Obeys f S0 n Y → ∀ t, 0 ≤ t → min S0 (front f n t) - ε * S0 ≤ Y t := by
  set e := min (ε / 4) (1 / 2) with he
  have he0 : 0 < e := by positivity
  obtain ⟨wb, w1, hwb, hw1, hsc⟩ := exists_scale hf hV he0 ((min_le_right _ _).trans (by norm_num))
  obtain ⟨α, hα, hlow⟩ := exists_lower hf hc h2 (hwb.trans_le hw1)
  have hl2 := Real.log_pos one_lt_two
  refine ⟨2 * Real.log 2 / (α * ε), by positivity, fun S0 hS n Y hY t ht => ?_⟩
  have hS0 : 0 < S0 := lt_of_lt_of_le (by positivity) hS
  have hlog : Real.log 2 / α ≤ ε / 2 * S0 := by
    rw [div_le_iff₀ (by positivity)] at hS
    rw [div_le_iff₀ hα]; linarith
  have hεS : 0 < ε * S0 := by positivity
  have hY0 := hY.nonneg t ht
  rw [sub_le_iff_le_add]
  refine min_front_le fun w hw => ?_
  rcases hw.eq_or_lt with rfl | hw
  · rw [hf.2.1, mul_zero, mul_zero, sub_zero]
    exact (min_le_right _ _).trans (by positivity)
  rcases le_or_gt w w1 with h | h
  · linarith [hlow S0 n Y hY w hw h t ht]
  rcases le_or_gt (t * f w - n * w) 0 with h0 | h0
  · exact ((min_le_right _ _).trans h0).trans (by positivity)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h3 := hsc t n n w ht hn (by linarith) h h0.le
  have h4 := hlow S0 n Y hY wb hwb hw1 t ht
  have h5 : min S0 (t * f w - n * w) ≤ t * f w := (min_le_right _ _).trans (by linarith [mul_nonneg hn hw.le])
  have he1 : 0 ≤ 1 - 2 * e := by linarith [min_le_right (ε / 4) (1 / 2 : ℝ)]
  have h6 := mul_le_mul_of_nonneg_left h5 he1
  have h7 := mul_le_mul_of_nonneg_left (min_le_left S0 (t * f w - n * w)) he0.le
  have h8 := mul_le_mul_of_nonneg_right (min_le_left (ε / 4) (1 / 2 : ℝ)) hS0.le
  have h9 : (1 - 2 * e) * min S0 (t * f w - n * w) ≤ min S0 (t * f wb - n * wb) := by
    refine le_min ?_ (h6.trans h3)
    have a1 := mul_le_mul_of_nonneg_left (min_le_left S0 (t * f w - n * w)) he1
    have a2 := mul_pos he0 hS0
    linarith
  linarith

/-- Proposition B of the written proof, for every real stage number `m` within `D √n` of `n`. -/
theorem exists_large {f : ℝ → ℝ} (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) (h2 : curv0 f < 0) {V : ℝ}
    (hV : ∀ u, 0 ≤ u → f u ≤ V) {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧
    ∀ S0, K ≤ S0 → ∀ n : ℕ, K ≤ n → ∀ m : ℝ, |m - n| ≤ D * Real.sqrt n → ∀ Y : ℝ → ℝ, Obeys f S0 n Y →
      ∀ t, 0 ≤ t → |Y t - min S0 (front f m t)| ≤ ε * S0 := by
  obtain ⟨D', hD', hDe⟩ : ∃ D' : ℝ, 0 < D' ∧ Real.exp (-(D' ^ 2 / 2)) ≤ ε / 2 := by
    have h1 : Tendsto (fun D : ℝ => Real.exp (-(D ^ 2 / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)
    obtain ⟨D, h2, h3⟩ := ((eventually_gt_atTop (0 : ℝ)).and (h1.eventually_le_const (half_pos hε))).exists
    exact ⟨D, h2, h3⟩
  obtain ⟨K1, hK1, p1⟩ := exists_perturb hf hc h2 hV (D := 2 * (D + D')) (half_pos hε)
  obtain ⟨K2, hK2, p2⟩ := exists_perturb hf hc h2 hV (D := D) (half_pos hε)
  obtain ⟨K3, hK3, p3⟩ := exists_lower_front hf hc h2 hV (half_pos hε)
  refine ⟨2 * K1 + K2 + K3 + (2 * (D + D')) ^ 2, by positivity, fun S0 hS n hn m hm Y hY t ht => ?_⟩
  have hDD : 0 ≤ (2 * (D + D')) ^ 2 := sq_nonneg _
  have hS0 : 0 < S0 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hs2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hsD : 2 * (D + D') ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨hm1, hm2⟩ := abs_le.1 hm
  have hmn : (n : ℝ) ≤ 2 * m := by nlinarith
  have hm0 : 0 < m := by linarith
  have hsm : Real.sqrt n ≤ 2 * Real.sqrt m := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hm0.le]; linarith
  rw [abs_le]
  constructor
  · have h3 := p2 S0 n m t (by linarith) (by linarith) (by linarith) ht
    have h4 := p3 S0 (by linarith) n Y hY t ht
    linarith
  · have h3 := hY.le_front hS0.le hf.2.1 hV hD'.le (by linarith) ht
    have h4 := p1 S0 m (n - D' * Real.sqrt n) t (by linarith) (by linarith) (by nlinarith) ht
    have h5 : Y t ≤ min S0 (front f (n - D' * Real.sqrt n) t) + S0 * Real.exp (-(D' ^ 2 / 2)) := by
      refine le_trans (le_min ?_ h3) (min_add_add_right S0 _ _).le
      have := mul_pos hS0 (Real.exp_pos (-(D' ^ 2 / 2)))
      linarith [hY.le_dose t ht]
    have h6 := mul_le_mul_of_nonneg_left hDe hS0.le
    linarith

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
