/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Density
public import Mathlib.Analysis.Calculus.LHopital

/-!
# Relative entropy, tilting, and the dependence of `P` on both arguments

For `0 ≤ p ≤ 1` and `0 < a < 1`, `kl p a` is the relative entropy of the Bernoulli laws with means `p` and `a`. The
identity `log_mix_eq` is the Gibbs variational formula in the proof of Lemma 4 of the written proof, at its maximiser. The
strict monotonicity of `P(z, ·)` on the whole real line follows from it. The file also has the partial derivatives of `P`
for `q > 0`, and the behaviour of `P(z, q)` as `q → 0` from the right.
-/

@[expose] public section

open Filter Topology Set

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The number `p log(p/a) + (1 - p) log((1 - p)/(1 - a))`, with `0 log 0 = 0`. For `0 ≤ p ≤ 1` and `0 < a < 1` it is
the relative entropy of the Bernoulli laws with means `p` and `a`. -/
noncomputable def kl (p a : ℝ) : ℝ := p * Real.log (p / a) + (1 - p) * Real.log ((1 - p) / (1 - a))

theorem sub_le_mul_log {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a) : p - a ≤ p * Real.log (p / a) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [ha.le]
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hp ha)
    have h2 := mul_le_mul_of_nonneg_left h1 hp.le
    have h3 : p * (1 - (p / a)⁻¹) = p - a := by field_simp
    linarith

theorem sub_lt_mul_log {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (h : p ≠ a) : p - a < p * Real.log (p / a) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [ha]
  · have h0 : a / p ≠ 1 := fun h' => h (by rw [div_eq_one_iff_eq hp.ne'] at h'; exact h'.symm)
    have h1 := Real.log_lt_sub_one_of_pos (div_pos ha hp) h0
    have h2 := mul_lt_mul_of_pos_left h1 hp
    have h3 : p * (a / p - 1) = a - p := by field_simp
    have h4 : Real.log (a / p) = -Real.log (p / a) := by rw [← Real.log_inv, inv_div]
    rw [h3, h4] at h2
    linarith

theorem kl_nonneg {p a : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) 1) : 0 ≤ kl p a := by
  have h1 := sub_le_mul_log hp.1 ha.1
  have h2 := sub_le_mul_log (sub_nonneg.2 hp.2) (sub_pos.2 ha.2)
  rw [kl]; linarith

theorem kl_pos {p a : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) 1) (h : p ≠ a) : 0 < kl p a := by
  have h1 := sub_lt_mul_log hp.1 ha.1 h
  have h2 := sub_le_mul_log (sub_nonneg.2 hp.2) (sub_pos.2 ha.2)
  rw [kl]; linarith

theorem kl_self (a : ℝ) : kl a a = 0 := by
  rw [kl]
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · rcases eq_or_ne (1 - a) 0 with h' | h'
    · simp [h', div_self h]
    · simp [div_self h, div_self h']

/-- The part of `kl p a` that depends on `p` alone, separated from the rest. -/
theorem kl_eq {p a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    kl p a = (p * Real.log p + (1 - p) * Real.log (1 - p)) - p * Real.log a - (1 - p) * Real.log (1 - a) := by
  have h1 : p * Real.log (p / a) = p * Real.log p - p * Real.log a := by
    rcases eq_or_ne p 0 with rfl | h
    · simp
    · rw [Real.log_div h ha.1.ne']; ring
  have h2 : (1 - p) * Real.log ((1 - p) / (1 - a)) = (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - a) := by
    rcases eq_or_ne (1 - p) 0 with h | h
    · simp [h]
    · rw [Real.log_div h (sub_pos.2 ha.2).ne']; ring
  rw [kl, h1, h2]; ring

theorem Phi_mem (z : ℝ) : Phi z ∈ Ioo (0 : ℝ) 1 := ⟨Phi_pos z, Phi_lt_one z⟩

/-! ## Tilting -/

/-- The tilted mean `p(z, q) = e^q Φ(z) / (Φ(-z) + e^q Φ(z))`. -/
noncomputable def tilt (z q : ℝ) : ℝ := Real.exp q * Phi z / mix z q

theorem one_sub_tilt (z q : ℝ) : 1 - tilt z q = Phi (-z) / mix z q := by
  have h := (mix_pos z q).ne'
  rw [tilt, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h, ← mix_eq]; ring

theorem tilt_mem (z q : ℝ) : tilt z q ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨div_pos (mul_pos (Real.exp_pos q) (Phi_pos z)) (mix_pos z q), ?_⟩
  have := div_pos (Phi_pos (-z)) (mix_pos z q)
  rw [← one_sub_tilt] at this
  linarith

theorem tilt_sub (z q : ℝ) : tilt z q - Phi z = Phi z * Phi (-z) * (Real.exp q - 1) / mix z q := by
  have h := (mix_pos z q).ne'
  rw [eq_div_iff h, sub_mul, tilt, div_mul_cancel₀ _ h, mix, Phi_neg]; ring

theorem Phi_lt_tilt (z : ℝ) {q : ℝ} (hq : 0 < q) : Phi z < tilt z q := by
  have h1 : 1 < Real.exp q := Real.one_lt_exp_iff.2 hq
  have := div_pos (mul_pos (mul_pos (Phi_pos z) (Phi_pos (-z))) (sub_pos.2 h1)) (mix_pos z q)
  rw [← tilt_sub] at this
  linarith

/-- The Gibbs variational formula of Part I of the written proof, as an identity: `kl p (tilt z q)` is the loss when
`p` is not the tilted mean. -/
theorem log_mix_eq (z q p : ℝ) :
    Real.log (mix z q) = q * p - kl p (Phi z) + kl p (tilt z q) := by
  have hm := mix_pos z q
  have hb := Phi_pos z
  have hb' := Phi_pos (-z)
  rw [kl_eq (Phi_mem z), kl_eq (tilt_mem z q), one_sub_tilt, tilt, Real.log_div (by positivity) hm.ne',
    Real.log_mul (Real.exp_pos q).ne' hb.ne', Real.log_exp, Real.log_div hb'.ne' hm.ne', Phi_neg]
  ring

theorem log_mix_ge (z q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : q * p - kl p (Phi z) ≤ Real.log (mix z q) := by
  rw [log_mix_eq z q p]
  linarith [kl_nonneg hp (tilt_mem z q)]

theorem log_mix_tilt (z q : ℝ) : Real.log (mix z q) = q * tilt z q - kl (tilt z q) (Phi z) := by
  rw [log_mix_eq z q (tilt z q), kl_self, add_zero]

theorem P_eq (z : ℝ) {q : ℝ} (hq : q ≠ 0) : P z q = Real.log (mix z q) / q := by
  rw [P, ite_eq_right hq, mix_eq]; ring

theorem mul_P (z : ℝ) {q : ℝ} (hq : q ≠ 0) : q * P z q = Real.log (mix z q) := by
  rw [P_eq z hq, mul_div_cancel₀ _ hq]

theorem P_zero_right (z : ℝ) : P z 0 = Phi z := by rw [P, ite_eq_left rfl]

/-- The reflection `P(z, -q) = 1 - P(-z, q)`. -/
theorem P_neg (z q : ℝ) : P z (-q) = 1 - P (-z) q := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [neg_zero, P_zero_right, P_zero_right, Phi_neg]; ring
  · have h1 : mix z (-q) = Real.exp (-q) * mix (-z) q := by
      have : Real.exp (-q) * Real.exp q = 1 := by rw [← Real.exp_add]; simp
      rw [← mix_eq, ← mix_eq, neg_neg]
      linear_combination -Phi (-z) * this
    rw [P_eq _ (neg_ne_zero.2 hq), P_eq _ hq, h1, Real.log_mul (Real.exp_pos _).ne' (mix_pos _ _).ne', Real.log_exp]
    field_simp; ring

theorem Phi_lt_P (z : ℝ) {q : ℝ} (hq : 0 < q) : Phi z < P z q := by
  have h := log_mix_eq z q (Phi z)
  rw [kl_self, sub_zero] at h
  have h1 := kl_pos ⟨(Phi_pos z).le, (Phi_lt_one z).le⟩ (tilt_mem z q) (Phi_lt_tilt z hq).ne
  rw [P_eq z hq.ne', lt_div_iff₀ hq]
  linarith

theorem P_strictMono_of_pos (z : ℝ) {q q' : ℝ} (hq : 0 < q) (h : q < q') : P z q < P z q' := by
  have hq' := hq.trans h
  have ht := tilt_mem z q
  have h1 := log_mix_ge z q' ⟨ht.1.le, ht.2.le⟩
  have h2 := log_mix_tilt z q
  have h3 := kl_pos ⟨ht.1.le, ht.2.le⟩ (Phi_mem z) (Phi_lt_tilt z hq).ne'
  have h4 : P z q = tilt z q - kl (tilt z q) (Phi z) / q := by
    rw [P_eq z hq.ne', h2]; field_simp
  have h5 : tilt z q - kl (tilt z q) (Phi z) / q' ≤ P z q' := by
    rw [P_eq z hq'.ne', le_div_iff₀ hq', sub_mul, div_mul_cancel₀ _ hq'.ne']
    linarith
  have h6 := div_lt_div_of_pos_left h3 hq h
  linarith

/-- The strict monotonicity of `P` in its second argument, stated at the start of the written proof. -/
theorem P_strictMono_right (z : ℝ) : StrictMono (P z) := by
  have hpos : ∀ z q, 0 < q → Phi z < P z q := fun z q hq => Phi_lt_P z hq
  have hneg : ∀ z q, q < 0 → P z q < Phi z := fun z q hq => by
    have h := hpos (-z) (-q) (neg_pos.2 hq)
    have h1 := P_neg z (-q)
    rw [neg_neg] at h1
    rw [h1]
    rw [Phi_neg] at h
    linarith
  intro q q' h
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rcases lt_trichotomy q' 0 with hq' | rfl | hq'
    · have h1 := P_neg z (-q)
      have h2 := P_neg z (-q')
      rw [neg_neg] at h1 h2
      have := P_strictMono_of_pos (-z) (neg_pos.2 hq') (neg_lt_neg h)
      rw [h1, h2]; linarith
    · rw [P_zero_right]; exact hneg z q hq
    · exact (hneg z q hq).trans (hpos z q' hq')
  · rw [P_zero_right]; exact hpos z q' h
  · exact P_strictMono_of_pos z hq h

theorem P_lt_one (z q : ℝ) : P z q < 1 :=
  (P_strictMono_right z (by have := le_max_left q 0; linarith : q < max q 0 + 1)).trans_le
    (P_le_one z (by have := le_max_right q 0; linarith))

theorem P_pos' (z q : ℝ) : 0 < P z q := by
  have h := P_neg z (-q)
  rw [neg_neg] at h
  rw [h]
  linarith [P_lt_one (-z) (-q)]

theorem P_strictMono_left' (q : ℝ) : StrictMono fun z => P z q := by
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · intro a b hab
    have h1 := P_neg a (-q)
    have h2 := P_neg b (-q)
    rw [neg_neg] at h1 h2
    have := P_strictMono_left (neg_pos.2 hq) (neg_lt_neg hab)
    dsimp only at this ⊢
    rw [h1, h2]; linarith
  · simp only [P_zero_right]; exact Phi_strictMono
  · exact P_strictMono_left hq

/-! ## Derivatives for `q > 0` -/

theorem hasDerivAt_mix (z q : ℝ) {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hz : f t = z) (hq : g t = q) :
    HasDerivAt (fun s => mix (f s) (g s)) ((Real.exp q - 1) * phi z * f' + Real.exp q * Phi z * g') t := by
  subst hz hq
  have h1 := (hg.exp.sub_const 1).mul ((hasDerivAt_Phi (f t)).comp t hf)
  refine (h1.const_add 1).congr_deriv ?_
  simp only [Function.comp]; ring

/-- Both partial derivatives of `P` at `q > 0`, along a curve. They serve the proof that `W` increases. -/
theorem hasDerivAt_P (z : ℝ) {q : ℝ} (hq : 0 < q) {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hz : f t = z) (hq' : g t = q) :
    HasDerivAt (fun s => P (f s) (g s))
      (mu z * (tilt z q - Phi z) / q * f' + kl (tilt z q) (Phi z) / q ^ 2 * g') t := by
  have hm := mix_pos z q
  have h0 : HasDerivAt (fun s => Real.log (mix (f s) (g s)) / g s)
      ((((Real.exp q - 1) * phi z * f' + Real.exp q * Phi z * g') / mix z q * q -
        Real.log (mix z q) * g') / q ^ 2) t := by
    have h1 := (hasDerivAt_mix z q hf hg hz hq').log (by rw [hz, hq']; exact hm.ne')
    have h2 := h1.div hg (by rw [hq']; exact hq.ne')
    rw [hz, hq'] at h2
    exact h2
  have h1 : (fun s => P (f s) (g s)) =ᶠ[𝓝 t] fun s => Real.log (mix (f s) (g s)) / g s := by
    have : ∀ᶠ s in 𝓝 t, 0 < g s := hg.continuousAt.eventually_mem (Ioi_mem_nhds (by rw [hq']; exact hq))
    filter_upwards [this] with s hs using P_of_pos _ hs
  refine (h0.congr_of_eventuallyEq h1).congr_deriv ?_
  rw [log_mix_tilt, tilt_sub, mu]
  have e : kl (tilt z q) (Phi z) = kl (tilt z q) (Phi z) := rfl
  generalize kl (tilt z q) (Phi z) = K at *
  have hb := (Phi_pos z).ne'
  have hb' := (Phi_pos (-z)).ne'
  rw [tilt]
  field_simp
  ring

theorem continuousAt_P (z : ℝ) {q : ℝ} (hq : 0 < q) : ContinuousAt (fun x : ℝ × ℝ => P x.1 x.2) (z, q) := by
  have h1 : (fun x : ℝ × ℝ => P x.1 x.2) =ᶠ[𝓝 (z, q)] fun x => Real.log (mix x.1 x.2) / x.2 := by
    have : ∀ᶠ x : ℝ × ℝ in 𝓝 (z, q), 0 < x.2 := continuousAt_snd.eventually_mem (Ioi_mem_nhds hq)
    filter_upwards [this] with x hx using P_of_pos _ hx
  refine ContinuousAt.congr ?_ h1.symm
  have h2 : Continuous fun x : ℝ × ℝ => mix x.1 x.2 := by
    unfold mix
    exact continuous_const.add (((Real.continuous_exp.comp continuous_snd).sub continuous_const).mul
      (continuous_Phi.comp continuous_fst))
  exact (h2.continuousAt.log (mix_pos z q).ne').div continuousAt_snd hq.ne'

/-! ## Small `q` -/

/-- The bound on `P(z, q) - Φ(z)` for small `q > 0` that takes the place of `q / 8` in the written proof. -/
theorem P_le_add (z : ℝ) {q : ℝ} (hq : 0 < q) (h1 : q ≤ 1) : P z q ≤ Phi z + q := by
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := q) (by rw [abs_of_pos hq]; exact h1)
  have h3 := (abs_le.1 h2).2
  have h4 := Real.log_le_sub_one_of_pos (mix_pos z q)
  rw [P_of_pos z hq, div_le_iff₀ hq]
  have h5 : mix z q - 1 = (Real.exp q - 1) * Phi z := by rw [mix]; ring
  nlinarith [mul_le_mul_of_nonneg_right h3 (Phi_nonneg z), mul_nonneg (sq_nonneg q) (sub_nonneg.2 (Phi_le_one z))]

/-- The expansion `P(z, q) = Φ(z) + (q/2) Φ(z) Φ(-z) + o(q)` as `q → 0`. -/
theorem tendsto_P_slope (z : ℝ) :
    Tendsto (fun q => (P z q - Phi z) / q) (𝓝[>] 0) (𝓝 (Phi z * Phi (-z) / 2)) := by
  have hJ : ∀ q, HasDerivAt (fun q => Real.log (mix z q) - q * Phi z) (tilt z q - Phi z) q := fun q => by
    have h1 := (hasDerivAt_mix z q (hasDerivAt_const q z) (hasDerivAt_id q) rfl rfl).log (mix_pos z q).ne'
    refine (h1.sub ((hasDerivAt_id q).mul_const (Phi z))).congr_deriv ?_
    rw [tilt]; simp
  have hsq : ∀ q : ℝ, HasDerivAt (fun q : ℝ => q ^ 2) (2 * q) q := fun q => by simpa using hasDerivAt_pow 2 q
  have hc : Continuous (mix z) := by unfold mix; fun_prop
  have hlim : Tendsto (fun q => (tilt z q - Phi z) / (2 * q)) (𝓝[>] 0) (𝓝 (Phi z * Phi (-z) / 2)) := by
    have h1 : Tendsto (fun q : ℝ => (Real.exp q - 1) / q) (𝓝[>] 0) (𝓝 1) := by
      have := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
      simpa [div_eq_inv_mul] using this
    have h2 : Tendsto (mix z) (𝓝[>] 0) (𝓝 1) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [mix] using this
    have h3 := (h1.div h2 one_ne_zero).const_mul (Phi z * Phi (-z) / 2)
    rw [div_one, mul_one] at h3
    refine h3.congr fun q => ?_
    rw [tilt_sub]; simp only [Pi.div_apply]; ring
  have h0 : Tendsto (fun q => (Real.log (mix z q) - q * Phi z) / q ^ 2) (𝓝[>] 0) (𝓝 (Phi z * Phi (-z) / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall hJ) (Eventually.of_forall hsq) ?_ ?_ ?_ hlim
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact mul_ne_zero two_ne_zero (ne_of_gt hq)
    · have h1 := (hJ 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [mix] using h1
    · have h1 := (hsq 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h1
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : (0 : ℝ) < q := hq
  rw [P_of_pos z hq']
  field_simp

theorem tendsto_P_zero (z : ℝ) : Tendsto (P z) (𝓝[>] 0) (𝓝 (Phi z)) := by
  have h1 : Tendsto (fun q : ℝ => Phi z + q) (𝓝[>] 0) (𝓝 (Phi z)) := by
    have : Tendsto (fun q : ℝ => Phi z + q) (𝓝 0) (𝓝 (Phi z + 0)) := (continuous_const.add continuous_id).tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq using (Phi_lt_P z hq).le
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with q hq hq1
    exact P_le_add z hq hq1.2.le

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
