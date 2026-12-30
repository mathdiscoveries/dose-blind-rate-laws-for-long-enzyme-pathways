/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.LimitLaw

/-!
# Exactness at fixed doses

If the error tends to `0` at one dose, the profiles of the two models agree along the whole window, and this fixes the
density of the stage plan and the first two derivatives of the law. The theorem `exactness_criterion` states the
converse too.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The lower tail of the normal law separates different affine arguments. -/
theorem not_forall_Phi_le {a b m : ℝ} (hm : 0 < m) (ha : 1 ≤ a) (hb : a = 1 → b < 0) :
    ¬ ∀ z, m * Phi z ≤ Phi (a * z + b) := by
  intro h
  -- a shift `s > 0` that is available for all very negative `z`
  obtain ⟨s, hs, z0, hz0⟩ : ∃ s : ℝ, 0 < s ∧ ∃ z0 : ℝ, ∀ z ≤ z0, a * z + b ≤ z - s := by
    rcases ha.eq_or_lt with h1 | h1
    · exact ⟨-b, neg_pos.2 (hb h1.symm), 0, fun z _ => by rw [← h1]; linarith⟩
    · refine ⟨1, one_pos, -(1 + |b|) / (a - 1), fun z hz => ?_⟩
      rw [le_div_iff₀ (by linarith)] at hz
      linarith [le_abs_self b]
  have hlim : Tendsto (fun z : ℝ => Real.exp (z * s - s ^ 2 / 2)) atBot (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_atBot_add_const_right _ _ (tendsto_id.atBot_mul_const hs)
  obtain ⟨z1, hz1⟩ := eventually_atBot.1 (hlim.eventually_lt_const hm)
  have h1 := hz1 (min z0 z1) (min_le_right _ _)
  have h2 := h (min z0 z1)
  have h3 := (Phi_strictMono.monotone (hz0 _ (min_le_left z0 z1))).trans (Phi_sub_le _ hs.le)
  have h4 := mul_lt_mul_of_pos_right h1 (Phi_pos (min z0 z1))
  linarith

/-- The profiles determine their parameters. -/
theorem profile_rigid {a b q q' : ℝ} (ha : 0 < a) (h : ∀ z, P z q = P (a * z + b) q') : a = 1 ∧ b = 0 ∧ q = q' := by
  obtain ⟨m1, K1, hm1, hK1, h1⟩ := P_comparable q
  obtain ⟨m2, K2, hm2, hK2, h2⟩ := P_comparable q'
  have g1 : ∀ z, m1 / K2 * Phi z ≤ Phi (a * z + b) := fun z => by
    have h3 := (h1 z).1.trans ((h z).le.trans (h2 (a * z + b)).2)
    rw [div_mul_eq_mul_div, div_le_iff₀ hK2]; linarith
  have g2 : ∀ z, m2 / K1 * Phi z ≤ Phi (1 / a * z + -(b / a)) := fun z => by
    have h3 := h (1 / a * z + -(b / a))
    have e : a * (1 / a * z + -(b / a)) + b = z := by field_simp; ring
    rw [e] at h3
    have h4 := (h2 z).1.trans (h3.ge.trans (h1 _).2)
    rw [div_mul_eq_mul_div, div_le_iff₀ hK1]; linarith
  have ha1 : a = 1 := by
    rcases lt_trichotomy a 1 with h3 | h3 | h3
    · have h4 : 1 < 1 / a := (one_lt_div ha).2 h3
      exact absurd g2 (not_forall_Phi_le (by positivity) h4.le fun h5 => absurd h5 h4.ne')
    · exact h3
    · exact absurd g1 (not_forall_Phi_le (by positivity) h3.le fun h5 => absurd h5 h3.ne')
  subst ha1
  have hb : b = 0 := by
    rcases lt_trichotomy b 0 with h3 | h3 | h3
    · exact absurd g1 (not_forall_Phi_le (by positivity) le_rfl fun _ => h3)
    · exact h3
    · exact absurd g2 (not_forall_Phi_le (by positivity) (by norm_num) fun _ => by simpa using h3)
  subst hb
  refine ⟨rfl, rfl, (P_strictMono_right 0).injective ?_⟩
  simpa using h 0

/-- Needed to read off a limit of the arguments from a limit of the values of `P`. -/
theorem exists_P_eq (q : ℝ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ∃ z, P z q = p :=
  mem_range_of_exists_le_of_exists_ge (continuous_P_left q)
    (((tendsto_P_atBot q).eventually_lt_const h0).exists.imp fun _ h => h.le)
    (((tendsto_P_atTop q).eventually_const_lt h1).exists.imp fun _ h => h.le)

/-- For a fixed second argument `q`, convergence of the values to `P z q` gives convergence of the first arguments to
`z`. -/
theorem tendsto_of_P {q z : ℝ} {y : ℕ → ℝ} (h : Tendsto (fun L => P (y L) q) atTop (𝓝 (P z q))) :
    Tendsto y atTop (𝓝 z) := by
  have hm := P_strictMono_left' q
  rw [tendsto_order] at h ⊢
  exact ⟨fun a ha => (h.1 _ (hm ha)).mono fun L hL => hm.lt_iff_lt.1 hL,
    fun a ha => (h.2 _ (hm ha)).mono fun L hL => hm.lt_iff_lt.1 hL⟩

section

variable {k : Kin} {S0 : ℝ} {f : ℝ → ℝ} {N : ℕ → ℕ}

/-- An error that tends to `0` at one dose fixes the density and the first two derivatives. -/
theorem density_of_tendsto_zero (hN : IsPlan N) (hf : IsLaw f) (hS0 : 0 < S0)
    (h : Tendsto (fun L => err k f L (N L) S0) atTop (𝓝 0)) :
    HasDensity N k.rsq ∧ slope0 f = k.rsq * k.c ∧ curv0 f = k.rsq ^ 2 * k.d2tQ := by
  obtain ⟨A, B, hA⟩ := exists_fullChain k hS0.le
  obtain ⟨M, hM⟩ := exists_redChain hf hS0.le
  have hc := k.c_pos
  have hc0 : 0 < slope0 f := hf.2.2 0 le_rfl
  have hr := k.rsq_pos
  have hsr : 0 < Real.sqrt k.rsq := Real.sqrt_pos.2 hr
  have UA := hA.unifLim hS0
  have UM := hM.unifLim hf hS0
  set α := slope0 f / k.c with hα
  have hα0 : 0 < α := by positivity
  have hαc : slope0 f = α * k.c := by rw [hα]; field_simp
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.2 hα0
  -- the profile of the reduced chain follows that of the full model
  have a1 : ∀ w, Tendsto (fun L : ℕ => A L (window k.c w L) / S0) atTop (𝓝 (P (Real.sqrt k.rsq * w) (-(k.R S0)))) := by
    intro w
    have := UA.tendsto_of (tendsto_window hc w) (n := fun L => L) ((continuous_P_left _).tendsto _)
      (arg_window (α := 1) (β := 0) hc (by positivity) (by ring) (by simp) w)
    have e : (1 * w - 0) / Real.sqrt (k.c / k.rsq / k.c) = Real.sqrt k.rsq * w := by
      have : k.c / k.rsq / k.c = k.rsq⁻¹ := by field_simp
      rw [this, Real.sqrt_inv]; field_simp; ring
    rwa [e] at this
  have a2 : ∀ w, Tendsto (fun L : ℕ => M (N L) (window k.c w L) / S0) atTop
      (𝓝 (P (Real.sqrt k.rsq * w) (-(k.R S0)))) := by
    intro w
    have hz : Tendsto (fun L : ℕ => A L (window k.c w L) / S0 - M (N L) (window k.c w L) / S0) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h
      filter_upwards [eventually_ge_atTop 1, (tendsto_window hc w).eventually_ge_atTop 0] with L hL ht
      exact le_err hf hS0 hA hM hL (hN L hL) ht
    have := (a1 w).sub hz
    rw [sub_zero] at this
    exact this.congr fun L => by ring
  -- the arguments at `w = 0` converge, so `(N L - α L) / √L` has a finite limit; `profile_rigid` below shows that it is `0`
  set y : ℝ → ℕ → ℝ := fun w L => (slope0 f * window k.c w L - (N L : ℕ)) / Real.sqrt (slope0 f * window k.c w L) with hy
  have a3 : ∀ w, Tendsto (fun L => P (y w L) (-(redBeta f * S0))) atTop (𝓝 (P (Real.sqrt k.rsq * w) (-(k.R S0)))) := by
    intro w
    have hz : Tendsto (fun L : ℕ => M (N L) (window k.c w L) / S0 - P (y w L) (-(redBeta f * S0))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨T0, _, hT⟩ := UM (ε / 2) (half_pos hε)
      filter_upwards [(tendsto_window hc w).eventually_ge_atTop T0] with L hL
      rw [Real.dist_eq, sub_zero]
      exact (hT _ hL (N L)).trans_lt (by linarith)
    have := (a2 w).sub hz
    rw [sub_zero] at this
    exact this.congr fun L => by ring
  obtain ⟨Y, hY⟩ := exists_P_eq (-(redBeta f * S0)) (P_pos' (Real.sqrt k.rsq * 0) (-(k.R S0))) (P_lt_one _ _)
  have a4 : Tendsto (y 0) atTop (𝓝 Y) := tendsto_of_P (by rw [hY]; exact a3 0)
  have a5 : Tendsto (fun L : ℕ => ((N L : ℝ) - α * L) / Real.sqrt L) atTop (𝓝 (-(Real.sqrt α * Y))) := by
    refine (a4.const_mul (Real.sqrt α)).neg.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [hy]
    simp only
    rw [arg_window_eq hc hαc hL]
    have e : slope0 f / k.c * (1 + 0 * (Real.sqrt (L : ℝ))⁻¹) = α := by rw [zero_mul, add_zero, mul_one]
    rw [e, mul_div_cancel₀ _ hsα.ne']; ring
  have a6 : ∀ w, P (Real.sqrt k.rsq * w) (-(k.R S0)) =
      P ((α * w - -(Real.sqrt α * Y)) / Real.sqrt (slope0 f / k.c)) (-(redBeta f * S0)) := fun w =>
    tendsto_nhds_unique (a3 w) (((continuous_P_left _).tendsto _).comp (arg_window hc hc0 hαc a5 w))
  have hsα2 : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα0.le
  have a7 : ∀ z, P z (-(k.R S0)) = P (Real.sqrt α / Real.sqrt k.rsq * z + Y) (-(redBeta f * S0)) := by
    intro z
    have := a6 (z / Real.sqrt k.rsq)
    rw [mul_div_cancel₀ _ hsr.ne', ← hα] at this
    rw [this]
    congr 1
    field_simp
    linear_combination (-z) * hsα2
  obtain ⟨r1, r2, r3⟩ := profile_rigid (by positivity) a7
  have hαr : α = k.rsq := by
    rw [div_eq_one_iff_eq hsr.ne'] at r1
    rw [← hsα2, r1, Real.mul_self_sqrt hr.le]
  rw [r2, mul_zero, neg_zero, hαr] at a5
  have hsl : slope0 f = k.rsq * k.c := by rw [hαc, hαr]
  refine ⟨hasDensity_of_tendsto a5, hsl, ?_⟩
  have r4 : k.beta * S0 = redBeta f * S0 := by rw [← k.R_eq]; exact neg_injective r3
  have r5 := mul_right_cancel₀ hS0.ne' r4
  have h1 := k.KM_pos; have h2 := k.E_pos
  have r6 : curv0 f = -(k.beta * slope0 f) := by rw [r5, redBeta]; field_simp
  rw [r6, hsl, Kin.beta, Kin.d2tQ]
  field_simp

theorem devSet_one (R : ℝ) : sSup (devSet 1 R R) = 0 := by
  have : devSet 1 R R = {0} := by
    ext y
    simp [devSet]
  rw [this, csSup_singleton]

/-- The conditions of the criterion are sufficient at every dose. -/
theorem tendsto_zero_of_density (hN : IsPlan N) (hf : IsLaw f) (hd : HasDensity N k.rsq) (h1 : slope0 f = k.rsq * k.c)
    (h2 : curv0 f = k.rsq ^ 2 * k.d2tQ) (hS0 : 0 < S0) : Tendsto (fun L => err k f L (N L) S0) atTop (𝓝 0) := by
  have hr := k.rsq_pos
  have h := err_tendsto_dev hr hN hd hf hS0 h1
  have h3 := redBeta_eq (S0 := S0) hr h1
  have h4 := k.d2tQ_neg.ne
  rw [h2, div_self (by positivity), one_mul, div_self hr.ne', div_one] at h3
  rwa [div_self hr.ne', ← h3, devSet_one] at h

theorem hasDensity_unique {N : ℕ → ℕ} {a b : ℝ} (ha : HasDensity N a) (hb : HasDensity N b) : a = b :=
  tendsto_nhds_unique ha.tendsto_div hb.tendsto_div

theorem hasDensity_mul (m : ℕ) : HasDensity (fun L => m * L) m := by
  refine hasDensity_of_tendsto (tendsto_const_nhds.congr fun L => ?_)
  push_cast; simp

theorem hasDensity_ceil {a : ℝ} (ha : 0 ≤ a) : HasDensity (fun L => ⌈a * L⌉₊) a := by
  refine hasDensity_of_tendsto (squeeze_zero (fun L => ?_) (fun L => ?_) (tendsto_inv_atTop_zero.comp tendsto_sqrt_nat))
  · exact div_nonneg (sub_nonneg.2 (Nat.le_ceil _)) (Real.sqrt_nonneg _)
  · simp only [Function.comp]
    rw [div_eq_mul_inv]
    refine mul_le_of_le_one_left (inv_nonneg.2 (Real.sqrt_nonneg _)) ?_
    linarith [Nat.ceil_lt_add_one (mul_nonneg ha (Nat.cast_nonneg L))]

end

/-- For a law `f` of the class `F` and any stage plan `N` the following are equivalent:

1. the error tends to `0` as `L → ∞` for at least one dose `S0 > 0`;
2. the error tends to `0` as `L → ∞` for every dose `S0 > 0`;
3. `N L = r² L + o(√L)`, `f'(0) = r² f_tQ'(0)` and `f''(0) = r⁴ f_tQ''(0)`. -/
theorem exactness_criterion (k : Kin) (f : ℝ → ℝ) (hf : IsLaw f) (N : ℕ → ℕ) (hN : IsPlan N) :
    List.TFAE [
      ∃ S0 : ℝ, 0 < S0 ∧ Tendsto (fun L => err k f L (N L) S0) atTop (𝓝 0),
      ∀ S0 : ℝ, 0 < S0 → Tendsto (fun L => err k f L (N L) S0) atTop (𝓝 0),
      HasDensity N k.rsq ∧ slope0 f = k.rsq * slope0 k.fTQ ∧ curv0 f = k.rsq ^ 2 * curv0 k.fTQ] := by
  rw [k.isLaw_fTQ.2.1, k.isLaw_fTQ.2.2]
  tfae_have 2 → 1 := fun h => ⟨1, one_pos, h 1 one_pos⟩
  tfae_have 1 → 3 := fun ⟨_, hS0, h⟩ => density_of_tendsto_zero hN hf hS0 h
  tfae_have 3 → 2 := fun ⟨h1, h2, h3⟩ _ hS0 => tendsto_zero_of_density hN hf h1 h2 h3 hS0
  tfae_finish

/-- The stage numbers of the explicit exact reduction. -/
theorem isPlan_ceil (k : Kin) : IsPlan (fun L => ⌈k.rsq * L⌉₊) := fun _ hL =>
  Nat.ceil_pos.2 (mul_pos k.rsq_pos (by exact_mod_cast hL))

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
