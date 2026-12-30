/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.LimitArg
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Constants
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.ErrSup

/-!
# The limit law at a fixed dose

The theorem `limit_law` gives the limit of the error at each fixed dose `S0 > 0`, for a law of the class `F` and a
stage plan of density `ρ > 0`.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The difference of the two limit profiles, in the variable of the full model. -/
noncomputable def dev (x R q z : ℝ) : ℝ := P z (-R) - P (z / Real.sqrt x) (-q)

/-- The set whose supremum is the limit of the error. -/
noncomputable def devSet (x R q : ℝ) : Set ℝ := {y | ∃ z : ℝ, y = |P z R - P (z / Real.sqrt x) q|}

theorem devSet_bddAbove (x R q : ℝ) : BddAbove (devSet x R q) := by
  refine ⟨1, ?_⟩
  rintro y ⟨z, rfl⟩
  exact (abs_P_sub_P_lt _ _ _ _).le

theorem abs_dev (x R q z : ℝ) : |dev x R q z| = |P (-z) R - P (-z / Real.sqrt x) q| := by
  rw [dev, P_neg, P_neg, neg_div, abs_sub_comm]
  congr 1; ring

theorem abs_dev_le (x R q z : ℝ) : |dev x R q z| ≤ sSup (devSet x R q) :=
  le_csSup (devSet_bddAbove _ _ _) ⟨-z, abs_dev x R q z⟩

theorem exists_lt_abs_dev (x R q : ℝ) {e : ℝ} (h : e < sSup (devSet x R q)) : ∃ z, e < |dev x R q z| := by
  obtain ⟨y, ⟨z, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (⟨_, 0, rfl⟩ : (devSet x R q).Nonempty) h
  refine ⟨-z, ?_⟩
  rwa [abs_dev, neg_neg]

section

variable {k : Kin} {S0 ρ : ℝ} {f : ℝ → ℝ} {N : ℕ → ℕ}

theorem tendsto_atTop_mul {τ : ℝ} (hτ : 0 < τ) : Tendsto (fun L : ℕ => τ * (L : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop hτ

theorem tendsto_self_div : Tendsto (fun L : ℕ => ((L : ℕ) : ℝ) / L) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact (div_self (by exact_mod_cast hL.ne')).symm

/-- Different speeds: the error tends to `1`. -/
theorem err_tendsto_one (hρ : 0 < ρ) (hN : IsPlan N) (hd : HasDensity N ρ) (hf : IsLaw f) (hS0 : 0 < S0)
    (hs : slope0 f ≠ ρ * k.c) : Tendsto (fun L => err k f L (N L) S0) atTop (𝓝 1) := by
  obtain ⟨A, B, hA⟩ := exists_fullChain k hS0.le
  obtain ⟨M, hM⟩ := exists_redChain hf hS0.le
  have hc := k.c_pos
  have hc0 : 0 < slope0 f := hf.2.2 0 le_rfl
  have hr := k.rsq_pos
  have UA := hA.unifLim hS0
  have UM := hM.unifLim hf hS0
  -- a common factor `θ` between the two arrival times
  set g := slope0 f / (ρ * k.c) with hg
  have hg0 : 0 < g := by positivity
  have hg1 : g ≠ 1 := fun h => hs (by rw [hg, div_eq_one_iff_eq (by positivity)] at h; exact h)
  set θ := (Real.sqrt g)⁻¹ with hθ
  have hsg : 0 < Real.sqrt g := Real.sqrt_pos.2 hg0
  have hsg2 : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg0.le
  have hθ0 : 0 < θ := by positivity
  set τ := θ / k.c with hτ
  have hτ0 : 0 < τ := by positivity
  have hτt := tendsto_atTop_mul hτ0
  have e1 : k.c * τ = θ := by rw [hτ]; field_simp
  have e2 : slope0 f * τ = ρ * Real.sqrt g := by
    have : slope0 f = Real.sqrt g * Real.sqrt g * (ρ * k.c) := by rw [hsg2, hg]; field_simp
    rw [this, hτ, hθ]
    field_simp
  have hupper : ∀ᶠ L in atTop, err k f L (N L) S0 ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    refine err_le hf hS0 hA hM hL (hN L hL) fun t ht => ?_
    have h1 : 0 ≤ A L t / S0 := div_nonneg (hA.nonneg L t ht) hS0.le
    have h2 : A L t / S0 ≤ 1 := (div_le_one hS0).2 (hA.le_dose L ht)
    have h3 : 0 ≤ M (N L) t / S0 := div_nonneg (hM.nonneg _ t ht) hS0.le
    have h4 : M (N L) t / S0 ≤ 1 := (div_le_one hS0).2 (hM.le_dose _ ht)
    rw [abs_le]; constructor <;> linarith
  have hlower : ∀ᶠ L in atTop, |A L (τ * L) / S0 - M (N L) (τ * L) / S0| ≤ err k f L (N L) S0 := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact le_err hf hS0 hA hM hL (hN L hL) (by positivity)
  have hlim : Tendsto (fun L : ℕ => |A L (τ * L) / S0 - M (N L) (τ * L) / S0|) atTop (𝓝 1) := by
    rcases lt_or_gt_of_ne hg1 with h | h
    · have hs1 : Real.sqrt g < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h
      have a1 := UA.tendsto_of hτt (n := fun L => L) (tendsto_P_atTop _)
        (arg_atTop (by positivity) hτ0 tendsto_self_div (by rw [e1, hθ]; exact (one_lt_inv₀ hsg).2 hs1))
      have a2 := UM.tendsto_of hτt (n := N) (tendsto_P_atBot _)
        (arg_atBot hc0 hτ0 hd.tendsto_div (by rw [e2]; exact mul_lt_of_lt_one_right hρ hs1))
      simpa using (a1.sub a2).abs
    · have hs1 : 1 < Real.sqrt g := by rw [Real.lt_sqrt zero_le_one]; simpa using h
      have a1 := UA.tendsto_of hτt (n := fun L => L) (tendsto_P_atBot _)
        (arg_atBot (by positivity) hτ0 tendsto_self_div (by rw [e1, hθ]; exact inv_lt_one_of_one_lt₀ hs1))
      have a2 := UM.tendsto_of hτt (n := N) (tendsto_P_atTop _)
        (arg_atTop hc0 hτ0 hd.tendsto_div (by rw [e2]; exact lt_mul_of_one_lt_right hρ hs1))
      simpa using (a1.sub a2).abs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlower hupper

/-- The same speed: the error tends to the supremum of the distance of the two profiles. -/
theorem err_tendsto_dev (hρ : 0 < ρ) (hN : IsPlan N) (hd : HasDensity N ρ) (hf : IsLaw f) (hS0 : 0 < S0)
    (hs : slope0 f = ρ * k.c) :
    Tendsto (fun L => err k f L (N L) S0) atTop (𝓝 (sSup (devSet (k.rsq / ρ) (k.R S0) (redBeta f * S0)))) := by
  obtain ⟨A, B, hA⟩ := exists_fullChain k hS0.le
  obtain ⟨M, hM⟩ := exists_redChain hf hS0.le
  have hc := k.c_pos
  have hc0 : 0 < slope0 f := hf.2.2 0 le_rfl
  have hr := k.rsq_pos
  have UA := hA.unifLim hS0
  have UM := hM.unifLim hf hS0
  set x := k.rsq / ρ with hx
  have hx0 : 0 < x := by positivity
  set R := k.R S0
  set q := redBeta f * S0
  -- the relation of the two arguments
  have hsqx : ∀ t, 0 < t → ∀ L : ℝ, (k.c * t - L) / Real.sqrt (k.c / k.rsq * t) / Real.sqrt x =
      (slope0 f * t - ρ * L) / Real.sqrt (slope0 f * t) := fun t ht L => by
    have h1 : Real.sqrt (slope0 f * t) = ρ * (Real.sqrt (k.c / k.rsq * t) * Real.sqrt x) := by
      rw [← Real.sqrt_mul (by positivity)]
      have : slope0 f * t = ρ ^ 2 * (k.c / k.rsq * t * x) := by rw [hs, hx]; field_simp
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hρ.le]
    have h2 : slope0 f * t - ρ * L = ρ * (k.c * t - L) := by rw [hs]; ring
    rw [h1, h2, mul_div_mul_left _ _ hρ.ne', div_div]
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- upper bound
  obtain ⟨T1, hT1, hUA⟩ := UA (ε / 8) (by positivity)
  obtain ⟨T2, hT2, hUM⟩ := UM (ε / 8) (by positivity)
  obtain ⟨K, hK, hLip⟩ := P_lipschitz (-q)
  set τ := 1 / (2 * k.c) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτt := tendsto_atTop_mul hτ0
  have early1 := UA.tendsto_of hτt (n := fun L => L) (tendsto_P_atBot _)
    (arg_atBot (by positivity) hτ0 tendsto_self_div (by rw [hτ]; field_simp; norm_num))
  have early2 := UM.tendsto_of hτt (n := N) (tendsto_P_atBot _)
    (arg_atBot hc0 hτ0 hd.tendsto_div (by rw [hτ, hs]; field_simp; norm_num))
  have hNd := (hd.tendsto.abs.div_const (Real.sqrt (ρ / 2))).const_mul K
  rw [abs_zero, zero_div, mul_zero] at hNd
  have hupper : ∀ᶠ L in atTop, err k f L (N L) S0 ≤ sSup (devSet x R q) + ε / 2 := by
    filter_upwards [eventually_ge_atTop 1, hτt.eventually_ge_atTop (max T1 T2),
      early1.eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity),
      early2.eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity),
      hNd.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity)] with L hL hLT hE1 hE2 hE3
    have hLp : (0 : ℝ) < L := by exact_mod_cast hL
    have hsup0 : 0 ≤ sSup (devSet x R q) := (abs_nonneg _).trans (abs_dev_le x R q 0)
    refine err_le hf hS0 hA hM hL (hN L hL) fun t ht => ?_
    rcases le_total t (τ * L) with h | h
    · have hm1 : A L t / S0 ≤ A L (τ * L) / S0 :=
        div_le_div_of_nonneg_right (hA.mono L ht (mem_Ici.2 (by positivity)) h) hS0.le
      have hm2 : M (N L) t / S0 ≤ M (N L) (τ * L) / S0 :=
        div_le_div_of_nonneg_right (hM.mono hf _ ht (mem_Ici.2 (by positivity)) h) hS0.le
      have h1 : 0 ≤ A L t / S0 := div_nonneg (hA.nonneg L t ht) hS0.le
      have h3 : 0 ≤ M (N L) t / S0 := div_nonneg (hM.nonneg _ t ht) hS0.le
      rw [abs_le]; constructor <;> linarith
    · have htT := hLT.trans h
      have htp : 0 < t := lt_of_lt_of_le (by positivity) h
      have b1 := hUA t ((le_max_left _ _).trans htT) L
      have b2 := hUM t ((le_max_right _ _).trans htT) (N L)
      set z := (k.c * t - L) / Real.sqrt (k.c / k.rsq * t) with hz
      set y := (slope0 f * t - (N L : ℕ)) / Real.sqrt (slope0 f * t) with hy
      have hst : 0 < Real.sqrt (slope0 f * t) := Real.sqrt_pos.2 (by positivity)
      have b3 : |y - z / Real.sqrt x| ≤ |((N L : ℝ) - ρ * L) / Real.sqrt L| / Real.sqrt (ρ / 2) := by
        rw [hz, hsqx t htp, hy, ← sub_div,
          show slope0 f * t - (N L : ℝ) - (slope0 f * t - ρ * L) = -((N L : ℝ) - ρ * L) by ring, abs_div, abs_neg,
          abs_of_pos hst, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_div, ← Real.sqrt_mul hLp.le]
        refine div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
        have h1 := mul_le_mul_of_nonneg_left h hc0.le
        have h2 : slope0 f * (τ * L) = L * (ρ / 2) := by rw [hs, hτ]; field_simp
        linarith
      have b4 := (hLip y (z / Real.sqrt x)).trans (mul_le_mul_of_nonneg_left b3 hK)
      have b5 := abs_dev_le x R q z
      rw [dev] at b5
      have b6 := b4.trans hE3.le
      rw [abs_le] at b1 b2 b5 b6 ⊢
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b5.1, b5.2, b6.1, b6.2]
  -- lower bound
  obtain ⟨z, hz⟩ := exists_lt_abs_dev x R q (show sSup (devSet x R q) - ε / 2 < _ by linarith)
  set w := z / Real.sqrt k.rsq with hw
  have hsr : 0 < Real.sqrt k.rsq := Real.sqrt_pos.2 hr
  have hwt := tendsto_window hc w
  have a1 := UA.tendsto_of hwt (n := fun L => L) ((continuous_P_left _).tendsto _)
    (arg_window (α := 1) (β := 0) hc (by positivity) (by ring) (by simp) w)
  have a2 := UM.tendsto_of hwt (n := N) ((continuous_P_left _).tendsto _) (arg_window hc hc0 hs hd.tendsto w)
  have c1 : (1 * w - 0) / Real.sqrt (k.c / k.rsq / k.c) = z := by
    have : k.c / k.rsq / k.c = k.rsq⁻¹ := by field_simp
    rw [this, Real.sqrt_inv, hw]; field_simp; ring
  have c2 : (ρ * w - 0) / Real.sqrt (slope0 f / k.c) = z / Real.sqrt x := by
    have h1 : slope0 f / k.c = ρ := by rw [hs]; field_simp
    have h2 : Real.sqrt x * Real.sqrt ρ = Real.sqrt k.rsq := by
      rw [← Real.sqrt_mul hx0.le, hx]; congr 1; field_simp
    have h3 : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ.le
    have h4 : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
    have h5 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    rw [h1, hw, ← h2]
    field_simp
    linear_combination (-z) * h3
  rw [c1] at a1
  rw [c2] at a2
  have hl := (a1.sub a2).abs
  have hlower : ∀ᶠ L in atTop, sSup (devSet x R q) - ε / 2 < err k f L (N L) S0 := by
    filter_upwards [eventually_ge_atTop 1, hl.eventually_const_lt hz, hwt.eventually_ge_atTop 0] with L hL h1 h2
    exact h1.trans_le (le_err hf hS0 hA hM hL (hN L hL) h2)
  filter_upwards [hupper, hlower] with L h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

theorem Kin.d2tQ_neg (k : Kin) : k.d2tQ < 0 := by
  have h1 := k.KM_pos; have h2 := k.E_pos; have h3 := k.c_pos
  rw [Kin.d2tQ, neg_div]
  exact neg_neg_of_pos (by positivity)

/-- The second argument of the reduced profile in the notation of the limit law. -/
theorem redBeta_eq {k : Kin} {ρ S0 : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (hs : slope0 f = ρ * k.c) :
    curv0 f / (ρ ^ 2 * k.d2tQ) * k.R S0 / (k.rsq / ρ) = redBeta f * S0 := by
  have h1 := k.KM_pos; have h2 := k.E_pos; have h3 := k.c_pos; have h4 := k.rsq_pos
  rw [redBeta, hs, Kin.d2tQ, Kin.R]
  field_simp

/-- Corollary A of the written proof at one dose. Let `ρ > 0`, let `N` be a stage plan with `N L = ρ L + o(√L)`, let
`f` be a law of the class `F` and `S0 > 0`. If `f'(0) ≠ ρ c`, the error tends to `1` as `L → ∞`. If `f'(0) = ρ c`, it
tends to `sup_{z ∈ ℝ} |P(z, R) - P(z/√x, λ R/x)|` with `x = r²/ρ` and `λ = f''(0) / (ρ² f_tQ''(0))`. -/
theorem limit_law (k : Kin) (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ → ℕ) (hN : IsPlan N) (hd : HasDensity N ρ)
    (f : ℝ → ℝ) (hf : IsLaw f) (S0 : ℝ) (hS0 : 0 < S0) :
    (slope0 f ≠ ρ * k.c → Tendsto (fun L => err k f L (N L) S0) atTop (𝓝 1)) ∧
    (slope0 f = ρ * k.c → Tendsto (fun L => err k f L (N L) S0) atTop
      (𝓝 (sSup {y | ∃ z : ℝ, y = |P z (k.R S0) - P (z / Real.sqrt (k.rsq / ρ))
        (curv0 f / (ρ ^ 2 * curv0 k.fTQ) * k.R S0 / (k.rsq / ρ))|}))) := by
  constructor
  · exact err_tendsto_one hρ hN hd hf hS0
  · intro hs
    have h := err_tendsto_dev hρ hN hd hf hS0 hs
    rw [← redBeta_eq hρ hs, ← k.isLaw_fTQ.2.2] at h
    exact h

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
