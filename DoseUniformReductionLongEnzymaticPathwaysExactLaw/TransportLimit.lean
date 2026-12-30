/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Transport
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The characteristic function of the weights, for long times

Take a sequence of times `T → ∞` and for each `T > 0` in it a stage `n` with `χ n t ≤ 1/T` for all `t` in `[0, T]`.
Cut the chain at the stage `n`. Then for each fixed real `u` the transform `weightSum` at time `T` and frequency
`u / √T` differs from `χ0 exp (T symb (u / √T))` by a quantity that tends to `0` along the sequence.
-/

@[expose] public section

open Set Filter Topology Finset

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- Variation of constants for `Z' = l Z + r` with a rate `l` whose real part is not positive. -/
theorem norm_sub_exp_mul_le {l : ℂ} (hl : l.re ≤ 0) {T : ℝ} (hT : 0 ≤ T) {Z r : ℝ → ℂ} {b b' : ℝ → ℝ}
    (hZ : ∀ t ∈ Icc 0 T, HasDerivAt Z (l * Z t + r t) t) (hb : ∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t)
    (hr : ∀ t ∈ Icc 0 T, ‖r t‖ ≤ b' t) : ‖Z T - Complex.exp (l * T) * Z 0‖ ≤ b T - b 0 := by
  have h1 : ∀ t ∈ Icc 0 T, HasDerivAt (fun t : ℝ => Complex.exp (l * ((T - t : ℝ) : ℂ)) * Z t - Complex.exp (l * T) * Z 0)
      (Complex.exp (l * ((T - t : ℝ) : ℂ)) * r t) t := by
    intro t ht
    have h2 : HasDerivAt (fun t : ℝ => l * ((T - t : ℝ) : ℂ)) (l * ((-1 : ℝ) : ℂ)) t :=
      ((hasDerivAt_id t).const_sub T).ofReal_comp.const_mul l
    refine ((h2.cexp.mul (hZ t ht)).sub_const _).congr_deriv ?_
    push_cast; ring
  have h3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := T)
    (f := fun t : ℝ => Complex.exp (l * ((T - t : ℝ) : ℂ)) * Z t - Complex.exp (l * T) * Z 0)
    (f' := fun t => Complex.exp (l * ((T - t : ℝ) : ℂ)) * r t) (B := fun t => b t - b 0) (B' := b')
    (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp)
    (fun t ht => ((hb t ht).sub_const _).continuousAt.continuousWithinAt)
    (fun t ht => ((hb t ⟨ht.1, ht.2.le⟩).sub_const _).hasDerivWithinAt)
    (fun t ht => by
      refine le_trans ?_ (hr t ⟨ht.1, ht.2.le⟩)
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      rw [Complex.re_mul_ofReal]
      exact mul_nonpos_of_nonpos_of_nonneg hl (sub_nonneg.2 ht.2.le)) (right_mem_Icc.2 hT)
  simpa using h3

namespace TransportData

variable {p q κ χ0 : ℝ} {χ ω e1 e2 : ℕ → ℝ → ℝ} (h : TransportData p q κ χ0 χ ω e1 e2)
include h

/-- The estimate at one time and one frequency, with all error terms explicit. -/
theorem weightSum_sub_le {C ε K1 K2 : ℝ} (hC : 0 ≤ C)
    (hdef : ∀ θ : ℝ, |θ| ≤ 1 → ‖((κ * p : ℝ) : ℂ) * (Complex.exp (θ * Complex.I) - 1) -
      symb p q κ θ * ((p + q + κ : ℝ) : ℂ) - symb p q κ θ ^ 2‖ ≤ C * |θ| ^ 3)
    {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : ∀ t ∈ Icc 0 T, χ n t ≤ 1 / T)
    (hm : ∃ b b' : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t) ∧
      (∀ t ∈ Icc 0 T, ∑ L ∈ range n, |(p + q) * e1 L t + κ * e2 L t| ≤ b' t) ∧ b T - b 0 ≤ ε * Real.sqrt T + K1)
    (ho : ∃ b b' : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t) ∧
      (∀ t ∈ Icc 0 T, ∑ L ∈ range n, |e1 L t| ≤ b' t) ∧ b T - b 0 ≤ K2 * (Real.sqrt T + 1))
    {θ : ℝ} (hθ : |θ| ≤ 1) :
    (p + q + κ) * ‖weightSum χ n (Complex.exp (θ * Complex.I)) T - (χ0 : ℂ) * Complex.exp (symb p q κ θ * T)‖ ≤
      C * |θ| ^ 3 * χ0 * T + |θ| * (κ * p) + |θ| * (ε * Real.sqrt T + K1) +
        (speed p q κ + spread p q κ) * |θ| ^ 2 * (K2 * (Real.sqrt T + 1)) +
        χ0 * ((3 * (speed p q κ + spread p q κ) + κ + 2 * (p + q + κ)) * |θ|) := by
  obtain ⟨b1, b1', hb1, hb1', hb1T⟩ := hm
  obtain ⟨b2, b2', hb2, hb2', hb2T⟩ := ho
  have hp := h.p_pos
  have hq := h.q_nonneg
  have hκ := h.κ_pos
  have hχ0 := h.χ0_pos
  have hP : 0 < p + q + κ := by positivity
  have hV := speed_pos hp hq hκ
  have hD := spread_pos hp hq hκ
  set e : ℂ := Complex.exp (θ * Complex.I) with he
  set l : ℂ := symb p q κ θ with hl
  have hen : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
  have he1 : ‖e - 1‖ ≤ |θ| := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    rwa [mul_comm Complex.I, ← he, Real.norm_eq_abs] at this
  have hln : ‖l‖ ≤ (speed p q κ + spread p q κ) * |θ| := symb_norm_le hp hq hκ hθ
  have hlre : l.re ≤ 0 := by
    rw [hl, symb_re]; nlinarith [mul_nonneg hD.le (sq_nonneg θ)]
  set Z : ℝ → ℂ := fun t => (e - 1) * ((((p + q : ℝ) : ℂ) + l) * ∑ L ∈ range n, e ^ (L + 1) * ((χ (L + 1) t : ℝ) : ℂ) +
        ((κ : ℝ) : ℂ) * ∑ L ∈ range n, e ^ (L + 1) * ((ω L t : ℝ) : ℂ)) +
          e * ((χ0 : ℝ) : ℂ) * (((p + q + κ : ℝ) : ℂ) + l) with hZ
  have key := norm_sub_exp_mul_le (l := l) hlre hT.le (Z := Z)
    (b := fun t => C * |θ| ^ 3 * χ0 * t + |θ| * (κ * p) * (1 / T) * t + |θ| * b1 t +
        |θ| * ((speed p q κ + spread p q κ) * |θ|) * b2 t)
    (b' := fun t => C * |θ| ^ 3 * χ0 + |θ| * (κ * p) * (1 / T) + |θ| * b1' t +
        |θ| * ((speed p q κ + spread p q κ) * |θ|) * b2' t)
    (fun t ht => h.hasDerivAt_comb n e l ht.1) (fun t ht => by
      have := ((((hasDerivAt_id t).const_mul (C * |θ| ^ 3 * χ0)).add ((hasDerivAt_id t).const_mul
        (|θ| * (κ * p) * (1 / T)))).add ((hb1 t ht).const_mul |θ|)).add
          ((hb2 t ht).const_mul (|θ| * ((speed p q κ + spread p q κ) * |θ|)))
      exact this.congr_deriv (by ring)) (fun t ht => by
      have n1 : ‖(((κ * p : ℝ) : ℂ) * (e - 1) - l * ((p + q + κ : ℝ) : ℂ) - l ^ 2) * weightSum χ n e t‖ ≤
          C * |θ| ^ 3 * χ0 := by
        rw [norm_mul]
        exact mul_le_mul (hdef θ hθ) (h.weightSum_norm_le n hen ht.1) (norm_nonneg _) (by positivity)
      have n2 : ‖(e - 1) * ((κ * p : ℝ) : ℂ) * e ^ (n + 1) * ((χ n t : ℝ) : ℂ)‖ ≤ |θ| * (κ * p) * (1 / T) := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow, hen, one_pow, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (h.nonneg n t ht.1)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right he1 (by positivity)) (hn t ht) (h.nonneg n t ht.1) (by positivity)
      have n3 : ∀ g : ℕ → ℝ, ‖∑ L ∈ range n, e ^ (L + 1) * ((g L : ℝ) : ℂ)‖ ≤ ∑ L ∈ range n, |g L| := fun g => by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => ?_)
        rw [norm_mul, norm_pow, hen, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have n4 : ‖(e - 1) * (∑ L ∈ range n, e ^ (L + 1) * (((p + q) * e1 L t + κ * e2 L t : ℝ) : ℂ) +
            l * ∑ L ∈ range n, e ^ (L + 1) * ((e1 L t : ℝ) : ℂ))‖ ≤
          |θ| * (b1' t + ((speed p q κ + spread p q κ) * |θ|) * b2' t) := by
        rw [norm_mul]
        refine mul_le_mul he1 ((norm_add_le _ _).trans (add_le_add ((n3 _).trans (hb1' t ht)) ?_)) (norm_nonneg _)
          (abs_nonneg _)
        rw [norm_mul]
        exact mul_le_mul hln ((n3 _).trans (hb2' t ht)) (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add n1 n2)) n4).trans (le_of_eq ?_))
      ring)
  have hZ0 : Z 0 = e * (χ0 : ℂ) * (((p + q + κ : ℝ) : ℂ) + l) := by
    simp [hZ, h.initχ, h.initω]
  have hZT : Z T = ((p + q + κ : ℝ) : ℂ) * weightSum χ n e T + (l * weightSum χ n e T + (e - 1) * ((κ : ℝ) : ℂ) *
      (∑ L ∈ range n, e ^ (L + 1) * ((ω L T : ℝ) : ℂ) - ∑ L ∈ range n, e ^ (L + 1) * ((χ (L + 1) T : ℝ) : ℂ))) := by
    rw [weightSum_eq, h.zero, hZ]
    push_cast; ring
  rw [hZ0, hZT] at key
  have hex : ‖Complex.exp (l * T)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.re_mul_ofReal]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hlre hT.le)
  have m1 : ‖l * weightSum χ n e T + (e - 1) * ((κ : ℝ) : ℂ) * (∑ L ∈ range n, e ^ (L + 1) * ((ω L T : ℝ) : ℂ) -
      ∑ L ∈ range n, e ^ (L + 1) * ((χ (L + 1) T : ℝ) : ℂ))‖ ≤
        (speed p q κ + spread p q κ) * |θ| * χ0 + |θ| * κ * χ0 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul hln (h.weightSum_norm_le n hen hT.le) (norm_nonneg _) (by positivity)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_right he1 hκ.le) (h.sum_gap_le n hen hT.le) (norm_nonneg _) (by positivity)
  have m2 : ‖Complex.exp (l * T) * ((e - 1) * (χ0 : ℂ) * ((p + q + κ : ℝ) : ℂ) + e * (χ0 : ℂ) * l)‖ ≤
      |θ| * χ0 * (p + q + κ) + χ0 * ((speed p q κ + spread p q κ) * |θ|) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hex).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hχ0.le, Real.norm_of_nonneg hP.le]
      gcongr
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ0.le, hen, one_mul]
      gcongr
  have e0 : ((p + q + κ : ℝ) : ℂ) * (weightSum χ n e T - (χ0 : ℂ) * Complex.exp (l * T)) =
      (((p + q + κ : ℝ) : ℂ) * weightSum χ n e T + (l * weightSum χ n e T + (e - 1) * ((κ : ℝ) : ℂ) *
      (∑ L ∈ range n, e ^ (L + 1) * ((ω L T : ℝ) : ℂ) - ∑ L ∈ range n, e ^ (L + 1) * ((χ (L + 1) T : ℝ) : ℂ))) -
        Complex.exp (l * T) * (e * (χ0 : ℂ) * (((p + q + κ : ℝ) : ℂ) + l))) -
      (l * weightSum χ n e T + (e - 1) * ((κ : ℝ) : ℂ) *
      (∑ L ∈ range n, e ^ (L + 1) * ((ω L T : ℝ) : ℂ) - ∑ L ∈ range n, e ^ (L + 1) * ((χ (L + 1) T : ℝ) : ℂ))) +
      Complex.exp (l * T) * ((e - 1) * (χ0 : ℂ) * ((p + q + κ : ℝ) : ℂ) + e * (χ0 : ℂ) * l) := by ring
  have e1' : (p + q + κ) * ‖weightSum χ n e T - (χ0 : ℂ) * Complex.exp (l * T)‖ =
      ‖((p + q + κ : ℝ) : ℂ) * (weightSum χ n e T - (χ0 : ℂ) * Complex.exp (l * T))‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hP.le]
  rw [e1', e0]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add key m1)) m2).trans ?_)
  have k1 := mul_le_mul_of_nonneg_left hb1T (abs_nonneg θ)
  have k2 := mul_le_mul_of_nonneg_left hb2T (by positivity : 0 ≤ |θ| * ((speed p q κ + spread p q κ) * |θ|))
  have k3 : |θ| * (κ * p) * (1 / T) * T = |θ| * (κ * p) := by field_simp
  have k4 : 0 ≤ χ0 * (p + q + κ) * |θ| := by positivity
  have k5 : 0 ≤ χ0 * (speed p q κ + spread p q κ) * |θ| := by positivity
  linarith

/-- The stages at which `transport_charFun` cuts the chain. -/
theorem exists_cut : ∃ m : ℝ → ℕ, ∀ T : ℝ, 0 < T → ∀ n, m T ≤ n → ∀ t ∈ Icc 0 T, χ n t ≤ 1 / T := by
  have : ∀ T : ℝ, ∃ n0 : ℕ, 0 < T → ∀ n, n0 ≤ n → ∀ t ∈ Icc 0 T, χ n t ≤ 1 / T := fun T => by
    by_cases hT : 0 < T
    · obtain ⟨n0, hn⟩ := h.small T (1 / T) (by positivity)
      exact ⟨n0, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hT⟩
  choose m hm using this
  exact ⟨m, hm⟩

theorem transport_charFun {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {n : ℕ → ℕ}
    (hn : ∀ j, 0 < T j → ∀ t ∈ Icc 0 (T j), χ (n j) t ≤ 1 / T j) (u : ℝ) :
    Tendsto (fun j => weightSum χ (n j) (Complex.exp (((u / Real.sqrt (T j) : ℝ) : ℂ) * Complex.I)) (T j) -
      (χ0 : ℂ) * Complex.exp (symb p q κ (u / Real.sqrt (T j)) * T j)) atTop (𝓝 0) := by
  have hP : 0 < p + q + κ := by linarith [h.p_pos, h.q_nonneg, h.κ_pos]
  have hχ0 := h.χ0_pos
  obtain ⟨C, hC, hdef⟩ := symb_defect h.p_pos h.q_nonneg h.κ_pos
  obtain ⟨K2, hK2⟩ := h.err_one
  set S := speed p q κ + spread p q κ
  have hs : Tendsto (fun j => Real.sqrt (T j)) atTop atTop := Real.tendsto_sqrt_atTop.comp hT
  have hi : Tendsto (fun j => (Real.sqrt (T j))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  rw [Metric.tendsto_atTop']
  intro ε hε
  set ε1 := ε * (p + q + κ) / (2 * (|u| + 1)) with hε1
  have hu : 0 < |u| + 1 := by positivity
  have hε1p : 0 < ε1 := by positivity
  obtain ⟨K1, hK1⟩ := h.err_main ε1 hε1p
  -- the remaining terms, as a polynomial in `1 / √T`
  have hlim : Tendsto (fun j => (C * |u| ^ 3 * χ0 + |u| * (κ * p) + |u| * K1 + S * |u| ^ 2 * K2 +
      χ0 * ((3 * S + κ + 2 * (p + q + κ)) * |u|)) * (Real.sqrt (T j))⁻¹ +
      S * |u| ^ 2 * K2 * (Real.sqrt (T j))⁻¹ ^ 2) atTop (𝓝 0) := by
    have := (hi.const_mul (C * |u| ^ 3 * χ0 + |u| * (κ * p) + |u| * K1 + S * |u| ^ 2 * K2 +
      χ0 * ((3 * S + κ + 2 * (p + q + κ)) * |u|))).add ((hi.pow 2).const_mul (S * |u| ^ 2 * K2))
    simpa using this
  have ev := (hlim.eventually_lt_const (by positivity : (0 : ℝ) < ε * (p + q + κ) / 2)).and
    ((hT.eventually_gt_atTop 0).and (hs.eventually_ge_atTop |u|))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN j hj.le
  have hsp : 0 < Real.sqrt (T j) := Real.sqrt_pos.2 h2
  have hθ : |u / Real.sqrt (T j)| = |u| * (Real.sqrt (T j))⁻¹ := by
    rw [abs_div, abs_of_pos hsp, div_eq_mul_inv]
  have hθ1 : |u / Real.sqrt (T j)| ≤ 1 := by rw [abs_div, abs_of_pos hsp]; exact div_le_one_of_le₀ h3 hsp.le
  have key := h.weightSum_sub_le hC hdef h2 (hn j h2) (hK1 (T j) h2.le (n j)) (hK2 (T j) h2.le (n j)) hθ1
  rw [hθ] at key
  rw [dist_zero_right]
  set y := (Real.sqrt (T j))⁻¹ with hy
  have hy0 : 0 < y := by positivity
  have hyT : y ^ 2 * T j = 1 := by rw [hy, inv_pow, Real.sq_sqrt h2.le, inv_mul_cancel₀ h2.ne']
  have hyS : y * Real.sqrt (T j) = 1 := inv_mul_cancel₀ hsp.ne'
  have e1 : C * (|u| * y) ^ 3 * χ0 * T j = C * |u| ^ 3 * χ0 * y := by
    linear_combination C * |u| ^ 3 * χ0 * y * hyT
  have e2 : |u| * y * (ε1 * Real.sqrt (T j) + K1) = |u| * ε1 + |u| * K1 * y := by
    linear_combination |u| * ε1 * hyS
  have e3 : S * (|u| * y) ^ 2 * (K2 * (Real.sqrt (T j) + 1)) = S * |u| ^ 2 * K2 * y + S * |u| ^ 2 * K2 * y ^ 2 := by
    linear_combination S * |u| ^ 2 * K2 * y * hyS
  have e4 : |u| * ε1 ≤ ε * (p + q + κ) / 2 := by
    have : (|u| + 1) * ε1 = ε * (p + q + κ) / 2 := by rw [hε1]; field_simp
    linarith
  rw [e1, e2, e3] at key
  refine lt_of_mul_lt_mul_left (lt_of_le_of_lt key ?_) hP.le
  linarith

end TransportData

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
