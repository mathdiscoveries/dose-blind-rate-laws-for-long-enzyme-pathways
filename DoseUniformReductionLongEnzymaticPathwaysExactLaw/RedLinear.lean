/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.RedChain
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Decay
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Psi
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.WeightLaw

/-!
# The reduced chain: energy decay and exponential variable

With `β = -f''(0) / f'(0)` the functions `psi β (M_n)` solve the linear chain with rate `f'(0)` up to small errors.
Two neighbouring stages together form one step of `TransportData`, with the rates `p = κ = f'(0)` and `q = 0`. The
energy is the sum of `∫₀^{x_i} f` over the first stages.
-/

@[expose] public section

open Set Filter Topology Finset

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The exponent `β = -f''(0) / f'(0)` of the change of variable for the law `f`. -/
noncomputable def redBeta (f : ℝ → ℝ) : ℝ := -(curv0 f / slope0 f)

/-- The rates `f(x_0), f(x_1), …`, preceded by `0`. -/
noncomputable def rate (f : ℝ → ℝ) (M : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | i + 1, t => f (M i t - M (i + 1) t)

/-- The energy of the first `n` stages. -/
noncomputable def redH (f : ℝ → ℝ) (M : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, prim f (M i t - M (i + 1) t)

/-- The dissipation of the first `n` stages. -/
noncomputable def redY (f : ℝ → ℝ) (M : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, (rate f M (i + 1) t - rate f M i t) ^ 2

/-- The error of the linear equation for `psi β (M_{i+1})`. -/
noncomputable def redE (f : ℝ → ℝ) (M : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(redBeta f * M (i + 1) t)) *
    (f (M i t - M (i + 1) t) - slope0 f * psi (redBeta f) (M i t - M (i + 1) t))

theorem mul_le_div_mul {a c x y : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (h : c * x ≤ y) : a * x ≤ a / c * y := by
  have h1 := mul_le_mul_of_nonneg_left h (div_nonneg ha hc.le)
  rwa [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at h1

namespace RedChain

variable {f : ℝ → ℝ} {S0 : ℝ} {M : ℕ → ℝ → ℝ} (h : RedChain f S0 M) (hf : IsLaw f)
include h

theorem sum_diff_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ∑ i ∈ range n, (M i t - M (i + 1) t) ≤ S0 := by
  rw [Finset.sum_range_sub' (fun i => M i t), h.zero]
  linarith [h.nonneg n t ht]

theorem hasDerivAt_diff (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t => M i t - M (i + 1) t) (rate f M i t - rate f M (i + 1) t) t := by
  cases i with
  | zero =>
    have hA : HasDerivAt (M 0) 0 t := by
      have : M 0 = fun _ => S0 := funext h.zero
      rw [this]; exact hasDerivAt_const t S0
    exact hA.fun_sub (h.d 0 t ht)
  | succ i => exact (h.d i t ht).fun_sub (h.d (i + 1) t ht)

include hf

theorem rate_nonneg (i : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rate f M i t := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact hf.nonneg (h.diff_mem i ht).1

theorem hasDerivAt_redH (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (redH f M n)
    (-∑ i ∈ range n, rate f M (i + 1) t * (rate f M (i + 1) t - rate f M i t)) t := by
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  refine ((hasDerivAt_prim hf.1.continuousOn (h.diff_mem i ht).1).comp t (h.hasDerivAt_diff i ht)).congr_deriv ?_
  simp only [rate]; ring

/-- The sums that bound the linearisation errors have small time integrals. -/
theorem exists_antideriv_sum (hS0 : 0 < S0) : ∃ K0 h0 m X0 : ℝ, 0 ≤ K0 ∧ 0 ≤ h0 ∧ 0 < m ∧ 0 ≤ X0 ∧
    (∀ (i : ℕ) (t : ℝ), 0 ≤ t → m * (M i t - M (i + 1) t) ≤ rate f M (i + 1) t) ∧
    (∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∑ i ∈ range n, rate f M (i + 1) t ^ 2 ≤ X0) ∧
    ∀ (n : ℕ) (η K T : ℝ), 0 ≤ η → 0 ≤ K → 0 ≤ T → ∃ b b' : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t) ∧
      (∀ t ∈ Icc 0 T, η * ∑ i ∈ range n, rate f M (i + 1) t ^ 2 + K * redY f M n t ≤ b' t) ∧
      b T - b 0 ≤ K0 * η * (Real.sqrt T + 1) + K * h0 := by
  obtain ⟨m, Kf, hm, hKf, hb⟩ := hf.exists_linear_bounds S0
  have hlo : ∀ (i : ℕ) (t : ℝ), 0 ≤ t → m * (M i t - M (i + 1) t) ≤ rate f M (i + 1) t := fun i t ht =>
    (hb _ (h.diff_mem i ht)).1
  have hhi : ∀ (i : ℕ) (t : ℝ), 0 ≤ t → rate f M (i + 1) t ≤ Kf * (M i t - M (i + 1) t) := fun i t ht =>
    (hb _ (h.diff_mem i ht)).2
  have hsq : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∑ i ∈ range n, (M i t - M (i + 1) t) ^ 2 ≤ S0 * S0 := fun n t ht => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_diff_le n ht) hS0.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h.diff_mem i ht).2 (h.diff_mem i ht).1
  have hsum : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∑ i ∈ range n, rate f M (i + 1) t ≤ Kf * S0 := fun n t ht => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_diff_le n ht) hKf.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hhi i t ht
  have hX : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∑ i ∈ range n, rate f M (i + 1) t ^ 2 ≤ Kf ^ 2 * (S0 * S0) := fun n t ht => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsq n t ht) (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (h.rate_nonneg hf (i + 1) ht) (hhi i t ht) 2
  have hplo : ∀ (i : ℕ) (t : ℝ), 0 ≤ t → m / 2 * (M i t - M (i + 1) t) ^ 2 ≤ prim f (M i t - M (i + 1) t) := fun i t ht =>
    le_prim (G := fun s => m / 2 * s ^ 2) (G' := fun s => m * s) hf.1.continuousOn (by simp)
      (fun s _ => ((hasDerivAt_pow 2 s).const_mul (m / 2)).congr_deriv (by push_cast; ring))
      (fun s hs => (hb s hs).1) (h.diff_mem i ht)
  have hphi : ∀ (i : ℕ) (t : ℝ), 0 ≤ t → prim f (M i t - M (i + 1) t) ≤ Kf / 2 * (M i t - M (i + 1) t) ^ 2 := fun i t ht =>
    prim_le (G := fun s => Kf / 2 * s ^ 2) (G' := fun s => Kf * s) hf.1.continuousOn (by simp)
      (fun s _ => ((hasDerivAt_pow 2 s).const_mul (Kf / 2)).congr_deriv (by push_cast; ring))
      (fun s hs => (hb s hs).2) (h.diff_mem i ht)
  have hH0 : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → 0 ≤ redH f M n t := fun n t ht =>
    Finset.sum_nonneg fun i _ => le_trans (by positivity) (hplo i t ht)
  have hHX : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → redH f M n t ≤ Kf / 2 / m ^ 2 * ∑ i ∈ range n, rate f M (i + 1) t ^ 2 :=
    fun n t ht => by
    rw [redH, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (hphi i t ht).trans ?_
    have h1 := pow_le_pow_left₀ (mul_nonneg hm.le (h.diff_mem i ht).1) (hlo i t ht) 2
    rw [mul_pow] at h1
    exact mul_le_div_mul (by positivity) (by positivity) h1
  have hXH : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∑ i ∈ range n, rate f M (i + 1) t ^ 2 ≤ 2 * Kf ^ 2 / m * redH f M n t :=
    fun n t ht => by
    rw [redH, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := pow_le_pow_left₀ (h.rate_nonneg hf (i + 1) ht) (hhi i t ht) 2
    have h2 := mul_le_mul_of_nonneg_left (hplo i t ht) (by positivity : 0 ≤ 2 * Kf ^ 2 / m)
    have e : 2 * Kf ^ 2 / m * (m / 2 * (M i t - M (i + 1) t) ^ 2) = (Kf * (M i t - M (i + 1) t)) ^ 2 := by field_simp
    linarith
  have hY0 : ∀ (n : ℕ) (t : ℝ), 0 ≤ redY f M n t := fun n t => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨K0, hK0, key⟩ := exists_antideriv (κ := 1 / 2) (a := 2 * Kf ^ 2 / m)
    (M := (Kf / 2 / m ^ 2) ^ 3 * (4 * (Kf * S0) ^ 4)) (h0 := Kf / 2 / m ^ 2 * (Kf ^ 2 * (S0 * S0)))
    (by norm_num) (by positivity) (by positivity)
  refine ⟨K0, Kf / 2 / m ^ 2 * (Kf ^ 2 * (S0 * S0)) / (1 / 2), m, Kf ^ 2 * (S0 * S0), hK0, by positivity, hm,
    by positivity, hlo, hX, fun n η K T hη hK hT => ?_⟩
  obtain ⟨b, b', h1, h2, h3⟩ := key (redH f M n) _ (fun t => ∑ i ∈ range n, rate f M (i + 1) t ^ 2) (redY f M n)
    (fun t ht => h.hasDerivAt_redH hf n ht) (hH0 n)
    (fun t ht => neg_le_neg (half_sum_le (C := fun i => rate f M i t) rfl n))
    (fun t ht => by
      have h4 := pow_le_pow_left₀ (hH0 n t ht) (hHX n t ht) 3
      rw [mul_pow] at h4
      have h5 := sum_sq_cube_le (C := fun i => rate f M i t) rfl (fun i => h.rate_nonneg hf i ht) n (hsum n t ht)
      refine h4.trans ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_))
      rw [redY]; ring)
    (hXH n) ((hHX n 0 le_rfl).trans (mul_le_mul_of_nonneg_left (hX n 0 le_rfl) (by positivity))) η K T hη hK hT
  exact ⟨b, b', h1, h2, h3.trans (le_of_eq (by ring))⟩

/-- The errors of the linear equations have small time integrals. -/
theorem err_sum (hS0 : 0 < S0) : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ T : ℝ, 0 ≤ T → ∀ n : ℕ, ∃ b b' : ℝ → ℝ,
    (∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t) ∧ (∀ t ∈ Icc 0 T, ∑ i ∈ range n, |redE f M i t| ≤ b' t) ∧
      b T - b 0 ≤ ε * Real.sqrt T + K := by
  intro ε hε
  obtain ⟨K0, h0, m, X0, hK0, hh0, hm, hX0, hlo, hX, key⟩ := h.exists_antideriv_sum hf hS0
  set G := Real.exp (|redBeta f| * S0) with hG
  have hG0 : 0 < G := Real.exp_pos _
  set ε1 := ε * m ^ 2 / (2 * G * (K0 + 1)) with hε1
  have hε10 : 0 < ε1 := by positivity
  obtain ⟨K1, hK1, hpsi⟩ := hf.sub_psi_le hS0 hε10
  set η := ε * m ^ 4 / (2 * G * (K1 + 1) * (K0 + 1)) with hη
  have hη0 : 0 < η := by positivity
  set a1 := G * (ε1 / m ^ 2 + K1 / m ^ 4 * η) with ha1
  set a2 := G * (K1 / m ^ 4 * (4 * X0 ^ 2 / η)) with ha2
  have ha10 : 0 ≤ a1 := by positivity
  have ha20 : 0 ≤ a2 := by positivity
  have ha1K : K0 * a1 ≤ ε := by
    have e1 : G * (ε1 / m ^ 2) * (K0 + 1) = ε / 2 := by rw [hε1]; field_simp
    have e2 : G * (1 / m ^ 4 * η) * (K1 + 1) * (K0 + 1) = ε / 2 := by rw [hη]; field_simp
    have e3 : a1 * (K0 + 1) + G * (1 / m ^ 4 * η) * (K0 + 1) = ε := by rw [ha1]; linear_combination e1 + e2
    have e4 : 0 ≤ G * (1 / m ^ 4 * η) * (K0 + 1) := by positivity
    linarith
  refine ⟨ε + a2 * h0, fun T hT n => ?_⟩
  obtain ⟨b, b', h1, h2, h3⟩ := key n a1 a2 T ha10 ha20 hT
  refine ⟨b, b', h1, fun t ht => (?_ : _ ≤ _).trans (h2 t ht), h3.trans ?_⟩
  · have c1 := sum_pow_four_le (C := fun i => rate f M i t) rfl n hη0 (hX n t ht.1)
    have c2 : ∑ i ∈ range n, |redE f M i t| ≤
        G * (ε1 / m ^ 2 * ∑ i ∈ range n, rate f M (i + 1) t ^ 2 + K1 / m ^ 4 * ∑ i ∈ range n, rate f M (i + 1) t ^ 4) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hx := h.diff_mem i ht.1
      have g1 := hpsi _ hx
      have g2 := hlo i t ht.1
      have g3 : Real.exp (-(redBeta f * M (i + 1) t)) ≤ G := by
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_neg, abs_mul, abs_of_nonneg (h.nonneg (i + 1) t ht.1)]
        exact mul_le_mul_of_nonneg_left (h.le_dose (i + 1) ht.1) (abs_nonneg _)
      rw [redE, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul g3 (g1.trans ?_) (abs_nonneg _) hG0.le
      have g4 := pow_le_pow_left₀ (mul_nonneg hm.le hx.1) g2 2
      have g5 := pow_le_pow_left₀ (mul_nonneg hm.le hx.1) g2 4
      rw [mul_pow] at g4 g5
      have g6 : ε1 * (M i t - M (i + 1) t) ^ 2 ≤ ε1 / m ^ 2 * rate f M (i + 1) t ^ 2 := mul_le_div_mul hε10.le (by positivity) g4
      have g7 : K1 * (M i t - M (i + 1) t) ^ 4 ≤ K1 / m ^ 4 * rate f M (i + 1) t ^ 4 := mul_le_div_mul hK1 (by positivity) g5
      exact add_le_add g6 g7
    refine c2.trans ?_
    have c3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c1 (by positivity : 0 ≤ K1 / m ^ 4)) hG0.le
    rw [redY, ha1, ha2]
    linarith
  · have g1 := mul_le_mul_of_nonneg_right ha1K (by positivity : 0 ≤ Real.sqrt T + 1)
    linarith

omit h hf in
theorem sum_pairs (g : ℕ → ℝ) (n : ℕ) : ∑ L ∈ range n, (g (2 * L + 1) + g (2 * L)) = ∑ i ∈ range (2 * n), g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]; ring

omit hf in
theorem hasDerivAt_psi_M (i : ℕ) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fun t => psi (redBeta f) (M (i + 1) t))
    (slope0 f * (psi (redBeta f) (M i t) - psi (redBeta f) (M (i + 1) t)) + redE f M i t) t := by
  refine ((hasDerivAt_psi (redBeta f) (M (i + 1) t)).comp t (h.d i t ht)).congr_deriv ?_
  rw [psi_sub, redE]; ring

/-- Two neighbouring stages of the reduced chain form one step of an almost linear chain. -/
theorem transportData (hS0 : 0 < S0) : TransportData (slope0 f) 0 (slope0 f) (psi (redBeta f) S0)
    (fun L t => psi (redBeta f) (M (2 * L) t)) (fun L t => psi (redBeta f) (M (2 * L + 1) t))
    (fun L => redE f M (2 * L + 1)) (fun L => redE f M (2 * L)) where
  p_pos := hf.2.2 0 le_rfl
  q_nonneg := le_rfl
  κ_pos := hf.2.2 0 le_rfl
  χ0_pos := psi_pos hS0
  zero t := by rw [mul_zero, h.zero]
  initχ L := by rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring, h.init, psi_zero]
  initω L := by rw [h.init, psi_zero]
  dχ L t ht := h.hasDerivAt_psi_M (2 * L + 1) ht
  dω L t ht := (h.hasDerivAt_psi_M (2 * L) ht).congr_deriv (by ring)
  nonneg L t ht := psi_nonneg (h.nonneg _ t ht)
  χ_le_ω L t ht := (psi_strictMono _).monotone (h.anti_succ (2 * L + 1) t ht)
  ω_le_χ L t ht := (psi_strictMono _).monotone (h.anti_succ (2 * L) t ht)
  small T e he := by
    have h1 := (continuous_psi (redBeta f)).tendsto 0
    rw [psi_zero] at h1
    obtain ⟨d, hd, hd'⟩ := Metric.tendsto_nhds_nhds.1 h1 e he
    obtain ⟨n0, hn0⟩ := h.small hf hS0.le (T := T) (half_pos hd)
    refine ⟨n0, fun n hn t ht => ?_⟩
    have h2 := hn0 (2 * n) (by omega) t ht
    have h3 := h.nonneg (2 * n) t ht.1
    have h4 := hd' (x := M (2 * n) t) (by rw [dist_zero_right, Real.norm_of_nonneg h3]; linarith)
    rw [dist_zero_right] at h4
    exact (le_abs_self _).trans h4.le
  err_main ε hε := by
    have hc : 0 < slope0 f := hf.2.2 0 le_rfl
    obtain ⟨K, hK⟩ := h.err_sum hf hS0 (ε / slope0 f) (by positivity)
    refine ⟨slope0 f * K, fun T hT n => ?_⟩
    obtain ⟨b, b', h1, h2, h3⟩ := hK T hT (2 * n)
    refine ⟨fun t => slope0 f * b t, fun t => slope0 f * b' t, fun t ht => (h1 t ht).const_mul _, fun t ht => ?_, ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (h2 t ht) hc.le)
      rw [← sum_pairs, Finset.mul_sum]
      refine Finset.sum_le_sum fun L _ => ?_
      rw [add_zero, ← mul_add, abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hc.le
    · have := mul_le_mul_of_nonneg_left h3 hc.le
      have e : slope0 f * (ε / slope0 f * Real.sqrt T + K) = ε * Real.sqrt T + slope0 f * K := by field_simp
      linarith
  err_one := by
    obtain ⟨K, hK⟩ := h.err_sum hf hS0 1 one_pos
    refine ⟨1 + |K|, fun T hT n => ?_⟩
    obtain ⟨b, b', h1, h2, h3⟩ := hK T hT (2 * n)
    refine ⟨b, b', h1, fun t ht => le_trans ?_ (h2 t ht), h3.trans ?_⟩
    · rw [← sum_pairs]
      exact Finset.sum_le_sum fun L _ => le_add_of_nonneg_right (abs_nonneg _)
    · have g1 := le_abs_self K
      have g2 := mul_nonneg (abs_nonneg K) (Real.sqrt_nonneg T)
      linarith

end RedChain

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
