/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.FullLinear
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.RedLinear
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Entropy

/-!
# The two models at long times, uniformly in the stage

`UnifLim A S0 a v q` says that `A L t / S0` is uniformly close to `P((a t - L) / √(v t), -q)` for large `t`. The full
model has this property with `a = c`, `v = c / r²`, `q = R`, and the reduced chain with `a = v = f'(0)` and
`q = -f''(0) S0 / f'(0)`.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem abs_Phi_sub_le (a b : ℝ) : |Phi a - Phi b| ≤ |a - b| := by
  have h : ∀ x, ‖phi x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (phi_pos x).le, phi]
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith [sq_nonneg x]))).trans
      (inv_le_one_of_one_le₀ ?_)
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Phi) (f' := phi) (C := 1) (s := univ)
    (fun x _ => (hasDerivAt_Phi x).hasDerivWithinAt) (fun x _ => h x) convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- On a bounded interval `psi β` increases at least linearly. -/
theorem psi_lower (β : ℝ) (S0 : ℝ) : ∃ m : ℝ, 0 < m ∧ ∀ a ∈ Icc 0 S0, ∀ b ∈ Icc 0 S0, m * |a - b| ≤ |psi β a - psi β b| := by
  refine ⟨Real.exp (-(|β| * S0)), Real.exp_pos _, ?_⟩
  have hm : MonotoneOn (fun u => psi β u - Real.exp (-(|β| * S0)) * u) (Icc 0 S0) := by
    have hd : ∀ u, HasDerivAt (fun u => psi β u - Real.exp (-(|β| * S0)) * u)
        (Real.exp (-(β * u)) - Real.exp (-(|β| * S0))) u := fun u =>
      ((hasDerivAt_psi β u).fun_sub ((hasDerivAt_id' u).const_mul _)).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 S0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    rw [(hd x).deriv, sub_nonneg]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc β * x ≤ |β| * x := mul_le_mul_of_nonneg_right (le_abs_self β) hx'.1
      _ ≤ _ := mul_le_mul_of_nonneg_left hx'.2 (abs_nonneg β)
  have key : ∀ a ∈ Icc 0 S0, ∀ b ∈ Icc 0 S0, b ≤ a → Real.exp (-(|β| * S0)) * |a - b| ≤ |psi β a - psi β b| := by
    intro a ha b hb hab
    have := hm hb ha hab
    simp only at this
    rw [abs_of_nonneg (sub_nonneg.2 hab), abs_of_nonneg (sub_nonneg.2 ((psi_strictMono β).monotone hab))]
    linarith
  intro a ha b hb
  rcases le_total b a with h | h
  · exact key a ha b hb h
  · rw [abs_sub_comm a, abs_sub_comm (psi β a)]; exact key b hb a ha h

theorem P_mem (z q : ℝ) : P z q ∈ Icc 0 1 := ⟨(P_pos' z q).le, (P_lt_one z q).le⟩

theorem psi_P_one (z q : ℝ) : psi (-q) (P z q) = psi (-q) 1 * Phi z := by
  have := psi_P (-q) z one_pos
  simpa using this

theorem P_lipschitz (q : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z z', |P z q - P z' q| ≤ K * |z - z'| := by
  obtain ⟨m, hm, h⟩ := psi_lower (-q) 1
  have h1 : 0 < psi (-q) 1 := psi_pos one_pos
  refine ⟨psi (-q) 1 / m, by positivity, fun z z' => ?_⟩
  have h2 := h _ (P_mem z q) _ (P_mem z' q)
  rw [psi_P_one, psi_P_one, ← mul_sub, abs_mul, abs_of_pos h1] at h2
  have h3 := mul_le_mul_of_nonneg_left (abs_Phi_sub_le z z') h1.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

/-- `P` in its first argument is comparable to `Phi`. -/
theorem P_comparable (q : ℝ) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ z, a * Phi z ≤ P z q ∧ P z q ≤ b * Phi z := by
  obtain ⟨m, hm, h⟩ := psi_lower (-q) 1
  have h1 : 0 < psi (-q) 1 := psi_pos one_pos
  refine ⟨psi (-q) 1 * Real.exp (-|q|), psi (-q) 1 / m, by positivity, by positivity, fun z => ⟨?_, ?_⟩⟩
  · -- the slope of `psi` on `[0, 1]` is at most `exp |q|`
    have hm : MonotoneOn (fun u => Real.exp |q| * u - psi (-q) u) (Icc 0 1) := by
      have hd : ∀ u, HasDerivAt (fun u => Real.exp |q| * u - psi (-q) u) (Real.exp |q| - Real.exp (-(-q * u))) u := fun u =>
        (((hasDerivAt_id' u).const_mul _).fun_sub (hasDerivAt_psi (-q) u)).congr_deriv (by ring)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx' := interior_subset hx
      rw [(hd x).deriv, sub_nonneg]
      refine Real.exp_le_exp.2 ?_
      have : q * x ≤ |q| * x := mul_le_mul_of_nonneg_right (le_abs_self q) hx'.1
      have h2 : |q| * x ≤ |q| * 1 := mul_le_mul_of_nonneg_left hx'.2 (abs_nonneg q)
      linarith
    have h2 := hm (left_mem_Icc.2 zero_le_one) (P_mem z q) (P_mem z q).1
    simp only [mul_zero, psi_zero, sub_zero, psi_P_one] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-|q|)).le
    have h4 : Real.exp (-|q|) * Real.exp |q| = 1 := by rw [← Real.exp_add]; simp
    have h5 : Real.exp (-|q|) * (Real.exp |q| * P z q) = P z q := by rw [← mul_assoc, h4, one_mul]
    linarith
  · have h2 := h _ (P_mem z q) 0 (left_mem_Icc.2 zero_le_one)
    rw [psi_P_one, psi_zero, sub_zero, sub_zero, abs_of_nonneg (P_mem z q).1,
      abs_of_nonneg (mul_nonneg h1.le (Phi_pos z).le)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith

theorem tendsto_P_atBot (q : ℝ) : Tendsto (fun z => P z q) atBot (𝓝 0) := by
  obtain ⟨a, b, _, _, h⟩ := P_comparable q
  refine squeeze_zero (fun z => (P_pos' z q).le) (fun z => (h z).2) ?_
  simpa using tendsto_Phi_atBot.const_mul b

theorem continuous_P_left (q : ℝ) : Continuous fun z => P z q := by
  obtain ⟨K, hK, h⟩ := P_lipschitz q
  exact (LipschitzWith.of_dist_le_mul (K := ⟨K, hK⟩) fun z z' => h z z').continuous

/-- `A L t / S0` is close to `P((a t - L) / √(v t), -q)` for large `t`, uniformly in `L`. -/
def UnifLim (A : ℕ → ℝ → ℝ) (S0 a v q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T0 : ℝ, 0 < T0 ∧ ∀ t, T0 ≤ t → ∀ L : ℕ, |A L t / S0 - P ((a * t - L) / Real.sqrt (v * t)) (-q)| ≤ ε

/-- Undoing the change of variable. -/
theorem unifLim_of_psi {A : ℕ → ℝ → ℝ} {S0 a v β : ℝ} (hS0 : 0 < S0) (hA : ∀ L t, 0 ≤ t → A L t ∈ Icc 0 S0)
    (h : ∀ ε : ℝ, 0 < ε → ∃ T0 : ℝ, 0 < T0 ∧ ∀ t, T0 ≤ t → ∀ L : ℕ,
      |psi β (A L t) / psi β S0 - Phi ((a * t - L) / Real.sqrt (v * t))| ≤ ε) : UnifLim A S0 a v (β * S0) := by
  intro ε hε
  obtain ⟨m, hm, hlow⟩ := psi_lower β S0
  have h1 : 0 < psi β S0 := psi_pos hS0
  obtain ⟨T0, hT0, hT⟩ := h (m * S0 * ε / psi β S0) (by positivity)
  refine ⟨T0, hT0, fun t ht L => ?_⟩
  have h2 := hT t ht L
  set z := (a * t - L) / Real.sqrt (v * t)
  have h3 : S0 * P z (-(β * S0)) ∈ Icc 0 S0 :=
    ⟨mul_nonneg hS0.le (P_mem _ _).1, mul_le_of_le_one_right hS0.le (P_mem _ _).2⟩
  have h4 := hlow _ (hA L t (hT0.le.trans ht)) _ h3
  rw [psi_P β z hS0] at h4
  have h5 : |psi β (A L t) - psi β S0 * Phi z| ≤ m * S0 * ε := by
    have e : psi β (A L t) - psi β S0 * Phi z = psi β S0 * (psi β (A L t) / psi β S0 - Phi z) := by
      rw [mul_sub, mul_div_cancel₀ _ h1.ne']
    rw [e, abs_mul, abs_of_pos h1]
    refine (mul_le_mul_of_nonneg_left h2 h1.le).trans (le_of_eq ?_)
    field_simp
  have h6 : A L t / S0 - P z (-(β * S0)) = (A L t - S0 * P z (-(β * S0))) / S0 := by field_simp
  rw [h6, abs_div, abs_of_pos hS0, div_le_iff₀ hS0]
  refine le_of_mul_le_mul_left (h4.trans (h5.trans (le_of_eq (by ring)))) hm

theorem Kin.c_pos (k : Kin) : 0 < k.c := by
  have := k.KM_pos; have := k.E_pos; have := k.kcat_pos
  unfold Kin.c; positivity

theorem Kin.speed_eq (k : Kin) : speed (k.kon * k.E) k.koff k.kcat = k.c := by
  have h1 := k.KM_pos; have h2 := k.E_pos; have h3 := k.kon_pos
  have e : k.kon * k.E + k.koff + k.kcat = k.kon * (k.KM + k.E) := by linear_combination -k.kon_mul_KM
  rw [speed, e, Kin.c]; field_simp

theorem Kin.two_spread_eq (k : Kin) : 2 * spread (k.kon * k.E) k.koff k.kcat = k.c / k.rsq := by
  have h1 := k.KM_pos; have h2 := k.E_pos; have h3 := k.kon_pos
  have e : k.kon * k.E + k.koff + k.kcat = k.kon * (k.KM + k.E) := by linear_combination -k.kon_mul_KM
  rw [spread, k.speed_eq, e, Kin.rsq, Kin.c]
  field_simp
  ring

theorem Kin.R_eq (k : Kin) (S0 : ℝ) : k.R S0 = k.beta * S0 := by rw [Kin.R, Kin.beta]; ring

/-- The full model at long times. -/
theorem FullChain.unifLim {k : Kin} {S0 : ℝ} {A B : ℕ → ℝ → ℝ} (h : FullChain k S0 A B) (hS0 : 0 < S0) :
    UnifLim A S0 k.c (k.c / k.rsq) (k.R S0) := by
  rw [k.R_eq]
  refine unifLim_of_psi hS0 (fun L t ht => ⟨h.nonneg L t ht, h.le_dose L ht⟩) fun ε hε => ?_
  have := (h.transportData hS0).uniform hε
  rwa [k.speed_eq, k.two_spread_eq] at this

theorem speed_red {c : ℝ} (hc : 0 < c) : speed c 0 c = c / 2 := by rw [speed]; field_simp; ring

theorem spread_red {c : ℝ} (hc : 0 < c) : 2 * spread c 0 c = c / 4 := by
  rw [spread, speed_red hc]; field_simp; ring

/-- The reduced chain at long times. -/
theorem RedChain.unifLim {f : ℝ → ℝ} {S0 : ℝ} {M : ℕ → ℝ → ℝ} (h : RedChain f S0 M) (hf : IsLaw f) (hS0 : 0 < S0) :
    UnifLim M S0 (slope0 f) (slope0 f) (redBeta f * S0) := by
  have hc : 0 < slope0 f := hf.2.2 0 le_rfl
  refine unifLim_of_psi hS0 (fun L t ht => ⟨h.nonneg L t ht, h.le_dose L ht⟩) fun ε hε => ?_
  obtain ⟨T0, hT0, hT⟩ := (h.transportData hf hS0).uniform (half_pos hε)
  rw [speed_red hc, spread_red hc] at hT
  have heven : ∀ t, T0 ≤ t → ∀ L : ℕ, |psi (redBeta f) (M (2 * L) t) / psi (redBeta f) S0 -
      Phi ((slope0 f * t - (2 * L : ℕ)) / Real.sqrt (slope0 f * t))| ≤ ε / 2 := fun t ht L => by
    have h1 := hT t ht L
    have e : (slope0 f / 2 * t - L) / Real.sqrt (slope0 f / 4 * t) =
        (slope0 f * t - (2 * L : ℕ)) / Real.sqrt (slope0 f * t) := by
      have e1 : slope0 f / 4 * t = (1 / 2) ^ 2 * (slope0 f * t) := by ring
      rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      push_cast
      rw [div_mul_eq_div_div]
      congr 1; ring
    rwa [e] at h1
  have hs : Tendsto (fun t => (Real.sqrt (slope0 f * t))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hc))
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hs.eventually_lt_const (half_pos hε))
  refine ⟨max T0 T1, lt_max_of_lt_left hT0, fun t ht N => ?_⟩
  have ht0 := (le_max_left _ _).trans ht
  have ht1 := hT1 t ((le_max_right _ _).trans ht)
  have htp : 0 ≤ t := hT0.le.trans ht0
  have hsp : 0 < Real.sqrt (slope0 f * t) := Real.sqrt_pos.2 (mul_pos hc (hT0.trans_le ht0))
  obtain ⟨L, rfl | rfl⟩ := N.even_or_odd'
  · exact (heven t ht0 L).trans (by linarith)
  · have g1 := abs_le.1 (heven t ht0 L)
    have g2 := abs_le.1 (heven t ht0 (L + 1))
    have hp : 0 < psi (redBeta f) S0 := psi_pos hS0
    have m1 : psi (redBeta f) (M (2 * L + 1) t) / psi (redBeta f) S0 ≤ psi (redBeta f) (M (2 * L) t) / psi (redBeta f) S0 :=
      div_le_div_of_nonneg_right ((psi_strictMono _).monotone (h.anti_succ _ t htp)) hp.le
    have m2 : psi (redBeta f) (M (2 * (L + 1)) t) / psi (redBeta f) S0 ≤
        psi (redBeta f) (M (2 * L + 1) t) / psi (redBeta f) S0 :=
      div_le_div_of_nonneg_right ((psi_strictMono _).monotone (h.anti_succ (2 * L + 1) t htp)) hp.le
    have p1 := abs_le.1 (abs_Phi_sub_le ((slope0 f * t - (2 * L : ℕ)) / Real.sqrt (slope0 f * t))
      ((slope0 f * t - (2 * L + 1 : ℕ)) / Real.sqrt (slope0 f * t)))
    have p2 := abs_le.1 (abs_Phi_sub_le ((slope0 f * t - (2 * (L + 1) : ℕ)) / Real.sqrt (slope0 f * t))
      ((slope0 f * t - (2 * L + 1 : ℕ)) / Real.sqrt (slope0 f * t)))
    have e1 : |(slope0 f * t - (2 * L : ℕ)) / Real.sqrt (slope0 f * t) -
        (slope0 f * t - (2 * L + 1 : ℕ)) / Real.sqrt (slope0 f * t)| = (Real.sqrt (slope0 f * t))⁻¹ := by
      rw [← sub_div]; push_cast
      rw [show slope0 f * t - 2 * L - (slope0 f * t - (2 * L + 1)) = 1 by ring, abs_div, abs_one, abs_of_pos hsp, one_div]
    have e2 : |(slope0 f * t - (2 * (L + 1) : ℕ)) / Real.sqrt (slope0 f * t) -
        (slope0 f * t - (2 * L + 1 : ℕ)) / Real.sqrt (slope0 f * t)| = (Real.sqrt (slope0 f * t))⁻¹ := by
      rw [← sub_div]; push_cast
      rw [show slope0 f * t - 2 * (L + 1) - (slope0 f * t - (2 * L + 1)) = -1 by ring, abs_div, abs_neg, abs_one,
        abs_of_pos hsp, one_div]
    rw [e1] at p1
    rw [e2] at p2
    rw [abs_le]
    constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, p1.1, p1.2, p2.1, p2.2]

/-- The limit along a sequence for which the argument converges. -/
theorem UnifLim.tendsto {A : ℕ → ℝ → ℝ} {S0 a v q z : ℝ} (h : UnifLim A S0 a v q) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {n : ℕ → ℕ} (hz : Tendsto (fun L => (a * t L - n L) / Real.sqrt (v * t L)) atTop (𝓝 z)) :
    Tendsto (fun L => A (n L) (t L) / S0) atTop (𝓝 (P z (-q))) := by
  have h1 : Tendsto (fun L => A (n L) (t L) / S0 - P ((a * t L - n L) / Real.sqrt (v * t L)) (-q)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨T0, _, hT⟩ := h (ε / 2) (half_pos hε)
    filter_upwards [ht.eventually_ge_atTop T0] with L hL
    rw [Real.dist_eq, sub_zero]
    exact (hT (t L) hL (n L)).trans_lt (by linarith)
  have h2 := h1.add (((continuous_P_left (-q)).tendsto z).comp hz)
  rw [zero_add] at h2
  refine h2.congr fun L => ?_
  simp only [Function.comp]; ring

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
