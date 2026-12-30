/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.TransportLimit
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Density
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The normal limit of the chain

Cut the chain at a stage `n`. The numbers `(χ L - χ (L + 1)) / χ0` for `L < n` and `χ n / χ0` for `L = n` are the
weights of a discrete law on the points `(V T - (L + 1)) / √(2 D T)`. For suitable `n` and times `T → ∞` its
characteristic function converges to that of the standard normal law, so Mathlib's continuity theorem for
characteristic functions gives the limit of `χ L` at time `T` when `(V T - L) / √(2 D T)` converges. A grid argument
makes the limit uniform in the stage `L`.
-/

@[expose] public section

open Set Filter Topology Finset MeasureTheory ProbabilityTheory

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The discrete measure with mass `g L` at the point `x L`, for `L < m`. -/
noncomputable def atoms (m : ℕ) (g x : ℕ → ℝ) : Measure ℝ := ∑ L ∈ range m, ENNReal.ofReal (g L) • Measure.dirac (x L)

theorem atoms_apply {m : ℕ} {g : ℕ → ℝ} (hg : ∀ L, 0 ≤ g L) (x : ℕ → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    atoms m g x A = ENNReal.ofReal (∑ L ∈ range m, g L * A.indicator 1 (x L)) := by
  rw [atoms, Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun L _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, ENNReal.ofReal_mul (hg L), smul_eq_mul]
    by_cases h : x L ∈ A <;> simp [h]
  · intro L _
    exact mul_nonneg (hg L) (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem isProbabilityMeasure_atoms {m : ℕ} {g : ℕ → ℝ} (hg : ∀ L, 0 ≤ g L) (h1 : ∑ L ∈ range m, g L = 1) (x : ℕ → ℝ) :
    IsProbabilityMeasure (atoms m g x) := by
  constructor
  rw [atoms_apply hg x MeasurableSet.univ]
  simp [h1]

theorem charFun_atoms {m : ℕ} {g : ℕ → ℝ} (hg : ∀ L, 0 ≤ g L) (x : ℕ → ℝ) (u : ℝ) :
    charFun (atoms m g x) u = ∑ L ∈ range m, (g L : ℂ) * Complex.exp (u * x L * Complex.I) := by
  rw [charFun_apply_real, atoms, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun L _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hg L), Complex.real_smul]
  · intro L _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

namespace TransportData

variable {p q κ χ0 : ℝ} {χ ω e1 e2 : ℕ → ℝ → ℝ} (h : TransportData p q κ χ0 χ ω e1 e2)

/-- The weight of position `L`, when the chain is cut at stage `n`. -/
noncomputable def weight (χ : ℕ → ℝ → ℝ) (χ0 : ℝ) (n : ℕ) (T : ℝ) (L : ℕ) : ℝ :=
  if L < n then (χ L T - χ (L + 1) T) / χ0 else if L = n then χ n T / χ0 else 0

theorem sum_weight (n : ℕ) (T : ℝ) (f : ℕ → ℂ) :
    ∑ L ∈ range (n + 1), (weight χ χ0 n T L : ℂ) * f L =
      (∑ L ∈ range n, ((χ L T - χ (L + 1) T : ℝ) : ℂ) * f L + ((χ n T : ℝ) : ℂ) * f n) / (χ0 : ℂ) := by
  rw [Finset.sum_range_succ, add_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun L hL => ?_
    rw [weight, ite_eq_left (Finset.mem_range.1 hL)]
    push_cast; ring
  · rw [weight, ite_eq_right (lt_irrefl n), ite_eq_left rfl]
    push_cast; ring

include h

theorem weight_nonneg (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (L : ℕ) : 0 ≤ weight χ χ0 n T L := by
  have := h.χ0_pos
  unfold weight
  split_ifs
  · exact div_nonneg (sub_nonneg.2 (h.anti hT (Nat.le_succ L))) this.le
  · exact div_nonneg (h.nonneg n T hT) this.le
  · exact le_rfl

omit h in
theorem sum_weight_Ico {n L0 : ℕ} (hL : L0 ≤ n) (T : ℝ) :
    ∑ L ∈ Finset.Ico L0 (n + 1), weight χ χ0 n T L = χ L0 T / χ0 := by
  rw [Finset.sum_Ico_succ_top hL, weight, ite_eq_right (lt_irrefl n), ite_eq_left rfl]
  have : ∑ L ∈ Finset.Ico L0 n, weight χ χ0 n T L = ∑ L ∈ Finset.Ico L0 n, (-(χ (L + 1) T / χ0) - -(χ L T / χ0)) := by
    refine Finset.sum_congr rfl fun L hL => ?_
    rw [weight, ite_eq_left (Finset.mem_Ico.1 hL).2]; ring
  rw [this, Finset.sum_Ico_sub (fun L => -(χ L T / χ0)) hL]
  ring

theorem sum_weight_one (n : ℕ) (T : ℝ) : ∑ L ∈ range (n + 1), weight χ χ0 n T L = 1 := by
  rw [Finset.range_eq_Ico, sum_weight_Ico (Nat.zero_le n), h.zero, div_self h.χ0_pos.ne']

/-- The limit along a sequence of times. -/
theorem tendsto_seq {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hT0 : ∀ j, 0 < T j) {L : ℕ → ℕ} {z : ℝ}
    (hz : Tendsto (fun j => (speed p q κ * T j - L j) / Real.sqrt (2 * spread p q κ * T j)) atTop (𝓝 z)) :
    Tendsto (fun j => χ (L j) (T j) / χ0) atTop (𝓝 (Phi z)) := by
  have hV := speed_pos h.p_pos h.q_nonneg h.κ_pos
  have hD := spread_pos h.p_pos h.q_nonneg h.κ_pos
  have hχ0 := h.χ0_pos
  obtain ⟨m, hm⟩ := h.exists_cut
  set n : ℕ → ℕ := fun j => max (m (T j)) (L j) with hn
  set x : ℕ → ℕ → ℝ := fun j l => (speed p q κ * T j - (l + 1)) / Real.sqrt (2 * spread p q κ * T j) with hx
  have hpr : ∀ j, IsProbabilityMeasure (atoms (n j + 1) (weight χ χ0 (n j) (T j)) (x j)) := fun j =>
    isProbabilityMeasure_atoms (h.weight_nonneg _ (hT0 j).le) (h.sum_weight_one _ _) _
  set μs : ℕ → ProbabilityMeasure ℝ := fun j => ⟨_, hpr j⟩ with hμs
  set μ0 : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩ with hμ0
  have hlevy : Tendsto μs atTop (𝓝 μ0) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun u => ?_
    set s := Real.sqrt (2 * spread p q κ) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = 2 * spread p q κ := Real.sq_sqrt (by positivity)
    have h1 := h.transport_charFun hT (n := n)
      (fun j hj => hm (T j) hj (n j) (le_max_left _ _)) (-u / s)
    have h2 : ∀ j, charFun (μs j : Measure ℝ) u = charFun (μ0 : Measure ℝ) u +
        Complex.exp ((u * (speed p q κ * T j / Real.sqrt (2 * spread p q κ * T j)) : ℝ) * Complex.I) / (χ0 : ℂ) *
        (weightSum χ (n j) (Complex.exp (((-u / s / Real.sqrt (T j) : ℝ) : ℂ) * Complex.I)) (T j) -
      (χ0 : ℂ) * Complex.exp (symb p q κ (-u / s / Real.sqrt (T j)) * T j)) := by
      intro j
      have hTj := hT0 j
      have hsq : Real.sqrt (2 * spread p q κ * T j) = s * Real.sqrt (T j) := Real.sqrt_mul (by positivity) _
      have hst : 0 < Real.sqrt (T j) := Real.sqrt_pos.2 hTj
      have hst2 : Real.sqrt (T j) ^ 2 = T j := Real.sq_sqrt hTj.le
      have hc : (χ0 : ℂ) ≠ 0 := by exact_mod_cast hχ0.ne'
      have e1 : charFun (μs j : Measure ℝ) u =
          Complex.exp ((u * (speed p q κ * T j / Real.sqrt (2 * spread p q κ * T j)) : ℝ) * Complex.I) / (χ0 : ℂ) *
          weightSum χ (n j) (Complex.exp (((-u / s / Real.sqrt (T j) : ℝ) : ℂ) * Complex.I)) (T j) := by
        have e2 : ∀ l : ℕ, Complex.exp (u * x j l * Complex.I) =
            Complex.exp ((u * (speed p q κ * T j / Real.sqrt (2 * spread p q κ * T j)) : ℝ) * Complex.I) *
            Complex.exp (((-u / s / Real.sqrt (T j) : ℝ) : ℂ) * Complex.I) ^ (l + 1) := by
          intro l
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1
          have : u * x j l = u * (speed p q κ * T j / Real.sqrt (2 * spread p q κ * T j)) +
              ((l + 1 : ℕ) : ℝ) * (-u / s / Real.sqrt (T j)) := by
            simp only [hx, hsq]
            push_cast
            field_simp
            ring
          rw [← Complex.ofReal_mul, this]
          push_cast; ring
        change charFun (atoms (n j + 1) (weight χ χ0 (n j) (T j)) (x j)) u = _
        rw [charFun_atoms (h.weight_nonneg _ hTj.le), sum_weight]
        simp only [e2]
        rw [weightSum, mul_add, add_div, Finset.sum_div, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun l _ => ?_
          ring
        · ring
      have e3 : charFun (μ0 : Measure ℝ) u =
          Complex.exp ((u * (speed p q κ * T j / Real.sqrt (2 * spread p q κ * T j)) : ℝ) * Complex.I) / (χ0 : ℂ) *
          ((χ0 : ℂ) * Complex.exp (symb p q κ (-u / s / Real.sqrt (T j)) * T j)) := by
        change charFun (gaussianReal 0 1) u = _
        rw [charFun_gaussianReal, div_mul_eq_mul_div, mul_left_comm, mul_div_assoc, mul_div_cancel_left₀ _ hc,
          ← Complex.exp_add]
        congr 1
        have r1 : u * (speed p q κ * T j / Real.sqrt (2 * spread p q κ * T j)) +
            speed p q κ * (-u / s / Real.sqrt (T j)) * T j = 0 := by
          rw [hsq]; field_simp; ring
        have r2 : spread p q κ * (-u / s / Real.sqrt (T j)) ^ 2 * T j = u ^ 2 / 2 := by
          rw [div_pow, div_pow, hst2, hs2]; field_simp
        have r1' := congrArg (fun r : ℝ => (r : ℂ)) r1
        have r2' := congrArg (fun r : ℝ => (r : ℂ)) r2
        rw [symb, mul_pow, Complex.I_sq]
        push_cast at r1' r2' ⊢
        linear_combination (-Complex.I) * r1' + r2'
      rw [mul_sub, ← e1, ← e3]; ring
    simp only [h2]
    have h3 : Tendsto (fun j => Complex.exp ((u * (speed p q κ * T j / Real.sqrt (2 * spread p q κ * T j)) : ℝ) *
        Complex.I) / (χ0 : ℂ) * (weightSum χ (n j) (Complex.exp (((-u / s / Real.sqrt (T j) : ℝ) : ℂ) * Complex.I)) (T j) -
      (χ0 : ℂ) * Complex.exp (symb p q κ (-u / s / Real.sqrt (T j)) * T j))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
      have h4 := h1.const_mul (1 / χ0)
      rw [mul_zero] at h4
      refine h4.congr fun j => ?_
      rw [norm_mul, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hχ0.le]
    simpa using h3.const_add (charFun (μ0 : Measure ℝ) u)
  -- distribution functions
  have hcdf : ∀ a : ℝ, Tendsto (fun j => ∑ l ∈ range (n j + 1), weight χ χ0 (n j) (T j) l *
      (Iic a).indicator 1 (x j l)) atTop (𝓝 (Phi a)) := by
    intro a
    have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlevy (E := Iic a) (by
      change gaussianReal 0 1 (frontier (Iic a)) = 0
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      rw [frontier_Iic]; exact measure_singleton a)
    have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
    have h3 : ((μ0 : Measure ℝ) (Iic a)).toReal = Phi a := by
      rw [Phi, cdf_eq_real]; rfl
    rw [h3] at h2
    refine h2.congr fun j => ?_
    change ((atoms (n j + 1) (weight χ χ0 (n j) (T j)) (x j)) (Iic a)).toReal = _
    rw [atoms_apply (h.weight_nonneg _ (hT0 j).le) _ measurableSet_Iic, ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (h.weight_nonneg _ (hT0 j).le l)
      (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hval : ∀ j, χ (L j) (T j) / χ0 = ∑ l ∈ range (n j + 1), if L j ≤ l then weight χ χ0 (n j) (T j) l else 0 := by
    intro j
    rw [← sum_weight_Ico (le_max_right (m (T j)) (L j)), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l; simp [Finset.mem_Ico, hn, and_comm]
  have hsqp : ∀ j, 0 < Real.sqrt (2 * spread p q κ * T j) := fun j => Real.sqrt_pos.2 (by have := hT0 j; positivity)
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.1 (continuous_Phi.continuousAt (x := z)) (ε / 2) (by positivity)
  have ha := hd' (x := z - d / 2) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hb := hd' (x := z + d / 2) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at ha hb
  have ev := ((hcdf (z - d / 2)).eventually_const_lt (show Phi (z - d / 2) - ε / 2 < _ by linarith)).and
    (((hcdf (z + d / 2)).eventually_lt_const (show _ < Phi (z + d / 2) + ε / 2 by linarith)).and
      ((hz.eventually_const_lt (show z - d / 2 < z by linarith)).and
        (hz.eventually_lt_const (show z < z + d / 2 by linarith))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hN j hj.le
  have hlo : ∑ l ∈ range (n j + 1), weight χ χ0 (n j) (T j) l * (Iic (z - d / 2)).indicator 1 (x j l) ≤
      χ (L j) (T j) / χ0 := by
    rw [hval]
    refine Finset.sum_le_sum fun l _ => ?_
    have hw := h.weight_nonneg (n j) (hT0 j).le l
    by_cases hc : L j ≤ l
    · rw [ite_eq_left hc]
      refine mul_le_of_le_one_right hw (indicator_le_self' (fun _ _ => zero_le_one) _)
    · rw [ite_eq_right hc, indicator_of_notMem, mul_zero]
      rw [Set.mem_Iic, not_le]
      refine lt_of_lt_of_le h3 (div_le_div_of_nonneg_right ?_ (hsqp j).le)
      have : (l : ℝ) + 1 ≤ L j := by exact_mod_cast not_le.1 hc
      linarith
  have hhi : χ (L j) (T j) / χ0 ≤
      ∑ l ∈ range (n j + 1), weight χ χ0 (n j) (T j) l * (Iic (z + d / 2)).indicator 1 (x j l) := by
    rw [hval]
    refine Finset.sum_le_sum fun l _ => ?_
    have hw := h.weight_nonneg (n j) (hT0 j).le l
    by_cases hc : L j ≤ l
    · rw [ite_eq_left hc, indicator_of_mem, Pi.one_apply, mul_one]
      rw [Set.mem_Iic]
      refine le_trans (div_le_div_of_nonneg_right ?_ (hsqp j).le) h4.le
      have : (L j : ℝ) ≤ l := by exact_mod_cast hc
      linarith
    · rw [ite_eq_right hc]
      exact mul_nonneg hw (indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end TransportData

/-- Nondecreasing functions from the real line to `[0, 1]` that converge pointwise to `Phi` converge uniformly. -/
theorem uniform_of_monotone {F : ℝ → ℝ → ℝ} (hm : ∀ T, 0 < T → Monotone (F T)) (h0 : ∀ T, 0 < T → ∀ z, 0 ≤ F T z)
    (h1 : ∀ T, 0 < T → ∀ z, F T z ≤ 1) (hF : ∀ z, Tendsto (fun T => F T z) atTop (𝓝 (Phi z))) {ε : ℝ} (hε : 0 < ε) :
    ∃ T0 : ℝ, 0 < T0 ∧ ∀ T, T0 ≤ T → ∀ z, |F T z - Phi z| ≤ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hke : 1 / (k : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hk0]; rw [div_lt_iff₀ hε] at hk; linarith
  have hsurj : ∀ v : ℝ, 0 < v → v < 1 → ∃ z, Phi z = v := fun v h0 h1 =>
    mem_range_of_exists_le_of_exists_ge continuous_Phi
      ((tendsto_Phi_atBot.eventually_lt_const h0).exists.imp fun _ h => h.le)
      ((tendsto_Phi_atTop.eventually_const_lt h1).exists.imp fun _ h => h.le)
  have hz : ∀ i : ℕ, ∃ z : ℝ, 0 < i → i < k → Phi z = i / k := fun i => by
    by_cases h : 0 < i ∧ i < k
    · obtain ⟨z, hz⟩ := hsurj (i / k) (div_pos (by exact_mod_cast h.1) hk0) ((div_lt_one hk0).2 (by exact_mod_cast h.2))
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose z hz using hz
  have ev : ∀ᶠ T in atTop, ∀ i ∈ Finset.range k, |F T (z i) - Phi (z i)| < ε / 2 :=
    (Finset.eventually_all _).2 fun i _ => by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.1 (hF (z i))) (ε / 2) (by positivity)
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (ev.and (eventually_gt_atTop 0))
  refine ⟨T0, (hT0 T0 le_rfl).2, fun T hT x => ?_⟩
  obtain ⟨hg, hTp⟩ := hT0 T hT
  have hv0 := Phi_pos x
  have hv1 := Phi_lt_one x
  set i := ⌊Phi x * k⌋₊ with hi
  have hi1 : (i : ℝ) ≤ Phi x * k := Nat.floor_le (by positivity)
  have hi2 : Phi x * k < i + 1 := Nat.lt_floor_add_one _
  have hik : i < k := by
    have : (i : ℝ) < k := lt_of_le_of_lt hi1 (by nlinarith)
    exact_mod_cast this
  have q1 : (i : ℝ) / k ≤ Phi x := (div_le_iff₀ hk0).2 hi1
  have q2 : Phi x < (i + 1 : ℝ) / k := (lt_div_iff₀ hk0).2 hi2
  have q3 : (i + 1 : ℝ) / k = i / k + 1 / k := add_div _ _ _
  rw [abs_le]
  constructor
  · rcases Nat.eq_zero_or_pos i with h | h
    · have := h0 T hTp x
      rw [h] at q2 q3
      simp only [Nat.cast_zero, zero_div, zero_add] at q2 q3
      linarith
    · have e := hz i h hik
      have h2 : z i ≤ x := by
        by_contra hc
        exact absurd (Phi_strictMono (not_le.1 hc)) (by rw [e]; exact not_lt.2 q1)
      have h3 := hm T hTp h2
      have h4 := (abs_lt.1 (hg i (Finset.mem_range.2 hik))).1
      rw [e] at h4
      linarith
  · rcases Nat.lt_or_ge (i + 1) k with h | h
    · have e := hz (i + 1) (Nat.succ_pos i) h
      push_cast at e
      have h2 : x ≤ z (i + 1) := by
        by_contra hc
        exact absurd (Phi_strictMono (not_le.1 hc)) (by rw [e]; exact not_lt.2 q2.le)
      have h3 := hm T hTp h2
      have h4 := (abs_lt.1 (hg (i + 1) (Finset.mem_range.2 h))).2
      rw [e] at h4
      linarith
    · have : (1 : ℝ) ≤ (i + 1) / k := (one_le_div hk0).2 (by exact_mod_cast h)
      have := h1 T hTp x
      linarith

namespace TransportData

variable {p q κ χ0 : ℝ} {χ ω e1 e2 : ℕ → ℝ → ℝ} (h : TransportData p q κ χ0 χ ω e1 e2)
include h

/-- The normal limit, uniformly in the stage. -/
theorem uniform {ε : ℝ} (hε : 0 < ε) : ∃ T0 : ℝ, 0 < T0 ∧ ∀ T, T0 ≤ T → ∀ L : ℕ,
    |χ L T / χ0 - Phi ((speed p q κ * T - L) / Real.sqrt (2 * spread p q κ * T))| ≤ ε := by
  have hV := speed_pos h.p_pos h.q_nonneg h.κ_pos
  have hD := spread_pos h.p_pos h.q_nonneg h.κ_pos
  have hχ0 := h.χ0_pos
  have hsq : ∀ T, 0 < T → 0 < Real.sqrt (2 * spread p q κ * T) := fun T hT => Real.sqrt_pos.2 (by positivity)
  set F : ℝ → ℝ → ℝ := fun T z => χ ⌈speed p q κ * T - z * Real.sqrt (2 * spread p q κ * T)⌉₊ T / χ0 with hF
  obtain ⟨T0, h0, hT0⟩ := uniform_of_monotone (F := F) (fun T hT z z' hz => by
      refine div_le_div_of_nonneg_right (h.anti hT.le (Nat.ceil_mono ?_)) hχ0.le
      nlinarith [hsq T hT]) (fun T hT z => div_nonneg (h.nonneg _ T hT.le) hχ0.le)
    (fun T hT z => (div_le_one hχ0).2 (h.le_start _ hT.le)) (fun z => by
      refine tendsto_of_seq_tendsto fun T hT => ?_
      -- make the times positive
      have hpos : ∀ᶠ j in atTop, 0 < T j := hT.eventually_gt_atTop 0
      set T' : ℕ → ℝ := fun j => max (T j) 1 with hT'
      have hT't : Tendsto T' atTop atTop := tendsto_atTop_mono (fun j => le_max_left _ _) hT
      have hE : ∀ᶠ j in atTop, T' j = T j := (hT.eventually_ge_atTop 1).mono fun j hj => max_eq_left hj
      have hs : Tendsto (fun j => Real.sqrt (2 * spread p q κ * T' j)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (hT't.const_mul_atTop (by positivity))
      have key := h.tendsto_seq hT't (fun j => lt_of_lt_of_le one_pos (le_max_right _ _))
        (L := fun j => ⌈speed p q κ * T' j - z * Real.sqrt (2 * spread p q κ * T' j)⌉₊) (z := z) (by
          have hge : ∀ᶠ j in atTop, 0 ≤ speed p q κ * T' j - z * Real.sqrt (2 * spread p q κ * T' j) := by
            filter_upwards [hs.eventually_ge_atTop (2 * spread p q κ * |z| / speed p q κ)] with j hj
            have hT1 : 1 ≤ T' j := le_max_right _ _
            have e : Real.sqrt (2 * spread p q κ * T' j) ^ 2 = 2 * spread p q κ * T' j := Real.sq_sqrt (by positivity)
            rw [div_le_iff₀ hV] at hj
            have h5 := hsq (T' j) (by linarith)
            have h6 : z * Real.sqrt (2 * spread p q κ * T' j) ≤ |z| * Real.sqrt (2 * spread p q κ * T' j) :=
              mul_le_mul_of_nonneg_right (le_abs_self z) h5.le
            have h7 := mul_le_mul_of_nonneg_right hj h5.le
            have h8 : 2 * spread p q κ * (|z| * Real.sqrt (2 * spread p q κ * T' j)) ≤
                2 * spread p q κ * (speed p q κ * T' j) := by nlinarith
            have h9 := le_of_mul_le_mul_left h8 (by positivity)
            linarith
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun j => z - (Real.sqrt (2 * spread p q κ * T' j))⁻¹)
            (h := fun _ => z) ?_ tendsto_const_nhds ?_ ?_
          · simpa using (tendsto_inv_atTop_zero.comp hs).const_sub z
          · filter_upwards [hge] with j hj
            have h5 := hsq (T' j) (lt_of_lt_of_le one_pos (le_max_right _ _))
            rw [le_div_iff₀ h5, sub_mul, inv_mul_cancel₀ h5.ne']
            linarith [(Nat.ceil_lt_add_one hj)]
          · refine Eventually.of_forall fun j => ?_
            have h5 := hsq (T' j) (lt_of_lt_of_le one_pos (le_max_right _ _))
            rw [div_le_iff₀ h5]
            linarith [Nat.le_ceil (speed p q κ * T' j - z * Real.sqrt (2 * spread p q κ * T' j))])
      refine key.congr' (hE.mono fun j hj => ?_)
      simp only [hF, hj, Function.comp]) hε
  refine ⟨T0, h0, fun T hT L => ?_⟩
  have hTp : 0 < T := h0.trans_le hT
  have := hT0 T hT ((speed p q κ * T - L) / Real.sqrt (2 * spread p q κ * T))
  simp only [hF] at this
  rwa [div_mul_cancel₀ _ (hsq T hTp).ne', sub_sub_cancel, Nat.ceil_natCast] at this

end TransportData

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
