/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.UniformLimit
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.WellPosed

/-!
# Times at which the two models are compared

The limits of the arguments `(a t - n) / √(v t)` along the times `t = τ L` and `t = (L + w √L) / c`, and bounds of the
error `err` by single times.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem tendsto_P_atTop (q : ℝ) : Tendsto (fun z => P z q) atTop (𝓝 1) := by
  have h := ((tendsto_P_atBot (-q)).comp tendsto_neg_atTop_atBot).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun z => ?_
  have := P_neg (-z) q
  rw [neg_neg] at this
  simp only [Function.comp, this]; ring

/-- The limit of `A (n L) (t L) / S0` when `P` has a limit along the arguments. -/
theorem UnifLim.tendsto_of {A : ℕ → ℝ → ℝ} {S0 a v q p : ℝ} (h : UnifLim A S0 a v q) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) {n : ℕ → ℕ} {F : Filter ℝ} (hF : Tendsto (fun z => P z (-q)) F (𝓝 p))
    (hz : Tendsto (fun L => (a * t L - n L) / Real.sqrt (v * t L)) atTop F) :
    Tendsto (fun L => A (n L) (t L) / S0) atTop (𝓝 p) := by
  have h1 : Tendsto (fun L => A (n L) (t L) / S0 - P ((a * t L - n L) / Real.sqrt (v * t L)) (-q)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨T0, _, hT⟩ := h (ε / 2) (half_pos hε)
    filter_upwards [ht.eventually_ge_atTop T0] with L hL
    rw [Real.dist_eq, sub_zero]
    exact (hT (t L) hL (n L)).trans_lt (by linarith)
  have h2 := h1.add (hF.comp hz)
  rw [zero_add] at h2
  refine h2.congr fun L => ?_
  simp only [Function.comp]; ring

theorem tendsto_sqrt_nat : Tendsto (fun L : ℕ => Real.sqrt L) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem arg_eq_mul {a v τ x : ℝ} (hx : 0 < x) (n : ℝ) :
    (a * (τ * x) - n) / Real.sqrt (v * (τ * x)) = (a * τ - n / x) / Real.sqrt (v * τ) * Real.sqrt x := by
  have h1 : Real.sqrt (v * (τ * x)) = Real.sqrt (v * τ) * Real.sqrt x := by
    rw [← mul_assoc, Real.sqrt_mul' _ hx.le]
  have h2 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h3 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h4 : a * (τ * x) - n = (a * τ - n / x) * (Real.sqrt x * Real.sqrt x) := by rw [h3]; field_simp
  rw [h1, h4, ← mul_assoc, mul_div_mul_right _ _ h2.ne', mul_div_right_comm]

/-- Times proportional to `L`, on the early side. -/
theorem arg_atBot {a v τ α : ℝ} {n : ℕ → ℕ} (hv : 0 < v) (hτ : 0 < τ) (hn : Tendsto (fun L : ℕ => (n L : ℝ) / L) atTop (𝓝 α))
    (h : a * τ < α) : Tendsto (fun L : ℕ => (a * (τ * L) - n L) / Real.sqrt (v * (τ * L))) atTop atBot := by
  have h1 : Tendsto (fun L : ℕ => (a * τ - (n L : ℝ) / L) / Real.sqrt (v * τ)) atTop
      (𝓝 ((a * τ - α) / Real.sqrt (v * τ))) := (hn.const_sub _).div_const _
  have h2 : (a * τ - α) / Real.sqrt (v * τ) < 0 := div_neg_of_neg_of_pos (sub_neg.2 h) (Real.sqrt_pos.2 (mul_pos hv hτ))
  refine (h1.neg_mul_atTop h2 tendsto_sqrt_nat).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact (arg_eq_mul (by exact_mod_cast hL) _).symm

/-- Times proportional to `L`, on the late side. -/
theorem arg_atTop {a v τ α : ℝ} {n : ℕ → ℕ} (hv : 0 < v) (hτ : 0 < τ) (hn : Tendsto (fun L : ℕ => (n L : ℝ) / L) atTop (𝓝 α))
    (h : α < a * τ) : Tendsto (fun L : ℕ => (a * (τ * L) - n L) / Real.sqrt (v * (τ * L))) atTop atTop := by
  have h1 : Tendsto (fun L : ℕ => (a * τ - (n L : ℝ) / L) / Real.sqrt (v * τ)) atTop
      (𝓝 ((a * τ - α) / Real.sqrt (v * τ))) := (hn.const_sub _).div_const _
  have h2 : 0 < (a * τ - α) / Real.sqrt (v * τ) := div_pos (sub_pos.2 h) (Real.sqrt_pos.2 (mul_pos hv hτ))
  refine (h1.pos_mul_atTop h2 tendsto_sqrt_nat).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact (arg_eq_mul (by exact_mod_cast hL) _).symm

/-- The time `(L + w √L) / c`, in the window where the front passes stage `L`. -/
noncomputable def window (c w : ℝ) (L : ℕ) : ℝ := (L + w * Real.sqrt L) / c

theorem window_factor (w : ℝ) {L : ℕ} (hL : 0 < L) :
    (L : ℝ) + w * Real.sqrt L = (1 + w * (Real.sqrt L)⁻¹) * L := by
  have h2 : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  have h3 : Real.sqrt (L : ℝ) * Real.sqrt L = L := Real.mul_self_sqrt (Nat.cast_nonneg L)
  have : (Real.sqrt L)⁻¹ * (L : ℝ) = Real.sqrt L := by
    rw [inv_mul_eq_iff_eq_mul₀ h2.ne']; exact h3.symm
  rw [add_mul, one_mul, mul_assoc, this]

theorem tendsto_factor (w : ℝ) : Tendsto (fun L : ℕ => 1 + w * (Real.sqrt L)⁻¹) atTop (𝓝 1) := by
  simpa using ((tendsto_inv_atTop_zero.comp tendsto_sqrt_nat).const_mul w).const_add 1

theorem tendsto_window {c : ℝ} (hc : 0 < c) (w : ℝ) : Tendsto (window c w) atTop atTop := by
  have h1 : Tendsto (fun L : ℕ => (1 + w * (Real.sqrt L)⁻¹) / c * (L : ℝ)) atTop atTop :=
    ((tendsto_factor w).div_const c).pos_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [window, window_factor w hL]; ring

theorem arg_window_eq {a v c α w : ℝ} (hc : 0 < c) (ha : a = α * c) {L : ℕ} (hL : 0 < L) (n : ℝ) :
    (a * window c w L - n) / Real.sqrt (v * window c w L) =
      (α * w - (n - α * L) / Real.sqrt L) / Real.sqrt (v / c * (1 + w * (Real.sqrt L)⁻¹)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h2 : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 hL'
  have e1 : v * window c w L = v / c * (1 + w * (Real.sqrt L)⁻¹) * L := by
    rw [window, window_factor w hL]; ring
  have e2 : a * window c w L - n = (α * w - (n - α * L) / Real.sqrt L) * Real.sqrt L := by
    rw [ha, window]; field_simp; ring
  rw [e1, Real.sqrt_mul' _ hL'.le, e2, mul_div_mul_right _ _ h2.ne']

/-- The argument in the window. -/
theorem arg_window {a v c α β : ℝ} (hc : 0 < c) (hv : 0 < v) (ha : a = α * c) {n : ℕ → ℕ}
    (hn : Tendsto (fun L : ℕ => ((n L : ℝ) - α * L) / Real.sqrt L) atTop (𝓝 β)) (w : ℝ) :
    Tendsto (fun L : ℕ => (a * window c w L - n L) / Real.sqrt (v * window c w L)) atTop
      (𝓝 ((α * w - β) / Real.sqrt (v / c))) := by
  have h1 : Tendsto (fun L : ℕ => Real.sqrt (v / c * (1 + w * (Real.sqrt L)⁻¹))) atTop (𝓝 (Real.sqrt (v / c))) := by
    have := (tendsto_factor w).const_mul (v / c)
    rw [mul_one] at this
    exact (Real.continuous_sqrt.tendsto _).comp this
  refine ((hn.const_sub (α * w)).div h1 (Real.sqrt_pos.2 (by positivity)).ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact (arg_window_eq hc ha hL _).symm

theorem HasDensity.tendsto {N : ℕ → ℕ} {ρ : ℝ} (h : HasDensity N ρ) :
    Tendsto (fun L : ℕ => ((N L : ℝ) - ρ * L) / Real.sqrt L) atTop (𝓝 0) := h.tendsto_div_nhds_zero

theorem HasDensity.tendsto_div {N : ℕ → ℕ} {ρ : ℝ} (h : HasDensity N ρ) :
    Tendsto (fun L : ℕ => (N L : ℝ) / L) atTop (𝓝 ρ) := by
  have h1 := (h.tendsto.mul (tendsto_inv_atTop_zero.comp tendsto_sqrt_nat)).const_add ρ
  rw [zero_mul, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h2 : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 hL'
  have h3 : Real.sqrt (L : ℝ) * Real.sqrt L = L := Real.mul_self_sqrt hL'.le
  have e : ((N L : ℝ) - ρ * L) / Real.sqrt L * (Real.sqrt L)⁻¹ = ((N L : ℝ) - ρ * L) / L := by
    rw [← div_eq_mul_inv, div_div, h3]
  simp only [Function.comp, e]
  field_simp; ring

theorem hasDensity_of_tendsto {N : ℕ → ℕ} {ρ : ℝ}
    (h : Tendsto (fun L : ℕ => ((N L : ℝ) - ρ * L) / Real.sqrt L) atTop (𝓝 0)) : HasDensity N ρ := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 h
  filter_upwards [eventually_gt_atTop 0] with L hL h0
  exact absurd h0 (Real.sqrt_pos.2 (by exact_mod_cast hL)).ne'

theorem RedChain.mono {f : ℝ → ℝ} {S0 : ℝ} {M : ℕ → ℝ → ℝ} (h : RedChain f S0 M) (hf : IsLaw f) (n : ℕ) :
    MonotoneOn (M n) (Ici 0) := by
  cases n with
  | zero =>
    have : M 0 = fun _ => S0 := funext h.zero
    rw [this]; exact monotoneOn_const
  | succ n => exact monotoneOn_of_hasDerivAt (h.d n) fun t ht => hf.nonneg (h.diff_mem n ht).1

section Err

variable {k : Kin} {S0 : ℝ} {f : ℝ → ℝ} {A B M : ℕ → ℝ → ℝ}

theorem le_err (hf : IsLaw f) (hS0 : 0 < S0) (hA : FullChain k S0 A B) (hM : RedChain f S0 M) {L n : ℕ} (hL : 1 ≤ L)
    (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) : |A L t / S0 - M n t / S0| ≤ err k f L n S0 := by
  refine (errTimes_isLUB hf hS0 hA hM hL hn).1 ⟨t, ht, ?_⟩
  rw [← sub_div, abs_div, abs_of_pos hS0]

theorem err_le (hf : IsLaw f) (hS0 : 0 < S0) (hA : FullChain k S0 A B) (hM : RedChain f S0 M) {L n : ℕ} (hL : 1 ≤ L)
    (hn : 1 ≤ n) {e : ℝ} (h : ∀ t, 0 ≤ t → |A L t / S0 - M n t / S0| ≤ e) : err k f L n S0 ≤ e := by
  refine (errTimes_isLUB hf hS0 hA hM hL hn).2 ?_
  rintro y ⟨t, ht, rfl⟩
  have := h t ht
  rwa [← sub_div, abs_div, abs_of_pos hS0] at this

end Err

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
