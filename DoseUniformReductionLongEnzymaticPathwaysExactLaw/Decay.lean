/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Ode
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Decay of an energy along a chain

The first part holds for a finite list `C 1, …, C n` of nonnegative numbers with `C 0 = 0`: the sums of `C ^ 3` and
`C ^ 4` and the cube of the sum of squares are bounded through the sum of the squared differences. The second part is
about a differentiable function `H ≥ 0` on `[0, ∞)` with `H 0 ≤ h0`. If `κ > 0` and `H' ≤ -κ H ^ 3`, then `decay_rate`
gives `H t ≤ K / √(1 + t)` for `t ≥ 0`, with `K` depending only on `κ` and `h0`. If `κ, M > 0`, `a ≥ 0`, `H' ≤ -κ Y`,
`H ^ 3 ≤ M Y` and `X ≤ a H` on `[0, ∞)`, then for all `η, K, T ≥ 0` the theorem `exists_antideriv` gives a function on
`[0, T]` whose derivative is at least `η X + K Y` and whose increase is at most `K0 η (√T + 1) + K h0 / κ`, with `K0`
depending only on `κ`, `a`, `M` and `h0`. Together they serve the energy estimates that replace the comparison
functions in the proof of Proposition A of the written proof.
-/

@[expose] public section

open Set Filter Topology Finset

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

section Sums

variable {C : ℕ → ℝ} (h0 : C 0 = 0) (hC : ∀ i, 0 ≤ C i)
include h0 hC

omit hC in
/-- Each term is bounded through the differences: telescoping and the Cauchy–Schwarz inequality. -/
theorem pow_four_le (n : ℕ) {i : ℕ} (hi : i < n) :
    C (i + 1) ^ 4 ≤ 4 * (∑ j ∈ range n, C (j + 1) ^ 2) * ∑ j ∈ range n, (C (j + 1) - C j) ^ 2 := by
  have e1 : C (i + 1) ^ 2 = ∑ j ∈ range (i + 1), (C (j + 1) - C j) * (C (j + 1) + C j) := by
    have : ∑ j ∈ range (i + 1), (C (j + 1) ^ 2 - C j ^ 2) = C (i + 1) ^ 2 - C 0 ^ 2 :=
      Finset.sum_range_sub (fun j => C j ^ 2) (i + 1)
    rw [h0] at this
    rw [← sub_zero (C (i + 1) ^ 2), show (0 : ℝ) = 0 ^ 2 by norm_num, ← this]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : C (i + 1) ^ 4 = (C (i + 1) ^ 2) ^ 2 := by ring
  have h1 : ∀ m : ℕ, ∑ j ∈ range m, C j ^ 2 ≤ ∑ j ∈ range m, C (j + 1) ^ 2 := fun m => by
    have : ∑ j ∈ range m, (C (j + 1) ^ 2 - C j ^ 2) = C m ^ 2 - C 0 ^ 2 := Finset.sum_range_sub (fun j => C j ^ 2) m
    rw [h0, Finset.sum_sub_distrib] at this
    nlinarith [sq_nonneg (C m)]
  have h2 : ∑ j ∈ range (i + 1), (C (j + 1) + C j) ^ 2 ≤ 4 * ∑ j ∈ range (i + 1), C (j + 1) ^ 2 := by
    calc ∑ j ∈ range (i + 1), (C (j + 1) + C j) ^ 2 ≤ ∑ j ∈ range (i + 1), (2 * C (j + 1) ^ 2 + 2 * C j ^ 2) :=
          Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (C (j + 1) - C j)]
      _ = 2 * ∑ j ∈ range (i + 1), C (j + 1) ^ 2 + 2 * ∑ j ∈ range (i + 1), C j ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by linarith [h1 (i + 1)]
  have h3 : ∑ j ∈ range (i + 1), C (j + 1) ^ 2 ≤ ∑ j ∈ range n, C (j + 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun _ _ _ => sq_nonneg _
  have h4 : ∑ j ∈ range (i + 1), (C (j + 1) - C j) ^ 2 ≤ ∑ j ∈ range n, (C (j + 1) - C j) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun _ _ _ => sq_nonneg _
  rw [e2, e1]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [mul_comm (4 * _)]
  refine mul_le_mul h4 (h2.trans (by linarith)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem sum_sq_cube_le (n : ℕ) {m : ℝ} (hm : ∑ j ∈ range n, C (j + 1) ≤ m) :
    (∑ j ∈ range n, C (j + 1) ^ 2) ^ 3 ≤ 4 * m ^ 4 * ∑ j ∈ range n, (C (j + 1) - C j) ^ 2 := by
  set X := ∑ j ∈ range n, C (j + 1) ^ 2 with hX
  set Y := ∑ j ∈ range n, (C (j + 1) - C j) ^ 2 with hY
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hX0.eq_or_lt with h | h
  · rw [← h, zero_pow three_ne_zero]; exact mul_nonneg (by positivity) hY0
  have hne : (range n).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    rw [hX, hc] at h; simp at h
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (range n) (fun j => C (j + 1)) hne
  have h1 : X ≤ m * C (i + 1) := by
    calc X ≤ ∑ j ∈ range n, C (j + 1) * C (i + 1) := Finset.sum_le_sum fun j hj => by
          rw [sq]; exact mul_le_mul_of_nonneg_left (hmax j hj) (hC _)
      _ = (∑ j ∈ range n, C (j + 1)) * C (i + 1) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (hC _)
  have h2 := pow_four_le h0 n (Finset.mem_range.1 hi)
  rw [← hX, ← hY] at h2
  have h3 : X ^ 4 ≤ (m * C (i + 1)) ^ 4 := pow_le_pow_left₀ hX0 h1 4
  have h4 : m ^ 4 * C (i + 1) ^ 4 ≤ m ^ 4 * (4 * X * Y) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : X * X ^ 3 ≤ X * (4 * m ^ 4 * Y) := by
    calc X * X ^ 3 = X ^ 4 := by ring
      _ ≤ m ^ 4 * C (i + 1) ^ 4 := by rw [← mul_pow]; exact h3
      _ ≤ _ := h4
      _ = _ := by ring
  exact le_of_mul_le_mul_left h5 h

theorem sum_cube_le (n : ℕ) {m η : ℝ} (hη : 0 < η) (hm : ∑ j ∈ range n, C (j + 1) ^ 2 ≤ m) :
    ∑ j ∈ range n, C (j + 1) ^ 3 ≤
      η * ∑ j ∈ range n, C (j + 1) ^ 2 + 4 * m ^ 2 / η ^ 3 * ∑ j ∈ range n, (C (j + 1) - C j) ^ 2 := by
  set X := ∑ j ∈ range n, C (j + 1) ^ 2 with hX
  set Y := ∑ j ∈ range n, (C (j + 1) - C j) ^ 2 with hY
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ j ∈ range n, C (j + 1) ^ 3 ≤ (η + 4 * X * Y / η ^ 3) * C (j + 1) ^ 2 := fun j hj => by
    have h2 := pow_four_le h0 n (Finset.mem_range.1 hj)
    rw [← hX, ← hY] at h2
    have hc := hC (j + 1)
    have h3 : C (j + 1) ≤ η + 4 * X * Y / η ^ 3 := by
      rcases le_total (C (j + 1)) η with h | h
      · have : 0 ≤ 4 * X * Y / η ^ 3 := by positivity
        linarith
      · have h4 : C (j + 1) ≤ C (j + 1) ^ 4 / η ^ 3 := by
          rw [le_div_iff₀ (by positivity)]
          have := pow_le_pow_left₀ hη.le h 3
          nlinarith
        have h5 : C (j + 1) ^ 4 / η ^ 3 ≤ 4 * X * Y / η ^ 3 := by gcongr
        linarith
    calc C (j + 1) ^ 3 = C (j + 1) * C (j + 1) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, ← hX, add_mul]
  have h6 : X * X ≤ m ^ 2 := by nlinarith
  have h7 : 4 * X * Y / η ^ 3 * X = 4 * (X * X) / η ^ 3 * Y := by ring
  rw [h7]
  gcongr

omit hC in
theorem sum_pow_four_le (n : ℕ) {m η : ℝ} (hη : 0 < η) (hm : ∑ j ∈ range n, C (j + 1) ^ 2 ≤ m) :
    ∑ j ∈ range n, C (j + 1) ^ 4 ≤
      η * ∑ j ∈ range n, C (j + 1) ^ 2 + 4 * m ^ 2 / η * ∑ j ∈ range n, (C (j + 1) - C j) ^ 2 := by
  set X := ∑ j ∈ range n, C (j + 1) ^ 2 with hX
  set Y := ∑ j ∈ range n, (C (j + 1) - C j) ^ 2 with hY
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ j ∈ range n, C (j + 1) ^ 4 ≤ (η + 4 * X * Y / η) * C (j + 1) ^ 2 := fun j hj => by
    have h2 := pow_four_le h0 n (Finset.mem_range.1 hj)
    rw [← hX, ← hY] at h2
    have h3 : C (j + 1) ^ 2 ≤ η + 4 * X * Y / η := by
      rcases le_total (C (j + 1) ^ 2) η with h | h
      · have : 0 ≤ 4 * X * Y / η := by positivity
        linarith
      · have h4 : C (j + 1) ^ 2 ≤ C (j + 1) ^ 4 / η := by
          rw [le_div_iff₀ hη]
          nlinarith [sq_nonneg (C (j + 1))]
        have h5 : C (j + 1) ^ 4 / η ≤ 4 * X * Y / η := by gcongr
        linarith
    calc C (j + 1) ^ 4 = C (j + 1) ^ 2 * C (j + 1) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, ← hX, add_mul]
  have h6 : X * X ≤ m ^ 2 := by nlinarith
  have h7 : 4 * X * Y / η * X = 4 * (X * X) / η * Y := by ring
  rw [h7]
  gcongr

omit hC in
/-- Summation by parts for `C (j + 1) (C (j + 1) - C j)`. -/
theorem half_sum_le (n : ℕ) :
    1 / 2 * ∑ j ∈ range n, (C (j + 1) - C j) ^ 2 ≤ ∑ j ∈ range n, C (j + 1) * (C (j + 1) - C j) := by
  have h1 : ∑ j ∈ range n, (C (j + 1) ^ 2 - C j ^ 2) = C n ^ 2 - C 0 ^ 2 := Finset.sum_range_sub (fun j => C j ^ 2) n
  have h2 : ∑ j ∈ range n, C (j + 1) * (C (j + 1) - C j) =
      1 / 2 * ∑ j ∈ range n, (C (j + 1) - C j) ^ 2 + 1 / 2 * ∑ j ∈ range n, (C (j + 1) ^ 2 - C j ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, h1, h0]
  nlinarith [sq_nonneg (C n)]

theorem sum_diff_sq_le (n : ℕ) :
    ∑ j ∈ range n, (C (j + 1) - C j) ^ 2 ≤ 2 * ∑ j ∈ range n, C (j + 1) ^ 2 := by
  have h1 : ∑ j ∈ range n, (C (j + 1) ^ 2 - C j ^ 2) = C n ^ 2 - C 0 ^ 2 := Finset.sum_range_sub (fun j => C j ^ 2) n
  rw [h0, Finset.sum_sub_distrib] at h1
  have h2 : ∑ j ∈ range n, (C (j + 1) - C j) ^ 2 ≤ ∑ j ∈ range n, C (j + 1) ^ 2 + ∑ j ∈ range n, C j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by nlinarith [mul_nonneg (hC (j + 1)) (hC j)]
  nlinarith [sq_nonneg (C n)]

end Sums

/-- The decay rate `H ≤ K / √(1 + t)`, with a constant that depends only on the constants of the hypotheses. -/
theorem decay_rate {κ h0 : ℝ} (hκ : 0 < κ) : ∃ K : ℝ, 0 < K ∧ ∀ H H' : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt H (H' t) t) →
    (∀ t, 0 ≤ t → 0 ≤ H t) → (∀ t, 0 ≤ t → H' t ≤ -(κ * H t ^ 3)) → H 0 ≤ h0 →
      ∀ t, 0 ≤ t → H t ≤ K * (Real.sqrt (1 + t))⁻¹ := by
  set a : ℝ := (h0 ^ 2 + 1)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set c : ℝ := min a (2 * κ) with hc
  have hc0 : 0 < c := lt_min ha0 (by positivity)
  refine ⟨(Real.sqrt c)⁻¹, by positivity, fun H H' hd hH hH' h00 t ht => ?_⟩
  have key : ∀ t, 0 ≤ t → H t ^ 2 * (a + 2 * κ * t) - 1 ≤ 0 := by
    intro t ht
    refine nonpos_of_deriv' (u := fun t => H t ^ 2 * (a + 2 * κ * t) - 1)
      (u' := fun t => 2 * H t * H' t * (a + 2 * κ * t) + H t ^ 2 * (2 * κ)) ?_ (fun s hs => ?_) (fun s hs hu => ?_) ht
    · have h1 : H 0 ^ 2 ≤ h0 ^ 2 := pow_le_pow_left₀ (hH 0 le_rfl) h00 2
      have h2 : (h0 ^ 2 + 1) * a = 1 := mul_inv_cancel₀ (by positivity)
      have h3 : H 0 ^ 2 * a ≤ h0 ^ 2 * a := mul_le_mul_of_nonneg_right h1 ha0.le
      simp only [mul_zero, add_zero]
      linarith
    · have h1 : HasDerivAt (fun t : ℝ => a + 2 * κ * t) (2 * κ) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * κ)).const_add a
      refine ((((hd s hs).fun_pow 2).mul h1).sub_const 1).congr_deriv ?_
      norm_num
    · have h1 := hH s hs
      have h2 := hH' s hs
      have h3 : 0 < a + 2 * κ * s := by positivity
      have h4 : 1 < H s ^ 2 * (a + 2 * κ * s) := by linarith
      have h5 : 2 * H s * H' s * (a + 2 * κ * s) ≤ 2 * H s * (-(κ * H s ^ 3)) * (a + 2 * κ * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) h3.le
      have h6 : 2 * H s * (-(κ * H s ^ 3)) * (a + 2 * κ * s) = -(2 * κ * H s ^ 2 * (H s ^ 2 * (a + 2 * κ * s))) := by ring
      have h7 : 2 * κ * H s ^ 2 * 1 ≤ 2 * κ * H s ^ 2 * (H s ^ 2 * (a + 2 * κ * s)) :=
        mul_le_mul_of_nonneg_left h4.le (by positivity)
      linarith
  have h1 := key t ht
  have h2 : H t ^ 2 * (c * (1 + t)) ≤ 1 := by
    have : c * (1 + t) ≤ a + 2 * κ * t := by
      have h3 : c ≤ a := min_le_left _ _
      have h4 : c * t ≤ 2 * κ * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht
      linarith
    nlinarith [sq_nonneg (H t)]
  rw [← mul_inv, ← Real.sqrt_mul hc0.le, ← one_div, le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
  refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
  exact h2

/-- The bound for time integrals that both chains use. -/
theorem exists_antideriv {κ a M h0 : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (hM : 0 < M) : ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ H H' X Y : ℝ → ℝ,
    (∀ t, 0 ≤ t → HasDerivAt H (H' t) t) → (∀ t, 0 ≤ t → 0 ≤ H t) → (∀ t, 0 ≤ t → H' t ≤ -(κ * Y t)) →
    (∀ t, 0 ≤ t → H t ^ 3 ≤ M * Y t) → (∀ t, 0 ≤ t → X t ≤ a * H t) → H 0 ≤ h0 →
    ∀ η K T : ℝ, 0 ≤ η → 0 ≤ K → 0 ≤ T → ∃ b b' : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t) ∧
      (∀ t ∈ Icc 0 T, η * X t + K * Y t ≤ b' t) ∧ b T - b 0 ≤ K0 * η * (Real.sqrt T + 1) + K * h0 / κ := by
  obtain ⟨K1, hK1, hdec⟩ := decay_rate (κ := κ / M) (h0 := h0) (by positivity)
  refine ⟨2 * (a * K1), by positivity, fun H H' X Y hd hH hH' hH3 hX h00 η K T hη hK hT => ?_⟩
  have hrate := hdec H H' hd hH (fun t ht => by
    have h1 := hH' t ht
    have h2 : κ / M * H t ^ 3 ≤ κ / M * (M * Y t) := mul_le_mul_of_nonneg_left (hH3 t ht) (by positivity)
    have h3 : κ / M * (M * Y t) = κ * Y t := by field_simp
    linarith) h00
  refine ⟨fun t => 2 * (a * K1) * η * Real.sqrt (1 + t) - K / κ * H t,
    fun t => a * K1 * η * (Real.sqrt (1 + t))⁻¹ - K / κ * H' t, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t)) (1 / (2 * Real.sqrt (1 + t))) t :=
      ((hasDerivAt_id t).const_add 1).sqrt (by have := ht.1; simp only [id]; positivity)
    refine ((h1.const_mul (2 * (a * K1) * η)).sub ((hd t ht.1).const_mul (K / κ))).congr_deriv ?_
    have : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith [ht.1])
    field_simp
  · have h1 := hX t ht.1
    have h2 := mul_le_mul_of_nonneg_left (hrate t ht.1) ha
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hη
    have h4 := mul_le_mul_of_nonneg_left (hH' t ht.1) (by positivity : 0 ≤ K / κ)
    have h5 : K / κ * -(κ * Y t) = -(K * Y t) := by field_simp
    change _ ≤ a * K1 * η * (Real.sqrt (1 + t))⁻¹ - K / κ * H' t
    linarith
  · have h1 : Real.sqrt (1 + T) ≤ Real.sqrt T + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt hT, Real.sqrt_nonneg T]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (a * K1) * η)
    have h3 : 0 ≤ K / κ * H T := mul_nonneg (by positivity) (hH T hT)
    have h4 := mul_le_mul_of_nonneg_left h00 (by positivity : 0 ≤ K / κ)
    have h5 : K / κ * h0 = K * h0 / κ := by ring
    have h6 : 0 ≤ 2 * (a * K1) * η * Real.sqrt (1 + 0) := by positivity
    change 2 * (a * K1) * η * Real.sqrt (1 + T) - K / κ * H T - (2 * (a * K1) * η * Real.sqrt (1 + 0) - K / κ * H 0) ≤ _
    generalize Real.sqrt (1 + 0) = r at h6 ⊢
    linarith

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
