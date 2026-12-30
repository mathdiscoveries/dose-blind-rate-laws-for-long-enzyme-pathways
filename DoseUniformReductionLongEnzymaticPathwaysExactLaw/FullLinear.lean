/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.FullEnergy
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.WeightLaw

/-!
# The full model in the exponential variable

With `β = 2 r² K_M / (K_M + E)²` the functions `psi β (A_L)` and `psi β (B_L)` solve a linear system with the errors
`fullE1` and `fullE2`. Each of the two errors can have quadratic terms. For one step let `S` be the free intermediate,
`C` the complex and `d = m(S) - C`. Then `|fullE1|` is at most a constant times `C²`. In the sum
`(k_on E + k_off) fullE1 + k_cat fullE2` the quadratic terms cancel on the line `S = (K_M/E) C` for this value of `β`,
and the absolute value of the sum is at most a constant times `C³ + C|d| + d²`. With the bounds for time integrals
from `FullEnergy.lean` the full model with a dose `S0 > 0` is an instance of `TransportData`.
-/

@[expose] public section

open Set Filter Topology Finset

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

namespace Kin

variable (k : Kin)

/-- The exponent `β = 2 r² K_M / (K_M + E)²` of the change of variable. -/
noncomputable def beta : ℝ := 2 * k.rsq * k.KM / (k.KM + k.E) ^ 2

theorem rsq_eq : k.rsq = k.kon * (k.E + k.KM) ^ 2 / (k.kon * (k.E ^ 2 + k.KM ^ 2) + 2 * k.koff * k.E) := by
  have h1 := k.KM_pos
  have h2 := k.E_pos
  have h3 := k.kon_pos
  have h4 := k.koff_nonneg
  have h5 := k.kon_mul_KM
  have h6 : 0 < k.kon * (k.E + k.KM) ^ 2 := by positivity
  have h7 : 0 < k.kon * (k.E ^ 2 + k.KM ^ 2) + 2 * k.koff * k.E := by positivity
  have e : 1 - 2 * k.kcat * k.E / (k.kon * (k.E + k.KM) ^ 2) =
      (k.kon * (k.E ^ 2 + k.KM ^ 2) + 2 * k.koff * k.E) / (k.kon * (k.E + k.KM) ^ 2) := by
    rw [eq_div_iff h6.ne', sub_mul, div_mul_cancel₀ _ h6.ne']
    linear_combination 2 * k.E * h5
  rw [rsq, e, one_div_div]

theorem rsq_pos : 0 < k.rsq := by
  have h1 := k.KM_pos
  have h2 := k.E_pos
  have h3 := k.kon_pos
  have h4 := k.koff_nonneg
  rw [rsq_eq]; positivity

theorem beta_eq : k.beta = 2 * k.kon * k.KM / (k.kon * (k.E ^ 2 + k.KM ^ 2) + 2 * k.koff * k.E) := by
  have h1 := k.KM_pos
  have h2 := k.E_pos
  have h3 := k.kon_pos
  have h4 := k.koff_nonneg
  rw [beta, rsq_eq]
  field_simp
  ring

theorem beta_pos : 0 < k.beta := by
  have h1 := k.KM_pos
  have h2 := k.E_pos
  have h3 := k.rsq_pos
  unfold beta; positivity

/-- The value of `β` for which the quadratic terms of `(k_on E + k_off) fullE1 + k_cat fullE2` cancel on the line
`S = (K_M/E) C`. -/
theorem beta_cancel : k.beta / 2 * (k.kon * k.E + 2 * k.koff + k.kon * k.E * (k.KM / k.E) ^ 2) = k.kon * (k.KM / k.E) := by
  have h1 := k.KM_pos
  have h2 := k.E_pos
  have h3 := k.kon_pos
  have h4 := k.koff_nonneg
  have h7 : 0 < k.kon * (k.E ^ 2 + k.KM ^ 2) + 2 * k.koff * k.E := by positivity
  rw [beta_eq]
  field_simp
  ring

end Kin

section Sizes

variable {C u U : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u) (huU : u ≤ U)
include hC hu huU

theorem size_three : (C + u) ^ 3 ≤ 4 * (1 + U) * (C ^ 3 + C * u + u ^ 2) := by
  have h1 : (C + u) ^ 3 ≤ 4 * (C ^ 3 + u ^ 3) := by nlinarith [mul_nonneg (add_nonneg hC hu) (sq_nonneg (C - u))]
  have h2 : u ^ 3 ≤ U * u ^ 2 := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right huU (sq_nonneg u)
  have hU := hu.trans huU
  have h3 : 0 ≤ C * u := by positivity
  have h4 : 0 ≤ U * C ^ 3 := by positivity
  have h5 : 0 ≤ U * (C * u) := by positivity
  linarith [sq_nonneg u]

theorem size_two (hCU : C ≤ U) : C * (C + u) ^ 2 ≤ 2 * (1 + U) * (C ^ 3 + C * u + u ^ 2) := by
  have h1 : C * (C + u) ^ 2 ≤ 2 * C ^ 3 + 2 * (C * u ^ 2) := by nlinarith [mul_nonneg hC (sq_nonneg (C - u))]
  have h2 : C * u ^ 2 ≤ U * u ^ 2 := mul_le_mul_of_nonneg_right hCU (sq_nonneg u)
  have hU := hu.trans huU
  have h3 : 0 ≤ C * u := by positivity
  have h4 : 0 ≤ U * C ^ 3 := by positivity
  have h5 : 0 ≤ U * (C * u) := by positivity
  linarith [sq_nonneg u]

theorem size_four (hCU : C ≤ U) : (C + u) ^ 4 ≤ 8 * (U + U ^ 2) * (C ^ 3 + C * u + u ^ 2) := by
  have hU := hu.trans huU
  have h1 : (C + u) ^ 4 ≤ 8 * (C ^ 4 + u ^ 4) := by
    have h2 : (C + u) ^ 2 ≤ 2 * (C ^ 2 + u ^ 2) := by nlinarith [sq_nonneg (C - u)]
    have h3 := pow_le_pow_left₀ (sq_nonneg _) h2 2
    nlinarith [sq_nonneg (C ^ 2 - u ^ 2)]
  have h2 : C ^ 4 ≤ U * C ^ 3 := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right hCU (by positivity)
  have h3 : u ^ 4 ≤ U ^ 2 * u ^ 2 := by
    calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huU 2) (sq_nonneg u)
  have h4 : 0 ≤ U ^ 2 * C ^ 3 := by positivity
  have h5 : 0 ≤ U ^ 2 * (C * u) := by positivity
  have h6 : 0 ≤ U * (C * u) := by positivity
  have h7 : 0 ≤ U * u ^ 2 := by positivity
  linarith

/-- The products of the deviation `ρ` that occur in the quadratic form. -/
theorem size_dev (hCU : C ≤ U) {a ρ : ℝ} (ha : 0 ≤ a) (hρ : |ρ| ≤ a * (u + (C + u) ^ 2)) :
    C * |ρ| ≤ a * (1 + 2 * (1 + U)) * (C ^ 3 + C * u + u ^ 2) ∧
      ρ ^ 2 ≤ 2 * a ^ 2 * (1 + 8 * (U + U ^ 2)) * (C ^ 3 + C * u + u ^ 2) := by
  have w2 := size_two hC hu huU hCU
  have w4 := size_four hC hu huU hCU
  have hC3 : 0 ≤ C ^ 3 := by positivity
  have hCu : 0 ≤ C * u := by positivity
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hρ hC
    have h3 : C * u + C * (C + u) ^ 2 ≤ (1 + 2 * (1 + U)) * (C ^ 3 + C * u + u ^ 2) := by
      rw [add_mul 1, one_mul]; linarith [sq_nonneg u]
    calc C * |ρ| ≤ a * (C * u + C * (C + u) ^ 2) := h1.trans (le_of_eq (by ring))
      _ ≤ a * ((1 + 2 * (1 + U)) * (C ^ 3 + C * u + u ^ 2)) := mul_le_mul_of_nonneg_left h3 ha
      _ = _ := by ring
  · have h1 := pow_le_pow_left₀ (abs_nonneg _) hρ 2
    rw [sq_abs, mul_pow] at h1
    have h3 : (u + (C + u) ^ 2) ^ 2 ≤ 2 * (u ^ 2 + (C + u) ^ 4) := by nlinarith [sq_nonneg (u - (C + u) ^ 2)]
    have h2 : (u + (C + u) ^ 2) ^ 2 ≤ 2 * ((1 + 8 * (U + U ^ 2)) * (C ^ 3 + C * u + u ^ 2)) := by
      rw [add_mul 1, one_mul]; linarith
    calc ρ ^ 2 ≤ a ^ 2 * (2 * ((1 + 8 * (U + U ^ 2)) * (C ^ 3 + C * u + u ^ 2))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring

end Sizes

/-- The Taylor bound with the factor `e^{β C}`. -/
theorem exp_mul_taylor {β K1 C U : ℝ} (hβ : 0 ≤ β) (hC0 : 0 ≤ C) (hCU : C ≤ U)
    (t1 : |C - psi β C - β * C ^ 2 / 2| ≤ K1 * C ^ 3) :
    |Real.exp (β * C) * (C - psi β C) - β * C ^ 2 / 2| ≤
      (Real.exp (β * U) * K1 + β * Real.exp (β * U) * (β / 2)) * C ^ 3 := by
  have hXC : Real.exp (β * C) ≤ Real.exp (β * U) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hCU hβ)
  have hXC1 : 0 ≤ Real.exp (β * C) - 1 := by linarith [Real.add_one_le_exp (β * C), mul_nonneg hβ hC0]
  have hXC2 : Real.exp (β * C) - 1 ≤ β * C * Real.exp (β * U) := by
    have h1 := Real.add_one_le_exp (-(β * C))
    have h2 : Real.exp (β * C) * Real.exp (-(β * C)) = 1 := by rw [← Real.exp_add]; simp
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (β * C)).le
    have h4 := mul_le_mul_of_nonneg_left hXC (mul_nonneg hβ hC0)
    linarith
  have e : Real.exp (β * C) * (C - psi β C) - β * C ^ 2 / 2 =
      Real.exp (β * C) * (C - psi β C - β * C ^ 2 / 2) + (Real.exp (β * C) - 1) * (β * C ^ 2 / 2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hXC1, abs_of_nonneg (by positivity : 0 ≤ β * C ^ 2 / 2)]
  have h1 := mul_le_mul hXC t1 (abs_nonneg _) (Real.exp_pos _).le
  have h2 := mul_le_mul_of_nonneg_right hXC2 (by positivity : 0 ≤ β * C ^ 2 / 2)
  linarith

/-- The free intermediate against its quasi-steady-state value. -/
theorem Kin.dev_le (k : Kin) {S S0 C : ℝ} (hS : S ∈ Icc 0 S0) (hC0 : 0 ≤ C) :
    S ≤ (k.KM + S0) / k.E * (C + |k.qss S - C|) ∧
    |S - k.KM / k.E * C| ≤ (k.KM / k.E + (k.KM + S0) / k.E / k.E) *
      (|k.qss S - C| + (C + |k.qss S - C|) ^ 2) := by
  have hKM := k.KM_pos
  have hE := k.E_pos
  have hS0 : 0 ≤ S0 := hS.1.trans hS.2
  set d := k.qss S - C with hd
  have hu0 : 0 ≤ |d| := abs_nonneg d
  have hSw : S ≤ (k.KM + S0) / k.E * (C + |d|) := by
    refine (k.le_qss hS.1 hS.2).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : d ≤ |d| := le_abs_self d
    linarith
  refine ⟨hSw, ?_⟩
  have hρe : S - k.KM / k.E * C = k.KM / k.E * d + S * (C + d) / k.E := by
    have h3 : k.KM + S ≠ 0 := by have := hS.1; positivity
    have h4 : (k.KM + S) * (C + d) = k.E * S := by
      have : C + d = k.qss S := by rw [hd]; ring
      rw [this, Kin.qss]; field_simp
    field_simp; linear_combination -h4
  rw [hρe]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < k.KM / k.E), abs_div, abs_of_pos hE, abs_mul, abs_of_nonneg hS.1]
  set u := |d|
  set s1 := (k.KM + S0) / k.E
  have hs1 : 0 ≤ s1 := by positivity
  have h1 : |C + d| ≤ C + u := (abs_add_le _ _).trans (by rw [abs_of_nonneg hC0])
  have h2 : S * |C + d| ≤ s1 * (C + u) * (C + u) := mul_le_mul hSw h1 (abs_nonneg _) (by positivity)
  have h3 : S * |C + d| / k.E ≤ s1 * (C + u) * (C + u) / k.E := div_le_div_of_nonneg_right h2 hE.le
  have h4 : s1 * (C + u) * (C + u) / k.E = s1 / k.E * (C + u) ^ 2 := by ring
  have h5 : 0 ≤ s1 / k.E * u := by positivity
  have h6 : 0 ≤ k.KM / k.E * (C + u) ^ 2 := by positivity
  linarith

/-- The quadratic part vanishes on the line `S = σ C`, so it is small near it. -/
theorem quad_le {p q kon β σ S C b1 b2 m : ℝ} (hp : 0 ≤ p) (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hkon : 0 ≤ kon) (hC : 0 ≤ C)
    (hc : β / 2 * (p + 2 * q + p * σ ^ 2) = kon * σ) (h1 : C * |S - σ * C| ≤ b1 * m) (h2 : (S - σ * C) ^ 2 ≤ b2 * m) :
    |(p + q) * (β * C ^ 2 / 2) + p * (β * S ^ 2 / 2) - kon * S * C + q * (β * C ^ 2 / 2)| ≤
      ((p * β * σ + kon) * b1 + p * β / 2 * b2) * m := by
  set ρ := S - σ * C with hρ
  have main : (p + q) * (β * C ^ 2 / 2) + p * (β * S ^ 2 / 2) - kon * S * C + q * (β * C ^ 2 / 2) =
      p * β * σ * (C * ρ) + p * β / 2 * ρ ^ 2 - kon * (C * ρ) := by
    rw [hρ]
    linear_combination (C ^ 2) * hc
  rw [main]
  have g1 : |p * β * σ * (C * ρ)| ≤ p * β * σ * (b1 * m) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p * β * σ), abs_mul C, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have g2 : |p * β / 2 * ρ ^ 2| ≤ p * β / 2 * (b2 * m) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p * β / 2), abs_of_nonneg (sq_nonneg ρ)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have g3 : |kon * (C * ρ)| ≤ kon * (b1 * m) := by
    rw [abs_mul, abs_of_nonneg hkon, abs_mul C, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left h1 hkon
  have g4 := (abs_sub (p * β * σ * (C * ρ) + p * β / 2 * ρ ^ 2) (kon * (C * ρ))).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add g1 g2)) g3)
  linarith

/-- The error of the change of variable in one step, as an inequality between numbers. -/
theorem Kin.lin_err (k : Kin) {S0 : ℝ} (hS0 : 0 < S0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ S ∈ Icc 0 S0, ∀ C ∈ Icc 0 k.E,
    |(k.kon * k.E + k.koff) * (k.kcat * Real.exp (k.beta * C) * (C - psi k.beta C)) +
      k.kcat * (k.kon * S * (k.E - C) - k.koff * C - k.kon * k.E * psi k.beta S - k.koff * psi k.beta (-C))| ≤
        K * (C ^ 3 + C * |k.qss S - C| + (k.qss S - C) ^ 2) := by
  have hKM := k.KM_pos
  have hE := k.E_pos
  have hkon := k.kon_pos
  have hkoff := k.koff_nonneg
  have hkc := k.kcat_pos
  have hβ := k.beta_pos
  obtain ⟨K1, hK1, ht⟩ := psi_taylor k.beta (k.E + S0)
  obtain ⟨X1, hX1⟩ : ∃ X1, X1 = Real.exp (k.beta * k.E) * K1 + k.beta * Real.exp (k.beta * k.E) * (k.beta / 2) := ⟨_, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ X3, X3 = K1 * (((k.KM + S0) / k.E) ^ 3 * (4 * (1 + k.E))) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = k.KM / k.E + (k.KM + S0) / k.E / k.E := ⟨_, rfl⟩
  obtain ⟨X5, hX5⟩ : ∃ X5, X5 = (k.kon * k.E * k.beta * (k.KM / k.E) + k.kon) * (a * (1 + 2 * (1 + k.E))) +
    k.kon * k.E * k.beta / 2 * (2 * a ^ 2 * (1 + 8 * (k.E + k.E ^ 2))) := ⟨_, rfl⟩
  have hX10 : 0 ≤ X1 := by rw [hX1]; positivity
  have hX30 : 0 ≤ X3 := by rw [hX3]; positivity
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hX50 : 0 ≤ X5 := by rw [hX5]; positivity
  refine ⟨(k.kon * k.E + k.koff) * k.kcat * X1 + k.kcat * (k.kon * k.E) * X3 + k.kcat * k.koff * K1 + k.kcat * X5,
    by positivity, fun S hS C hC => ?_⟩
  obtain ⟨d1, d2⟩ := k.dev_le hS hC.1
  have huE : |k.qss S - C| ≤ k.E :=
    abs_le.2 ⟨by linarith [hC.2, k.qss_nonneg hS.1], by linarith [k.qss_le hS.1, hC.1]⟩
  rw [← sq_abs (k.qss S - C)]
  rw [← ha] at d2
  obtain ⟨b1, b2⟩ := size_dev hC.1 (abs_nonneg _) huE hC.2 ha0 d2
  have w3 := size_three hC.1 (abs_nonneg _) huE
  have hq := quad_le (q := k.koff) (by positivity : 0 ≤ k.kon * k.E) hβ.le (by positivity) hkon.le hC.1 k.beta_cancel b1 b2
  rw [← hX5] at hq
  have hC0 := hC.1
  have hCm : C ^ 3 ≤ C ^ 3 + C * |k.qss S - C| + |k.qss S - C| ^ 2 := by
    have : 0 ≤ C * |k.qss S - C| := by positivity
    linarith [sq_nonneg |k.qss S - C|]
  generalize C ^ 3 + C * |k.qss S - C| + |k.qss S - C| ^ 2 = m at *
  have t1 : |C - psi k.beta C - k.beta * C ^ 2 / 2| ≤ K1 * C ^ 3 := by
    have := ht C (by rw [abs_of_nonneg hC0]; linarith [hC.2])
    rwa [abs_of_nonneg hC0] at this
  have t4 : |-C - psi k.beta (-C) - k.beta * (-C) ^ 2 / 2| ≤ K1 * m := by
    have := ht (-C) (by rw [abs_neg, abs_of_nonneg hC0]; linarith [hC.2])
    rw [abs_neg, abs_of_nonneg hC0] at this
    exact this.trans (mul_le_mul_of_nonneg_left hCm hK1)
  have t3 : |S - psi k.beta S - k.beta * S ^ 2 / 2| ≤ X3 * m := by
    have h1 := ht S (by rw [abs_of_nonneg hS.1]; linarith [hS.2])
    rw [abs_of_nonneg hS.1] at h1
    refine h1.trans ?_
    rw [hX3, mul_assoc K1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK1
    calc S ^ 3 ≤ ((k.KM + S0) / k.E * (C + |k.qss S - C|)) ^ 3 := pow_le_pow_left₀ hS.1 d1 3
      _ = ((k.KM + S0) / k.E) ^ 3 * (C + |k.qss S - C|) ^ 3 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left w3 (by positivity)
  have t2 := exp_mul_taylor hβ.le hC0 hC.2 t1
  rw [← hX1] at t2
  replace t2 := t2.trans (mul_le_mul_of_nonneg_left hCm hX10)
  generalize hr1 : Real.exp (k.beta * C) * (C - psi k.beta C) - k.beta * C ^ 2 / 2 = r1 at t2
  generalize hr3 : S - psi k.beta S - k.beta * S ^ 2 / 2 = r3 at t3
  generalize hr4 : -C - psi k.beta (-C) - k.beta * (-C) ^ 2 / 2 = r4 at t4
  generalize hr5 : (k.kon * k.E + k.koff) * (k.beta * C ^ 2 / 2) + k.kon * k.E * (k.beta * S ^ 2 / 2) - k.kon * S * C +
    k.koff * (k.beta * C ^ 2 / 2) = r5 at hq
  have e : (k.kon * k.E + k.koff) * (k.kcat * Real.exp (k.beta * C) * (C - psi k.beta C)) +
      k.kcat * (k.kon * S * (k.E - C) - k.koff * C - k.kon * k.E * psi k.beta S - k.koff * psi k.beta (-C)) =
      (k.kon * k.E + k.koff) * k.kcat * r1 + k.kcat * (k.kon * k.E) * r3 + k.kcat * k.koff * r4 + k.kcat * r5 := by
    rw [← hr1, ← hr3, ← hr4, ← hr5]; ring
  rw [e]
  have f : ∀ c r X : ℝ, 0 ≤ c → |r| ≤ X * m → |c * r| ≤ c * X * m := fun c r X hc hr => by
    rw [abs_mul, abs_of_nonneg hc, mul_assoc]; exact mul_le_mul_of_nonneg_left hr hc
  have f1 := f ((k.kon * k.E + k.koff) * k.kcat) r1 X1 (by positivity) t2
  have f2 := f (k.kcat * (k.kon * k.E)) r3 X3 (by positivity) t3
  have f3 := f (k.kcat * k.koff) r4 K1 (by positivity) t4
  have f4 := f k.kcat r5 X5 hkc.le hq
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add f1 f2)) f3)) f4)).trans (le_of_eq (by ring))

/-- The error of the first equation of the linear system. -/
noncomputable def fullE1 (k : Kin) (A B : ℕ → ℝ → ℝ) (L : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(k.beta * A (L + 1) t)) * (k.kcat * (B L t - A (L + 1) t - psi k.beta (B L t - A (L + 1) t)))

/-- The error of the second equation of the linear system. -/
noncomputable def fullE2 (k : Kin) (A B : ℕ → ℝ → ℝ) (L : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(k.beta * B L t)) * (k.kon * (A L t - B L t) * (k.E - (B L t - A (L + 1) t)) -
    k.koff * (B L t - A (L + 1) t) - k.kon * k.E * psi k.beta (A L t - B L t) -
      k.koff * psi k.beta (-(B L t - A (L + 1) t)))

namespace FullChain

variable {k : Kin} {S0 : ℝ} {A B : ℕ → ℝ → ℝ} (h : FullChain k S0 A B)
include h

theorem main_err_le {K : ℝ} (hK : ∀ S ∈ Icc 0 S0, ∀ C ∈ Icc 0 k.E,
    |(k.kon * k.E + k.koff) * (k.kcat * Real.exp (k.beta * C) * (C - psi k.beta C)) +
      k.kcat * (k.kon * S * (k.E - C) - k.koff * C - k.kon * k.E * psi k.beta S - k.koff * psi k.beta (-C))| ≤
        K * (C ^ 3 + C * |k.qss S - C| + (k.qss S - C) ^ 2)) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |(k.kon * k.E + k.koff) * fullE1 k A B L t + k.kcat * fullE2 k A B L t| ≤
      K * (cplx A B (L + 1) t ^ 3 + cplx A B (L + 1) t * |offs k A B L t| + offs k A B L t ^ 2) := by
  have h1 := hK _ ⟨h.subs_nonneg L ht, h.subs_le L ht⟩ _ ⟨h.cplx_nonneg (L + 1) ht, h.cplx_le (L + 1) ht⟩
  refine le_trans ?_ h1
  have e : Real.exp (-(k.beta * A (L + 1) t)) = Real.exp (-(k.beta * B L t)) *
      Real.exp (k.beta * (B L t - A (L + 1) t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : (k.kon * k.E + k.koff) * fullE1 k A B L t + k.kcat * fullE2 k A B L t = Real.exp (-(k.beta * B L t)) *
      ((k.kon * k.E + k.koff) * (k.kcat * Real.exp (k.beta * cplx A B (L + 1) t) *
        (cplx A B (L + 1) t - psi k.beta (cplx A B (L + 1) t))) +
      k.kcat * (k.kon * subs A B L t * (k.E - cplx A B (L + 1) t) - k.koff * cplx A B (L + 1) t -
        k.kon * k.E * psi k.beta (subs A B L t) - k.koff * psi k.beta (-(cplx A B (L + 1) t)))) := by
    rw [fullE1, fullE2, e]; simp only [cplx, subs]; ring
  rw [e2, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
  have := mul_nonneg k.beta_pos.le ((h.nonneg (L + 1) t ht).trans (h.A_le_B L t ht))
  linarith

theorem one_err_le {K1 : ℝ} (hK1 : 0 ≤ K1)
    (ht1 : ∀ u : ℝ, |u| ≤ k.E → |u - psi k.beta u - k.beta * u ^ 2 / 2| ≤ K1 * |u| ^ 3) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |fullE1 k A B L t| ≤ k.kcat * (k.beta / 2 + K1 * k.E) * cplx A B (L + 1) t ^ 2 := by
  have hβ := k.beta_pos
  have hkc := k.kcat_pos
  have hC0 := h.cplx_nonneg (L + 1) ht
  have hC1 := h.cplx_le (L + 1) ht
  have h1 := ht1 (cplx A B (L + 1) t) (by rwa [abs_of_nonneg hC0])
  change |Real.exp _ * (k.kcat * (cplx A B (L + 1) t - psi k.beta (cplx A B (L + 1) t)))| ≤ _
  generalize cplx A B (L + 1) t = C at *
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hkc, mul_assoc k.kcat]
  have h2 : Real.exp (-(k.beta * A (L + 1) t)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg hβ.le (h.nonneg (L + 1) t ht); linarith)
  refine (mul_le_of_le_one_left (by positivity) h2).trans (mul_le_mul_of_nonneg_left ?_ hkc.le)
  rw [abs_of_nonneg hC0] at h1
  have h3 : K1 * C ^ 3 ≤ K1 * k.E * C ^ 2 := by
    rw [mul_assoc, pow_succ']
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC1 (sq_nonneg C)) hK1
  have h4 : 0 ≤ k.beta * C ^ 2 / 2 := by positivity
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-- The full model is an almost linear chain. -/
theorem transportData (hS0 : 0 < S0) : TransportData (k.kon * k.E) k.koff k.kcat (psi k.beta S0)
    (fun L t => psi k.beta (A L t)) (fun L t => psi k.beta (B L t)) (fullE1 k A B) (fullE2 k A B) where
  p_pos := mul_pos k.kon_pos k.E_pos
  q_nonneg := k.koff_nonneg
  κ_pos := k.kcat_pos
  χ0_pos := psi_pos hS0
  zero t := by rw [h.zero]
  initχ L := by rw [h.initA, psi_zero]
  initω L := by rw [h.initB, psi_zero]
  dχ L t ht := by
    refine ((hasDerivAt_psi k.beta (A (L + 1) t)).comp t (h.dA L t ht)).congr_deriv ?_
    rw [psi_sub, fullE1]; ring
  dω L t ht := by
    refine ((hasDerivAt_psi k.beta (B L t)).comp t (h.dB L t ht)).congr_deriv ?_
    rw [psi_sub, psi_sub, fullE2, show A (L + 1) t - B L t = -(B L t - A (L + 1) t) by ring]; ring
  nonneg L t ht := psi_nonneg (h.nonneg L t ht)
  χ_le_ω L t ht := (psi_strictMono _).monotone (h.A_le_B L t ht)
  ω_le_χ L t ht := (psi_strictMono _).monotone (h.B_le_A L t ht)
  small T e he := by
    have h1 := (continuous_psi k.beta).tendsto 0
    rw [psi_zero] at h1
    obtain ⟨d, hd, hd'⟩ := Metric.tendsto_nhds_nhds.1 h1 e he
    obtain ⟨n0, hn0⟩ := h.small hS0.le (T := T) (half_pos hd)
    refine ⟨n0, fun n hn t ht => ?_⟩
    have h2 := hn0 n hn t ht
    have h3 := h.nonneg n t ht.1
    have h4 := hd' (x := A n t) (by rw [dist_zero_right, Real.norm_of_nonneg h3]; linarith)
    rw [dist_zero_right] at h4
    exact (le_abs_self _).trans h4.le
  err_main ε hε := by
    have hE := k.E_pos
    obtain ⟨K, hK0, hK⟩ := k.lin_err hS0
    obtain ⟨K0, h0, hK00, hh0, key⟩ := exists_antideriv_sum k S0 hS0
    set η := ε / (2 * (K * K0 + 1)) with hη
    have hη0 : 0 < η := by positivity
    set Kc := 4 * (k.E * S0) ^ 2 / η ^ 3 + (1 / η + 1) with hKc
    have hKc0 : 0 ≤ Kc := by positivity
    refine ⟨ε + K * Kc * h0, fun T hT n => ?_⟩
    obtain ⟨b, b', h1, h2, h3⟩ := key A B h n (2 * K * η) (K * Kc) T (by positivity) (by positivity) hT
    refine ⟨b, b', h1, fun t ht => (?_ : _ ≤ _).trans (h2 t ht), h3.trans ?_⟩
    · have c1 := sum_cube_le (C := fun j => cplx A B j t) rfl (fun j => h.cplx_nonneg j ht.1) n hη0 (h.sum_sq_le n ht.1)
      have c2 : ∑ j ∈ range n, cplx A B (j + 1) t * |offs k A B j t| ≤
          η * ∑ j ∈ range n, cplx A B (j + 1) t ^ 2 + 1 / η * ∑ j ∈ range n, offs k A B j t ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs (offs k A B j t)]
        generalize |offs k A B j t| = u
        generalize cplx A B (j + 1) t = C
        have e : 1 / η * (η * C - u) ^ 2 = η * C ^ 2 - 2 * (C * u) + 1 / η * u ^ 2 := by field_simp; ring
        have h5 : 0 ≤ 1 / η * (η * C - u) ^ 2 := by positivity
        have h6 : 0 ≤ 1 / η * u ^ 2 := by positivity
        have h7 : 0 ≤ η * C ^ 2 := by positivity
        linarith
      have c3 : fullY k A B n t = ∑ j ∈ range n, offs k A B j t ^ 2 +
          ∑ j ∈ range n, (cplx A B (j + 1) t - cplx A B j t) ^ 2 := Finset.sum_add_distrib
      have c4 : 0 ≤ ∑ j ∈ range n, offs k A B j t ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have c5 : 0 ≤ ∑ j ∈ range n, (cplx A B (j + 1) t - cplx A B j t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have c6 : ∑ L ∈ range n, |(k.kon * k.E + k.koff) * fullE1 k A B L t + k.kcat * fullE2 k A B L t| ≤
          K * (∑ j ∈ range n, cplx A B (j + 1) t ^ 3 + ∑ j ∈ range n, cplx A B (j + 1) t * |offs k A B j t| +
            ∑ j ∈ range n, offs k A B j t ^ 2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => h.main_err_le hK j ht.1
      refine c6.trans ?_
      have c7 : ∑ j ∈ range n, cplx A B (j + 1) t ^ 3 + ∑ j ∈ range n, cplx A B (j + 1) t * |offs k A B j t| +
          ∑ j ∈ range n, offs k A B j t ^ 2 ≤ 2 * η * ∑ j ∈ range n, cplx A B (j + 1) t ^ 2 + Kc * fullY k A B n t := by
        rw [c3, hKc]
        have g1 : 0 ≤ 4 * (k.E * S0) ^ 2 / η ^ 3 * ∑ j ∈ range n, offs k A B j t ^ 2 := by positivity
        have g2 : 0 ≤ (1 / η + 1) * ∑ j ∈ range n, (cplx A B (j + 1) t - cplx A B j t) ^ 2 := by positivity
        linarith
      refine (mul_le_mul_of_nonneg_left c7 hK0).trans (le_of_eq (by ring))
    · have g1 : K0 * (2 * K * η) ≤ ε := by
        have : 2 * (K * K0 + 1) * η = ε := by rw [hη]; field_simp
        linarith
      have g2 := mul_le_mul_of_nonneg_right g1 (by positivity : 0 ≤ Real.sqrt T + 1)
      linarith
  err_one := by
    have hβ := k.beta_pos
    have hkc := k.kcat_pos
    have hE := k.E_pos
    obtain ⟨K1, hK1, ht1⟩ := psi_taylor k.beta k.E
    obtain ⟨K0, h0, hK00, hh0, key⟩ := exists_antideriv_sum k S0 hS0
    refine ⟨K0 * (k.kcat * (k.beta / 2 + K1 * k.E)), fun T hT n => ?_⟩
    obtain ⟨b, b', h1, h2, h3⟩ := key A B h n (k.kcat * (k.beta / 2 + K1 * k.E)) 0 T (by positivity) le_rfl hT
    refine ⟨b, b', h1, fun t ht => (?_ : _ ≤ _).trans (h2 t ht), h3.trans (by simp)⟩
    rw [zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h.one_err_le hK1 ht1 j ht.1

end FullChain

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
