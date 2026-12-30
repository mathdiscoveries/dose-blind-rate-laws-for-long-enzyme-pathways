/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Sample objects for the tests

The kinetic constants `k_on = k_cat = E = 1`, `k_off = 0`, for which `K_M = 1` and `r² = 2`; the identity as a rate
law; the plan `N L = L`; large-dose responses with explicit values; and the solution of the reduced chain with one
stage, the identity as its law and dose `1`.
-/

@[expose] public section

open Filter Topology Asymptotics Set

noncomputable section

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The kinetic constants `k_on = k_cat = E = 1` and `k_off = 0`. -/
def sampleKin : Kin := ⟨1, 1, 1, 0, one_pos, one_pos, one_pos, le_rfl⟩

theorem sampleKin_KM : Kin.KM sampleKin = 1 := by norm_num [Kin.KM, sampleKin]

theorem sampleKin_c : Kin.c sampleKin = 1 / 2 := by
  rw [Kin.c, sampleKin_KM]; norm_num [sampleKin]

theorem sampleKin_rsq : Kin.rsq sampleKin = 2 := by
  rw [Kin.rsq, sampleKin_KM]; norm_num [sampleKin]

theorem sampleKin_fTQ : Kin.fTQ sampleKin (3 / 2) = 1 / 2 := by
  rw [Kin.fTQ, sampleKin_KM]
  have h : Real.sqrt ((sampleKin.E + 1 + 3 / 2) ^ 2 - 4 * sampleKin.E * (3 / 2)) = 5 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num [sampleKin]
  rw [h]; norm_num [sampleKin]

theorem sampleKin_d2tQ : Kin.d2tQ sampleKin = -(1 / 4) := by
  rw [Kin.d2tQ, sampleKin_KM, sampleKin_c]; norm_num [sampleKin]

theorem sampleKin_R : Kin.R sampleKin 1 = 1 := by
  rw [Kin.R, sampleKin_KM, sampleKin_rsq]; norm_num [sampleKin]

theorem slope0_id : slope0 (fun u => u) = 1 := derivWithin_id' _ _ (uniqueDiffOn_Ici 0 0 self_mem_Ici)

theorem isLaw_id : IsLaw fun u => u := by
  refine ⟨contDiffOn_id, rfl, fun u hu => ?_⟩
  rw [derivWithin_id' _ _ (uniqueDiffOn_Ici 0 u hu)]
  exact one_pos

theorem curv0_sq : curv0 (fun u => u ^ 2) = 2 := by
  have h : ContDiff ℝ 2 fun u : ℝ => u ^ 2 := contDiff_id.pow 2
  rw [curv0, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) h.contDiffAt self_mem_Ici]
  simp

theorem isPlan_id : IsPlan fun L => L := fun _ h => h

theorem hasDensity_id : HasDensity (fun L => L) 1 := by
  simp only [HasDensity, one_mul, sub_self]
  exact isLittleO_zero _ _

theorem not_hasDensity_id_two : ¬ HasDensity (fun L => L) 2 := by
  intro h
  have h1 := h.bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨L, h2, hL⟩ := (h1.and (eventually_ge_atTop 1)).exists
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h3 : Real.sqrt L ≤ L := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h4 : (L : ℝ) - 2 * L = -L := by ring
  rw [h4, norm_neg, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h2
  linarith

/-- With one stage, the identity as its law and dose `1`: `x_0(t) = e^{-t}` and `x_1(t) = 1 - e^{-t}`. -/
def sampleRed (i : ℕ) (t : ℝ) : ℝ := if i = 0 then Real.exp (-t) else 1 - Real.exp (-t)

theorem isRed_sampleRed : IsRed (fun u => u) 1 1 sampleRed := by
  have h0 : sampleRed 0 = fun t => Real.exp (-t) := by funext t; simp [sampleRed]
  have h1 : sampleRed 1 = fun t => 1 - Real.exp (-t) := by funext t; simp [sampleRed]
  have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := fun t => by
    simpa using (hasDerivAt_neg t).exp
  refine ⟨by simp [h0], ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hi'
    obtain rfl : i = 1 := le_antisymm hi' hi
    simp [h1]
  · intro i hi t ht
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · rw [h0]; exact (Real.exp_pos _).le
    · rw [h1]; exact sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  · intro t _
    rw [h0]; exact (hd t).hasDerivWithinAt
  · intro i hi hi'
    omega
  · intro t _
    rw [h1, Nat.sub_self, h0]
    simpa using ((hd t).const_sub 1).hasDerivWithinAt

/-- For the sample constants `a(4) = 4 - 2 √3`. The maximum is at `w = 2/√3`. -/
theorem sampleKin_aResp : aResp sampleKin 4 = 4 - 2 * Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have e : ∀ w, 4 * sampleKin.fTQ (w / 1) - w = 4 + w - 2 * Real.sqrt (w ^ 2 + 4) := fun w => by
    rw [Kin.fTQ, sampleKin_KM, div_one]
    have : (sampleKin.E + 1 + w) ^ 2 - 4 * sampleKin.E * w = w ^ 2 + 4 := by simp only [sampleKin]; ring
    rw [this]; simp only [sampleKin]; ring
  refine IsGreatest.csSup_eq ⟨⟨2 / Real.sqrt 3, by positivity, ?_⟩, ?_⟩
  · have h : Real.sqrt ((2 / Real.sqrt 3) ^ 2 + 4) = 4 / Real.sqrt 3 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
      field_simp
      nlinarith
    rw [e, h]
    field_simp
    nlinarith
  · rintro y ⟨w, hw, rfl⟩
    rw [e]
    have h : w / 2 + Real.sqrt 3 ≤ Real.sqrt (w ^ 2 + 4) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (Real.sqrt 3 * w - 2)]
    linarith

/-- For `f(u) = u/(1 + u)` and `ρ = 1`, `b_f(4) = 1`. The maximum is at `w = 1`. -/
theorem bResp_rational : bResp (fun u => u / (1 + u)) 1 4 = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨1, zero_le_one, by norm_num⟩, ?_⟩
  rintro y ⟨w, hw, rfl⟩
  have h : 4 * (w / 1 / (1 + w / 1)) = 4 * w / (1 + w) := by rw [div_one]; ring
  rw [h, sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (w - 1)]

/-- For the identity the large-dose response of the chain is infinite. -/
theorem not_bddAbove_respSet_id : ¬ BddAbove (respSet (fun u => u) 1 4) := by
  rintro ⟨M, hM⟩
  have h := hM ⟨|M| + 1, by positivity, rfl⟩
  simp only [div_one] at h
  linarith [le_abs_self M, abs_nonneg M]

/-- With dose `0` all variables of the full model stay `0`. -/
theorem isFull_zero (k : Kin) (L : ℕ) : IsFull k L 0 (fun _ _ => 0) fun _ _ => 0 := by
  have h : ∀ t : ℝ, HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ici 0) t := fun t => hasDerivWithinAt_const t _ 0
  constructor <;> intros <;> first | rfl | simpa [flux] using h _

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
