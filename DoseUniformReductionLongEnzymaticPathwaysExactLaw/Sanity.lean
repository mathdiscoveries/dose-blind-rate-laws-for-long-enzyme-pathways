/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Main
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Samples

/-!
# Sanity tests

1. For each compared theorem with hypotheses, objects that satisfy them.
2. For each definition of `Challenge.lean`, a test that holds and a test that fails.

Most tests use the kinetic constants `k_on = k_cat = E = 1`, `k_off = 0`, for which `K_M = 1` and `r² = 2`. The
function `W` and the solution `λ_x` are tested at `x = 2`.
-/

@[expose] public section

open Filter Topology Asymptotics Set

noncomputable section

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

namespace Sanity

/-! ## Hypotheses of the compared theorems -/

/-- The law `f_tQ`, the plan `N L = L` and `ρ = 1` satisfy every hypothesis in `dose_uniform_reduction`, those of part
(3) included. The numbers `x = 2` and `θ = 4 > 1/c = 2` are in the ranges used there. -/
theorem dose_uniform_reduction_nonvacuous :
    ∃ (x : ℝ) (_ : 1 < x) (k : Kin) (ρ : ℝ) (N : ℕ → ℕ) (_ : 0 < ρ) (_ : IsPlan N) (_ : HasDensity N ρ) (f : ℝ → ℝ)
      (_ : IsLaw f) (_ : ConcaveOn ℝ (Ici 0) f) (_ : slope0 f = ρ * k.c) (θ : ℝ) (_ : 1 / k.c < θ), True :=
  ⟨2, one_lt_two, sampleKin, 1, fun L => L, one_pos, isPlan_id, hasDensity_id, sampleKin.fTQ, sampleKin.isLaw_fTQ.1,
    (strictConcaveOn_fTQ sampleKin).concaveOn, by rw [sampleKin.isLaw_fTQ.2.1, one_mul], 4,
    by rw [sampleKin_c]; norm_num, trivial⟩

/-- For all kinetic constants the right side of the equivalence in part (1) of `dose_uniform_reduction` holds for some
law and some plan. -/
theorem uniform_exactness_condition_holds (k : Kin) :
    ∃ (f : ℝ → ℝ) (N : ℕ → ℕ), IsLaw f ∧ IsPlan N ∧ HasDensity N k.rsq ∧ ∀ u, 0 ≤ u → f u = k.fTQ (k.rsq * u) :=
  ⟨fun u => k.fTQ (k.rsq * u), fun L => ⌈k.rsq * L⌉₊, (k.fTQ_scaled k.rsq_pos).1, isPlan_ceil k,
    hasDensity_ceil k.rsq_pos.le, fun _ _ => rfl⟩

theorem exact_reduction_nonvacuous : ∃ (_ : Kin), True := ⟨sampleKin, trivial⟩

theorem kernel_theorem_nonvacuous : ∃ (x : ℝ) (_ : 1 < x), True := ⟨2, one_lt_two, trivial⟩

/-- The range of `l` in the last part of `kernel_theorem` is not empty either. -/
theorem kernel_theorem_range_nonvacuous : ∃ (x : ℝ) (_ : 1 < x) (l : ℝ) (_ : lam0 x ≤ l), True :=
  ⟨2, one_lt_two, lam0 2, le_rfl, trivial⟩

theorem constants_nonvacuous : ∃ (_ : Kin), True := ⟨sampleKin, trivial⟩

theorem models_well_posed_nonvacuous :
    ∃ (_ : Kin) (S0 : ℝ) (_ : 0 < S0) (L : ℕ) (_ : 1 ≤ L) (f : ℝ → ℝ) (_ : IsLaw f) (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨sampleKin, 1, one_pos, 1, le_rfl, fun u => u, isLaw_id, 1, le_rfl, trivial⟩

theorem errors_well_defined_nonvacuous : ∃ (_ : Kin) (f : ℝ → ℝ) (_ : IsLaw f), True :=
  ⟨sampleKin, fun u => u, isLaw_id, trivial⟩

/-- The conditions inside the two parts of `errors_well_defined` can be met too. -/
theorem errors_well_defined_parts_nonvacuous : ∃ (_ : Kin) (f : ℝ → ℝ) (_ : IsLaw f) (L n : ℕ) (_ : 1 ≤ L) (_ : 1 ≤ n)
    (N : ℕ → ℕ) (_ : IsPlan N), True :=
  ⟨sampleKin, fun u => u, isLaw_id, 1, 1, le_rfl, le_rfl, fun L => L, isPlan_id, trivial⟩

theorem responses_well_defined_nonvacuous : ∃ (k : Kin) (θ : ℝ) (_ : 1 / k.c < θ), True :=
  ⟨sampleKin, 4, by rw [sampleKin_c]; norm_num, trivial⟩

/-- The conditions on the law in `responses_well_defined` can be met too, with a finite response. -/
theorem responses_well_defined_law_nonvacuous :
    ∃ (k : Kin) (θ : ℝ) (_ : 1 / k.c < θ) (ρ : ℝ) (f : ℝ → ℝ) (_ : 0 < ρ) (_ : IsLaw f) (_ : slope0 f = ρ * k.c)
      (_ : BddAbove (respSet f ρ θ)), True :=
  ⟨sampleKin, 4, by rw [sampleKin_c]; norm_num, 1, sampleKin.fTQ, one_pos, sampleKin.isLaw_fTQ.1,
    by rw [sampleKin.isLaw_fTQ.2.1, one_mul], bddAbove_respSet_fTQ sampleKin (by norm_num), trivial⟩

/-! ## Tests of the kinetic constants -/

theorem Kin_holds : ∃ k : Kin, k.koff = 0 ∧ k.E = k.KM := ⟨sampleKin, rfl, sampleKin_KM.symm⟩

theorem Kin_fails : ¬ ∃ k : Kin, k.kon ≤ 0 := fun ⟨k, h⟩ => h.not_gt k.kon_pos

theorem KM_holds : Kin.KM sampleKin = 1 := sampleKin_KM

theorem KM_fails : ¬ Kin.KM sampleKin = 0 := by rw [sampleKin_KM]; exact one_ne_zero

theorem c_holds : Kin.c sampleKin = 1 / 2 := sampleKin_c

theorem c_fails : ¬ Kin.c sampleKin = 1 := by rw [sampleKin_c]; norm_num

theorem rsq_holds : Kin.rsq sampleKin = 2 := sampleKin_rsq

theorem rsq_fails : ¬ Kin.rsq sampleKin = 1 := by rw [sampleKin_rsq]; norm_num

theorem fTQ_holds : Kin.fTQ sampleKin (3 / 2) = 1 / 2 := sampleKin_fTQ

theorem fTQ_fails : ¬ Kin.fTQ sampleKin (3 / 2) = 3 / 4 := by rw [sampleKin_fTQ]; norm_num

/-! ## Tests of the rate laws -/

theorem IsLaw_holds : IsLaw fun u => u := isLaw_id

/-- The square has slope `0` at `0`. -/
theorem IsLaw_fails : ¬ IsLaw fun u => u ^ 2 := by
  intro h
  have h1 := h.2.2 0 le_rfl
  have h2 : HasDerivWithinAt (fun u : ℝ => u ^ 2) 0 (Ici 0) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
  rw [h2.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)] at h1
  exact lt_irrefl _ h1

theorem slope0_holds : slope0 (fun u => u) = 1 := slope0_id

theorem slope0_fails : ¬ slope0 (fun u => u) = 0 := by rw [slope0_id]; exact one_ne_zero

theorem curv0_holds : curv0 (fun u => u ^ 2) = 2 := curv0_sq

theorem curv0_fails : ¬ curv0 (fun u => u ^ 2) = 1 := by rw [curv0_sq]; norm_num

/-! ## Tests of the two models -/

theorem flux_holds : flux sampleKin (fun _ _ => 3) (fun _ _ => 1 / 2) 1 0 = 3 / 2 := by norm_num [flux, sampleKin]

theorem flux_fails : ¬ flux sampleKin (fun _ _ => 3) (fun _ _ => 1 / 2) 1 0 = 3 := by norm_num [flux, sampleKin]

/-- Two enzymes and dose `1`: the model has a solution. -/
theorem IsFull_holds : ∃ S C : ℕ → ℝ → ℝ, IsFull sampleKin 2 1 S C := by
  obtain ⟨S, C, _, h, _⟩ := models_well_posed sampleKin 1 one_pos 2 one_le_two (fun u => u) isLaw_id 1 le_rfl
  exact ⟨S, C, h⟩

/-- With dose `1` the substrate cannot stay at the first step: it is bound at rate `1` at time `0`. -/
theorem IsFull_fails :
    ¬ IsFull sampleKin 1 1 (fun i _ => if i = 0 then 1 else 0) fun _ _ => 0 := by
  intro h
  have h1 := h.dS0 0 le_rfl
  have h2 := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 : ℝ))
  have h3 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1 h2
  norm_num [flux, sampleKin] at h3

/-- One stage with the identity as its law: `x_0(t) = e^{-t}` and `x_1(t) = 1 - e^{-t}`. -/
theorem IsRed_holds :
    IsRed (fun u => u) 1 1 fun i t => if i = 0 then Real.exp (-t) else 1 - Real.exp (-t) := isRed_sampleRed

theorem IsRed_fails : ¬ IsRed (fun u => u) 1 1 fun _ _ => 0 := fun h => zero_ne_one h.init0

/-! ## Tests of the errors and the stage plans -/

/-- One enzyme against one stage with the identity as its law. At time `0` the product of the reduced chain grows at
rate `1` and that of the full model at rate `0`, so the error is positive. -/
theorem err_holds : 0 < err sampleKin (fun u => u) 1 1 1 ∧ err sampleKin (fun u => u) 1 1 1 ≤ 1 := by
  obtain ⟨S, C, x, hS, hx, _, _, hlub, h1⟩ :=
    models_well_posed sampleKin 1 one_pos 1 le_rfl (fun u => u) isLaw_id 1 le_rfl
  refine ⟨lt_of_not_ge fun h0 => ?_, h1⟩
  have e : ∀ t ∈ Ici (0 : ℝ), S 1 t = x 1 t := fun t ht => by
    have h2 := (hlub.1 ⟨t, ht, rfl⟩).trans h0
    rw [div_one] at h2
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
  have d1 := hS.dSL 0 le_rfl
  have d2 := (hx.dn 0 le_rfl).congr e (e 0 self_mem_Ici)
  have h3 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ d1 d2
  rw [hS.initC 1 le_rfl le_rfl, mul_zero] at h3
  simp only [Nat.sub_self, hx.init0] at h3
  exact zero_ne_one h3

theorem err_fails : ¬ err sampleKin (fun u => u) 1 1 1 = 0 := err_holds.1.ne'

/-- The same sample as for `err`. -/
theorem worstErr_holds :
    0 < worstErr sampleKin (fun u => u) 1 1 ∧ worstErr sampleKin (fun u => u) 1 1 ≤ 1 :=
  ⟨err_holds.1.trans_le (err_le_worstErr isLaw_id le_rfl le_rfl one_pos), worstErr_le_one isLaw_id le_rfl le_rfl⟩

theorem worstErr_fails : ¬ worstErr sampleKin (fun u => u) 1 1 = 0 := worstErr_holds.1.ne'

/-- The identity has slope `1`, but `ρ c = 1/2` for one stage per enzyme, so the two fronts separate. -/
theorem eFix_holds : eFix sampleKin (fun u => u) (fun L => L) = 1 :=
  eFix_eq_one one_pos isPlan_id hasDensity_id isLaw_id (by rw [slope0_id, sampleKin_c]; norm_num)

theorem eFix_fails : ¬ eFix sampleKin (fun u => u) (fun L => L) = 0 := by rw [eFix_holds]; exact one_ne_zero

/-- The uniform error lies between the fixed-dose error, which is `1` here, and `1`. -/
theorem uErr_holds : uErr sampleKin (fun u => u) (fun L => L) = 1 :=
  le_antisymm (uErr_le_one isLaw_id isPlan_id) (eFix_holds.symm.trans_le (eFix_le_uErr isLaw_id isPlan_id))

theorem uErr_fails : ¬ uErr sampleKin (fun u => u) (fun L => L) = 0 := by rw [uErr_holds]; exact one_ne_zero

theorem IsPlan_holds : IsPlan fun L => L := isPlan_id

theorem IsPlan_fails : ¬ IsPlan fun _ => 0 := fun h => Nat.not_succ_le_zero 0 (h 1 le_rfl)

theorem HasDensity_holds : HasDensity (fun L => L) 1 := hasDensity_id

theorem HasDensity_fails : ¬ HasDensity (fun L => L) 2 := not_hasDensity_id_two

/-! ## Tests of the function `W` -/

theorem Phi_holds : Phi 0 = 1 / 2 := Phi_zero

theorem Phi_fails : ¬ Phi 1 ≤ 1 / 2 := by
  rw [← Phi_zero]
  exact not_le.2 (Phi_strictMono one_pos)

theorem P_holds : P 0 1 = Real.log ((1 + Real.exp 1) / 2) := by
  rw [P_of_pos 0 one_pos, mix, Phi_zero, div_one]
  congr 1
  ring

theorem P_fails : ¬ P 0 1 < 1 / 2 := not_lt.2 (half_le_P_zero one_pos)

theorem IsLam_holds : ∃ l, IsLam 2 l := exists_isLam_two

theorem IsLam_fails : ¬ IsLam 2 3 := fun h => by linarith [isLam_two_le h]

theorem lam_holds : 1 < lam 2 ∧ lam 2 ≤ 2 := ⟨one_lt_lam_two, isLam_two_le isLam_lam_two⟩

theorem lam_fails : ¬ lam 2 = 1 := one_lt_lam_two.ne'

theorem W_holds : W 1 = 0 ∧ 0 < W 2 ∧ W 2 ≤ 1 / 2 ∧ W (1 / 2) = W 2 := by
  refine ⟨by rw [W, ite_eq_left rfl], W_two_pos, W_two_le, ?_⟩
  rw [W_two, W, ite_eq_right (by norm_num), ite_eq_right (by norm_num), one_div_one_div]

theorem W_fails : ¬ W 2 = 0 := W_two_pos.ne'

theorem delta_holds : 0 < delta 4 := by
  have h1 : Phi 1 - Phi (1 / Real.sqrt 4) ≤ delta 4 := by
    refine le_csSup ⟨1, ?_⟩ ⟨1, rfl⟩
    rintro d ⟨z, rfl⟩
    linarith [Phi_le_one z, Phi_nonneg (z / Real.sqrt 4)]
  have h2 : (1 : ℝ) / Real.sqrt 4 < 1 := by
    rw [div_lt_one (by positivity)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith [Phi_strictMono h2]

theorem delta_fails : ¬ 1 < delta 4 := by
  refine not_lt.2 (csSup_le ⟨_, 0, rfl⟩ ?_)
  rintro d ⟨z, rfl⟩
  linarith [Phi_le_one z, Phi_nonneg (z / Real.sqrt 4)]

theorem lam0_holds : 1 < lam0 4 ∧ lam0 4 ≤ 2 := by
  have h2 := delta_le_half (n := 4) (by norm_num)
  have h3 : 0 < 1 - delta 4 := by linarith
  rw [lam0]
  exact ⟨(one_lt_div h3).2 (by linarith [delta_holds]), (div_le_iff₀ h3).2 (by linarith)⟩

theorem lam0_fails : ¬ lam0 4 = 1 := lam0_holds.1.ne'

/-- For `r² = 2`: the factor is `1` at density `2` and `λ_2 > 1` at density `1`. -/
theorem Lam_holds : Lam sampleKin 2 = 1 ∧ Lam sampleKin 1 = lam 2 := by
  refine ⟨by rw [Lam, sampleKin_rsq, ite_eq_left rfl], ?_⟩
  rw [Lam, sampleKin_rsq, ite_eq_right (by norm_num), ite_eq_left (by norm_num), div_one]

theorem Lam_fails : ¬ Lam sampleKin 1 = 1 := by
  rw [Lam_holds.2]
  exact lam_fails

/-! ## Tests of the large-dose responses -/

/-- For the identity and `ρ = 1` the member for `w = 1` at `θ = 2` is `2 - 1 = 1`. -/
theorem respSet_holds : (1 : ℝ) ∈ respSet (fun u => u) 1 2 := ⟨1, zero_le_one, by norm_num⟩

theorem respSet_fails : ¬ (-1 : ℝ) ∈ respSet (fun u => u) 1 2 := by
  rintro ⟨w, hw, h⟩
  rw [div_one] at h
  linarith

theorem aResp_holds : aResp sampleKin 4 = 4 - 2 * Real.sqrt 3 := sampleKin_aResp

theorem aResp_fails : ¬ aResp sampleKin 4 = 0 := (aResp_pos (by rw [sampleKin_c]; norm_num)).ne'

theorem bResp_holds : bResp (fun u => u / (1 + u)) 1 4 = 1 := bResp_rational

theorem bResp_fails : ¬ bResp (fun u => u / (1 + u)) 1 4 = 0 := by rw [bResp_holds]; exact one_ne_zero

/-- The mismatch vanishes when both models have the same response, and it is `1` when the response of the chain is
infinite. -/
theorem respGap_holds : respGap sampleKin sampleKin.fTQ 1 4 = 0 ∧ respGap sampleKin (fun u => u) 1 4 = 1 := by
  refine ⟨?_, by rw [respGap, ite_eq_right not_bddAbove_respSet_id]⟩
  rw [respGap, ite_eq_left (bddAbove_respSet_fTQ sampleKin (by norm_num)), show bResp sampleKin.fTQ 1 4 = aResp sampleKin 4
    from rfl, min_self, max_self, div_self aResp_fails, sub_self]

theorem respGap_fails : ¬ respGap sampleKin (fun u => u) 1 4 = 0 := by rw [respGap_holds.2]; exact one_ne_zero

end Sanity

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
