/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Normal
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The equation for `λ_x`, and a solution at `x = 2`

`gapSup x l` is the supremum on the left side of the equation in `IsLam`. For `x > 0` it is nonincreasing in `l > 0`,
with a bound on its decrease. At `x = 2` the intermediate value theorem on `[1, 2]` gives a solution of the equation,
so `1 < lam 2 ≤ 2` and `0 < W 2 ≤ 1/2`.
-/

@[expose] public section

open Filter Topology Set

noncomputable section

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The set of all differences `P(z, R) - P(z/√x, l R/x)` with `R > 0` and `z` real. -/
def gapSet (x l : ℝ) : Set ℝ := {d | ∃ R z : ℝ, 0 < R ∧ d = P z R - P (z / Real.sqrt x) (l * R / x)}

/-- The supremum of `gapSet x l`. -/
def gapSup (x l : ℝ) : ℝ := sSup (gapSet x l)

theorem isLam_iff (x l : ℝ) : IsLam x l ↔ 1 < l ∧ gapSup x l = 1 - 1 / l := Iff.rfl

theorem gapSet_nonempty (x l : ℝ) : (gapSet x l).Nonempty := ⟨_, 1, 0, one_pos, rfl⟩

theorem gapSet_bddAbove {x l : ℝ} (hx : 0 < x) (hl : 0 < l) : BddAbove (gapSet x l) := by
  refine ⟨1, ?_⟩
  rintro d ⟨R, z, hR, rfl⟩
  have h1 := P_le_one z hR
  have h2 := P_pos (z / Real.sqrt x) (by positivity : 0 < l * R / x)
  linarith

theorem le_gapSup {x l : ℝ} (hx : 0 < x) (hl : 0 < l) {R : ℝ} (hR : 0 < R) (z : ℝ) :
    P z R - P (z / Real.sqrt x) (l * R / x) ≤ gapSup x l :=
  le_csSup (gapSet_bddAbove hx hl) ⟨R, z, hR, rfl⟩

theorem gapSup_anti {x l l' : ℝ} (hx : 0 < x) (hl : 0 < l) (h : l ≤ l') : gapSup x l' ≤ gapSup x l := by
  refine csSup_le (gapSet_nonempty x l') ?_
  rintro d ⟨R, z, hR, rfl⟩
  have h1 : l * R / x ≤ l' * R / x := by gcongr
  have h2 := P_mono_right (z / Real.sqrt x) (by positivity : 0 < l * R / x) h1
  linarith [le_gapSup hx hl hR z]

theorem gapSup_le_add {x l l' : ℝ} (hx : 0 < x) (hl : 0 < l) (h : l ≤ l') :
    gapSup x l ≤ gapSup x l' + (1 - l / l') := by
  have hl' : 0 < l' := hl.trans_le h
  refine csSup_le (gapSet_nonempty x l) ?_
  rintro d ⟨R, z, hR, rfl⟩
  have h1 : l * R / x ≤ l' * R / x := by gcongr
  have h2 := P_sub_le (z / Real.sqrt x) (by positivity : 0 < l * R / x) h1
  have h3 : l * R / x / (l' * R / x) = l / l' := by field_simp
  rw [h3] at h2
  linarith [le_gapSup hx hl' hR z]

theorem continuousOn_gapSup {x : ℝ} (hx : 0 < x) : ContinuousOn (gapSup x) (Icc 1 2) := by
  have key : ∀ a ∈ Icc (1 : ℝ) 2, ∀ b ∈ Icc (1 : ℝ) 2, a ≤ b → |gapSup x a - gapSup x b| ≤ |a - b| := by
    intro a ha b hb hab
    have ha0 : 0 < a := one_pos.trans_le ha.1
    have hb0 : 0 < b := ha0.trans_le hab
    have h1 := gapSup_anti hx ha0 hab
    have h2 := gapSup_le_add hx ha0 hab
    have h3 : 1 - a / b ≤ b - a := by
      rw [one_sub_div hb0.ne', div_le_iff₀ hb0]
      nlinarith [hb.1]
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total a b with h | h
  · exact key a ha b hb h
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact key b hb a ha h

theorem gapSup_two_one_pos : 0 < gapSup 2 1 := by
  have h1 := le_gapSup two_pos one_pos one_pos 1
  have h2 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 := P_mono_right (1 / Real.sqrt 2) (by norm_num : (0 : ℝ) < 1 * 1 / 2) (by norm_num : (1 * 1 / 2 : ℝ) ≤ 1)
  have h4 := P_strictMono_left one_pos h2
  dsimp only at h4
  linarith

theorem gapSup_two_two_le : gapSup 2 2 ≤ 1 / 2 := by
  refine csSup_le (gapSet_nonempty 2 2) ?_
  rintro d ⟨R, z, hR, rfl⟩
  have hs : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have e : 2 * R / 2 = R := by ring
  rw [e]
  rcases le_total 0 z with hz | hz
  · have h1 := (P_strictMono_left hR).monotone (div_nonneg hz (Real.sqrt_nonneg 2))
    linarith [P_le_one z hR, half_le_P_zero hR]
  · have h2 : z ≤ z / Real.sqrt 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h1 := (P_strictMono_left hR).monotone h2
    linarith

theorem exists_isLam_two : ∃ l, IsLam 2 l := by
  have hc : ContinuousOn (fun l => gapSup 2 l - (1 - 1 / l)) (Icc 1 2) := by
    refine (continuousOn_gapSup two_pos).sub (continuousOn_const.sub ?_)
    exact continuousOn_const.div continuousOn_id fun l hl => (one_pos.trans_le hl.1).ne'
  have h1 := gapSup_two_one_pos
  have h2 := gapSup_two_two_le
  obtain ⟨l, hl, h0⟩ := intermediate_value_Icc' one_le_two hc
    (⟨by norm_num; linarith, by norm_num; exact h1.le⟩ :
      (0 : ℝ) ∈ Icc (gapSup 2 2 - (1 - 1 / 2)) (gapSup 2 1 - (1 - 1 / 1)))
  dsimp only at h0
  refine ⟨l, (isLam_iff 2 l).2 ⟨lt_of_le_of_ne hl.1 ?_, by linarith⟩⟩
  rintro rfl
  norm_num at h0
  linarith

theorem isLam_lam_two : IsLam 2 (lam 2) := by
  rw [lam, dite_eq_left exists_isLam_two]
  exact exists_isLam_two.choose_spec

theorem one_lt_lam_two : 1 < lam 2 := isLam_lam_two.1

theorem isLam_two_le {l : ℝ} (h : IsLam 2 l) : l ≤ 2 := by
  by_contra hl
  have hl := not_le.1 hl
  have h1 := gapSup_anti two_pos two_pos hl.le
  have h2 := ((isLam_iff 2 l).1 h).2
  have h3 : 1 / l < 1 / 2 := one_div_lt_one_div_of_lt two_pos hl
  linarith [gapSup_two_two_le]

theorem W_two : W 2 = 1 - 1 / lam 2 := by
  rw [W, ite_eq_right (by norm_num), ite_eq_left one_lt_two]

theorem W_two_pos : 0 < W 2 := by
  have h := one_lt_lam_two
  have h1 : 1 / lam 2 < 1 := (div_lt_one (one_pos.trans h)).2 h
  rw [W_two]; linarith

theorem W_two_le : W 2 ≤ 1 / 2 := by
  have h := isLam_two_le isLam_lam_two
  have h1 : 1 / 2 ≤ 1 / lam 2 := one_div_le_one_div_of_le (one_pos.trans one_lt_lam_two) h
  rw [W_two]; linarith

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
