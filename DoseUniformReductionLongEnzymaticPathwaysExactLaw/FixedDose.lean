/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Exactness
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.WShape

/-!
# The fixed-dose error

For a stage plan of density `ρ > 0` and a law `f` of the class `F` with `f'(0) = ρ c`, the fixed-dose error
`eFix k f N` is `errSup x l`, where `x = r²/ρ` and `l = f''(0)/(ρ² f_tQ''(0))`. If `f'(0) ≠ ρ c`, it is `1`. So it is
never below `W(ρ/r²)`, and equality fixes the first two derivatives of the law at `0`.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

section

variable {k : Kin} {ρ : ℝ} {f : ℝ → ℝ} {N : ℕ → ℕ}

/-- The case `f'(0) ≠ ρ c`, in which the two fronts separate. -/
theorem eFix_eq_one (hρ : 0 < ρ) (hN : IsPlan N) (hd : HasDensity N ρ) (hf : IsLaw f) (hs : slope0 f ≠ ρ * k.c) :
    eFix k f N = 1 := by
  have : {y | ∃ S0 : ℝ, 0 < S0 ∧ y = limsup (fun L : ℕ => err k f L (N L) S0) atTop} = {1} := by
    ext y
    constructor
    · rintro ⟨S0, hS0, rfl⟩
      exact (err_tendsto_one hρ hN hd hf hS0 hs).limsup_eq
    · rintro rfl
      exact ⟨1, one_pos, (err_tendsto_one hρ hN hd hf one_pos hs).limsup_eq.symm⟩
  rw [eFix, this, csSup_singleton]

/-- The case `f'(0) = ρ c`, from the limit of the error at each dose. -/
theorem eFix_eq_errSup (hρ : 0 < ρ) (hN : IsPlan N) (hd : HasDensity N ρ) (hf : IsLaw f) (hs : slope0 f = ρ * k.c) :
    eFix k f N = errSup (k.rsq / ρ) (curv0 f / (ρ ^ 2 * k.d2tQ)) := by
  have hβ := k.beta_pos
  have hl : ∀ S0 : ℝ, 0 < S0 → limsup (fun L : ℕ => err k f L (N L) S0) atTop =
      sSup (devSet (k.rsq / ρ) (k.R S0) (curv0 f / (ρ ^ 2 * k.d2tQ) * k.R S0 / (k.rsq / ρ))) := fun S0 hS0 => by
    rw [redBeta_eq hρ hs]; exact (err_tendsto_dev hρ hN hd hf hS0 hs).limsup_eq
  have hRp : ∀ S0 : ℝ, 0 < S0 → 0 < k.R S0 := fun S0 hS0 => by rw [k.R_eq]; positivity
  have hub : ∀ S0 : ℝ, 0 < S0 → limsup (fun L : ℕ => err k f L (N L) S0) atTop ≤
      errSup (k.rsq / ρ) (curv0 f / (ρ ^ 2 * k.d2tQ)) := fun S0 hS0 => by
    rw [hl S0 hS0]
    refine csSup_le ⟨_, 0, rfl⟩ ?_
    rintro y ⟨z, rfl⟩
    exact le_errSup _ _ (hRp S0 hS0) z
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
    rintro y ⟨S0, hS0, rfl⟩
    exact hub S0 hS0
  · refine errSup_le fun R z hR => ?_
    have hS : 0 < R / k.beta := by positivity
    have hR' : k.R (R / k.beta) = R := by rw [k.R_eq]; field_simp
    have h1 : limsup (fun L : ℕ => err k f L (N L) (R / k.beta)) atTop ≤ eFix k f N := by
      refine le_csSup ⟨errSup (k.rsq / ρ) (curv0 f / (ρ ^ 2 * k.d2tQ)), ?_⟩ ⟨_, hS, rfl⟩
      rintro y ⟨S0, hS0, rfl⟩
      exact hub S0 hS0
    refine le_trans ?_ h1
    rw [hl _ hS, hR']
    exact le_csSup (devSet_bddAbove _ _ _) ⟨z, rfl⟩

theorem Lam_eq_best (hρ : 0 < ρ) : Lam k ρ = best (k.rsq / ρ) := by
  have hr := k.rsq_pos
  rcases lt_trichotomy ρ k.rsq with h | h | h
  · rw [Lam, ite_eq_right h.ne, ite_eq_left h, best_of_one_lt ((one_lt_div hρ).2 h)]
  · rw [Lam, ite_eq_left h, h, div_self hr.ne', best, ite_eq_left rfl]
  · rw [Lam, ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le), best_of_lt_one ((div_lt_one hρ).2 h), one_div_div]

theorem W_density (hρ : 0 < ρ) : W (ρ / k.rsq) = W (k.rsq / ρ) := by
  rw [← W_inv (div_pos k.rsq_pos hρ), one_div_div]

theorem W_lt_one {x : ℝ} (hx : 0 < x) : W x < 1 := by
  have := W_lt_half' hx
  linarith

/-- The lower bound for the fixed-dose error, with the case of equality. -/
theorem W_le_eFix_and (hρ : 0 < ρ) (hN : IsPlan N) (hd : HasDensity N ρ) (hf : IsLaw f) :
    W (ρ / k.rsq) ≤ eFix k f N ∧
      (eFix k f N = W (ρ / k.rsq) ↔ slope0 f = ρ * k.c ∧ curv0 f = Lam k ρ * ρ ^ 2 * k.d2tQ) := by
  have hx : 0 < k.rsq / ρ := div_pos k.rsq_pos hρ
  have hd2 := k.d2tQ_neg.ne
  rw [W_density hρ, Lam_eq_best hρ]
  by_cases hs : slope0 f = ρ * k.c
  · rw [eFix_eq_errSup hρ hN hd hf hs, errSup_eq_W_iff hx, div_eq_iff (by positivity)]
    refine ⟨?_, ⟨fun h => ⟨hs, by rw [h]; ring⟩, fun h => by rw [h.2]; ring⟩⟩
    by_cases hl : curv0 f / (ρ ^ 2 * k.d2tQ) = best (k.rsq / ρ)
    · rw [hl, errSup_best hx]
    · exact (W_lt_errSup_all hx hl).le
  · rw [eFix_eq_one hρ hN hd hf hs]
    exact ⟨(W_lt_one hx).le, fun h => absurd h (W_lt_one hx).ne', fun h => absurd h.1 hs⟩

end

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
