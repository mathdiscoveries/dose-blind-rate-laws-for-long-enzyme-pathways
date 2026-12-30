/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.LimitArg

/-!
# The errors are what their definitions name

For a law of the class `F` the errors at each dose lie in `[0, 1]`. So the worst error over the doses, the fixed-dose
error and the uniform error are suprema and upper limits of bounded families, and the fixed-dose error is at most the
uniform error. The theorem `errors_well_defined` collects these facts.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

variable {k : Kin} {f : ℝ → ℝ} {N : ℕ → ℕ}

theorem err_nonneg (k : Kin) (f : ℝ → ℝ) (L n : ℕ) {S0 : ℝ} (hS0 : 0 < S0) : 0 ≤ err k f L n S0 := by
  refine Real.sSup_nonneg ?_
  rintro y ⟨S, C, x, t, _, _, _, rfl⟩
  exact div_nonneg (abs_nonneg _) hS0.le

theorem err_le_one (hf : IsLaw f) {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) {S0 : ℝ} (hS0 : 0 < S0) :
    err k f L n S0 ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := models_well_posed k S0 hS0 L hL f hf n hn
  exact h

theorem worstErr_isLUB (hf : IsLaw f) {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) :
    IsLUB {y | ∃ S0 : ℝ, 0 < S0 ∧ y = err k f L n S0} (worstErr k f L n) := by
  refine isLUB_csSup ⟨_, 1, one_pos, rfl⟩ ⟨1, ?_⟩
  rintro y ⟨S0, hS0, rfl⟩
  exact err_le_one hf hL hn hS0

theorem err_le_worstErr (hf : IsLaw f) {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) {S0 : ℝ} (hS0 : 0 < S0) :
    err k f L n S0 ≤ worstErr k f L n := (worstErr_isLUB hf hL hn).1 ⟨S0, hS0, rfl⟩

theorem worstErr_nonneg (k : Kin) (f : ℝ → ℝ) (L n : ℕ) : 0 ≤ worstErr k f L n := by
  refine Real.sSup_nonneg ?_
  rintro y ⟨S0, hS0, rfl⟩
  exact err_nonneg k f L n hS0

theorem worstErr_le_one (hf : IsLaw f) {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) : worstErr k f L n ≤ 1 := by
  refine (worstErr_isLUB hf hL hn).2 ?_
  rintro y ⟨S0, hS0, rfl⟩
  exact err_le_one hf hL hn hS0

/-- The bounds that make the upper limits in `eFix` and `uErr` the usual ones. -/
theorem isBoundedUnder_of_eventually {u : ℕ → ℝ} (h : ∀ᶠ L in atTop, u L ≤ 1) :
    IsBoundedUnder (· ≤ ·) atTop u := ⟨1, h⟩

theorem isCoboundedUnder_of_nonneg {u : ℕ → ℝ} (h : ∀ L, 0 ≤ u L) : IsCoboundedUnder (· ≤ ·) atTop u :=
  IsBoundedUnder.isCoboundedUnder_le (isBoundedUnder_of ⟨0, h⟩)

theorem limsup_nonneg {u : ℕ → ℝ} (h0 : ∀ L, 0 ≤ u L) (h1 : ∀ᶠ L in atTop, u L ≤ 1) : 0 ≤ limsup u atTop :=
  le_limsup_of_frequently_le (Eventually.of_forall h0).frequently (isBoundedUnder_of_eventually h1)

theorem limsup_le_one {u : ℕ → ℝ} (h0 : ∀ L, 0 ≤ u L) (h1 : ∀ᶠ L in atTop, u L ≤ 1) : limsup u atTop ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_of_nonneg h0) h1

theorem worstErr_eventually_le_one (hf : IsLaw f) (hN : IsPlan N) : ∀ᶠ L in atTop, worstErr k f L (N L) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 1] with L hL
  exact worstErr_le_one hf hL (hN L hL)

theorem err_eventually_le_one (hf : IsLaw f) (hN : IsPlan N) {S0 : ℝ} (hS0 : 0 < S0) :
    ∀ᶠ L in atTop, err k f L (N L) S0 ≤ 1 := by
  filter_upwards [eventually_ge_atTop 1] with L hL
  exact err_le_one hf hL (hN L hL) hS0

theorem limsup_err_le_uErr (hf : IsLaw f) (hN : IsPlan N) {S0 : ℝ} (hS0 : 0 < S0) :
    limsup (fun L : ℕ => err k f L (N L) S0) atTop ≤ uErr k f N := by
  refine limsup_le_limsup ?_ (isCoboundedUnder_of_nonneg fun L => err_nonneg k f L (N L) hS0)
    (isBoundedUnder_of_eventually (worstErr_eventually_le_one hf hN))
  filter_upwards [eventually_ge_atTop 1] with L hL
  exact err_le_worstErr hf hL (hN L hL) hS0

theorem uErr_le_one (hf : IsLaw f) (hN : IsPlan N) : uErr k f N ≤ 1 :=
  limsup_le_one (fun L => worstErr_nonneg k f L (N L)) (worstErr_eventually_le_one hf hN)

theorem eFix_isLUB (hf : IsLaw f) (hN : IsPlan N) :
    IsLUB {y | ∃ S0 : ℝ, 0 < S0 ∧ y = limsup (fun L : ℕ => err k f L (N L) S0) atTop} (eFix k f N) := by
  refine isLUB_csSup ⟨_, 1, one_pos, rfl⟩ ⟨uErr k f N, ?_⟩
  rintro y ⟨S0, hS0, rfl⟩
  exact limsup_err_le_uErr hf hN hS0

/-- Taking the supremum over the doses first can only increase the error. -/
theorem eFix_le_uErr (hf : IsLaw f) (hN : IsPlan N) : eFix k f N ≤ uErr k f N := by
  refine (eFix_isLUB hf hN).2 ?_
  rintro y ⟨S0, hS0, rfl⟩
  exact limsup_err_le_uErr hf hN hS0

/-- For a law `f` of the class `F` the errors are what their definitions name. For `L, n ≥ 1` the number
`worstErr k f L n` is the least upper bound of `|S_L(t) - x_n(t)| / S0` over all doses `S0 > 0` and all times `t ≥ 0`,
and it lies in `[0, 1]`. For every stage plan `N` the number `e(f, N)` is the least upper bound over all doses
`S0 > 0` of the upper limits, and `0 ≤ e(f, N) ≤ U(f, N) ≤ 1`. -/
theorem errors_well_defined (k : Kin) (f : ℝ → ℝ) (hf : IsLaw f) :
    (∀ L n : ℕ, 1 ≤ L → 1 ≤ n →
      IsLUB {y | ∃ (S0 : ℝ) (S C x : ℕ → ℝ → ℝ) (t : ℝ), 0 < S0 ∧ IsFull k L S0 S C ∧ IsRed f n S0 x ∧ 0 ≤ t ∧
        y = |S L t - x n t| / S0} (worstErr k f L n) ∧
      worstErr k f L n ∈ Icc (0 : ℝ) 1) ∧
    ∀ N : ℕ → ℕ, IsPlan N →
      IsLUB {y | ∃ S0 : ℝ, 0 < S0 ∧ y = limsup (fun L : ℕ => err k f L (N L) S0) atTop} (eFix k f N) ∧
      0 ≤ eFix k f N ∧ eFix k f N ≤ uErr k f N ∧ uErr k f N ≤ 1 := by
  refine ⟨fun L n hL hn => ⟨⟨?_, fun b hb => ?_⟩, worstErr_nonneg k f L n, worstErr_le_one hf hL hn⟩, fun N hN =>
    ⟨eFix_isLUB hf hN, (limsup_nonneg (fun L => err_nonneg k f L (N L) one_pos)
      (err_eventually_le_one hf hN one_pos)).trans ((eFix_isLUB hf hN).1 ⟨1, one_pos, rfl⟩), eFix_le_uErr hf hN,
      uErr_le_one hf hN⟩⟩
  · rintro y ⟨S0, S, C, x, t, hS0, hS, hx, ht, rfl⟩
    obtain ⟨S', C', x', _, _, u1, u2, hlub, _⟩ := models_well_posed k S0 hS0 L hL f hf n hn
    refine le_trans (hlub.1 ⟨t, ht, ?_⟩) (err_le_worstErr hf hL hn hS0)
    rw [(u1 S C hS t ht).1 L le_rfl, u2 x hx t ht n le_rfl]
  · refine (worstErr_isLUB hf hL hn).2 ?_
    rintro y ⟨S0, hS0, rfl⟩
    obtain ⟨S, C, x, hS, hx, _, _, hlub, _⟩ := models_well_posed k S0 hS0 L hL f hf n hn
    refine hlub.2 ?_
    rintro y ⟨t, ht, rfl⟩
    exact hb ⟨S0, S, C, x, t, hS0, hS, hx, ht, rfl⟩

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
