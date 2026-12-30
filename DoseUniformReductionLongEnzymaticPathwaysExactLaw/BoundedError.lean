/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.BoundedDose
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Errors
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.FixedDose

/-!
# The error at bounded doses

Let `N` be a stage plan with `N L → ∞` and `f` a concave law with `f''(0) < 0`. For every `K` and every `ε > 0`, the
errors at all doses `0 < S0 ≤ K` are at most `e(f, N) + ε` once the pathway is long enough. This is what Part V of the
written proof uses of Corollary A. The errors are compared with those at finitely many doses.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem abs_P_neg_sub_le (z : ℝ) {β S s : ℝ} (hβ : 0 < β) (hS : 0 < S) (h : S ≤ s) :
    |P z (-(β * S)) - P z (-(β * s))| ≤ 1 - S / s := by
  have hs := hS.trans_le h
  have h1 := P_neg_anti z (by positivity : 0 < β * S) (mul_le_mul_of_nonneg_left h hβ.le)
  have h2 := P_neg_sub_le z (by positivity : 0 < β * S) (mul_le_mul_of_nonneg_left h hβ.le)
  rw [mul_div_mul_left _ _ hβ.ne'] at h2
  rw [abs_of_nonneg (by linarith)]; linarith

theorem abs_P_neg_sub_le' (z : ℝ) {β S s : ℝ} (hβ : 0 < β) (hS : 0 < S) (h : S ≤ s) (h1 : β * s ≤ 1) :
    |P z (-(β * S)) - P z (-(β * s))| ≤ β * s := by
  have hs := hS.trans_le h
  have h2 := P_neg_anti z (by positivity : 0 < β * S) (mul_le_mul_of_nonneg_left h hβ.le)
  have h3 := P_neg_le_Phi z (by positivity : 0 < β * S)
  have h4 := Phi_sub_le_P_neg z (by positivity : 0 < β * s) h1
  rw [abs_of_nonneg (by linarith)]; linarith

/-- Finitely many doses represent all doses in `(0, K]`, for the limit profiles of both models. -/
theorem exists_grid {β β' : ℝ} (hβ : 0 < β) (hβ' : 0 < β') (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Finset ℝ, (∀ s ∈ D, 0 < s) ∧ ∀ S, 0 < S → S ≤ K → ∃ s ∈ D, ∀ z,
      |P z (-(β * S)) - P z (-(β * s))| ≤ ε ∧ |P z (-(β' * S)) - P z (-(β' * s))| ≤ ε := by
  set s0 := min ε 1 / (β + β') with hs0
  have hs0p : 0 < s0 := by positivity
  have h1 : ∀ b, 0 < b → b ≤ β + β' → b * s0 ≤ min ε 1 := fun b hb hb' => by
    rw [hs0, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (K / s0) (by linarith : 1 < 1 + ε)
  rw [div_lt_iff₀ hs0p] at hJ
  classical
  refine ⟨(Finset.range (J + 1)).image fun j => s0 * (1 + ε) ^ j, fun s hs => ?_, fun S hS hSK => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
    positivity
  have hex : ∃ j : ℕ, S ≤ s0 * (1 + ε) ^ j := ⟨J, by linarith⟩
  have hj := Nat.find_spec hex
  have hjJ : Nat.find hex ≤ J := Nat.find_min' hex (by linarith)
  refine ⟨_, Finset.mem_image.2 ⟨Nat.find hex, Finset.mem_range.2 (by omega), rfl⟩, fun z => ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, pow_zero, mul_one] at hj ⊢
    have h2 := h1 β hβ (by linarith)
    have h3 := h1 β' hβ' (by linarith)
    exact ⟨(abs_P_neg_sub_le' z hβ hS hj (h2.trans (min_le_right _ _))).trans (h2.trans (min_le_left _ _)),
      (abs_P_neg_sub_le' z hβ' hS hj (h3.trans (min_le_right _ _))).trans (h3.trans (min_le_left _ _))⟩
  · have h2 : 1 - S / (s0 * (1 + ε) ^ Nat.find hex) ≤ ε := by
      have h3 := not_le.1 (Nat.find_min hex (Nat.sub_one_lt_of_lt h0))
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [hi] at h3 ⊢
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h3
      rw [Nat.succ_eq_add_one, pow_succ, sub_le_comm, le_div_iff₀ (by positivity)]
      have h4 : 0 < s0 * (1 + ε) ^ i := by positivity
      nlinarith [mul_nonneg h4.le (sq_nonneg ε)]
    exact ⟨(abs_P_neg_sub_le z hβ hS hj).trans h2, (abs_P_neg_sub_le z hβ' hS hj).trans h2⟩

variable {k : Kin} {f : ℝ → ℝ} {N : ℕ → ℕ}

theorem eFix_nonneg (hf : IsLaw f) (hN : IsPlan N) : 0 ≤ eFix k f N :=
  ((errors_well_defined k f hf).2 N hN).2.1

theorem eventually_err_le (hf : IsLaw f) (hN : IsPlan N) {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, err k f L (N L) s ≤ eFix k f N + ε := by
  have h1 : limsup (fun L : ℕ => err k f L (N L) s) atTop < eFix k f N + ε :=
    lt_of_le_of_lt ((eFix_isLUB hf hN).1 ⟨s, hs, rfl⟩) (by linarith)
  exact (eventually_lt_of_limsup_lt h1 (isBoundedUnder_of_eventually (err_eventually_le_one hf hN hs))).mono
    fun _ h => h.le

/-- The step `E_L ≤ e + ε` for all doses up to `K` in Part V of the written proof. -/
theorem eventually_err_le_of_le (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) (h2 : curv0 f < 0) (hN : IsPlan N)
    (hNt : Tendsto (fun L => (N L : ℝ)) atTop atTop) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ S, 0 < S → S ≤ K → err k f L (N L) S ≤ eFix k f N + ε := by
  obtain ⟨D, hD, hgrid⟩ := exists_grid k.beta_pos (redBeta_pos hf h2) K (by positivity : 0 < ε / 8)
  obtain ⟨K', hK'⟩ := D.bddAbove
  obtain ⟨T1, hT1, u1⟩ := prodS_uniform k (max K K') (by positivity : 0 < ε / 8)
  obtain ⟨T2, hT2, u2⟩ := prodR_uniform hf hc h2 (max K K') (by positivity : 0 < ε / 8)
  have hl : ∀ u, 0 ≤ u → k.fTQ u ≤ k.c * u := fun u hu =>
    k.isLaw_fTQ.2.1 ▸ k.isLaw_fTQ.1.le_slope_mul (strictConcaveOn_fTQ k).concaveOn hu
  obtain ⟨n1, s1⟩ := small_of_obeys k.c_pos.le hl (max T1 T2) (by positivity : 0 < ε / 8)
  obtain ⟨n2, s2⟩ := small_of_obeys (g := f) hf.slope0_pos.le (fun u hu => hf.le_slope_mul hc hu) (max T1 T2)
    (by positivity : 0 < ε / 8)
  have hall : ∀ᶠ L in atTop, ∀ s ∈ D, err k f L (N L) s ≤ eFix k f N + ε / 8 :=
    (Finset.eventually_all D).2 fun s hs => eventually_err_le hf hN (hD s hs) (by positivity)
  filter_upwards [hall, eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop n1,
    hNt.eventually_ge_atTop n2] with L hL hL1 hLn1 hLn2 S hS hSK
  obtain ⟨B, hB⟩ := prodS_spec k hS.le
  have hM := prodR_spec hf hS.le
  have he0 := eFix_nonneg (k := k) hf hN
  refine err_le hf hS hB hM hL1 (hN L hL1) fun t ht => ?_
  rcases le_or_gt t (max T1 T2) with h | h
  · have a1 := (div_le_iff₀ hS).2 (s1 L hLn1 S hS.le _ (hB.obeys L) t ht h)
    have a2 := (div_le_iff₀ hS).2 (s2 (N L) hLn2 S hS.le _ (hM.obeys hf (N L)) t ht h)
    have a3 := div_nonneg (hB.nonneg L t ht) hS.le
    have a4 := div_nonneg (hM.nonneg (N L) t ht) hS.le
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨s, hsD, hs⟩ := hgrid S hS hSK
    have hs0 := hD s hsD
    have ht1 := (le_max_left _ _).trans h.le
    have ht2 := (le_max_right _ _).trans h.le
    have hsK : s ≤ max K K' := (hK' (Finset.mem_coe.2 hsD)).trans (le_max_right _ _)
    obtain ⟨B', hB'⟩ := prodS_spec k hs0.le
    have a1 := abs_le.1 (u1 t ht1 L S hS (hSK.trans (le_max_left _ _)))
    have a2 := abs_le.1 (u1 t ht1 L s hs0 hsK)
    have a3 := abs_le.1 (u2 t ht2 (N L) S hS (hSK.trans (le_max_left _ _)))
    have a4 := abs_le.1 (u2 t ht2 (N L) s hs0 hsK)
    have a5 := abs_le.1 (hs ((k.c * t - L) / Real.sqrt (k.c / k.rsq * t))).1
    have a6 := abs_le.1 (hs ((slope0 f * t - N L) / Real.sqrt (slope0 f * t))).2
    have a7 := abs_le.1 ((le_err hf hs0 hB' (prodR_spec hf hs0.le) hL1 (hN L hL1) ht).trans (hL s hsD))
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2, a7.1, a7.2]

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
