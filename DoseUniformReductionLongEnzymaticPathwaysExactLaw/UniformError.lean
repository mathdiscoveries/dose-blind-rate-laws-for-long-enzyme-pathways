/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.BoundedError
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Kernel
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.LargeDose
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Response

/-!
# The uniform error of concave laws

Part V of the written proof. For a stage plan of density `ρ > 0` and a concave law with `f'(0) = ρ c`, the uniform
error is the maximum of the fixed-dose error and of the supremum of the large-dose mismatch. The three cases are
`f''(0) = 0`, `f` unbounded and `f` bounded.
-/

@[expose] public section

open Set Filter Topology Pointwise

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The elementary fact at the start of Part V of the written proof. For `A = B = 0` the quotient is `0` in Lean, and
the bound is `S`. -/
theorem abs_min_sub_min_le {S A B : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |min S A - min S B| ≤ S * (1 - min A B / max A B) := by
  wlog h : A ≤ B generalizing A B
  · rw [abs_sub_comm, min_comm A B, max_comm A B]; exact this hB hA (le_of_not_ge h)
  rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (min_le_min_left S h))]
  rcases hB.eq_or_lt with rfl | hB
  · rw [le_antisymm h hA]; simpa using hS
  have h1 : A / B ≤ 1 := (div_le_one hB).2 h
  have h2 : A / B * B = A := div_mul_cancel₀ _ hB.ne'
  have h3 : 0 ≤ A / B := by positivity
  have h4 := min_le_left S B
  have h5 := min_le_right S B
  have h6 : A / B * min S B ≤ min S A := le_min (by nlinarith) (by nlinarith)
  have h7 : 0 ≤ min S B := le_min hS hB.le
  nlinarith

/-- The equality case of that fact, at the dose `max A B`. -/
theorem abs_min_sub_min_eq {A B : ℝ} (h : 0 < max A B) :
    |min (max A B) A - min (max A B) B| = max A B * (1 - min A B / max A B) := by
  rw [min_eq_right (le_max_left _ _), min_eq_right (le_max_right _ _), mul_sub, mul_one, mul_div_cancel₀ _ h.ne',
    max_sub_min_eq_abs']

theorem frontSet_eq_smul (f : ℝ → ℝ) {ρ x : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    frontSet f (ρ * x) (θ * x) = x • respSet f ρ θ := by
  ext y
  simp only [frontSet, respSet, mem_smul_set, mem_ofPred_eq, smul_eq_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨_, ⟨ρ * w, by positivity, rfl⟩, ?_⟩
    rw [mul_div_cancel_left₀ _ hρ.ne']; ring
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w / ρ, by positivity, by field_simp⟩

/-- The relation `B_f(θ x; ρ x) = b_f(θ) x` of Part IV of the written proof, between the real numbers that Lean
assigns to the two suprema. These are the suprema when they are finite. -/
theorem front_eq (f : ℝ → ℝ) {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (θ : ℝ) :
    front f (ρ * x) (θ * x) = x * bResp f ρ θ := by
  rw [front, frontSet_eq_smul f hρ, Real.sSup_smul_of_nonneg hx, bResp, smul_eq_mul]

theorem front_fTQ_eq (k : Kin) {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) : front k.fTQ x (θ * x) = x * aResp k θ := by
  have := front_eq k.fTQ one_pos hx θ
  rwa [one_mul] at this

variable {k : Kin} {f : ℝ → ℝ} {N : ℕ → ℕ} {ρ : ℝ}

theorem bResp_eq_zero (hρ : 0 < ρ) (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) (hs : slope0 f = ρ * k.c) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / k.c) : bResp f ρ θ = 0 := by
  refine le_antisymm (csSup_le ⟨0, respSet_zero_mem hf.2.1 ρ θ⟩ ?_) (le_csSup ⟨0, ?_⟩ (respSet_zero_mem hf.2.1 ρ θ)) <;>
  · rintro _ ⟨w, hw, rfl⟩
    have h1 := mul_le_mul_of_nonneg_left (hf.le_slope_mul hc (div_nonneg hw hρ.le)) hθ
    have e : θ * (slope0 f * (w / ρ)) = θ * k.c * w := by rw [hs]; field_simp
    rw [le_div_iff₀ k.c_pos] at hθ'
    have h2 := mul_le_mul_of_nonneg_right hθ' hw
    linarith

theorem aResp_eq_zero {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / k.c) : aResp k θ = 0 :=
  bResp_eq_zero (k := k) one_pos k.isLaw_fTQ.1 (strictConcaveOn_fTQ k).concaveOn (by rw [k.isLaw_fTQ.2.1, one_mul]) hθ hθ'

theorem bResp_nonneg (hf : f 0 = 0) {θ : ℝ} (hb : BddAbove (respSet f ρ θ)) : 0 ≤ bResp f ρ θ :=
  le_csSup hb (respSet_zero_mem hf ρ θ)

/-- The supremum of the large-dose mismatch over `θ > 1/c`. -/
noncomputable def gapMax (k : Kin) (f : ℝ → ℝ) (ρ : ℝ) : ℝ := sSup {y | ∃ θ : ℝ, 1 / k.c < θ ∧ y = respGap k f ρ θ}

theorem gapMax_isLUB (hρ : 0 < ρ) (hf : IsLaw f) (hs : slope0 f = ρ * k.c) :
    IsLUB {y | ∃ θ : ℝ, 1 / k.c < θ ∧ y = respGap k f ρ θ} (gapMax k f ρ) := by
  refine isLUB_csSup ⟨_, 1 / k.c + 1, by linarith, rfl⟩ ⟨1, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact (((responses_well_defined k θ hθ).2.2 ρ f hρ hf hs).2).2

theorem gapMax_le_one (hρ : 0 < ρ) (hf : IsLaw f) (hs : slope0 f = ρ * k.c) : gapMax k f ρ ≤ 1 := by
  refine (gapMax_isLUB hρ hf hs).2 ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact (((responses_well_defined k θ hθ).2.2 ρ f hρ hf hs).2).2

theorem gapMax_nonneg (hρ : 0 < ρ) (hf : IsLaw f) (hs : slope0 f = ρ * k.c) : 0 ≤ gapMax k f ρ := by
  have hθ : 1 / k.c < 1 / k.c + 1 := by linarith
  exact (((responses_well_defined k _ hθ).2.2 ρ f hρ hf hs).2).1.trans ((gapMax_isLUB hρ hf hs).1 ⟨_, hθ, rfl⟩)

theorem HasDensity.tendsto_atTop (hd : HasDensity N ρ) (hρ : 0 < ρ) : Tendsto (fun L => (N L : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun L : ℕ => (N L : ℝ) / L * L) atTop atTop :=
    hd.tendsto_div.pos_mul_atTop hρ tendsto_natCast_atTop_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have : (0 : ℝ) < L := by exact_mod_cast hL
  field_simp

theorem Kin.fTQ_bdd (k : Kin) (u : ℝ) (_ : 0 ≤ u) : k.fTQ u ≤ k.kcat * k.E := fTQ_le k u

theorem Kin.curv0_fTQ_neg (k : Kin) : curv0 k.fTQ < 0 := by rw [k.isLaw_fTQ.2.2]; exact k.d2tQ_neg

/-- Proposition B of the written proof for the full model with `L` enzymes. -/
theorem exists_large_full (k : Kin) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, K ≤ L → ∀ S, K ≤ S → ∀ t, 0 ≤ t →
    |prodS k S L t - min S (front k.fTQ L t)| ≤ ε * S := by
  obtain ⟨K, hK, h⟩ := exists_large k.isLaw_fTQ.1 (strictConcaveOn_fTQ k).concaveOn k.curv0_fTQ_neg k.fTQ_bdd
    (le_refl (0 : ℝ)) hε
  refine ⟨K, hK, fun L hL S hS t ht => ?_⟩
  obtain ⟨B, hB⟩ := prodS_spec k (hK.le.trans hS)
  exact h S hS L hL L (by simp) _ (hB.obeys L) t ht

/-- Proposition B of the written proof for the chain with `N L` stages, with `ρ L` in place of `N L` in the front. -/
theorem exists_large_red (hρ : 0 < ρ) (hd : HasDensity N ρ) (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) (h2 : curv0 f < 0)
    {V : ℝ} (hV : ∀ u, 0 ≤ u → f u ≤ V) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ L in atTop, ∀ S, K ≤ S → ∀ t, 0 ≤ t →
    |prodR f S (N L) t - min S (front f (ρ * L) t)| ≤ ε * S := by
  obtain ⟨K, hK, h⟩ := exists_large hf hc h2 hV (Real.sqrt_nonneg (2 / ρ)) hε
  refine ⟨K, hK, ?_⟩
  filter_upwards [(hd.tendsto_atTop hρ).eventually_ge_atTop K, hd.def one_pos,
    hd.tendsto_div.eventually_const_le (half_lt_self hρ), eventually_ge_atTop 1] with L h1 h3 h4 h5 S hS t ht
  have hL : (0 : ℝ) < L := by exact_mod_cast h5
  refine h S hS (N L) h1 (ρ * L) ?_ _ ((prodR_spec hf (hK.le.trans hS)).obeys hf (N L)) t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h3
  rw [abs_sub_comm, ← Real.sqrt_mul (by positivity)]
  refine h3.trans (Real.sqrt_le_sqrt ?_)
  rw [le_div_iff₀ hL] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith

/-- Case 3 of Part V of the written proof, upper bound. -/
theorem uErr_le_max (hρ : 0 < ρ) (hN : IsPlan N) (hd : HasDensity N ρ) (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f)
    (hs : slope0 f = ρ * k.c) (h2 : curv0 f < 0) {V : ℝ} (hV : ∀ u, 0 ≤ u → f u ≤ V) :
    uErr k f N ≤ max (eFix k f N) (gapMax k f ρ) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K1, hK1, l1⟩ := exists_large_full k (half_pos hε)
  obtain ⟨K2, hK2, l2⟩ := exists_large_red hρ hd hf hc h2 hV (half_pos hε)
  have hb : ∀ᶠ L in atTop, worstErr k f L (N L) ≤ max (eFix k f N) (gapMax k f ρ) + ε := by
    filter_upwards [eventually_err_le_of_le (k := k) hf hc h2 hN (hd.tendsto_atTop hρ) (max K1 K2) hε, l2,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop K1, eventually_ge_atTop 1] with L b1 b2 b3 b4
    refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    rcases le_or_gt S (max K1 K2) with h | h
    · linarith [b1 S hS h, le_max_left (eFix k f N) (gapMax k f ρ)]
    obtain ⟨B, hB⟩ := prodS_spec k hS.le
    have hL : (0 : ℝ) < L := by exact_mod_cast b4
    refine err_le hf hS hB (prodR_spec hf hS.le) b4 (hN L b4) fun t ht => ?_
    have c1 := l1 L b3 S ((le_max_left _ _).trans h.le) t ht
    have c2 := b2 S ((le_max_right _ _).trans h.le) t ht
    have et : t = t / L * L := by field_simp
    have hθ : 0 ≤ t / L := by positivity
    rw [et, front_fTQ_eq k hL.le, ← et] at c1
    rw [et, front_eq f hρ hL.le, ← et] at c2
    have hbd : BddAbove (respSet f ρ (t / L)) := by
      refine ⟨t / L * V, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      linarith [mul_le_mul_of_nonneg_left (hV (w / ρ) (by positivity)) hθ]
    have c3 : |min S (L * aResp k (t / L)) - min S (L * bResp f ρ (t / L))| ≤ S * gapMax k f ρ := by
      rcases le_or_gt (t / L) (1 / k.c) with h1 | h1
      · rw [aResp_eq_zero hθ h1, bResp_eq_zero hρ hf hc hs hθ h1, sub_self, abs_zero]
        exact mul_nonneg hS.le (gapMax_nonneg hρ hf hs)
      · refine (abs_min_sub_min_le hS.le (mul_nonneg hL.le (aResp_pos h1).le)
          (mul_nonneg hL.le (bResp_nonneg hf.2.1 hbd))).trans (mul_le_mul_of_nonneg_left ?_ hS.le)
        refine le_trans (le_of_eq ?_) ((gapMax_isLUB hρ hf hs).1 ⟨_, h1, rfl⟩)
        rw [respGap, ite_eq_left hbd, ← mul_min_of_nonneg _ _ hL.le, ← mul_max_of_nonneg _ _ hL.le,
          mul_div_mul_left _ _ hL.ne']
    rw [← sub_div, abs_div, abs_of_pos hS, div_le_iff₀ hS]
    have c4 := mul_le_mul_of_nonneg_left (le_max_right (eFix k f N) (gapMax k f ρ)) hS.le
    rw [abs_le] at *
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]
  exact limsup_le_of_le (isCoboundedUnder_of_nonneg fun L => worstErr_nonneg k f L (N L)) hb

theorem le_uErr (hf : IsLaw f) (hN : IsPlan N) {e : ℝ} (h : ∀ᶠ L in atTop, e ≤ worstErr k f L (N L)) : e ≤ uErr k f N :=
  le_limsup_of_frequently_le h.frequently (isBoundedUnder_of_eventually (worstErr_eventually_le_one hf hN))

/-- Case 3 of Part V of the written proof, lower bound. -/
theorem gapMax_le_uErr (hρ : 0 < ρ) (hN : IsPlan N) (hd : HasDensity N ρ) (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f)
    (hs : slope0 f = ρ * k.c) (h2 : curv0 f < 0) {V : ℝ} (hV : ∀ u, 0 ≤ u → f u ≤ V) : gapMax k f ρ ≤ uErr k f N := by
  refine (gapMax_isLUB hρ hf hs).2 ?_
  rintro _ ⟨θ, hθ, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [← sub_le_iff_le_add]
  obtain ⟨K1, hK1, l1⟩ := exists_large_full k (half_pos hε)
  obtain ⟨K2, hK2, l2⟩ := exists_large_red hρ hd hf hc h2 hV (half_pos hε)
  have hθ0 := theta_pos hθ
  have hbd : BddAbove (respSet f ρ θ) := by
    refine ⟨θ * V, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    linarith [mul_le_mul_of_nonneg_left (hV (w / ρ) (by positivity)) hθ0.le]
  have ha := aResp_pos hθ
  have hb := bResp_pos hρ hθ hf hs hbd
  set m := max (aResp k θ) (bResp f ρ θ) with hm
  have hm0 : 0 < m := lt_max_of_lt_left ha
  refine le_uErr hf hN ?_
  filter_upwards [l2, tendsto_natCast_atTop_atTop.eventually_ge_atTop K1, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.atTop_mul_const hm0).eventually_ge_atTop (max K1 K2)] with L b2 b3 b4 b5
  have hL : (0 : ℝ) < L := by exact_mod_cast b4
  set S := (L : ℝ) * m with hSd
  have hS : 0 < S := by positivity
  obtain ⟨B, hB⟩ := prodS_spec k hS.le
  have ht : 0 ≤ θ * L := by positivity
  refine le_trans ?_ ((le_err hf hS hB (prodR_spec hf hS.le) b4 (hN L b4) ht).trans
    (err_le_worstErr hf b4 (hN L b4) hS))
  have c1 := l1 L b3 S ((le_max_left _ _).trans b5) _ ht
  have c2 := b2 S ((le_max_right _ _).trans b5) _ ht
  rw [front_fTQ_eq k hL.le, min_eq_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hL.le)] at c1
  rw [front_eq f hρ hL.le, min_eq_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hL.le)] at c2
  have c3 : S * respGap k f ρ θ = |L * aResp k θ - L * bResp f ρ θ| := by
    rw [respGap, ite_eq_left hbd, ← hm, mul_sub, mul_one, hSd, ← mul_sub, abs_mul, abs_of_pos hL]
    have e : (L : ℝ) * m * (min (aResp k θ) (bResp f ρ θ) / m) = L * min (aResp k θ) (bResp f ρ θ) := by field_simp
    rw [e, ← mul_sub, hm, max_sub_min_eq_abs']
  rw [← sub_div, abs_div, abs_of_pos hS, le_div_iff₀ hS, sub_mul, mul_comm _ S, c3]
  have c4 := abs_sub_le (L * aResp k θ) (prodS k S L (θ * L)) (L * bResp f ρ θ)
  have c5 := abs_sub_le (prodS k S L (θ * L)) (prodR f S (N L) (θ * L)) (L * bResp f ρ θ)
  rw [abs_sub_comm (L * aResp k θ) (prodS k S L (θ * L))] at c4
  linarith

/-- The bound `G_L(t) ≤ V t` of Lemma 10(b) of the written proof, where `V = k_cat E`. -/
theorem FullChain.le_mul {S0 : ℝ} {A B : ℕ → ℝ → ℝ} (h : FullChain k S0 A B) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    A (L + 1) t ≤ k.kcat * k.E * t := by
  refine sub_nonpos.1 (nonpos_of_deriv' (u := fun s => A (L + 1) s - k.kcat * k.E * s) (by rw [h.initA]; simp)
    (fun s hs => (h.dA L s hs).fun_sub ((hasDerivAt_id' s).const_mul (k.kcat * k.E))) (fun s hs _ => ?_) ht)
  have := mul_le_mul_of_nonneg_left (h.C_le L s hs) k.kcat_pos.le
  linarith

/-- Case 2 of Part V of the written proof: the uniform error of an unbounded concave law. -/
theorem uErr_of_unbounded (hN : IsPlan N) (hNt : Tendsto (fun L => (N L : ℝ)) atTop atTop) (hf : IsLaw f)
    (hc : ConcaveOn ℝ (Ici 0) f) (h2 : curv0 f < 0) (hu : ∀ V, ∃ u, 0 < u ∧ V < f u) : uErr k f N = 1 := by
  refine le_antisymm (uErr_le_one hf hN) (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [← sub_le_iff_le_add]
  have hV0 : 0 < k.kcat * k.E := mul_pos k.kcat_pos k.E_pos
  obtain ⟨p, hp, hfp⟩ := hu (4 * (k.kcat * k.E) / ε)
  have hfp0 : 0 < f p := lt_trans (by positivity) hfp
  obtain ⟨α, hα, hlow⟩ := exists_lower hf hc h2 hp
  have hl2 := Real.log_pos one_lt_two
  refine le_uErr hf hN ?_
  filter_upwards [(hNt.atTop_mul_const hp).eventually_ge_atTop (2 * (Real.log 2 / α) / ε), eventually_ge_atTop 1]
    with L b1 b2
  have hNL : (0 : ℝ) < N L := by exact_mod_cast hN L b2
  set S := (N L : ℝ) * p with hSd
  have hS : 0 < S := by positivity
  obtain ⟨B, hB⟩ := prodS_spec k hS.le
  have hM := prodR_spec hf hS.le
  have ht : 0 ≤ 2 * S / f p := by positivity
  refine le_trans ?_ ((le_err hf hS hB hM b2 (hN L b2) ht).trans (err_le_worstErr hf b2 (hN L b2) hS))
  have c1 := hlow S (N L) _ (hM.obeys hf (N L)) p hp le_rfl _ ht
  have e : 2 * S / f p * f p - N L * p = S := by rw [div_mul_cancel₀ _ hfp0.ne', ← hSd]; ring
  rw [e, min_self] at c1
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' b2
  have c2 := hB.le_mul L' ht
  have c3 : k.kcat * k.E * (2 * S / f p) ≤ ε / 2 * S := by
    rw [div_lt_iff₀ hε] at hfp
    rw [mul_div_assoc', div_le_iff₀ hfp0]
    nlinarith
  rw [div_le_iff₀ hε] at b1
  rw [← sub_div, abs_div, abs_of_pos hS, le_div_iff₀ hS, abs_sub_comm]
  refine le_trans ?_ (le_abs_self _)
  linarith

/-- Case 2 of Part V of the written proof: the large-dose mismatch of an unbounded concave law. -/
theorem gapMax_of_unbounded (hρ : 0 < ρ) (hf : IsLaw f) (hs : slope0 f = ρ * k.c)
    (hu : ∀ V, ∃ u, 0 < u ∧ V < f u) : gapMax k f ρ = 1 := by
  refine le_antisymm (gapMax_le_one hρ hf hs) (le_of_forall_pos_le_add fun ε hε => ?_)
  have hV0 : 0 < k.kcat * k.E := mul_pos k.kcat_pos k.E_pos
  obtain ⟨p, hp, hfp⟩ := hu (2 * (k.kcat * k.E) / ε)
  have hfp0 : 0 < f p := lt_trans (by positivity) hfp
  set θ := 1 / k.c + 2 * ρ * p / f p with hθd
  have hpos : 0 < 2 * ρ * p / f p := by positivity
  have hθ : 1 / k.c < θ := by linarith
  have hθ0 := theta_pos hθ
  refine le_trans ?_ (add_le_add_left ((gapMax_isLUB hρ hf hs).1 ⟨θ, hθ, rfl⟩) ε)
  rw [respGap]
  split_ifs with hbd
  · have ha := aResp_pos hθ
    have hb := bResp_pos hρ hθ hf hs hbd
    have h1 : aResp k θ ≤ θ * (k.kcat * k.E) := by
      refine csSup_le ⟨0, respSet_zero_mem k.isLaw_fTQ.1.2.1 1 θ⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      linarith [mul_le_mul_of_nonneg_left (fTQ_le k (w / 1)) hθ0.le]
    have h3 : θ * f p - ρ * p ≤ bResp f ρ θ :=
      le_csSup hbd ⟨ρ * p, by positivity, by rw [mul_div_cancel_left₀ _ hρ.ne']⟩
    have h4 : 2 * (ρ * p) ≤ θ * f p := by
      have h5 : 2 * ρ * p / f p * f p = 2 * ρ * p := div_mul_cancel₀ _ hfp0.ne'
      have h6 : 0 < 1 / k.c * f p := mul_pos (one_div_pos.2 k.c_pos) hfp0
      rw [hθd, add_mul, h5]; linarith
    have h5 : min (aResp k θ) (bResp f ρ θ) / max (aResp k θ) (bResp f ρ θ) ≤ aResp k θ / bResp f ρ θ :=
      div_le_div₀ ha.le (min_le_left _ _) hb (le_max_right _ _)
    have h6 : aResp k θ / bResp f ρ θ ≤ ε := by
      rw [div_le_iff₀ hb]
      rw [div_lt_iff₀ hε] at hfp
      have h7 := mul_le_mul_of_nonneg_left hfp.le hθ0.le
      have h8 := mul_le_mul_of_nonneg_left (by linarith : θ * f p / 2 ≤ bResp f ρ θ) hε.le
      linarith
    linarith
  · linarith

/-- The formula in part (3). -/
theorem uErr_eq_max (hρ : 0 < ρ) (hN : IsPlan N) (hd : HasDensity N ρ) (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f)
    (hs : slope0 f = ρ * k.c) : uErr k f N = max (eFix k f N) (gapMax k f ρ) := by
  rcases (hf.curv0_nonpos hc).eq_or_lt with h2 | h2
  · have h1 : eFix k f N = 1 := by
      rw [eFix_eq_errSup hρ hN hd hf hs, h2, zero_div]
      exact errSup_of_nonpos (div_pos (one_pos.trans k.one_lt_rsq) hρ) le_rfl
    have h3 := eFix_le_uErr (k := k) hf hN
    rw [h1, max_eq_left (gapMax_le_one hρ hf hs)]
    exact le_antisymm (uErr_le_one hf hN) (h1 ▸ h3)
  by_cases hb : ∃ V, ∀ u, 0 ≤ u → f u ≤ V
  · obtain ⟨V, hV⟩ := hb
    exact le_antisymm (uErr_le_max hρ hN hd hf hc hs h2 hV)
      (max_le (eFix_le_uErr hf hN) (gapMax_le_uErr hρ hN hd hf hc hs h2 hV))
  · push Not at hb
    have hu : ∀ V, ∃ u, 0 < u ∧ V < f u := fun V => by
      obtain ⟨u, hu, h⟩ := hb (max V 0)
      refine ⟨u, hu.lt_of_ne ?_, (le_max_left _ _).trans_lt h⟩
      rintro rfl
      rw [hf.2.1] at h
      exact absurd h (not_lt.2 (le_max_right _ _))
    rw [uErr_of_unbounded hN (hd.tendsto_atTop hρ) hf hc h2 hu, gapMax_of_unbounded hρ hf hs hu,
      max_eq_right ((eFix_le_uErr hf hN).trans (uErr_le_one hf hN))]

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
