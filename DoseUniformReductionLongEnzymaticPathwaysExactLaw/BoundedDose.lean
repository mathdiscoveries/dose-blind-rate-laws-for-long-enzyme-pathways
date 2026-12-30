/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.LinearPathway
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.LargeUpper

/-!
# All bounded doses at once

The estimates for large times in Proposition A of the written proof, uniformly over the doses `0 < S0 ≤ M`.
`BoundedError.lean` uses them for the upper bound of Corollary A that Part V needs. For the pathway, and for a chain
with a concave law with `f''(0) < 0`, the product divided by the dose does not increase with the dose, and it is at
most the product of the corresponding linear system with dose `1`. So the limits at the finitely many doses of a
geometric grid, together with the linear limit, give a limit that is uniform over all these doses. The argument
replaces the comparison functions of Part III.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem P_neg_le_Phi (z : ℝ) {q : ℝ} (hq : 0 < q) : P z (-q) ≤ Phi z := by
  have := Phi_lt_P (-z) hq
  rw [P_neg, ← sub_nonneg]; rw [Phi_neg] at this; linarith

theorem Phi_sub_le_P_neg (z : ℝ) {q : ℝ} (hq : 0 < q) (h1 : q ≤ 1) : Phi z - q ≤ P z (-q) := by
  have := P_le_add (-z) hq h1
  rw [Phi_neg] at this
  rw [P_neg]; linarith

theorem P_neg_anti (z : ℝ) {q q' : ℝ} (hq : 0 < q) (h : q ≤ q') : P z (-q') ≤ P z (-q) := by
  rw [P_neg, P_neg]; linarith [P_mono_right (-z) hq h]

theorem P_neg_sub_le (z : ℝ) {q q' : ℝ} (hq : 0 < q) (h : q ≤ q') : P z (-q) ≤ P z (-q') + (1 - q / q') := by
  rw [P_neg, P_neg]; linarith [P_sub_le (-z) hq h]

/-- The step from a grid of doses to all doses `0 < S ≤ K`. -/
theorem uniform_of_antitone {φ : ℝ → ℕ → ℝ → ℝ} {ψ : ℕ → ℝ → ℝ} {a v β : ℝ} (hβ : 0 < β)
    (anti : ∀ S S', 0 < S → S ≤ S' → ∀ L t, 0 ≤ t → φ S' L t ≤ φ S L t)
    (env : ∀ S, 0 < S → ∀ L t, 0 ≤ t → φ S L t ≤ ψ L t)
    (hψ : ∀ ε : ℝ, 0 < ε → ∃ T0 : ℝ, 0 < T0 ∧ ∀ t, T0 ≤ t → ∀ L : ℕ, |ψ L t - Phi ((a * t - L) / Real.sqrt (v * t))| ≤ ε)
    (hφ : ∀ S, 0 < S → ∀ ε : ℝ, 0 < ε → ∃ T0 : ℝ, 0 < T0 ∧ ∀ t, T0 ≤ t → ∀ L : ℕ,
      |φ S L t - P ((a * t - L) / Real.sqrt (v * t)) (-(β * S))| ≤ ε) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T0 : ℝ, 0 < T0 ∧ ∀ t, T0 ≤ t → ∀ L : ℕ, ∀ S, 0 < S → S ≤ K →
      |φ S L t - P ((a * t - L) / Real.sqrt (v * t)) (-(β * S))| ≤ ε := by
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε
  set s0 := min δ 1 / β with hs0
  have hs0p : 0 < s0 := by positivity
  have hβs0 : β * s0 = min δ 1 := by rw [hs0]; field_simp
  have key : ∀ j : ℕ, ∃ T0 : ℝ, 0 < T0 ∧ ∀ t, T0 ≤ t → ∀ L : ℕ, ∀ S, 0 < S → S ≤ s0 * (1 + δ) ^ j →
      |φ S L t - P ((a * t - L) / Real.sqrt (v * t)) (-(β * S))| ≤ ε := by
    intro j
    induction j with
    | zero =>
      obtain ⟨T1, hT1, h1⟩ := hψ δ hδ0
      obtain ⟨T2, _, h2⟩ := hφ s0 hs0p δ hδ0
      refine ⟨max T1 T2, lt_max_of_lt_left hT1, fun t ht L S hS hSs => ?_⟩
      rw [pow_zero, mul_one] at hSs
      have ht0 : 0 ≤ t := hT1.le.trans ((le_max_left _ _).trans ht)
      have g1 := abs_le.1 (h1 t ((le_max_left _ _).trans ht) L)
      have g2 := abs_le.1 (h2 t ((le_max_right _ _).trans ht) L)
      set z := (a * t - L) / Real.sqrt (v * t)
      have hq : 0 < β * S := by positivity
      have hqs : β * S ≤ min δ 1 := by rw [← hβs0]; exact mul_le_mul_of_nonneg_left hSs hβ.le
      have p1 := Phi_sub_le_P_neg z hq (hqs.trans (min_le_right _ _))
      have p2 := P_neg_le_Phi z hq
      have p3 := Phi_sub_le_P_neg z (by positivity : 0 < β * s0) (by rw [hβs0]; exact min_le_right _ _)
      have p4 : β * S ≤ δ := hqs.trans (min_le_left _ _)
      have p5 : β * s0 ≤ δ := by rw [hβs0]; exact min_le_left _ _
      have p6 := anti S s0 hS hSs L t ht0
      have p7 := env S hS L t ht0
      rw [abs_le]; constructor <;> linarith [g1.2, g2.1]
    | succ j ih =>
      obtain ⟨T1, hT1, h1⟩ := ih
      set s := s0 * (1 + δ) ^ j with hs
      have hsp : 0 < s := by positivity
      have hs1 : 0 < s * (1 + δ) := by positivity
      obtain ⟨T2, _, h2⟩ := hφ s hsp δ hδ0
      obtain ⟨T3, _, h3⟩ := hφ (s * (1 + δ)) hs1 δ hδ0
      refine ⟨max T1 (max T2 T3), lt_max_of_lt_left hT1, fun t ht L S hS hSs => ?_⟩
      have ht1 := (le_max_left _ _).trans ht
      have ht2 := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
      have ht3 := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
      rcases le_or_gt S s with hle | hgt
      · exact h1 t ht1 L S hS hle
      have ht0 : 0 ≤ t := hT1.le.trans ht1
      have hSs' : S ≤ s * (1 + δ) := by rw [hs, mul_assoc, ← pow_succ]; exact hSs
      have g2 := abs_le.1 (h2 t ht2 L)
      have g3 := abs_le.1 (h3 t ht3 L)
      set z := (a * t - L) / Real.sqrt (v * t)
      have p1 := P_neg_sub_le z (by positivity : 0 < β * s) (mul_le_mul_of_nonneg_left hgt.le hβ.le)
      have p2 := P_neg_sub_le z (by positivity : 0 < β * S) (mul_le_mul_of_nonneg_left hSs' hβ.le)
      rw [mul_div_mul_left _ _ hβ.ne'] at p1 p2
      have hfr : ∀ x y : ℝ, 0 < y → 0 < x → y ≤ x * (1 + δ) → 1 - x / y ≤ δ := fun x y hy hx h => by
        rw [sub_le_comm, le_div_iff₀ hy]
        rcases le_total δ 1 with h1 | h1
        · have g := mul_le_mul_of_nonneg_left h (sub_nonneg.2 h1)
          nlinarith [mul_nonneg hx.le (sq_nonneg δ)]
        · nlinarith
      have p3 := hfr s S hS hsp hSs'
      have p4 := hfr S (s * (1 + δ)) hs1 hS (mul_le_mul_of_nonneg_right hgt.le (by positivity))
      have p5 := anti s S hsp hgt.le L t ht0
      have p6 := anti S (s * (1 + δ)) hS hSs' L t ht0
      rw [abs_le]; constructor <;> linarith [g2.2, g3.1]
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (K / s0) (by linarith : 1 < 1 + δ)
  obtain ⟨T0, hT0, h⟩ := key j
  refine ⟨T0, hT0, fun t ht L S hS hSK => h t ht L S hS (hSK.trans ?_)⟩
  rw [div_lt_iff₀ hs0p] at hj
  linarith

/-! ## The products of the two models as functions of the dose -/

/-- The cumulative variables `A 0, A 1, …` of the pathway with dose `S0 ≥ 0`: for `L ≥ 1`, `prodS k S0 L t` is the
product `S_L(t)` of the pathway with `L` enzymes. -/
noncomputable def prodS (k : Kin) (S0 : ℝ) : ℕ → ℝ → ℝ :=
  open Classical in if h : 0 ≤ S0 then (exists_fullChain k h).choose else 0

theorem prodS_spec (k : Kin) {S0 : ℝ} (h : 0 ≤ S0) : ∃ B, FullChain k S0 (prodS k S0) B := by
  rw [prodS, dite_eq_left h]; exact (exists_fullChain k h).choose_spec

/-- The products `M 0, M 1, …` of the chains with the law `f` and the dose `S0 ≥ 0`: for `n ≥ 1`, `prodR f S0 n t` is
the product at time `t` of the chain with `n` stages. -/
noncomputable def prodR (f : ℝ → ℝ) (S0 : ℝ) : ℕ → ℝ → ℝ :=
  open Classical in if h : IsLaw f ∧ 0 ≤ S0 then (exists_redChain h.1 h.2).choose else 0

theorem prodR_spec {f : ℝ → ℝ} (hf : IsLaw f) {S0 : ℝ} (h : 0 ≤ S0) : RedChain f S0 (prodR f S0) := by
  rw [prodR, dite_eq_left ⟨hf, h⟩]; exact (exists_redChain hf h).choose_spec

theorem redBeta_pos {f : ℝ → ℝ} (hf : IsLaw f) (h2 : curv0 f < 0) : 0 < redBeta f := by
  rw [redBeta, neg_pos]; exact div_neg_of_neg_of_pos h2 hf.slope0_pos

/-- Proposition A of the written proof for the pathway, for large times. -/
theorem prodS_uniform (k : Kin) (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ T0 : ℝ, 0 < T0 ∧ ∀ t, T0 ≤ t → ∀ L : ℕ, ∀ S, 0 < S → S ≤ K →
    |prodS k S L t / S - P ((k.c * t - L) / Real.sqrt (k.c / k.rsq * t)) (-(k.beta * S))| ≤ ε := by
  obtain ⟨p, q, hp⟩ := exists_linChain k
  refine uniform_of_antitone (φ := fun S L t => prodS k S L t / S) (ψ := p) k.beta_pos (fun S S' hS h L t ht => ?_)
    (fun S hS L t ht => ?_) (fun ε hε => hp.uniform hε) (fun S hS ε hε => ?_) K hε
  · obtain ⟨B, hB⟩ := prodS_spec k hS.le
    obtain ⟨B', hB'⟩ := prodS_spec k (hS.le.trans h)
    exact (hB.norm hS).anti hS.le h (hB'.norm (hS.trans_le h)) L t ht
  · obtain ⟨B, hB⟩ := prodS_spec k hS.le
    exact hp.anti le_rfl hS.le (hB.norm hS) L t ht
  · obtain ⟨B, hB⟩ := prodS_spec k hS.le
    have := hB.unifLim hS ε hε
    rwa [k.R_eq] at this

theorem RedChain.norm {f : ℝ → ℝ} {S : ℝ} (hS : 0 < S) {M : ℕ → ℝ → ℝ} (h : RedChain f S M) :
    RedChain (fun u => f (S * u) / S) 1 fun n t => M n t / S where
  zero := fun t => by rw [h.zero, div_self hS.ne']
  init := fun n => by rw [h.init, zero_div]
  d := fun n t ht => ((h.d n t ht).div_const S).congr_deriv (by rw [← sub_div, mul_div_cancel₀ _ hS.ne'])
  nonneg := fun n t ht => div_nonneg (h.nonneg n t ht) hS.le
  anti_succ := fun n t ht => div_le_div_of_nonneg_right (h.anti_succ n t ht) hS.le

theorem prodR_div_le {f : ℝ → ℝ} (hf : IsLaw f) {S : ℝ} (hS : 0 < S) {g : ℝ → ℝ} {Z : ℕ → ℝ → ℝ} (hZ : RedChain g 1 Z)
    (hg : ∀ u, 0 ≤ u → f (S * u) / S ≤ g u) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : prodR f S n t / S ≤ Z n t := by
  refine ((prodR_spec hf hS.le).norm hS).le_of_super (fun u hu u' hu' huu => ?_) (fun i t ht => hZ.d i t ht)
    (fun t _ => (hZ.zero t).ge) (fun i => (hZ.init i).ge) (fun i t ht => ?_) n t ht
  · exact div_le_div_of_nonneg_right (hf.strictMonoOn.monotoneOn (mem_Ici.2 (mul_nonneg hS.le hu))
      (mem_Ici.2 (mul_nonneg hS.le hu')) (mul_le_mul_of_nonneg_left huu hS.le)) hS.le
  · exact hg _ (sub_nonneg.2 (hZ.anti_succ i t ht))

/-- Proposition A of the written proof for the chain, for large times and for a concave law with `f''(0) < 0`. -/
theorem prodR_uniform {f : ℝ → ℝ} (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f) (h2 : curv0 f < 0) (K : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ T0 : ℝ, 0 < T0 ∧ ∀ t, T0 ≤ t → ∀ n : ℕ, ∀ S, 0 < S → S ≤ K →
    |prodR f S n t / S - P ((slope0 f * t - n) / Real.sqrt (slope0 f * t)) (-(redBeta f * S))| ≤ ε := by
  obtain ⟨hlin, hs, hcv⟩ := isLaw_linear hf.slope0_pos
  obtain ⟨Z, hZ⟩ := exists_redChain hlin zero_le_one
  have hψ := hZ.unifLim hlin one_pos
  rw [hs, redBeta, hcv, zero_div, neg_zero, zero_mul] at hψ
  refine uniform_of_antitone (φ := fun S n t => prodR f S n t / S) (ψ := Z) (redBeta_pos hf h2)
    (fun S S' hS h n t ht => ?_) (fun S hS n t ht => ?_) (fun ε hε => ?_) (fun S hS ε hε => ?_) K hε
  · exact prodR_div_le hf (hS.trans_le h) ((prodR_spec hf hS.le).norm hS) (fun u hu => hf.div_anti hc hu hS h) n ht
  · refine prodR_div_le hf hS hZ (fun u hu => ?_) n ht
    rw [div_le_iff₀ hS]
    exact (hf.le_slope_mul hc (mul_nonneg hS.le hu)).trans (le_of_eq (by ring))
  · obtain ⟨T0, hT0, h⟩ := hψ ε hε
    refine ⟨T0, hT0, fun t ht L => ?_⟩
    have := h t ht L
    rwa [neg_zero, P_zero_right, div_one] at this
  · exact (prodR_spec hf hS.le).unifLim hf hS ε hε

/-- At bounded times both products are at most `ε S0` when the stage number is large, for all doses at once. -/
theorem small_of_obeys {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : ∀ u, 0 ≤ u → g u ≤ c * u) (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℝ, ∀ n : ℕ, n0 ≤ n → ∀ S0, 0 ≤ S0 → ∀ Y, Obeys g S0 n Y →
    ∀ t, 0 ≤ t → t ≤ T → Y t ≤ ε * S0 := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (c * (Real.exp 1 - 1) * T - x)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    simp only [sub_eq_add_neg]
    exact tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h1.eventually_le_const hε)
  refine ⟨n0, fun n hn S0 hS0 Y hY t ht htT => (hY.le_exp_linear hc hg hS0 ht).trans ?_⟩
  rw [mul_comm ε]
  refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) (hn0 n hn)) hS0
  have : 0 ≤ c * (Real.exp 1 - 1) := mul_nonneg hc (sub_nonneg.2 (Real.one_le_exp zero_le_one))
  linarith [mul_le_mul_of_nonneg_left htT this]

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
