/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.FullChain
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The reduced chain in cumulative variables

`M n` is the product of a reduced chain with `n` stages. These functions solve one infinite system, given by
(2.1) of the written proof. The file collects the elementary facts on laws of the class `F` and constructs a solution.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

namespace IsLaw

variable {f : ℝ → ℝ}

theorem hasDeriv (hf : IsLaw f) {u : ℝ} (hu : 0 ≤ u) : HasDerivWithinAt f (derivWithin f (Ici 0) u) (Ici 0) u :=
  ((hf.1.differentiableOn (by norm_num)) u hu).hasDerivWithinAt

theorem continuousOn_deriv (hf : IsLaw f) : ContinuousOn (derivWithin f (Ici 0)) (Ici 0) :=
  hf.1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)

theorem strictMonoOn (hf : IsLaw f) : StrictMonoOn f (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf.1.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  have h := (hf.hasDeriv (le_of_lt hx)).hasDerivAt (Ici_mem_nhds hx)
  rw [h.deriv]
  exact hf.2.2 x (le_of_lt hx)

theorem nonneg (hf : IsLaw f) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  rw [← hf.2.1]; exact hf.strictMonoOn.monotoneOn self_mem_Ici hu hu

theorem exists_lipschitz (hf : IsLaw f) (b : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc 0 b) := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
    (hf.continuousOn_deriv.mono Icc_subset_Ici_self)
  refine ⟨⟨max K 0, le_max_right _ _⟩, ?_⟩
  refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := derivWithin f (Ici 0)) (convex_Icc 0 b)
    (fun x hx => (hf.hasDeriv hx.1).mono Icc_subset_Ici_self) fun x hx => ?_
  exact NNReal.coe_le_coe.1 ((hK x hx).trans (le_max_left _ _))

/-- Two linear bounds on a bounded interval. -/
theorem exists_linear_bounds (hf : IsLaw f) (b : ℝ) :
    ∃ m K : ℝ, 0 < m ∧ 0 < K ∧ ∀ u ∈ Icc 0 b, m * u ≤ f u ∧ f u ≤ K * u := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitz b
  obtain ⟨m, hm, hmb⟩ : ∃ m : ℝ, 0 < m ∧ ∀ u ∈ Icc 0 b, m ≤ derivWithin f (Ici 0) u := by
    rcases (Icc 0 b).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun u hu => by rw [h] at hu; exact absurd hu (notMem_empty u)⟩
    · obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn h (hf.continuousOn_deriv.mono Icc_subset_Ici_self)
      exact ⟨_, hf.2.2 x hx.1, fun u hu => hmin hu⟩
  refine ⟨m, K + 1, hm, by positivity, fun u hu => ⟨?_, ?_⟩⟩
  · have hg : MonotoneOn (fun u => f u - m * u) (Icc 0 b) := by
      have hd : ∀ x ∈ Icc 0 b, HasDerivWithinAt (fun u => f u - m * u) (derivWithin f (Ici 0) x - m) (Icc 0 b) x :=
        fun x hx => ((hf.hasDeriv hx.1).mono Icc_subset_Ici_self).sub
          (by simpa using ((hasDerivAt_id x).const_mul m).hasDerivWithinAt)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (fun x hx => (hd x hx).continuousWithinAt)
        (fun x hx => ((hd x (interior_subset hx)).mono interior_subset).differentiableWithinAt) fun x hx => ?_
      have h1 := (hd x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.1 hx)
      rw [h1.deriv]
      exact sub_nonneg.2 (hmb x (interior_subset hx))
    have := hg (left_mem_Icc.2 (hu.1.trans hu.2)) hu hu.1
    simp only [hf.2.1, mul_zero, sub_zero] at this
    linarith
  · have h1 := hK.dist_le_mul u hu 0 (left_mem_Icc.2 (hu.1.trans hu.2))
    rw [Real.dist_eq, Real.dist_eq, hf.2.1, sub_zero, sub_zero, abs_of_nonneg hu.1] at h1
    have h2 := le_abs_self (f u)
    have := hu.1
    linarith

end IsLaw

/-- The infinite system for the reduced chain, with law `f` and dose `S0`, for times `t ≥ 0`, together with the order
of its variables. In a reduced chain with more than `n` stages the variable `x_n` is `M n - M (n + 1)`. In the
chain with exactly `n` stages the final product `x_n` is `M n`. -/
structure RedChain (f : ℝ → ℝ) (S0 : ℝ) (M : ℕ → ℝ → ℝ) : Prop where
  zero : ∀ t, M 0 t = S0
  init : ∀ n, M (n + 1) 0 = 0
  d : ∀ n t, 0 ≤ t → HasDerivAt (M (n + 1)) (f (M n t - M (n + 1) t)) t
  nonneg : ∀ n t, 0 ≤ t → 0 ≤ M n t
  anti_succ : ∀ n t, 0 ≤ t → M (n + 1) t ≤ M n t

theorem exists_redStep {f : ℝ → ℝ} (hf : IsLaw f) {S0 : ℝ} (hS0 : 0 ≤ S0) {a : ℝ → ℝ} (ha : IsDrive S0 a) :
    ∃ m : ℝ → ℝ, IsDrive S0 m ∧ m 0 = 0 ∧ ∀ t, 0 ≤ t → HasDerivAt m (f (a t - m t)) t ∧ m t ≤ a t := by
  obtain ⟨hac, a', ha'⟩ := ha
  obtain ⟨K, hK⟩ := hf.exists_lipschitz S0
  have hcS : ∀ x, clamp S0 x ∈ Icc 0 S0 := fun x => ⟨clamp_nonneg _ _, clamp_le hS0 x⟩
  have hLip : ∀ t, LipschitzWith K (fun x => f (clamp S0 (a t - x))) := fun t => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (hK.dist_le_mul _ (hcS _) _ (hcS _)).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    rw [Real.dist_eq, Real.dist_eq]
    refine (abs_clamp_sub_le _ _ _).trans (le_of_eq ?_)
    rw [show a t - x - (a t - y) = -(x - y) by ring, abs_neg]
  have hfc : Continuous fun x => f (clamp S0 x) :=
    hK.continuousOn.comp_continuous (continuous_clamp S0) hcS
  have hfS := hf.nonneg hS0
  obtain ⟨m, hm0, hm⟩ := exists_global_solution (v := fun t x => f (clamp S0 (a t - x))) hLip
    (fun x => hfc.comp (hac.sub continuous_const)) (C := ⟨f S0, hfS⟩) (fun t x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg (hcS _).1)]
      exact hf.strictMonoOn.monotoneOn (hcS _).1 hS0 (hcS _).2) 0
  have hma : ∀ t, 0 ≤ t → m t ≤ a t := fun t ht => by
    refine sub_nonpos.1 (nonpos_of_deriv' (u := fun t => m t - a t) (by
      have := (ha' 0 le_rfl).2.2.1
      rw [hm0]; linarith) (fun s hs => (hm s).sub (ha' s hs).1) (fun s hs0 hs => ?_) ht)
    rw [clamp_of_neg (by linarith : a s - m s ≤ 0), hf.2.1]
    linarith [(ha' s hs0).2.1]
  have hm_nonneg : ∀ t, 0 ≤ t → 0 ≤ m t := fun t ht => by
    have := monotoneOn_of_hasDerivAt (fun s _ => hm s) (fun s _ => hf.nonneg (hcS _).1)
      (self_mem_Ici : (0 : ℝ) ∈ Ici 0) ht ht
    rwa [hm0] at this
  have hd : ∀ t, 0 ≤ t → HasDerivAt m (f (a t - m t)) t := fun t ht => by
    have := hm t
    rwa [clamp_of_mem (sub_nonneg.2 (hma t ht)) (by linarith [(ha' t ht).2.2.2, hm_nonneg t ht])] at this
  refine ⟨m, ⟨continuous_iff_continuousAt.2 fun t => (hm t).continuousAt, fun t => f (a t - m t), fun t ht =>
    ⟨hd t ht, hf.nonneg (sub_nonneg.2 (hma t ht)), hm_nonneg t ht, (hma t ht).trans (ha' t ht).2.2.2⟩⟩, hm0,
    fun t ht => ⟨hd t ht, hma t ht⟩⟩

theorem exists_redChain {f : ℝ → ℝ} (hf : IsLaw f) {S0 : ℝ} (hS0 : 0 ≤ S0) : ∃ M, RedChain f S0 M := by
  choose nM hN using fun a : {a // IsDrive S0 a} => exists_redStep hf hS0 a.2
  let next : {a // IsDrive S0 a} → {a // IsDrive S0 a} := fun a => ⟨nM a, (hN a).1⟩
  let D : ℕ → {a // IsDrive S0 a} := fun n => next^[n] ⟨fun _ => S0, isDrive_const hS0⟩
  have hD : ∀ n, (D (n + 1)).1 = nM (D n) := fun n => by
    simp only [D, Function.iterate_succ_apply']; rfl
  refine ⟨fun n => (D n).1, ?_⟩
  exact
    { zero := fun t => rfl
      init := fun n => by rw [hD]; exact (hN (D n)).2.1
      d := fun n t ht => by rw [hD]; exact ((hN (D n)).2.2 t ht).1
      nonneg := fun n t ht => by
        obtain ⟨-, a', h⟩ := (D n).2
        exact (h t ht).2.2.1
      anti_succ := fun n t ht => by rw [hD]; exact ((hN (D n)).2.2 t ht).2 }

namespace RedChain

variable {f : ℝ → ℝ} {S0 : ℝ} {M : ℕ → ℝ → ℝ}

theorem anti (h : RedChain f S0 M) {t : ℝ} (ht : 0 ≤ t) : Antitone fun n => M n t :=
  antitone_nat_of_succ_le fun n => h.anti_succ n t ht

theorem le_dose (h : RedChain f S0 M) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : M n t ≤ S0 := by
  rw [← h.zero t]; exact h.anti ht (Nat.zero_le n)

theorem diff_mem (h : RedChain f S0 M) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : M n t - M (n + 1) t ∈ Icc 0 S0 :=
  ⟨sub_nonneg.2 (h.anti_succ n t ht), by linarith [h.le_dose n ht, h.nonneg (n + 1) t ht]⟩

theorem small (h : RedChain f S0 M) (hf : IsLaw f) (hS0 : 0 ≤ S0) {T e : ℝ} (he : 0 < e) :
    ∃ n0, ∀ n, n0 ≤ n → ∀ t ∈ Icc 0 T, M n t ≤ e := by
  obtain ⟨m, K, -, hK, hb⟩ := hf.exists_linear_bounds S0
  refine tail_small hS0 hK.le (fun t _ => (h.zero t).le) h.init (fun n t ht => ⟨_, h.d n t ht, ?_⟩) he
  refine (hb _ (h.diff_mem n ht)).2.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  linarith [h.nonneg (n + 1) t ht]

end RedChain

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
