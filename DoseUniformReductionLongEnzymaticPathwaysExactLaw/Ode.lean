/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differential equations: global solutions and invariant regions

On a complete real normed space, let a vector field be bounded, continuous in time, and Lipschitz in the state with
one constant for all times. Then for each initial value at time `0` it has a solution on the whole real line. The file
also proves two lemmas on scalar functions that keep solutions inside a region, and a lemma for uniqueness.
-/

@[expose] public section

open Set Metric Filter
open scoped NNReal Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem exists_global_solution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {v : ℝ → F → F} {K C : ℝ≥0} (hK : ∀ t, LipschitzWith K (v t)) (hc : ∀ x, Continuous fun t => v t x)
    (hC : ∀ t x, ‖v t x‖ ≤ C) (x0 : F) :
    ∃ y : ℝ → F, y 0 = x0 ∧ ∀ t, HasDerivAt y (v t (y t)) t := by
  have hloc : ∀ m : ℕ, ∃ y : ℝ → F, y 0 = x0 ∧
      ∀ t ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1),
        HasDerivWithinAt y (v t (y t)) (Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)) t := by
    intro m
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let t0 : Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := ⟨0, by linarith, hm.le⟩
    have hPL : IsPicardLindelof v t0 x0 (C * (m + 1)) 0 C K :=
      { lipschitzOnWith := fun t _ => (hK t).lipschitzOnWith
        continuousOn := fun x _ => (hc x).continuousOn
        norm_le := fun t _ x _ => hC t x
        mul_max_le := by
          change (C : ℝ) * max ((m : ℝ) + 1 - 0) (0 - -((m : ℝ) + 1)) ≤ ((C * (m + 1) : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ)
          push_cast
          rw [sub_zero, zero_sub, neg_neg, max_self, sub_zero] }
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose sol h0 hD using hloc
  have hD' : ∀ m : ℕ, ∀ t ∈ Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1), HasDerivAt (sol m) (v t (sol m t)) t :=
    fun m t ht => (hD m t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (sol m) (sol n) (Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1)) := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine ODE_solution_unique_of_mem_Ioo (K := K) (v := v) (s := fun _ => univ) (t₀ := 0)
      (fun t _ => (hK t).lipschitzOnWith) ⟨by linarith, hm⟩ (fun t ht => ⟨hD' m t ht, mem_univ _⟩)
      (fun t ht => ⟨hD' n t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩) (by rw [h0, h0])
  let y : ℝ → F := fun t => sol ⌊|t|⌋₊ t
  have hy : ∀ (m : ℕ) (t : ℝ), t ∈ Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1) → y t = sol m t := by
    intro m t ht
    have h1 : |t| < (⌊|t|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rcases le_total ⌊|t|⌋₊ m with h | h
    · exact hagree _ _ h (abs_lt.1 h1)
    · exact (hagree _ _ h ht).symm
  refine ⟨y, ?_, fun t => ?_⟩
  · rw [hy 0 0 (by simp), h0]
  · have h1 : t ∈ Ioo (-((⌊|t|⌋₊ : ℝ) + 1)) ((⌊|t|⌋₊ : ℝ) + 1) := abs_lt.1 (Nat.lt_floor_add_one _)
    have h2 := hD' _ t h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h1.1 h1.2] with s hs
    exact hy _ s hs

/-- A function that starts at most `0` and cannot increase while it is positive stays at most `0`. -/
theorem nonpos_of_deriv {u u' : ℝ → ℝ} (h0 : u 0 ≤ 0) (hd : ∀ t, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici 0) t)
    (h : ∀ t, 0 ≤ t → 0 < u t → u' t ≤ 0) {t : ℝ} (ht : 0 ≤ t) : u t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  have hB : ∀ x, HasDerivAt (fun x : ℝ => e / (1 + t) * (1 + x)) (e / (1 + t)) x := fun x => by
    simpa using ((hasDerivAt_id x).const_add 1).const_mul (e / (1 + t))
  have he' : 0 < e / (1 + t) := by positivity
  have h1 := image_le_of_deriv_right_lt_deriv_boundary (f := u) (f' := u') (a := 0) (b := t)
    (fun x hx => (hd x hx.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun x hx => (hd x hx.1).mono (Ici_subset_Ici.2 hx.1)) (B := fun x => e / (1 + t) * (1 + x))
    (by simp only [add_zero, mul_one]; linarith) hB (fun x hx hux => by
      refine lt_of_le_of_lt (h x hx.1 ?_) he'
      rw [hux]
      have := hx.1
      positivity) (right_mem_Icc.2 ht)
  have h2 : e / (1 + t) * (1 + t) = e := by field_simp
  linarith

theorem nonpos_of_deriv' {u u' : ℝ → ℝ} (h0 : u 0 ≤ 0) (hd : ∀ t, 0 ≤ t → HasDerivAt u (u' t) t)
    (h : ∀ t, 0 ≤ t → 0 < u t → u' t ≤ 0) {t : ℝ} (ht : 0 ≤ t) : u t ≤ 0 :=
  nonpos_of_deriv h0 (fun s hs => (hd s hs).hasDerivWithinAt) h ht

/-- The lemma behind the uniqueness of the solutions of both models. -/
theorem eq_zero_of_deriv_le {w w' : ℝ → ℝ} {K T : ℝ} (h0 : w 0 = 0)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt w (w' t) (Ici 0) t) (hw : ∀ t, 0 ≤ t → 0 ≤ w t)
    (h : ∀ t ∈ Icc 0 T, w' t ≤ K * w t) {t : ℝ} (ht : t ∈ Icc 0 T) : w t = 0 := by
  refine le_antisymm ?_ (hw t ht.1)
  have hg : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => w s * Real.exp (-K * s))
      (w' s * Real.exp (-K * s) + w s * (Real.exp (-K * s) * (-K * 1))) (Ici 0) s := fun s hs =>
    (hd s hs).mul (((hasDerivAt_id s).const_mul (-K)).exp).hasDerivWithinAt
  have h1 := image_le_of_deriv_right_le_deriv_boundary (f := fun s => w s * Real.exp (-K * s)) (a := 0) (b := T)
    (B := fun _ => 0) (B' := fun _ => 0)
    (fun x hx => (hg x hx.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun x hx => (hg x hx.1).mono (Ici_subset_Ici.2 hx.1)) (by simp [h0]) continuousOn_const
    (fun x _ => hasDerivWithinAt_const x _ _) (fun x hx => by
      have := h x (Ico_subset_Icc_self hx)
      have h2 := mul_nonneg (sub_nonneg.2 this) (Real.exp_pos (-K * x)).le
      linarith) ht
  by_contra hc
  have := mul_pos (not_le.1 hc) (Real.exp_pos (-K * t))
  linarith

/-- The nondecreasing case. -/
theorem monotoneOn_of_hasDerivAt {u u' : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt u (u' t) t)
    (h : ∀ t, 0 ≤ t → 0 ≤ u' t) : MonotoneOn u (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(hd x (interior_subset hx)).deriv]
  exact h x (interior_subset hx)

/-- The number `x` moved into the interval `[0, b]`. -/
noncomputable def clamp (b x : ℝ) : ℝ := max 0 (min x b)

theorem clamp_nonneg (b x : ℝ) : 0 ≤ clamp b x := le_max_left _ _

theorem clamp_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : clamp b x ≤ b := max_le hb (min_le_right _ _)

theorem clamp_of_mem {b x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ b) : clamp b x = x := by
  rw [clamp, min_eq_left h1, max_eq_right h0]

theorem clamp_of_neg {b x : ℝ} (h0 : x ≤ 0) : clamp b x = 0 :=
  max_eq_left ((min_le_left _ _).trans h0)

theorem clamp_of_ge {b x : ℝ} (hb : 0 ≤ b) (h : b ≤ x) : clamp b x = b := by
  rw [clamp, min_eq_right h, max_eq_right hb]

theorem abs_clamp_sub_le (b x y : ℝ) : |clamp b x - clamp b y| ≤ |x - y| := by
  have h : ∀ x y : ℝ, x ≤ y → clamp b y - clamp b x ≤ y - x ∧ clamp b x ≤ clamp b y := fun x y hxy => by
    refine ⟨?_, max_le_max le_rfl (min_le_min hxy le_rfl)⟩
    unfold clamp
    rcases le_total y b with h1 | h1
    · rw [min_eq_left h1, min_eq_left (hxy.trans h1)]
      rcases le_total y 0 with h2 | h2
      · rw [max_eq_left h2]; linarith [le_max_left 0 x]
      · rw [max_eq_right h2]; linarith [le_max_right 0 x]
    · rw [min_eq_right h1]
      rcases le_total x b with h2 | h2
      · rw [min_eq_left h2]
        rcases le_total b 0 with h3 | h3
        · rw [max_eq_left h3]; linarith [le_max_left 0 x]
        · rw [max_eq_right h3]; linarith [le_max_right 0 x]
      · rw [min_eq_right h2]; linarith
  rcases le_total x y with hxy | hxy
  · obtain ⟨h1, h2⟩ := h x y hxy
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h1
  · obtain ⟨h1, h2⟩ := h y x hxy
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact h1

theorem continuous_clamp (b : ℝ) : Continuous (clamp b) :=
  continuous_const.max (continuous_id.min continuous_const)

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
