/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Compare
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Large doses: the upper bound

Lemma 10 of the written proof, for every function `Y` with `Obeys g S0 n Y` and a bounded law `g`, hence for the chain
and for the pathway. The number `front g m t = sup_(w ≥ 0) (t g(w) - m w)` is `B_g(t; m)` in the written proof. For
`0 ≤ D < √n`, `S0 ≥ 0` and `t ≥ 0`, an exponential supersolution gives `Y t ≤ front g (n - D √n) t + S0 e^(-D²/2)`.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

namespace Obeys

variable {g : ℝ → ℝ} {S0 : ℝ} {n : ℕ} {Y : ℝ → ℝ}

/-- An exponential supersolution. It replaces the comparison with the Poisson law in the proof of Lemma 10(a) of the
written proof. -/
theorem le_exp (h : Obeys g S0 n Y) (hS0 : 0 ≤ S0) {a κ η : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (hf : ∀ u, 0 ≤ u → g u ≤ a + κ * u) {t : ℝ} (ht : 0 ≤ t) :
    Y t ≤ a * t + S0 * Real.exp (κ * (Real.exp η - 1) * t - η * n) := by
  set b := κ * (Real.exp η - 1) with hb
  have he : 0 ≤ Real.exp η - 1 := sub_nonneg.2 (Real.one_le_exp hη)
  have hb0 : 0 ≤ b := mul_nonneg hκ he
  have hstep : ∀ (i : ℕ) (t : ℝ), S0 * Real.exp (b * t - η * i) - S0 * Real.exp (b * t - η * (i + 1 : ℕ)) =
      (Real.exp η - 1) * (S0 * Real.exp (b * t - η * (i + 1 : ℕ))) := fun i t => by
    have : Real.exp (b * t - η * i) = Real.exp η * Real.exp (b * t - η * (i + 1 : ℕ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have hpos : ∀ (i : ℕ) (t : ℝ), 0 ≤ S0 * Real.exp (b * t - η * i) := fun i t => mul_nonneg hS0 (Real.exp_pos _).le
  refine h.super (fun i t => a * t + S0 * Real.exp (b * t - η * i)) (fun i t => a + S0 * Real.exp (b * t - η * i) * b)
    (fun i t _ => ?_) (fun t ht => ?_) (fun i => ?_) (fun i t _ => ?_) (fun i t _ => ?_) (fun i t ht => ?_) t ht
  · have h1 : HasDerivAt (fun t : ℝ => b * t - η * i) b t := by
      simpa using ((hasDerivAt_id' t).const_mul b).sub_const (η * i)
    have h2 : HasDerivAt (fun t : ℝ => a * t) a t := by simpa using (hasDerivAt_id' t).const_mul a
    exact (h2.fun_add (h1.exp.const_mul S0)).congr_deriv (by ring)
  · have h1 : 1 ≤ Real.exp (b * t - η * (0 : ℕ)) := Real.one_le_exp (by simp; positivity)
    have := mul_le_mul_of_nonneg_left h1 hS0
    have := mul_nonneg ha ht
    linarith
  · rw [mul_zero, zero_add]; exact hpos i 0
  · have := hstep i t
    have := mul_nonneg he (hpos (i + 1) t)
    linarith
  · have h1 := hstep i t
    have h2 := mul_nonneg (mul_nonneg he (hpos (i + 1) t)) hb0
    rw [← h1, sub_mul] at h2
    linarith
  · have h1 := hstep i t
    have e : a * t + S0 * Real.exp (b * t - η * i) - (a * t + S0 * Real.exp (b * t - η * (i + 1 : ℕ))) =
        (Real.exp η - 1) * (S0 * Real.exp (b * t - η * (i + 1 : ℕ))) := by rw [← h1]; ring
    rw [e]
    refine (hf _ (mul_nonneg he (hpos (i + 1) t))).trans (le_of_eq ?_)
    rw [hb]; ring

theorem le_exp_linear (h : Obeys g S0 n Y) {c : ℝ} (hc : 0 ≤ c) (hg : ∀ u, 0 ≤ u → g u ≤ c * u) (hS0 : 0 ≤ S0) {t : ℝ}
    (ht : 0 ≤ t) : Y t ≤ S0 * Real.exp (c * (Real.exp 1 - 1) * t - n) := by
  have := h.le_exp hS0 le_rfl hc zero_le_one (fun u hu => by rw [zero_add]; exact hg u hu) ht
  simpa using this

end Obeys

theorem exp_mul_one_sub_le {e : ℝ} (he : 0 ≤ e) : Real.exp e * (1 - e) ≤ 1 - e ^ 2 / 2 := by
  have h := nonpos_of_deriv' (u := fun e => Real.exp e * (1 - e) - (1 - e ^ 2 / 2)) (u' := fun e => e * (1 - Real.exp e))
    (by simp) (fun x _ => by
      have h1 := (Real.hasDerivAt_exp x).fun_mul ((hasDerivAt_id' x).const_sub 1)
      have h2 := (((hasDerivAt_id' x).fun_pow 2).div_const 2).const_sub 1
      exact (h1.fun_sub h2).congr_deriv (by push_cast; ring))
    (fun x hx _ => mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.2 (Real.one_le_exp hx))) he
  linarith

namespace Obeys

variable {g : ℝ → ℝ} {S0 : ℝ} {n : ℕ} {Y : ℝ → ℝ}

/-- The bound of `Obeys.le_exp` with a good choice of the exponent. -/
theorem le_of_mul_le (h : Obeys g S0 n Y) (hS0 : 0 ≤ S0) {a κ e : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (he : 0 ≤ e)
    (hf : ∀ u, 0 ≤ u → g u ≤ a + κ * u) {t : ℝ} (ht : 0 ≤ t) (hκt : κ * t ≤ (1 - e) * n) :
    Y t ≤ a * t + S0 * Real.exp (-(n * e ^ 2 / 2)) := by
  refine (h.le_exp hS0 ha hκ he hf ht).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hκt (sub_nonneg.2 (Real.one_le_exp he))
  have h2 := mul_le_mul_of_nonneg_left (exp_mul_one_sub_le he) n.cast_nonneg
  have h3 : κ * (Real.exp e - 1) * t - e * n ≤ -(n * e ^ 2 / 2) := by linarith
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) hS0
  linarith

end Obeys

/-! ## The front -/

/-- The numbers `t g(w) - m w` for `w ≥ 0`. -/
def frontSet (g : ℝ → ℝ) (m t : ℝ) : Set ℝ := {y | ∃ w : ℝ, 0 ≤ w ∧ y = t * g w - m * w}

/-- The number `B_g(t; m) = sup_{w ≥ 0} (t g(w) - m w)` of Part IV of the written proof. It is used for a bounded law
`g`, for `t ≥ 0` and for `m ≥ 0`, where the supremum is finite. -/
noncomputable def front (g : ℝ → ℝ) (m t : ℝ) : ℝ := sSup (frontSet g m t)

section Front

variable {g : ℝ → ℝ} {V m t : ℝ}

theorem frontSet_bddAbove (hV : ∀ u, 0 ≤ u → g u ≤ V) (hm : 0 ≤ m) (ht : 0 ≤ t) : BddAbove (frontSet g m t) := by
  refine ⟨t * V, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  linarith [mul_le_mul_of_nonneg_left (hV w hw) ht, mul_nonneg hm hw]

theorem le_front (hV : ∀ u, 0 ≤ u → g u ≤ V) (hm : 0 ≤ m) (ht : 0 ≤ t) {w : ℝ} (hw : 0 ≤ w) :
    t * g w - m * w ≤ front g m t := le_csSup (frontSet_bddAbove hV hm ht) ⟨w, hw, rfl⟩

theorem front_nonneg (hV : ∀ u, 0 ≤ u → g u ≤ V) (h0 : g 0 = 0) (hm : 0 ≤ m) (ht : 0 ≤ t) : 0 ≤ front g m t := by
  simpa [h0] using le_front hV hm ht (le_refl (0 : ℝ))

/-- The monotonicity of `B_g` in both arguments, stated in Part IV of the written proof. -/
theorem front_mono (h0 : ∀ u, 0 ≤ u → 0 ≤ g u) (hV : ∀ u, 0 ≤ u → g u ≤ V) {m' t' : ℝ} (hm' : 0 ≤ m') (hm : m' ≤ m)
    (ht : 0 ≤ t) (htt : t ≤ t') : front g m t ≤ front g m' t' := by
  refine csSup_le ⟨_, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  refine le_trans ?_ (le_front hV hm' (ht.trans htt) hw)
  have h1 := mul_le_mul_of_nonneg_right htt (h0 w hw)
  have h2 := mul_le_mul_of_nonneg_right hm hw
  linarith

/-- To bound the smaller of `S0` and the front it is enough to bound the smaller of `S0` and each of its terms. -/
theorem min_front_le {S0 X : ℝ} (h : ∀ w, 0 ≤ w → min S0 (t * g w - m * w) ≤ X) : min S0 (front g m t) ≤ X := by
  rcases le_or_gt S0 X with h1 | h1
  · exact (min_le_left _ _).trans h1
  refine (min_le_right _ _).trans (csSup_le ⟨_, 0, le_rfl, rfl⟩ ?_)
  rintro _ ⟨w, hw, rfl⟩
  rcases min_le_iff.1 (h w hw) with h2 | h2
  · exact absurd h2 (not_le.2 h1)
  · exact h2

end Front

/-- Lemma 10 of the written proof, with the exponential `e^(-D²/2)` in place of its remainder terms. -/
theorem Obeys.le_front {g : ℝ → ℝ} {S0 V D : ℝ} {n : ℕ} {Y : ℝ → ℝ} (h : Obeys g S0 n Y) (hS0 : 0 ≤ S0) (h0 : g 0 = 0)
    (hV : ∀ u, 0 ≤ u → g u ≤ V) (hD : 0 ≤ D) (hn : D < Real.sqrt n) {t : ℝ} (ht : 0 ≤ t) :
    Y t ≤ front g (n - D * Real.sqrt n) t + S0 * Real.exp (-(D ^ 2 / 2)) := by
  have hs : 0 < Real.sqrt n := hD.trans_lt hn
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt n.cast_nonneg
  set s := Real.sqrt n with hsd
  have hm : (1 - D / s) * n = n - D * s := by rw [← hs2]; field_simp
  have hmp : 0 < n - D * s := by nlinarith
  have hexp : (n : ℝ) * (D / s) ^ 2 / 2 = D ^ 2 / 2 := by rw [← hs2]; field_simp
  have hF := front_nonneg hV h0 hmp.le ht
  rcases ht.eq_or_lt with rfl | htp
  · have hV0 : 0 ≤ V := by rw [← h0]; exact hV 0 le_rfl
    have h1 := h.le_of_mul_le hS0 hV0 le_rfl (by positivity : 0 ≤ D / s) (fun u hu => by linarith [hV u hu]) le_rfl
      (by rw [hm, mul_zero]; exact hmp.le)
    rw [hexp] at h1
    linarith
  · have h1 := h.le_of_mul_le hS0 (a := front g (n - D * s) t / t) (κ := (n - D * s) / t) (by positivity)
      (by positivity) (by positivity : 0 ≤ D / s) (fun u hu => by
        have h2 := _root_.DoseUniformReductionLongEnzymaticPathwaysExactLaw.le_front hV hmp.le ht hu
        rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ htp]; linarith) ht
      (by rw [hm, div_mul_cancel₀ _ htp.ne'])
    rwa [hexp, div_mul_cancel₀ _ htp.ne'] at h1

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
