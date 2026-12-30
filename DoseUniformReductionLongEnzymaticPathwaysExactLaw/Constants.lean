/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.UniformLimit
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The kinetic constants and explicit laws

A criterion for a function to be a law of the class `F`, applied to the total quasi-steady-state law and its
rescalings `u ↦ f_tQ(s u)` for `s > 0`. The theorem `constants` collects the facts on `r²` and on the total
quasi-steady-state law.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- A function that vanishes at `0`, with explicit derivatives at all `u ≥ 0`, a positive first derivative and a
continuous second derivative there, is a law, and its two constants are the values of these derivatives at `0`. -/
theorem isLaw_of_hasDerivAt {f f' f'' : ℝ → ℝ} (h0 : f 0 = 0) (h1 : ∀ u, 0 ≤ u → HasDerivAt f (f' u) u)
    (h2 : ∀ u, 0 ≤ u → HasDerivAt f' (f'' u) u) (hc : ContinuousOn f'' (Ici 0)) (hp : ∀ u, 0 ≤ u → 0 < f' u) :
    IsLaw f ∧ slope0 f = f' 0 ∧ curv0 f = f'' 0 := by
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have e1 : ∀ u ∈ Ici (0 : ℝ), derivWithin f (Ici 0) u = f' u := fun u hu' => (h1 u hu').hasDerivWithinAt.derivWithin (hu u hu')
  have h3 : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (derivWithin f (Ici 0)) (f'' u) (Ici 0) u := fun u hu' =>
    (h2 u hu').hasDerivWithinAt.congr e1 (e1 u hu')
  have e2 : ∀ u ∈ Ici (0 : ℝ), derivWithin (derivWithin f (Ici 0)) (Ici 0) u = f'' u := fun u hu' =>
    (h3 u hu').derivWithin (hu u hu')
  refine ⟨⟨?_, h0, fun u hu' => by rw [e1 u hu']; exact hp u hu'⟩, e1 0 self_mem_Ici, ?_⟩
  · have : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    rw [this, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨fun u hu' => (h1 u hu').hasDerivWithinAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_one_iff_derivWithin hu]
    exact ⟨fun u hu' => (h3 u hu').differentiableWithinAt, hc.congr e2⟩
  · rw [curv0, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact e2 0 self_mem_Ici

namespace Kin

variable (k : Kin)

/-- The argument of the square root of the total quasi-steady-state law. -/
noncomputable def disc (u : ℝ) : ℝ := (u + (k.KM - k.E)) ^ 2 + 4 * k.E * k.KM

theorem disc_pos (u : ℝ) : 0 < k.disc u := by
  have h1 := k.KM_pos; have h2 := k.E_pos
  unfold disc; positivity

theorem disc_zero : Real.sqrt (k.disc 0) = k.KM + k.E := by
  have h1 := k.KM_pos; have h2 := k.E_pos
  rw [disc, show (0 + (k.KM - k.E)) ^ 2 + 4 * k.E * k.KM = (k.KM + k.E) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- The rescaled law `u ↦ f_tQ(s u)` and its derivatives. For `s = 1` it is the law itself. -/
theorem fTQ_scaled {s : ℝ} (hs : 0 < s) : IsLaw (fun u => k.fTQ (s * u)) ∧ slope0 (fun u => k.fTQ (s * u)) = s * k.c ∧
    curv0 (fun u => k.fTQ (s * u)) = s ^ 2 * k.d2tQ := by
  have h1 := k.KM_pos; have h2 := k.E_pos; have hkc := k.kcat_pos
  have hd : ∀ u, HasDerivAt (fun u => k.disc (s * u)) (2 * (s * u + (k.KM - k.E)) * s) u := fun u => by
    have : HasDerivAt (fun u : ℝ => s * u + (k.KM - k.E)) s u := by
      simpa using ((hasDerivAt_id' u).const_mul s).add_const (k.KM - k.E)
    exact ((this.fun_pow 2).add_const (4 * k.E * k.KM)).congr_deriv (by push_cast; ring)
  have hsq : ∀ u, 0 < Real.sqrt (k.disc (s * u)) := fun u => Real.sqrt_pos.2 (k.disc_pos _)
  have hsd : ∀ u, HasDerivAt (fun u => Real.sqrt (k.disc (s * u)))
      ((s * u + (k.KM - k.E)) * s / Real.sqrt (k.disc (s * u))) u := fun u =>
    ((hd u).sqrt (k.disc_pos _).ne').congr_deriv (by rw [mul_assoc 2, mul_div_mul_left _ _ two_ne_zero])
  have e : (fun u => k.fTQ (s * u)) = fun u => k.kcat / 2 * (k.E + k.KM + s * u - Real.sqrt (k.disc (s * u))) := by
    funext u
    rw [fTQ, disc]
    congr 4; ring
  rw [e]
  have key := isLaw_of_hasDerivAt (f := fun u => k.kcat / 2 * (k.E + k.KM + s * u - Real.sqrt (k.disc (s * u))))
    (f' := fun u => k.kcat / 2 * (s - (s * u + (k.KM - k.E)) * s / Real.sqrt (k.disc (s * u))))
    (f'' := fun u => -(k.kcat / 2 * (s ^ 2 * (4 * k.E * k.KM) / Real.sqrt (k.disc (s * u)) ^ 3)))
    (by simp only [mul_zero, k.disc_zero]; ring)
    (fun u _ => by
      have h3 : HasDerivAt (fun u : ℝ => k.E + k.KM + s * u) s u := by
        simpa using ((hasDerivAt_id' u).const_mul s).const_add (k.E + k.KM)
      exact (h3.fun_sub (hsd u)).const_mul _)
    (fun u _ => by
      have h3 : HasDerivAt (fun u : ℝ => (s * u + (k.KM - k.E)) * s) (s * s) u := by
        simpa using (((hasDerivAt_id' u).const_mul s).add_const (k.KM - k.E)).mul_const s
      refine (((h3.fun_div (hsd u) (hsq u).ne').const_sub s).const_mul (k.kcat / 2)).congr_deriv ?_
      have h4 := (hsq u).ne'
      have h5 : Real.sqrt (k.disc (s * u)) ^ 2 = (s * u + (k.KM - k.E)) ^ 2 + 4 * k.E * k.KM :=
        Real.sq_sqrt (k.disc_pos _).le
      field_simp
      rw [h5]; ring)
    (by
      refine ContinuousOn.neg (continuousOn_const.mul (continuousOn_const.div ?_ fun u _ => (pow_pos (hsq u) 3).ne'))
      exact (continuous_iff_continuousAt.2 fun u => (hsd u).continuousAt).continuousOn.pow 3)
    (fun u _ => by
      have h3 : (s * u + (k.KM - k.E)) < Real.sqrt (k.disc (s * u)) := by
        refine Real.lt_sqrt_of_sq_lt ?_
        rw [disc]; have : 0 < 4 * k.E * k.KM := by positivity
        linarith
      have h4 : (s * u + (k.KM - k.E)) * s / Real.sqrt (k.disc (s * u)) < s := by
        rw [div_lt_iff₀ (hsq u)]; exact (mul_lt_mul_of_pos_right h3 hs).trans_eq (mul_comm _ _)
      exact mul_pos (by positivity) (sub_pos.2 h4))
  refine ⟨key.1, key.2.1.trans ?_, key.2.2.trans ?_⟩
  · simp only [mul_zero, zero_add, k.disc_zero]
    rw [Kin.c]; field_simp; ring
  · simp only [mul_zero, k.disc_zero]
    rw [Kin.d2tQ, Kin.c]; field_simp; ring

theorem isLaw_fTQ : IsLaw k.fTQ ∧ slope0 k.fTQ = k.c ∧ curv0 k.fTQ = k.d2tQ := by
  have := k.fTQ_scaled one_pos
  simpa using this

theorem one_lt_rsq : 1 < k.rsq := by
  have h1 := k.KM_pos; have h2 := k.E_pos; have h3 := k.kon_pos; have h4 := k.koff_nonneg; have h5 := k.kcat_pos
  rw [rsq_eq, one_lt_div (by positivity)]
  have := k.kon_mul_KM
  have h6 : k.kon * (k.E + k.KM) ^ 2 = k.kon * (k.E ^ 2 + k.KM ^ 2) + 2 * k.E * (k.koff + k.kcat) := by rw [← this]; ring
  rw [h6]
  have : 0 < k.E * k.kcat := by positivity
  linarith

theorem rsq_le_two_and : k.rsq ≤ 2 ∧ (k.rsq = 2 ↔ k.koff = 0 ∧ k.E = k.KM) := by
  have h1 := k.KM_pos; have h2 := k.E_pos; have h3 := k.kon_pos; have h4 := k.koff_nonneg
  have hD : 0 < k.kon * (k.E ^ 2 + k.KM ^ 2) + 2 * k.koff * k.E := by positivity
  have e : 2 * (k.kon * (k.E ^ 2 + k.KM ^ 2) + 2 * k.koff * k.E) - k.kon * (k.E + k.KM) ^ 2 =
      k.kon * (k.E - k.KM) ^ 2 + 4 * k.koff * k.E := by ring
  have g1 : 0 ≤ k.kon * (k.E - k.KM) ^ 2 := by positivity
  have g2 : 0 ≤ 4 * k.koff * k.E := by positivity
  refine ⟨by rw [rsq_eq, div_le_iff₀ hD]; linarith, ?_⟩
  rw [rsq_eq, div_eq_iff hD.ne']
  constructor
  · intro h
    have z1 : k.kon * (k.E - k.KM) ^ 2 = 0 := by linarith
    have z2 : 4 * k.koff * k.E = 0 := by linarith
    constructor
    · rcases mul_eq_zero.1 z2 with h | h
      · linarith
      · exact absurd h h2.ne'
    · rcases mul_eq_zero.1 z1 with h | h
      · exact absurd h h3.ne'
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  · rintro ⟨h5, h6⟩
    rw [h5, h6]; ring

end Kin

/-- The strict concavity of the total quasi-steady-state law, from that of `u ↦ -√((u + d)² + m)` for `m > 0`. -/
theorem strictConcaveOn_fTQ (k : Kin) : StrictConcaveOn ℝ (Ici 0) k.fTQ := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have h1 := k.KM_pos; have h2 := k.E_pos; have hkc := k.kcat_pos
  have e : ∀ u, k.fTQ u = k.kcat / 2 * (k.E + k.KM + u - Real.sqrt (k.disc u)) := fun u => by
    rw [Kin.fTQ, Kin.disc]; congr 4; ring
  have hm : 0 < 4 * k.E * k.KM := by positivity
  have hs := Real.sq_sqrt (k.disc_pos x).le
  have ht := Real.sq_sqrt (k.disc_pos y).le
  have hs0 := Real.sqrt_pos.2 (k.disc_pos x)
  have ht0 := Real.sqrt_pos.2 (k.disc_pos y)
  have key : Real.sqrt (k.disc (a * x + b * y)) < a * Real.sqrt (k.disc x) + b * Real.sqrt (k.disc y) := by
    rw [Real.sqrt_lt' (by positivity)]
    set s := Real.sqrt (k.disc x)
    set t := Real.sqrt (k.disc y)
    have hd : (0 : ℝ) < (x - y) ^ 2 := by have := sub_ne_zero.2 hxy; positivity
    have hst : (x + (k.KM - k.E)) * (y + (k.KM - k.E)) + 4 * k.E * k.KM < s * t := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, hs, ht, Kin.disc, Kin.disc]
      nlinarith [mul_pos hm hd]
    have hab2 : b = 1 - a := by linarith
    have h3 := mul_lt_mul_of_pos_left hst (by positivity : 0 < 2 * a * b)
    have h4 : (a * s + b * t) ^ 2 = a ^ 2 * k.disc x + b ^ 2 * k.disc y + 2 * a * b * (s * t) := by
      rw [← hs, ← ht]; ring
    rw [h4]
    refine lt_of_eq_of_lt ?_ (add_lt_add_right h3 _)
    simp only [Kin.disc]
    rw [hab2]; ring
  have h5 := mul_lt_mul_of_pos_left key (by positivity : 0 < k.kcat / 2)
  simp only [smul_eq_mul, e]
  have h6 : k.kcat / 2 * (k.E + k.KM) * (a + b) = k.kcat / 2 * (k.E + k.KM) := by rw [hab, mul_one]
  linarith

/-- The constants, for all kinetic constants: `1 < r² ≤ 2`, and the total quasi-steady-state law belongs to the class
`F` and is strictly concave on `[0, ∞)`, with `f_tQ'(0) = c` and `f_tQ''(0) = -2 c K_M / (K_M + E)²`. -/
theorem constants (k : Kin) :
    (1 < k.rsq ∧ k.rsq ≤ 2) ∧ IsLaw k.fTQ ∧ StrictConcaveOn ℝ (Ici 0) k.fTQ ∧ slope0 k.fTQ = k.c ∧
    curv0 k.fTQ = -(2 * k.c * k.KM) / (k.KM + k.E) ^ 2 := by
  exact ⟨⟨k.one_lt_rsq, k.rsq_le_two_and.1⟩, k.isLaw_fTQ.1, strictConcaveOn_fTQ k, k.isLaw_fTQ.2.1, k.isLaw_fTQ.2.2⟩

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
