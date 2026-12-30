/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Constants

/-!
# The bound enzyme at the quasi-steady state

`k.bind u = f_tQ(u) / k_cat` is the amount of bound enzyme at total substrate `u`, the number `C_*(u)` of Part II of
the written proof. For `u ≥ 0` it is the root in `[0, E)` of the quasi-steady-state equation.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

namespace Kin

variable (k : Kin)

/-- The derivative of the total quasi-steady-state law. -/
noncomputable def dTQ (u : ℝ) : ℝ := k.kcat / 2 * (1 - (u + (k.KM - k.E)) / Real.sqrt (k.disc u))

/-- The amount of bound enzyme at total substrate `u`. -/
noncomputable def bind (u : ℝ) : ℝ := k.fTQ u / k.kcat

theorem fTQ_eq (u : ℝ) : k.fTQ u = k.kcat / 2 * (k.E + k.KM + u - Real.sqrt (k.disc u)) := by
  rw [fTQ, disc]
  congr 4; ring

theorem sqrt_disc_pos (u : ℝ) : 0 < Real.sqrt (k.disc u) := Real.sqrt_pos.2 (k.disc_pos u)

theorem sq_sqrt_disc (u : ℝ) : Real.sqrt (k.disc u) ^ 2 = (u + (k.KM - k.E)) ^ 2 + 4 * k.E * k.KM :=
  Real.sq_sqrt (k.disc_pos u).le

theorem hasDerivAt_sqrt_disc (u : ℝ) :
    HasDerivAt (fun u => Real.sqrt (k.disc u)) ((u + (k.KM - k.E)) / Real.sqrt (k.disc u)) u := by
  have hd : HasDerivAt k.disc (2 * (u + (k.KM - k.E))) u := by
    have : HasDerivAt (fun u : ℝ => u + (k.KM - k.E)) 1 u := (hasDerivAt_id' u).add_const _
    exact ((this.fun_pow 2).add_const (4 * k.E * k.KM)).congr_deriv (by push_cast; ring)
  exact (hd.sqrt (k.disc_pos u).ne').congr_deriv (by rw [mul_div_mul_left _ _ two_ne_zero])

theorem hasDerivAt_fTQ (u : ℝ) : HasDerivAt k.fTQ (k.dTQ u) u := by
  have h : HasDerivAt (fun u : ℝ => k.E + k.KM + u) 1 u := (hasDerivAt_id' u).const_add _
  have h2 := (h.fun_sub (k.hasDerivAt_sqrt_disc u)).const_mul (k.kcat / 2)
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun u => k.fTQ_eq u)

theorem continuous_fTQ : Continuous k.fTQ := continuous_iff_continuousAt.2 fun u => (k.hasDerivAt_fTQ u).continuousAt

theorem dTQ_pos (u : ℝ) : 0 < k.dTQ u := by
  have h1 := k.KM_pos; have h2 := k.E_pos; have h3 := k.kcat_pos
  have h4 : u + (k.KM - k.E) < Real.sqrt (k.disc u) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [disc]; have : 0 < 4 * k.E * k.KM := by positivity
    linarith
  have h5 := (div_lt_one (k.sqrt_disc_pos u)).2 h4
  exact mul_pos (by positivity) (sub_pos.2 h5)

theorem strictMono_fTQ : StrictMono k.fTQ :=
  strictMono_of_hasDerivAt_pos (fun u => k.hasDerivAt_fTQ u) fun u => k.dTQ_pos u

theorem fTQ_zero : k.fTQ 0 = 0 := by rw [fTQ_eq, disc_zero]; ring

theorem fTQ_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ k.fTQ u := by
  rw [← k.fTQ_zero]; exact k.strictMono_fTQ.monotone hu

theorem kcat_mul_bind (u : ℝ) : k.kcat * k.bind u = k.fTQ u := mul_div_cancel₀ _ k.kcat_pos.ne'

theorem hasDerivAt_bind (u : ℝ) : HasDerivAt k.bind (k.dTQ u / k.kcat) u := (k.hasDerivAt_fTQ u).div_const _

theorem bind_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ k.bind u := div_nonneg (k.fTQ_nonneg hu) k.kcat_pos.le

theorem bind_zero : k.bind 0 = 0 := by rw [bind, fTQ_zero, zero_div]

/-- The equation `g(u, C) = 0` of Part II of the written proof, divided by `k_on`. -/
theorem bind_eq (u : ℝ) : (u - k.bind u) * (k.E - k.bind u) = k.KM * k.bind u := by
  have h3 := k.kcat_pos
  have e : k.bind u = (k.E + k.KM + u - Real.sqrt (k.disc u)) / 2 := by
    rw [bind, fTQ_eq]; field_simp
  rw [e]
  linear_combination k.sq_sqrt_disc u / 4

theorem bind_lt (u : ℝ) : k.bind u < k.E := by
  have h1 := k.KM_pos; have h2 := k.E_pos; have h3 := k.kcat_pos
  have e : k.bind u = (k.E + k.KM + u - Real.sqrt (k.disc u)) / 2 := by
    rw [bind, fTQ_eq]; field_simp
  have h4 : u + (k.KM - k.E) < Real.sqrt (k.disc u) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [disc]; have : 0 < 4 * k.E * k.KM := by positivity
    linarith
  rw [e]; linarith

theorem bind_le {u : ℝ} (hu : 0 ≤ u) : k.bind u ≤ u := by
  have h1 := k.bind_eq u
  have h2 := mul_nonneg k.KM_pos.le (k.bind_nonneg hu)
  have h3 := k.bind_lt u
  by_contra h
  have := mul_neg_of_neg_of_pos (sub_neg.2 (not_le.1 h)) (sub_pos.2 h3)
  linarith

/-- The binding flux at the quasi-steady state is `f_tQ`. -/
theorem flux_bind (u : ℝ) :
    k.kon * (u - k.bind u) * (k.E - k.bind u) - k.koff * k.bind u = k.fTQ u := by
  rw [mul_assoc, bind_eq, ← kcat_mul_bind]
  linear_combination k.bind u * k.kon_mul_KM

end Kin

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
