/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.NoBalance

/-!
# The supremum increases with `n`

Let `1 < l < n` and `δ(n) < 1 - 1/l ≤ gapSup n l`. Then `gapSup n' l > gapSup n l` for all `n' > n` close enough to
`n`. For `l = lam m` with `m > n` the condition on `δ(n)` holds.
-/

@[expose] public section

open Filter Topology Set

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-! ## The lemma -/

/-- `P` at its tilted probability. -/
theorem P_tilt (z : ℝ) {q : ℝ} (hq : 0 < q) : P z q = tilt z q - kl (tilt z q) (Phi z) / q := by
  rw [P_eq _ hq.ne', log_mix_tilt]; field_simp

/-- The local step behind the strict monotonicity of `W`. -/
theorem eventually_gapSup_lt {n l : ℝ} (hl : 1 < l) (hln : l < n)
    (hd : delta n < 1 - 1 / l) (hA : 1 - 1 / l ≤ gapSup n l) :
    ∀ᶠ n' in 𝓝[>] n, gapSup n l < gapSup n' l := by
  have hn : 1 < n := hl.trans hln
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have hs1 : 1 < Real.sqrt n := Real.lt_sqrt_of_sq_lt (by linarith)
  have hs0 : 0 < Real.sqrt n := by linarith
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  obtain ⟨z, R, hR, hz⟩ := exists_gapSup_eq hn hl (hd.trans_le hA)
  set y := z / Real.sqrt n with hy
  set q := l * R / n with hq
  have hq0 : 0 < q := by positivity
  have hzy : z = Real.sqrt n * y := by rw [hy]; field_simp
  have hmax : ∀ z' R', 0 < R' → gap n l z' R' ≤ gap n l z R := fun z' R' hR' => by
    rw [hz]; exact le_gapSup hn0 hl0 hR' z'
  set X := mu y * (tilt y q - Phi y) with hX
  set Y := kl (tilt y q) (Phi y) with hY
  -- the two critical point equations
  have hcz : mu z * (tilt z R - Phi z) / R = X / q / Real.sqrt n := by
    have h1 : HasDerivAt (fun z' => gap n l z' R)
        ((mu z * (tilt z R - Phi z) / R * 1 + kl (tilt z R) (Phi z) / R ^ 2 * 0) -
          (X / q * (1 / Real.sqrt n) + Y / q ^ 2 * 0)) z :=
      (hasDerivAt_P z hR (hasDerivAt_id z) (hasDerivAt_const z R) rfl rfl).sub
        (hasDerivAt_P y hq0 ((hasDerivAt_id z).div_const (Real.sqrt n)) (hasDerivAt_const z q) rfl rfl)
    have h2 : IsLocalMax (fun z' => gap n l z' R) z := Eventually.of_forall fun z' => hmax z' R hR
    have := h2.hasDerivAt_eq_zero h1
    have e : X / q / Real.sqrt n = X / q * (1 / Real.sqrt n) := by ring
    rw [e]; linarith
  have hcR : kl (tilt z R) (Phi z) / R = Y / q := by
    have h1 : HasDerivAt (fun R' => gap n l z R')
        ((mu z * (tilt z R - Phi z) / R * 0 + kl (tilt z R) (Phi z) / R ^ 2 * 1) -
          (X / q * 0 + Y / q ^ 2 * (l * 1 / n))) R :=
      (hasDerivAt_P z hR (hasDerivAt_const R z) (hasDerivAt_id R) rfl rfl).sub
        (hasDerivAt_P y hq0 (hasDerivAt_const R y) (((hasDerivAt_id R).const_mul l).div_const n) rfl rfl)
    have h2 : IsLocalMax (fun R' => gap n l z R') R := by
      filter_upwards [lt_mem_nhds hR] with R' hR'
      exact hmax z R' hR'
    have h3 := h2.hasDerivAt_eq_zero h1
    have h4 : kl (tilt z R) (Phi z) / R ^ 2 = Y / q ^ 2 * (l / n) := by
      have e3 : Y / q ^ 2 * (l * 1 / n) = Y / q ^ 2 * (l / n) := by rw [mul_one]
      rw [e3] at h3; linarith
    have h5 : l / n = q / R := by rw [hq]; field_simp
    rw [h5] at h4
    have h6 := congrArg (· * R) h4
    have e1 : kl (tilt z R) (Phi z) / R ^ 2 * R = kl (tilt z R) (Phi z) / R := by field_simp
    have e2 : Y / q ^ 2 * (q / R) * R = Y / q := by field_simp
    rwa [e1, e2] at h6
  -- positivity of the derivative in `n`
  have hpos : 0 < y / 2 * X + Y := by
    rcases le_or_gt 0 y with h0 | h0
    · have h1 : 0 ≤ X := (mul_pos (mu_pos y) (sub_pos.2 (Phi_lt_tilt y hq0))).le
      have h2 := tilt_mem y q
      have h3 : 0 < Y := kl_pos ⟨h2.1.le, h2.2.le⟩ (Phi_mem y) (Phi_lt_tilt y hq0).ne'
      positivity
    have ht := tilt_mem z R
    have hz0 : z < 0 := by rw [hzy]; exact mul_neg_of_pos_of_neg hs0 h0
    rcases le_or_gt (1 / 2) (tilt z R) with h1 | h1
    · have h2 := kl_gt h1 ht.2.le (neg_pos.2 hz0)
      rw [neg_neg, mu_neg] at h2
      have h3 : 0 < z / 2 * (mu z * (tilt z R - Phi z) / R) + kl (tilt z R) (Phi z) / R := by
        rw [← mul_div_assoc, ← add_div]; exact div_pos (by linarith) hR
      rw [hcz, hcR] at h3
      have h4 : z / 2 * (X / q / Real.sqrt n) + Y / q = (y / 2 * X + Y) / q := by
        rw [hzy]; field_simp
      rw [h4] at h3
      exact (div_pos_iff_of_pos_right hq0).1 h3
    · exfalso
      have hM : gapSup n l = tilt z R - tilt y q := by
        rw [← hz, gap, ← hy, ← hq, P_tilt z hR, P_tilt y hq0, hcR]; ring
      have h2 := no_balance (n := n) (l := l) (M := gapSup n l) (v := -y) (p := tilt y q) (neg_pos.2 h0) hn hl hln
        (by
          have h3 := mul_lt_mul_of_pos_left hd hl0
          have h4 : l * (1 - 1 / l) = l - 1 := by field_simp
          linarith) hA (by rw [neg_neg]; exact Phi_lt_tilt y hq0) (by rw [hM]; linarith)
      apply h2
      have e1 : tilt y q + gapSup n l = tilt z R := by rw [hM]; ring
      have e2 : -(Real.sqrt n * -y) = z := by rw [hzy]; ring
      rw [e1, e2, neg_neg]
      have h3 : kl (tilt z R) (Phi z) = R * (Y / q) := by rw [← hcR]; field_simp
      have h5 : l * R = n * q := by rw [hq]; field_simp
      rw [h3, ← mul_assoc, h5, ← hY]; field_simp
  -- the derivative in `n`
  have hder : HasDerivAt (fun n' => P (z / Real.sqrt n') (l * R / n')) (-((y / 2 * X + Y) / (n * q))) n := by
    have h1 : HasDerivAt (fun n' => z / Real.sqrt n') (z * (-(1 / (2 * Real.sqrt n)) / Real.sqrt n ^ 2)) n :=
      ((Real.hasDerivAt_sqrt hn0.ne').fun_inv hs0.ne').const_mul z
    have h2 : HasDerivAt (fun n' => l * R / n') (l * R * (-(1 : ℝ) / n ^ 2)) n :=
      ((hasDerivAt_id n).fun_inv hn0.ne').const_mul (l * R)
    refine (hasDerivAt_P y hq0 h1 h2 rfl rfl).congr_deriv ?_
    rw [Real.sq_sqrt hn0.le]
    have e1 : l * R = n * q := by rw [hq]; field_simp
    rw [e1, hzy, ← hX, ← hY]
    field_simp
    ring
  have hneg : -((y / 2 * X + Y) / (n * q)) < 0 := neg_neg_of_pos (by positivity)
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hder).eventually (gt_mem_nhds hneg)
  have hslope := hslope.filter_mono (nhdsWithin_mono n fun x (hx : n < x) => (hx.ne' : x ∈ ({n} : Set ℝ)ᶜ))
  filter_upwards [hslope, self_mem_nhdsWithin] with n' h1 (h2 : n < n')
  rw [slope_def_field, div_neg_iff] at h1
  have h3 : P (z / Real.sqrt n') (l * R / n') < P (z / Real.sqrt n) (l * R / n) := by
    rcases h1 with h1 | h1 <;> linarith [h1.1, h1.2]
  have h4 := le_gapSup (hn0.trans h2) hl0 hR z
  rw [← hz, gap]; linarith

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
