/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Attain

/-!
# The two-sided error and its minimiser

`errSup x l` is the supremum of `|P(z, R) - P(z/√x, l R/x)|` over `R > 0` and real `z`. For `x > 0` its minimum over
`l > 0` is `W x`, reached only at `l = best x`. Hence `W(x y) ≤ W(x) + W(y)` for `x, y > 0`, and `W` is continuous on
`(0, ∞)`. The value of the minimum and its minimiser are the cases `x > 1`, `x = 1` and `x < 1` with `γ > 0` of
Proposition B0 of the written proof.
-/

@[expose] public section

open Filter Topology Set

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The set of all `|P(z, R) - P(z/√x, l R/x)|` with `R > 0` and `z` real. -/
def errSet (x l : ℝ) : Set ℝ := {y | ∃ R z : ℝ, 0 < R ∧ y = |P z R - P (z / Real.sqrt x) (l * R / x)|}

/-- The supremum of `errSet x l`. -/
noncomputable def errSup (x l : ℝ) : ℝ := sSup (errSet x l)

theorem errSet_nonempty (x l : ℝ) : (errSet x l).Nonempty := ⟨_, 1, 0, one_pos, rfl⟩

theorem abs_P_sub_P_lt (z z' q q' : ℝ) : |P z q - P z' q'| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [P_lt_one z q, P_lt_one z' q', P_pos' z q, P_pos' z' q']

theorem errSet_bddAbove (x l : ℝ) : BddAbove (errSet x l) := by
  refine ⟨1, ?_⟩
  rintro d ⟨R, z, hR, rfl⟩
  exact (abs_P_sub_P_lt _ _ _ _).le

theorem le_errSup (x l : ℝ) {R : ℝ} (hR : 0 < R) (z : ℝ) :
    |P z R - P (z / Real.sqrt x) (l * R / x)| ≤ errSup x l := le_csSup (errSet_bddAbove x l) ⟨R, z, hR, rfl⟩

theorem errSup_le {x l M : ℝ} (h : ∀ R z : ℝ, 0 < R → |P z R - P (z / Real.sqrt x) (l * R / x)| ≤ M) :
    errSup x l ≤ M := by
  refine csSup_le (errSet_nonempty x l) ?_
  rintro d ⟨R, z, hR, rfl⟩
  exact h R z hR

theorem errSup_nonneg (x l : ℝ) : 0 ≤ errSup x l := (abs_nonneg _).trans (le_errSup x l one_pos 0)

theorem errSup_le_one (x l : ℝ) : errSup x l ≤ 1 := errSup_le fun _ _ _ => (abs_P_sub_P_lt _ _ _ _).le

/-! ## The case `x > 1` -/

theorem errSup_lam {n : ℝ} (hn : 1 < n) : errSup n (lam n) = W n := by
  have hn0 : 0 < n := by linarith
  have hl := one_lt_lam hn
  have hl0 := one_pos.trans hl
  have hA := gapSup_lam hn
  rw [W_of_one_lt hn]
  refine le_antisymm (errSup_le fun R z hR => ?_) ?_
  · rw [abs_le]
    have h1 := le_gapSup hn0 hl0 hR z
    have h2 := undershoot_le hn hl (lam_lt_self hn).le (fun z => by
      have := le_delta hn.le z
      have := delta_lt_W hn
      rw [W_of_one_lt hn] at this
      linarith) z hR
    constructor <;> linarith
  · rw [← hA]
    refine csSup_le (gapSet_nonempty _ _) ?_
    rintro d ⟨R, z, hR, rfl⟩
    exact (le_abs_self _).trans (le_errSup n _ hR z)

theorem W_lt_errSup {n l : ℝ} (hn : 1 < n) (h : l ≠ lam n) : W n < errSup n l := by
  have hn0 : 0 < n := by linarith
  have hl := one_lt_lam hn
  have hl0 := one_pos.trans hl
  rcases lt_or_gt_of_ne h with h | h
  · obtain ⟨z, R, hR, hz⟩ := exists_gapSup_eq hn hl (by
      rw [gapSup_lam hn, ← W_of_one_lt hn]; exact delta_lt_W hn)
    rw [gapSup_lam hn, ← W_of_one_lt hn] at hz
    refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (le_errSup n l hR z))
    have h1 : l * R / n < lam n * R / n := by gcongr
    have h2 := P_strictMono_right (z / Real.sqrt n) h1
    rw [← hz, gap]; linarith
  · have h1 : 1 - 1 / lam n < 1 - 1 / l := one_sub_inv_strictMonoOn hl0 (hl0.trans h : (0 : ℝ) < l) h
    rw [W_of_one_lt hn]
    obtain ⟨z, R, hR, hz⟩ := exists_undershoot (n := n) (l := l) hn0 (hl0.trans h) (sub_pos.2 h1)
    have h2 := (neg_abs_le _).trans' (neg_le_neg (le_errSup n l hR z))
    linarith

/-! ## Duality and composition -/

theorem errSup_inv {x l : ℝ} (hx : 0 < x) (hl : 0 < l) : errSup (1 / x) (1 / l) = errSup x l := by
  have key : ∀ x l : ℝ, 0 < x → 0 < l → errSup (1 / x) (1 / l) ≤ errSup x l := by
    intro x l hx hl
    refine errSup_le fun R z hR => ?_
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    have h := le_errSup x l (R := R / l * x) (by positivity) (z * Real.sqrt x)
    have e1 : z * Real.sqrt x / Real.sqrt x = z := by field_simp
    have e2 : l * (R / l * x) / x = R := by field_simp
    have e3 : z / Real.sqrt (1 / x) = z * Real.sqrt x := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp
    have e4 : 1 / l * R / (1 / x) = R / l * x := by field_simp
    rw [e1, e2, abs_sub_comm] at h
    rwa [e3, e4]
  refine le_antisymm (key x l hx hl) ?_
  have := key (1 / x) (1 / l) (by positivity) (by positivity)
  rwa [one_div_one_div, one_div_one_div] at this

theorem errSup_mul_le {x l x' l' : ℝ} (hx : 0 < x) (hl : 0 < l) (hx' : 0 < x') :
    errSup (x * x') (l * l') ≤ errSup x l + errSup x' l' := by
  refine errSup_le fun R z hR => ?_
  have h1 := le_errSup x l hR z
  have h2 := le_errSup x' l' (R := l * R / x) (by positivity) (z / Real.sqrt x)
  have e1 : z / Real.sqrt x / Real.sqrt x' = z / Real.sqrt (x * x') := by
    rw [Real.sqrt_mul hx.le, div_div]
  have e2 : l' * (l * R / x) / x' = l * l' * R / (x * x') := by field_simp
  rw [e1, e2] at h2
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-! ## The minimiser for every `x > 0` -/

open Classical in
/-- The minimiser: `λ_x` for `x > 1`, `1` for `x = 1`, and `1/λ_{1/x}` for `0 < x < 1`. -/
noncomputable def best (x : ℝ) : ℝ := if x = 1 then 1 else if 1 < x then lam x else 1 / lam (1 / x)

theorem best_of_one_lt {x : ℝ} (hx : 1 < x) : best x = lam x := by
  rw [best, ite_eq_right hx.ne', ite_eq_left hx]

theorem best_of_lt_one {x : ℝ} (hx : x < 1) : best x = 1 / lam (1 / x) := by
  rw [best, ite_eq_right hx.ne, ite_eq_right (not_lt.2 hx.le)]

theorem one_lt_one_div' {x : ℝ} (hx : 0 < x) (h : x < 1) : 1 < 1 / x := (one_lt_div hx).2 h

theorem best_pos {x : ℝ} (hx : 0 < x) : 0 < best x := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · rw [best_of_lt_one h]
    exact one_div_pos.2 (one_pos.trans (one_lt_lam (one_lt_one_div' hx h)))
  · rw [best, ite_eq_left rfl]; exact one_pos
  · rw [best_of_one_lt h]; exact one_pos.trans (one_lt_lam h)

theorem W_one : W 1 = 0 := by rw [W, ite_eq_left rfl]

theorem W_inv {x : ℝ} (hx : 0 < x) : W (1 / x) = W x := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · rw [W_of_one_lt (one_lt_one_div' hx h), W, ite_eq_right h.ne, ite_eq_right (not_lt.2 h.le)]
  · rw [one_div_one]
  · have h1 : 1 / x < 1 := (div_lt_one hx).2 h
    rw [W, ite_eq_right h1.ne, ite_eq_right (not_lt.2 h1.le), one_div_one_div, W_of_one_lt h]

theorem errSup_one_one : errSup 1 1 = 0 := by
  refine le_antisymm (errSup_le fun R z hR => ?_) (errSup_nonneg 1 1)
  simp

theorem errSup_one_pos {l : ℝ} (hl : l ≠ 1) : 0 < errSup 1 l := by
  refine lt_of_lt_of_le ?_ (le_errSup 1 l one_pos 0)
  rw [abs_pos, sub_ne_zero]
  intro h
  rw [zero_div] at h
  have := (P_strictMono_right 0).injective h
  exact hl (by linarith)

theorem errSup_best {x : ℝ} (hx : 0 < x) : errSup x (best x) = W x := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · have h1 := one_lt_one_div' hx h
    have h2 := errSup_inv (x := 1 / x) (l := lam (1 / x)) (by positivity) (one_pos.trans (one_lt_lam h1))
    rw [one_div_one_div] at h2
    rw [best_of_lt_one h, h2, errSup_lam h1, W_inv hx]
  · rw [best, ite_eq_left rfl, errSup_one_one, W_one]
  · rw [best_of_one_lt h, errSup_lam h]

theorem W_lt_errSup_of_pos {x l : ℝ} (hx : 0 < x) (hl : 0 < l) (h : l ≠ best x) : W x < errSup x l := by
  rcases lt_trichotomy x 1 with h1 | rfl | h1
  · have h2 := one_lt_one_div' hx h1
    rw [best_of_lt_one h1] at h
    rw [← errSup_inv hx hl, ← W_inv hx]
    refine W_lt_errSup h2 fun h3 => h ?_
    rw [← h3, one_div_one_div]
  · rw [best, ite_eq_left rfl] at h
    rw [W_one]; exact errSup_one_pos h
  · rw [best_of_one_lt h1] at h
    exact W_lt_errSup h1 h

theorem W_le_errSup {x l : ℝ} (hx : 0 < x) (hl : 0 < l) : W x ≤ errSup x l := by
  by_cases h : l = best x
  · rw [h, errSup_best hx]
  · exact (W_lt_errSup_of_pos hx hl h).le

theorem W_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ W x := by rw [← errSup_best hx]; exact errSup_nonneg _ _

/-- Subadditivity of `W`. -/
theorem W_mul_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : W (x * y) ≤ W x + W y := by
  have h := errSup_mul_le (l' := best y) hx (best_pos hx) hy
  rw [errSup_best hx, errSup_best hy] at h
  exact (W_le_errSup (mul_pos hx hy) (mul_pos (best_pos hx) (best_pos hy))).trans h

theorem W_le_abs {x : ℝ} (hx : 0 < x) : W x ≤ |x - 1| := by
  have key : ∀ n : ℝ, 1 < n → W n ≤ 1 - 1 / n := fun n hn => by
    rw [W_of_one_lt hn]
    exact (one_sub_inv_strictMonoOn (one_pos.trans (one_lt_lam hn)) (by linarith : (0 : ℝ) < n) (lam_lt_self hn)).le
  rcases lt_trichotomy x 1 with h | rfl | h
  · have := key _ (one_lt_one_div' hx h)
    rw [W_inv hx, one_div_one_div] at this
    rw [abs_of_neg (by linarith)]; linarith
  · simp [W_one]
  · have h1 := key x h
    have h2 : 1 - 1 / x ≤ x - 1 := by
      rw [one_sub_div hx.ne', div_le_iff₀ hx]; nlinarith
    rw [abs_of_pos (by linarith)]; linarith

theorem continuousOn_W : ContinuousOn W (Ioi 0) := by
  intro x (hx : 0 < x)
  refine ContinuousAt.continuousWithinAt ?_
  have key : ∀ y : ℝ, 0 < y → |W y - W x| ≤ max |y / x - 1| |x / y - 1| := fun y hy => by
    have h1 := W_mul_le (div_pos hy hx) hx
    have h2 := W_mul_le (div_pos hx hy) hy
    rw [div_mul_cancel₀ _ hx.ne'] at h1
    rw [div_mul_cancel₀ _ hy.ne'] at h2
    have h3 := W_le_abs (div_pos hy hx)
    have h4 := W_le_abs (div_pos hx hy)
    have h5 := le_max_left |y / x - 1| |x / y - 1|
    have h6 := le_max_right |y / x - 1| |x / y - 1|
    rw [abs_le]
    constructor <;> linarith
  have h1 : ContinuousAt (fun y => max |y / x - 1| |x / y - 1|) x :=
    ((((continuousAt_id.div_const x).sub_const 1).abs).max
      (((continuousAt_const.div continuousAt_id hx.ne').sub_const 1).abs))
  have h2 : Tendsto (fun y => max |y / x - 1| |x / y - 1|) (𝓝 x) (𝓝 0) := by
    have := h1.tendsto
    simpa [div_self hx.ne'] using this
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [Real.dist_eq]; exact key y hy

/-! ## Continuity of the supremum in `n` -/

theorem errSup_one_le {x : ℝ} (hx : 0 < x) : errSup x 1 ≤ 2 * |x - 1| := by
  have key : ∀ n : ℝ, 1 < n → errSup n 1 ≤ 2 * W n := fun n hn => by
    have hn0 : 0 < n := by linarith
    have hl := one_lt_lam hn
    refine errSup_le fun R z hR => ?_
    have h1 := le_errSup n (lam n) hR z
    rw [errSup_lam hn] at h1
    have h2 : 1 * R / n ≤ lam n * R / n := by gcongr
    have h3 := P_sub_le (z / Real.sqrt n) (by positivity : 0 < 1 * R / n) h2
    have h4 := P_mono_right (z / Real.sqrt n) (by positivity : 0 < 1 * R / n) h2
    have h5 : 1 * R / n / (lam n * R / n) = 1 / lam n := by field_simp
    rw [h5, ← W_of_one_lt hn] at h3
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  rcases lt_trichotomy x 1 with h | rfl | h
  · have h1 := key _ (one_lt_one_div' hx h)
    have h2 := errSup_inv hx one_pos
    rw [one_div_one] at h2
    rw [h2, W_inv hx] at h1
    linarith [W_le_abs hx]
  · simp [errSup_one_one]
  · linarith [key x h, W_le_abs hx]

theorem gapSup_sub_le {n n' l : ℝ} (hn : 0 < n) (hn' : 0 < n') (hl : 0 < l) :
    gapSup n' l ≤ gapSup n l + 2 * |n' / n - 1| := by
  refine csSup_le (gapSet_nonempty _ _) ?_
  rintro d ⟨R, z, hR, rfl⟩
  have h1 := le_gapSup hn hl hR z
  have h2 := (le_errSup (n' / n) 1 (R := l * R / n) (by positivity) (z / Real.sqrt n)).trans
    (errSup_one_le (div_pos hn' hn))
  have e1 : z / Real.sqrt n / Real.sqrt (n' / n) = z / Real.sqrt n' := by
    have := Real.sqrt_pos.2 hn
    rw [Real.sqrt_div hn'.le]; field_simp
  have e2 : 1 * (l * R / n) / (n' / n) = l * R / n' := by field_simp
  rw [e1, e2] at h2
  linarith [(abs_le.1 h2).2]

theorem continuousOn_gapSup_left {l : ℝ} (hl : 0 < l) : ContinuousOn (fun n => gapSup n l) (Ioi 0) := by
  intro x (hx : 0 < x)
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun y => 2 * max |y / x - 1| |x / y - 1|) x :=
    (((((continuousAt_id.div_const x).sub_const 1).abs).max
      (((continuousAt_const.div continuousAt_id hx.ne').sub_const 1).abs))).const_mul 2
  have h2 : Tendsto (fun y => 2 * max |y / x - 1| |x / y - 1|) (𝓝 x) (𝓝 0) := by
    have := h1.tendsto
    simpa [div_self hx.ne'] using this
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2
  filter_upwards [lt_mem_nhds hx] with y hy
  have h3 := gapSup_sub_le hx hy hl
  have h4 := gapSup_sub_le hy hx hl
  have h5 := le_max_left |y / x - 1| |x / y - 1|
  have h6 := le_max_right |y / x - 1| |x / y - 1|
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
