/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.RedChain

/-!
# Both models have exactly one solution

The chains in cumulative variables give solutions of the full model and of the reduced model. Uniqueness follows step
by step along each pathway from a differential inequality for the square of the difference. Hence the error `err` is
the supremum over time of `|A L t - M n t| / S0`. The file proves the statement `models_well_posed`.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

variable {k : Kin} {S0 : ℝ}

/-! ## The full model -/

/-- The intermediates of a pathway with `L` enzymes, from the cumulative variables. -/
noncomputable def fullS (A B : ℕ → ℝ → ℝ) (L i : ℕ) (t : ℝ) : ℝ := if i < L then A i t - B i t else A L t

/-- The amounts of bound enzyme, from the cumulative variables. -/
noncomputable def fullC (A B : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ := B (i - 1) t - A i t

theorem fullS_of_lt {A B : ℕ → ℝ → ℝ} {L i : ℕ} (h : i < L) : fullS A B L i = fun t => A i t - B i t := by
  funext t; rw [fullS, ite_eq_left h]

theorem fullS_self (A B : ℕ → ℝ → ℝ) (L : ℕ) : fullS A B L L = A L := by
  funext t; rw [fullS, ite_eq_right (lt_irrefl L)]

theorem FullChain.isFull {A B : ℕ → ℝ → ℝ} (h : FullChain k S0 A B) {L : ℕ} (hL : 1 ≤ L) :
    IsFull k L S0 (fullS A B L) (fullC A B) := by
  have hflux : ∀ i t, i < L → flux k (fullS A B L) (fullC A B) (i + 1) t =
      k.kon * (A i t - B i t) * (k.E - (B i t - A (i + 1) t)) - k.koff * (B i t - A (i + 1) t) := fun i t hi => by
    rw [flux, Nat.add_sub_cancel, fullS_of_lt hi, fullC, Nat.add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullS_of_lt hL]; dsimp only; rw [h.zero, h.initB, sub_zero]
  · intro i hi hiL
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rcases hiL.eq_or_lt with h1 | h1
    · rw [← h1, fullS_self, h.initA]
    · rw [fullS_of_lt h1]; dsimp only; rw [h.initA, h.initB, sub_zero]
  · intro i hi _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [fullC, Nat.add_sub_cancel, h.initA, h.initB, sub_zero]
  · intro t ht
    rw [hflux 0 t hL, fullS_of_lt hL]
    have h1 : HasDerivAt (A 0) 0 t := by
      have e : A 0 = fun _ => S0 := funext h.zero
      rw [e]; exact hasDerivAt_const t S0
    refine ((h1.sub (h.dB 0 t ht)).congr_deriv ?_).hasDerivWithinAt
    ring
  · intro i hi hiL t ht
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [hflux (j + 1) t hiL, fullS_of_lt hiL, fullC, Nat.add_sub_cancel]
    exact ((h.dA j t ht).sub (h.dB (j + 1) t ht)).hasDerivWithinAt
  · intro t ht
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hL
    rw [fullS_self, fullC, Nat.add_sub_cancel]
    exact (h.dA j t ht).hasDerivWithinAt
  · intro i hi hiL t ht
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [hflux j t hiL]
    have e : fullC A B (j + 1) = fun t => B j t - A (j + 1) t := by
      funext t; rw [fullC, Nat.add_sub_cancel]
    rw [e]
    exact ((h.dB j t ht).sub (h.dA j t ht)).hasDerivWithinAt

/-- One step of a pathway is determined by its inflow. -/
theorem step_unique {s c s' c' g : ℝ → ℝ} (hs0 : s 0 = s' 0) (hc0 : c 0 = c' 0)
    (hs : ∀ t, 0 ≤ t → HasDerivWithinAt s (g t - (k.kon * s t * (k.E - c t) - k.koff * c t)) (Ici 0) t)
    (hc : ∀ t, 0 ≤ t → HasDerivWithinAt c (k.kon * s t * (k.E - c t) - k.koff * c t - k.kcat * c t) (Ici 0) t)
    (hs' : ∀ t, 0 ≤ t → HasDerivWithinAt s' (g t - (k.kon * s' t * (k.E - c' t) - k.koff * c' t)) (Ici 0) t)
    (hc' : ∀ t, 0 ≤ t → HasDerivWithinAt c' (k.kon * s' t * (k.E - c' t) - k.koff * c' t - k.kcat * c' t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : s t = s' t ∧ c t = c' t := by
  have hsc : ContinuousOn (fun x => k.kon * s x + k.koff) (Icc 0 t) := fun x hx =>
    (((hs x hx.1).continuousWithinAt.const_mul k.kon).add continuousWithinAt_const).mono Icc_subset_Ici_self
  have hcc : ContinuousOn (fun x => k.kon * (k.E - c' x)) (Icc 0 t) := fun x hx =>
    ((continuousWithinAt_const.sub (hc' x hx.1).continuousWithinAt).const_mul k.kon).mono Icc_subset_Ici_self
  obtain ⟨R1, hR1⟩ := isCompact_Icc.exists_bound_of_continuousOn hsc
  obtain ⟨R2, hR2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcc
  set R := max R1 R2
  have hw := eq_zero_of_deriv_le (w := fun x => (s x - s' x) * (s x - s' x) + (c x - c' x) * (c x - c' x))
    (K := 4 * R) (T := t) (by simp only [hs0, hc0, sub_self, mul_zero, add_zero])
    (fun x hx => (((hs x hx).sub (hs' x hx)).mul ((hs x hx).sub (hs' x hx))).add
      (((hc x hx).sub (hc' x hx)).mul ((hc x hx).sub (hc' x hx))))
    (fun x _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (fun x hx => by
      have h1 := abs_le.1 ((hR1 x hx).trans (le_max_left R1 R2))
      have h2 := abs_le.1 ((hR2 x hx).trans (le_max_right R1 R2))
      set p := k.kon * s x + k.koff
      set q := k.kon * (k.E - c' x)
      set u := s x - s' x with hu
      set v := c x - c' x with hv
      have e : k.kon * s x * (k.E - c x) - k.koff * c x - (k.kon * s' x * (k.E - c' x) - k.koff * c' x) =
          q * u - p * v := by simp only [hu, hv, q, p]; ring
      have e1 : (g x - (k.kon * s x * (k.E - c x) - k.koff * c x) -
          (g x - (k.kon * s' x * (k.E - c' x) - k.koff * c' x))) = -(q * u - p * v) := by rw [← e]; ring
      have e2 : k.kon * s x * (k.E - c x) - k.koff * c x - k.kcat * c x -
          (k.kon * s' x * (k.E - c' x) - k.koff * c' x - k.kcat * c' x) = (q * u - p * v) - k.kcat * v := by
        rw [← e, hv]; ring
      simp only [Pi.sub_apply]
      rw [← hu, ← hv, e1, e2]
      have h3 := mul_nonneg k.kcat_pos.le (mul_self_nonneg v)
      have g1 : 0 ≤ (R + q) * (u - v) ^ 2 := mul_nonneg (by linarith [h2.1]) (sq_nonneg _)
      have g2 : 0 ≤ (R - q) * (u + v) ^ 2 := mul_nonneg (by linarith [h2.2]) (sq_nonneg _)
      have g3 : 0 ≤ (R + p) * (u - v) ^ 2 := mul_nonneg (by linarith [h1.1]) (sq_nonneg _)
      have g4 : 0 ≤ (R - p) * (u + v) ^ 2 := mul_nonneg (by linarith [h1.2]) (sq_nonneg _)
      have g5 : 0 ≤ (R + q) * u ^ 2 := mul_nonneg (by linarith [h2.1]) (sq_nonneg _)
      have g7 : 0 ≤ (R + p) * v ^ 2 := mul_nonneg (by linarith [h1.1]) (sq_nonneg _)
      linarith) (right_mem_Icc.2 ht)
  have h1 := mul_self_nonneg (s t - s' t)
  have h2 := mul_self_nonneg (c t - c' t)
  have h3 : (s t - s' t) * (s t - s' t) = 0 := by linarith
  have h4 : (c t - c' t) * (c t - c' t) = 0 := by linarith
  exact ⟨sub_eq_zero.1 (mul_self_eq_zero.1 h3), sub_eq_zero.1 (mul_self_eq_zero.1 h4)⟩

/-- Two functions with the same derivative and the same start agree. -/
theorem eq_of_same_deriv {u v d : ℝ → ℝ} (h0 : u 0 = v 0)
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (d t) (Ici 0) t) (hv : ∀ t, 0 ≤ t → HasDerivWithinAt v (d t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : u t = v t := by
  have hw := eq_zero_of_deriv_le (w := fun x => (u x - v x) * (u x - v x)) (K := 0) (T := t)
    (by simp only [h0, sub_self, mul_zero])
    (fun x hx => ((hu x hx).sub (hv x hx)).mul ((hu x hx).sub (hv x hx)))
    (fun x _ => mul_self_nonneg _) (fun x _ => by simp) (right_mem_Icc.2 ht)
  exact sub_eq_zero.1 (mul_self_eq_zero.1 hw)

theorem IsFull.unique {L : ℕ} {S C S' C' : ℕ → ℝ → ℝ} (h : IsFull k L S0 S C) (h' : IsFull k L S0 S' C')
    (hL : 1 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i, i ≤ L → S' i t = S i t) ∧ ∀ i, 1 ≤ i → i ≤ L → C' i t = C i t := by
  have key : ∀ i, i < L → ∀ t, 0 ≤ t → S' i t = S i t ∧ C' (i + 1) t = C (i + 1) t := by
    intro i
    induction i with
    | zero =>
      intro hi t ht
      refine step_unique (k := k) (g := fun _ => 0) (by rw [h.init0, h'.init0])
        (by rw [h.initC 1 le_rfl hL, h'.initC 1 le_rfl hL]) (fun x hx => ?_) (fun x hx => h'.dC 1 le_rfl hL x hx)
        (fun x hx => ?_) (fun x hx => h.dC 1 le_rfl hL x hx) ht
      · rw [zero_sub]; exact h'.dS0 x hx
      · rw [zero_sub]; exact h.dS0 x hx
    | succ i ih =>
      intro hi t ht
      have hi1 : 1 ≤ i + 1 := Nat.le_add_left 1 i
      have hi2 : 1 ≤ i + 1 + 1 := Nat.le_add_left 1 (i + 1)
      refine step_unique (k := k) (g := fun x => k.kcat * C (i + 1) x)
        ((h'.initS _ hi1 hi.le).trans (h.initS _ hi1 hi.le).symm)
        (by rw [h.initC _ hi2 hi, h'.initC _ hi2 hi]) (fun x hx => ?_) (fun x hx => h'.dC _ hi2 hi x hx)
        (fun x hx => h.dS _ hi1 hi x hx) (fun x hx => h.dC _ hi2 hi x hx) ht
      rw [← (ih (Nat.lt_of_succ_lt hi) x hx).2]
      exact h'.dS _ hi1 hi x hx
  have hC : ∀ i, 1 ≤ i → i ≤ L → ∀ t, 0 ≤ t → C' i t = C i t := fun i hi hiL t ht => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact (key j hiL t ht).2
  refine ⟨fun i hi => ?_, fun i hi hiL => hC i hi hiL t ht⟩
  rcases hi.eq_or_lt with rfl | hi
  · refine eq_of_same_deriv (d := fun x => k.kcat * C i x) (by rw [h.initS _ hL le_rfl, h'.initS _ hL le_rfl])
      (fun x hx => ?_) h.dSL ht
    rw [← hC i hL le_rfl x hx]
    exact h'.dSL x hx
  · exact (key i hi t ht).1

/-! ## The reduced model -/

/-- The variables of a reduced chain with `n` stages, from the cumulative variables. -/
noncomputable def redX (M : ℕ → ℝ → ℝ) (n i : ℕ) (t : ℝ) : ℝ := if i < n then M i t - M (i + 1) t else M n t

theorem redX_of_lt {M : ℕ → ℝ → ℝ} {n i : ℕ} (h : i < n) : redX M n i = fun t => M i t - M (i + 1) t := by
  funext t; rw [redX, ite_eq_left h]

theorem redX_self (M : ℕ → ℝ → ℝ) (n : ℕ) : redX M n n = M n := by
  funext t; rw [redX, ite_eq_right (lt_irrefl n)]

theorem RedChain.isRed {f : ℝ → ℝ} {M : ℕ → ℝ → ℝ} (h : RedChain f S0 M) {n : ℕ} (hn : 1 ≤ n) :
    IsRed f n S0 (redX M n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [redX_of_lt hn]; dsimp only; rw [h.zero, h.init, sub_zero]
  · intro i hi hin
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rcases hin.eq_or_lt with h1 | h1
    · rw [← h1, redX_self, h.init]
    · rw [redX_of_lt h1]; dsimp only; rw [h.init, h.init, sub_zero]
  · intro i hi t ht
    rcases hi.eq_or_lt with h1 | h1
    · rw [h1, redX_self]; exact h.nonneg n t ht
    · rw [redX_of_lt h1]; exact (h.diff_mem i ht).1
  · intro t ht
    rw [redX_of_lt hn]
    have h1 : HasDerivAt (M 0) 0 t := by
      have e : M 0 = fun _ => S0 := funext h.zero
      rw [e]; exact hasDerivAt_const t S0
    refine ((h1.sub (h.d 0 t ht)).congr_deriv ?_).hasDerivWithinAt
    rw [zero_sub]
  · intro i hi hin t ht
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [redX_of_lt hin, Nat.add_sub_cancel, redX_of_lt (Nat.lt_of_succ_lt hin)]
    exact ((h.d j t ht).sub (h.d (j + 1) t ht)).hasDerivWithinAt
  · intro t ht
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [redX_self, Nat.add_sub_cancel, redX_of_lt (Nat.lt_succ_self j)]
    exact (h.d j t ht).hasDerivWithinAt

theorem IsRed.unique {f : ℝ → ℝ} (hf : IsLaw f) {n : ℕ} {x x' : ℕ → ℝ → ℝ} (h : IsRed f n S0 x)
    (h' : IsRed f n S0 x') (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) : ∀ i, i ≤ n → x' i t = x i t := by
  have hstep : ∀ (u v g : ℝ → ℝ), u 0 = v 0 → (∀ s, 0 ≤ s → 0 ≤ u s) → (∀ s, 0 ≤ s → 0 ≤ v s) →
      (∀ s, 0 ≤ s → HasDerivWithinAt u (g s - f (u s)) (Ici 0) s) →
      (∀ s, 0 ≤ s → HasDerivWithinAt v (g s - f (v s)) (Ici 0) s) → ∀ t, 0 ≤ t → u t = v t := by
    intro u v g h0 hu0 hv0 hu hv t ht
    have hw := eq_zero_of_deriv_le (w := fun x => (u x - v x) * (u x - v x)) (K := 0) (T := t)
      (by simp only [h0, sub_self, mul_zero])
      (fun x hx => ((hu x hx).sub (hv x hx)).mul ((hu x hx).sub (hv x hx)))
      (fun x _ => mul_self_nonneg _) (fun x hx => by
        have hm := hf.strictMonoOn.monotoneOn
        have h1 : 0 ≤ (u x - v x) * (f (u x) - f (v x)) := by
          rcases le_total (u x) (v x) with h2 | h2
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h2) (sub_nonpos.2 (hm (hu0 x hx.1) (hv0 x hx.1) h2))
          · exact mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 (hm (hv0 x hx.1) (hu0 x hx.1) h2))
        simp only [Pi.sub_apply]
        linarith) (right_mem_Icc.2 ht)
    exact sub_eq_zero.1 (mul_self_eq_zero.1 hw)
  have key : ∀ i, i < n → ∀ t, 0 ≤ t → x' i t = x i t := by
    intro i
    induction i with
    | zero =>
      intro _ t ht
      refine hstep _ _ (fun _ => 0) (by rw [h.init0, h'.init0]) (h'.nonneg 0 (Nat.zero_le n)) (h.nonneg 0 (Nat.zero_le n))
        (fun s hs => ?_) (fun s hs => ?_) t ht
      · rw [zero_sub]; exact h'.d0 s hs
      · rw [zero_sub]; exact h.d0 s hs
    | succ i ih =>
      intro hi t ht
      have hi1 : 1 ≤ i + 1 := Nat.le_add_left 1 i
      refine hstep _ _ (fun s => f (x i s)) (by rw [h.init _ hi1 hi.le, h'.init _ hi1 hi.le]) (h'.nonneg _ hi.le)
        (h.nonneg _ hi.le) (fun s hs => ?_) (fun s hs => h.dx _ hi1 hi s hs) t ht
      rw [← ih (Nat.lt_of_succ_lt hi) s hs]
      exact h'.dx _ hi1 hi s hs
  intro i hi
  rcases hi.eq_or_lt with rfl | hi
  · refine eq_of_same_deriv (d := fun s => f (x (i - 1) s)) (by rw [h.init _ hn le_rfl, h'.init _ hn le_rfl])
      (fun s hs => ?_) h.dn ht
    rw [← key (i - 1) (Nat.sub_lt hn one_pos) s hs]
    exact h'.dn s hs
  · exact key i hi t ht

/-! ## The error -/

/-- The set of all values `|A L t - M n t| / S0`. -/
def errTimes (A M : ℕ → ℝ → ℝ) (S0 : ℝ) (L n : ℕ) : Set ℝ := {y | ∃ t : ℝ, 0 ≤ t ∧ y = |A L t - M n t| / S0}

theorem err_set_eq {A B M : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hf : IsLaw f) (hA : FullChain k S0 A B) (hM : RedChain f S0 M)
    {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) :
    {y | ∃ (S C x : ℕ → ℝ → ℝ) (t : ℝ), IsFull k L S0 S C ∧ IsRed f n S0 x ∧ 0 ≤ t ∧ y = |S L t - x n t| / S0} =
      errTimes A M S0 L n := by
  ext y
  constructor
  · rintro ⟨S, C, x, t, h1, h2, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [((hA.isFull hL).unique h1 hL ht).1 L le_rfl, (hM.isRed hn).unique hf h2 hn ht n le_rfl, fullS_self, redX_self]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, _, _, t, hA.isFull hL, hM.isRed hn, ht, by rw [fullS_self, redX_self]⟩

theorem err_eq {A B M : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hf : IsLaw f) (hA : FullChain k S0 A B) (hM : RedChain f S0 M)
    {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) : err k f L n S0 = sSup (errTimes A M S0 L n) := by
  rw [err, err_set_eq hf hA hM hL hn]

theorem errTimes_le {A B M : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hS0 : 0 < S0) (hA : FullChain k S0 A B) (hM : RedChain f S0 M)
    (L n : ℕ) : ∀ y ∈ errTimes A M S0 L n, y ≤ 1 := by
  rintro y ⟨t, ht, rfl⟩
  rw [div_le_one hS0, abs_le]
  constructor <;> linarith [hA.nonneg L t ht, hA.le_dose L ht, hM.nonneg n t ht, hM.le_dose n ht]

theorem errTimes_isLUB {A B M : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hf : IsLaw f) (hS0 : 0 < S0) (hA : FullChain k S0 A B)
    (hM : RedChain f S0 M) {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) : IsLUB (errTimes A M S0 L n) (err k f L n S0) := by
  rw [err_eq hf hA hM hL hn]
  exact isLUB_csSup ⟨_, 0, le_rfl, rfl⟩ ⟨1, errTimes_le hS0 hA hM L n⟩

/-- For `L, n ≥ 1`, a dose `S0 > 0` and a law `f` of the class `F`, the full model with `L` enzymes and the reduced
chain with `n` stages have solutions for all `t ≥ 0`, and each of them has only one. For these solutions `err` is
the least upper bound of `|S_L(t) - x_n(t)| / S0` over `t ≥ 0`, and it is at most `1`. -/
theorem models_well_posed (k : Kin) (S0 : ℝ) (hS0 : 0 < S0) (L : ℕ) (hL : 1 ≤ L) (f : ℝ → ℝ) (hf : IsLaw f)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ S C x : ℕ → ℝ → ℝ, IsFull k L S0 S C ∧ IsRed f n S0 x ∧
      (∀ S' C' : ℕ → ℝ → ℝ, IsFull k L S0 S' C' → ∀ t, 0 ≤ t →
        (∀ i, i ≤ L → S' i t = S i t) ∧ ∀ i, 1 ≤ i → i ≤ L → C' i t = C i t) ∧
      (∀ x' : ℕ → ℝ → ℝ, IsRed f n S0 x' → ∀ t, 0 ≤ t → ∀ i, i ≤ n → x' i t = x i t) ∧
      IsLUB {y | ∃ t : ℝ, 0 ≤ t ∧ y = |S L t - x n t| / S0} (err k f L n S0) ∧
      err k f L n S0 ≤ 1 := by
  obtain ⟨A, B, hA⟩ := exists_fullChain k hS0.le
  obtain ⟨M, hM⟩ := exists_redChain hf hS0.le
  have h1 := errTimes_isLUB hf hS0 hA hM hL hn
  refine ⟨fullS A B L, fullC A B, redX M n, hA.isFull hL, hM.isRed hn, fun S' C' h' t ht => (hA.isFull hL).unique h' hL ht,
    fun x' h' t ht => (hM.isRed hn).unique hf h' hn ht, ?_, h1.2 (errTimes_le hS0 hA hM L n)⟩
  rw [fullS_self, redX_self]
  exact h1

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
