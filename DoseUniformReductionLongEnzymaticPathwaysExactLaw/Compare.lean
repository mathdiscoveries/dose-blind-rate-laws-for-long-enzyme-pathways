/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.ConcaveLaw
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.FullChain
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.TqLaw

/-!
# Comparison

Part II of the written proof: comparison of the two models with functions that satisfy differential inequalities. The
induction step for the pathway rests on one lemma on two coupled linear differential inequalities with nonnegative
off-diagonal coefficients, which replaces the argument with a first contact time. The class `Obeys g S0 n Y` of
functions `Y` collects what the large-dose estimates use of either model.
-/

@[expose] public section

open Set Filter Topology

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-! ## A pair of coupled inequalities -/

/-- The induction step for the comparison with the pathway and for its dose monotonicity. -/
theorem coupled_nonneg {X U X' U' α β : ℝ → ℝ} {K κ : ℝ} (hκ : 0 ≤ κ) (hX0 : 0 ≤ X 0) (hU0 : 0 ≤ U 0)
    (dX : ∀ t, 0 ≤ t → HasDerivAt X (X' t) t) (dU : ∀ t, 0 ≤ t → HasDerivAt U (U' t) t)
    (hα : ∀ t, 0 ≤ t → 0 ≤ α t) (hβ : ∀ t, 0 ≤ t → 0 ≤ β t ∧ β t ≤ K)
    (hX : ∀ t, 0 ≤ t → -(α t * X t) + β t * U t ≤ X' t) (hU : ∀ t, 0 ≤ t → κ * (X t - U t) ≤ U' t)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ X t ∧ 0 ≤ U t := by
  have hd : ∀ (Y Y' : ℝ → ℝ), (∀ t, 0 ≤ t → HasDerivAt Y (Y' t) t) → ∀ s, 0 ≤ s →
      HasDerivAt (fun s => max 0 (-Y s) ^ 2) (2 * max 0 (-Y s) * -Y' s) s := fun Y Y' h s hs =>
    (hasDerivAt_posPart_sq (-Y s)).comp (h₂ := fun x : ℝ => max 0 x ^ 2) (h := fun s => -Y s) s (h s hs).fun_neg
  have hw := eq_zero_of_deriv_le (w := fun s => max 0 (-X s) ^ 2 + max 0 (-U s) ^ 2) (K := K + κ) (T := t)
    (by simp only [max_eq_left (neg_nonpos.2 hX0), max_eq_left (neg_nonpos.2 hU0)]; norm_num)
    (fun s hs => ((hd X X' dX s hs).fun_add (hd U U' dU s hs)).hasDerivWithinAt) (fun s _ => by positivity)
    (fun s hs => ?_) (right_mem_Icc.2 ht)
  · have h1 : max 0 (-X t) ^ 2 = 0 := by nlinarith [sq_nonneg (max 0 (-X t)), sq_nonneg (max 0 (-U t))]
    have h2 : max 0 (-U t) ^ 2 = 0 := by nlinarith [sq_nonneg (max 0 (-X t)), sq_nonneg (max 0 (-U t))]
    have h3 := le_max_right 0 (-X t)
    have h4 := le_max_right 0 (-U t)
    rw [pow_eq_zero_iff two_ne_zero] at h1 h2
    constructor <;> linarith
  · obtain ⟨hb0, hbK⟩ := hβ s hs.1
    have ha := hα s hs.1
    have g1 := hX s hs.1
    have g2 := hU s hs.1
    set x := max 0 (-X s) with hx
    set u := max 0 (-U s) with hu
    have hx0 : 0 ≤ x := le_max_left _ _
    have hu0 : 0 ≤ u := le_max_left _ _
    have ex : x * X s = -x ^ 2 := by
      rcases le_total 0 (-X s) with h | h
      · rw [hx, max_eq_right h]; ring
      · rw [hx, max_eq_left h]; ring
    have eu : u * U s = -u ^ 2 := by
      rcases le_total 0 (-U s) with h | h
      · rw [hu, max_eq_right h]; ring
      · rw [hu, max_eq_left h]; ring
    have hUu : -u ≤ U s := by linarith [le_max_right 0 (-U s)]
    have hXx : -x ≤ X s := by linarith [le_max_right 0 (-X s)]
    have m1 := mul_le_mul_of_nonneg_left g1 hx0
    have m2 := mul_le_mul_of_nonneg_left g2 hu0
    have m3 := mul_le_mul_of_nonneg_left hUu (mul_nonneg hx0 hb0)
    have m4 := mul_le_mul_of_nonneg_left hXx (mul_nonneg hu0 hκ)
    have m5 := mul_nonneg ha (sq_nonneg x)
    have m6 := mul_le_mul_of_nonneg_right hbK (add_nonneg (sq_nonneg x) (sq_nonneg u))
    have m7 : 2 * (x * u) ≤ x ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (x - u)]
    have m8 := mul_le_mul_of_nonneg_left m7 hb0
    have m9 := mul_le_mul_of_nonneg_left m7 hκ
    have m10 : x * (α s * X s) = -(α s * x ^ 2) := by linear_combination α s * ex
    have m11 : u * (κ * U s) = -(κ * u ^ 2) := by linear_combination κ * eu
    have m12 := mul_nonneg hκ (sq_nonneg u)
    have m13 := mul_nonneg hκ (sq_nonneg x)
    nlinarith

/-! ## The reduced chain -/

/-- Lemma 7(a) of the written proof, for any law that is nondecreasing on `[0, ∞)` and with inequalities that need not
be strict. -/
theorem RedChain.le_of_super {f : ℝ → ℝ} {S0 : ℝ} {M : ℕ → ℝ → ℝ} (h : RedChain f S0 M)
    (hf : MonotoneOn f (Ici 0)) {Z Z' : ℕ → ℝ → ℝ}
    (dZ : ∀ i t, 0 ≤ t → HasDerivAt (Z (i + 1)) (Z' i t) t) (h0 : ∀ t, 0 ≤ t → S0 ≤ Z 0 t) (hi : ∀ i, 0 ≤ Z (i + 1) 0)
    (hZ : ∀ i t, 0 ≤ t → f (Z i t - Z (i + 1) t) ≤ Z' i t) (n : ℕ) : ∀ t, 0 ≤ t → M n t ≤ Z n t := by
  induction n with
  | zero => intro t ht; rw [h.zero]; exact h0 t ht
  | succ n ih =>
    intro t ht
    refine sub_nonpos.1 (nonpos_of_deriv' (u := fun s => M (n + 1) s - Z (n + 1) s)
      (by rw [h.init]; linarith [hi n]) (fun s hs => (h.d n s hs).fun_sub (dZ n s hs)) (fun s hs hp => ?_) ht)
    have h1 := h.anti_succ n s hs
    have h2 := ih s hs
    have h3 := hf (mem_Ici.2 (sub_nonneg.2 h1)) (mem_Ici.2 (by linarith)) (by linarith :
      M n s - M (n + 1) s ≤ Z n s - Z (n + 1) s)
    linarith [hZ n s hs]

/-- Lemma 7(b) of the written proof, for any law that is nondecreasing on `[0, ∞)` and with inequalities that need not
be strict. -/
theorem RedChain.ge_of_sub {f : ℝ → ℝ} {S0 : ℝ} {M : ℕ → ℝ → ℝ} (h : RedChain f S0 M)
    (hf : MonotoneOn f (Ici 0)) {Z Z' : ℕ → ℝ → ℝ}
    (dZ : ∀ i t, 0 ≤ t → HasDerivAt (Z (i + 1)) (Z' i t) t) (h0 : ∀ t, 0 ≤ t → Z 0 t ≤ S0) (hi : ∀ i, Z (i + 1) 0 ≤ 0)
    (hu : ∀ i t, 0 ≤ t → Z (i + 1) t ≤ Z i t)
    (hZ : ∀ i t, 0 ≤ t → Z' i t ≤ f (Z i t - Z (i + 1) t)) (n : ℕ) : ∀ t, 0 ≤ t → Z n t ≤ M n t := by
  induction n with
  | zero => intro t ht; rw [h.zero]; exact h0 t ht
  | succ n ih =>
    intro t ht
    refine sub_nonpos.1 (nonpos_of_deriv' (u := fun s => Z (n + 1) s - M (n + 1) s)
      (by rw [h.init]; linarith [hi n]) (fun s hs => (dZ n s hs).fun_sub (h.d n s hs)) (fun s hs hp => ?_) ht)
    have h1 := hu n s hs
    have h2 := ih s hs
    have h3 := hf (mem_Ici.2 (sub_nonneg.2 h1)) (mem_Ici.2 (by linarith)) (by linarith :
      Z n s - Z (n + 1) s ≤ M n s - M (n + 1) s)
    linarith [hZ n s hs]

/-! ## The pathway -/

namespace FullChain

variable {k : Kin} {S0 : ℝ} {A B : ℕ → ℝ → ℝ}

/-- Lemma 8(a) of the written proof in a simpler form: the complex of a test function is the quasi-steady-state value
`k.bind (Z i t - Z (i + 1) t)`, which is admissible when the derivatives of the test functions decrease in `i`. -/
theorem le_of_super (h : FullChain k S0 A B) {Z Z' : ℕ → ℝ → ℝ} (dZ : ∀ i t, 0 ≤ t → HasDerivAt (Z i) (Z' i t) t)
    (h0 : ∀ t, 0 ≤ t → S0 ≤ Z 0 t) (hi : ∀ i, 0 ≤ Z i 0) (hu : ∀ i t, 0 ≤ t → Z (i + 1) t ≤ Z i t)
    (hu' : ∀ i t, 0 ≤ t → Z' (i + 1) t ≤ Z' i t)
    (hZ : ∀ i t, 0 ≤ t → k.fTQ (Z i t - Z (i + 1) t) ≤ Z' (i + 1) t) (n : ℕ) : ∀ t, 0 ≤ t → A n t ≤ Z n t := by
  have hkon := k.kon_pos.le
  have hkcat := k.kcat_pos
  induction n with
  | zero => intro t ht; rw [h.zero]; exact h0 t ht
  | succ n ih =>
    intro t ht
    have key := coupled_nonneg (X := fun s => Z (n + 1) s + k.bind (Z n s - Z (n + 1) s) - B n s)
      (U := fun s => Z (n + 1) s - A (n + 1) s) (K := k.kon * S0 + k.koff) (κ := k.kcat)
      (α := fun s => k.kon * (k.E - k.bind (Z n s - Z (n + 1) s)) + k.kon * (A n s - B n s) + k.koff)
      (β := fun s => k.kon * (A n s - B n s) + k.koff) hkcat.le
      (by
        rw [h.initB, sub_zero]
        exact add_nonneg (hi _) (k.bind_nonneg (sub_nonneg.2 (hu n 0 le_rfl))))
      (by rw [h.initA, sub_zero]; exact hi _)
      (fun s hs => ((dZ (n + 1) s hs).fun_add ((k.hasDerivAt_bind _).comp s ((dZ n s hs).fun_sub (dZ (n + 1) s hs)))).fun_sub
        (h.dB n s hs))
      (fun s hs => (dZ (n + 1) s hs).fun_sub (h.dA n s hs)) (fun s hs => ?_) (fun s hs => ⟨?_, ?_⟩) (fun s hs => ?_)
      (fun s hs => ?_) ht
    · linarith [key.2]
    · have h1 := mul_nonneg hkon (sub_nonneg.2 (k.bind_lt (Z n s - Z (n + 1) s)).le)
      have h2 := mul_nonneg hkon (sub_nonneg.2 (h.B_le_A n s hs))
      linarith [k.koff_nonneg]
    · linarith [mul_nonneg hkon (sub_nonneg.2 (h.B_le_A n s hs)), k.koff_nonneg]
    · have := mul_le_mul_of_nonneg_left (by linarith [h.le_dose n hs, h.A_le_B n s hs, h.nonneg (n + 1) s hs] :
        A n s - B n s ≤ S0) hkon
      linarith
    · have h1 := hZ n s hs
      rw [← k.flux_bind] at h1
      have h2 : 0 ≤ k.dTQ (Z n s - Z (n + 1) s) / k.kcat * (Z' n s - Z' (n + 1) s) :=
        mul_nonneg (div_pos (k.dTQ_pos _) hkcat).le (sub_nonneg.2 (hu' n s hs))
      have h3 := mul_nonneg (mul_nonneg hkon (sub_nonneg.2 (ih s hs)))
        (sub_nonneg.2 (k.bind_lt (Z n s - Z (n + 1) s)).le)
      generalize k.bind (Z n s - Z (n + 1) s) = C at *
      nlinarith
    · have h1 := hZ n s hs
      rw [← k.kcat_mul_bind] at h1
      linarith

/-- Lemma 8(b) of the written proof in the same simpler form, for test functions whose derivatives increase in `i`. -/
theorem ge_of_sub (h : FullChain k S0 A B) {Z Z' : ℕ → ℝ → ℝ} (dZ : ∀ i t, 0 ≤ t → HasDerivAt (Z i) (Z' i t) t)
    (h0 : ∀ t, 0 ≤ t → Z 0 t ≤ S0) (hi : ∀ i, Z i 0 ≤ 0) (hu : ∀ i t, 0 ≤ t → Z (i + 1) t ≤ Z i t)
    (hu' : ∀ i t, 0 ≤ t → Z' i t ≤ Z' (i + 1) t)
    (hZ : ∀ i t, 0 ≤ t → Z' (i + 1) t ≤ k.fTQ (Z i t - Z (i + 1) t)) (n : ℕ) : ∀ t, 0 ≤ t → Z n t ≤ A n t := by
  have hkon := k.kon_pos.le
  have hkcat := k.kcat_pos
  induction n with
  | zero => intro t ht; rw [h.zero]; exact h0 t ht
  | succ n ih =>
    intro t ht
    have key := coupled_nonneg (X := fun s => B n s - (Z (n + 1) s + k.bind (Z n s - Z (n + 1) s)))
      (U := fun s => A (n + 1) s - Z (n + 1) s) (K := k.kon * S0 + k.koff) (κ := k.kcat)
      (α := fun s => k.kon * (k.E - k.bind (Z n s - Z (n + 1) s)) + k.kon * (A n s - B n s) + k.koff)
      (β := fun s => k.kon * (A n s - B n s) + k.koff) hkcat.le
      (by
        rw [h.initB]
        linarith [k.bind_le (sub_nonneg.2 (hu n 0 le_rfl)), hi n])
      (by rw [h.initA]; linarith [hi (n + 1)])
      (fun s hs => (h.dB n s hs).fun_sub
        ((dZ (n + 1) s hs).fun_add ((k.hasDerivAt_bind _).comp s ((dZ n s hs).fun_sub (dZ (n + 1) s hs)))))
      (fun s hs => (h.dA n s hs).fun_sub (dZ (n + 1) s hs)) (fun s hs => ?_) (fun s hs => ⟨?_, ?_⟩) (fun s hs => ?_)
      (fun s hs => ?_) ht
    · linarith [key.2]
    · have h1 := mul_nonneg hkon (sub_nonneg.2 (k.bind_lt (Z n s - Z (n + 1) s)).le)
      have h2 := mul_nonneg hkon (sub_nonneg.2 (h.B_le_A n s hs))
      linarith [k.koff_nonneg]
    · linarith [mul_nonneg hkon (sub_nonneg.2 (h.B_le_A n s hs)), k.koff_nonneg]
    · have := mul_le_mul_of_nonneg_left (by linarith [h.le_dose n hs, h.A_le_B n s hs, h.nonneg (n + 1) s hs] :
        A n s - B n s ≤ S0) hkon
      linarith
    · have h1 := hZ n s hs
      rw [← k.flux_bind] at h1
      have h2 : k.dTQ (Z n s - Z (n + 1) s) / k.kcat * (Z' n s - Z' (n + 1) s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_pos (k.dTQ_pos _) hkcat).le (sub_nonpos.2 (hu' n s hs))
      have h3 := mul_nonneg (mul_nonneg hkon (sub_nonneg.2 (ih s hs)))
        (sub_nonneg.2 (k.bind_lt (Z n s - Z (n + 1) s)).le)
      generalize k.bind (Z n s - Z (n + 1) s) = C at *
      nlinarith
    · have h1 := hZ n s hs
      rw [← k.kcat_mul_bind] at h1
      linarith

end FullChain

/-! ## Dose monotonicity of the pathway -/

/-- The system (2.2) of the written proof in units of the dose. The parameter `s ≥ 0` is the dose, and `s = 0` is the
linear system. -/
structure NormChain (k : Kin) (s : ℝ) (p q : ℕ → ℝ → ℝ) : Prop where
  zero : ∀ t, p 0 t = 1
  initp : ∀ L, p (L + 1) 0 = 0
  initq : ∀ L, q L 0 = 0
  dp : ∀ L t, 0 ≤ t → HasDerivAt (p (L + 1)) (k.kcat * (q L t - p (L + 1) t)) t
  dq : ∀ L t, 0 ≤ t → HasDerivAt (q L) (k.kon * (p L t - q L t) * (k.E - s * (q L t - p (L + 1) t)) -
    k.koff * (q L t - p (L + 1) t)) t
  nonneg : ∀ L t, 0 ≤ t → 0 ≤ p L t
  p_le_q : ∀ L t, 0 ≤ t → p (L + 1) t ≤ q L t
  q_le_p : ∀ L t, 0 ≤ t → q L t ≤ p L t
  C_le : ∀ L t, 0 ≤ t → s * (q L t - p (L + 1) t) ≤ k.E

theorem NormChain.le_one {k : Kin} {s : ℝ} {p q : ℕ → ℝ → ℝ} (h : NormChain k s p q) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    p L t ≤ 1 := by
  induction L with
  | zero => rw [h.zero]
  | succ L ih => exact (h.p_le_q L t ht).trans ((h.q_le_p L t ht).trans ih)

theorem FullChain.norm {k : Kin} {S0 : ℝ} {A B : ℕ → ℝ → ℝ} (h : FullChain k S0 A B) (hS0 : 0 < S0) :
    NormChain k S0 (fun L t => A L t / S0) (fun L t => B L t / S0) where
  zero := fun t => by rw [h.zero, div_self hS0.ne']
  initp := fun L => by rw [h.initA, zero_div]
  initq := fun L => by rw [h.initB, zero_div]
  dp := fun L t ht => ((h.dA L t ht).div_const S0).congr_deriv (by ring)
  dq := fun L t ht => ((h.dB L t ht).div_const S0).congr_deriv (by field_simp)
  nonneg := fun L t ht => div_nonneg (h.nonneg L t ht) hS0.le
  p_le_q := fun L t ht => div_le_div_of_nonneg_right (h.A_le_B L t ht) hS0.le
  q_le_p := fun L t ht => div_le_div_of_nonneg_right (h.B_le_A L t ht) hS0.le
  C_le := fun L t ht => by rw [← sub_div, mul_div_cancel₀ _ hS0.ne']; exact h.C_le L t ht

/-- In units of the dose, the products of the pathway do not increase with the dose. The linear system is the case
`s = 0`. This serves the limit that is uniform over bounded doses. -/
theorem NormChain.anti {k : Kin} {s s' : ℝ} {p q p' q' : ℕ → ℝ → ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (h : NormChain k s p q)
    (h' : NormChain k s' p' q') (n : ℕ) : ∀ t, 0 ≤ t → p' n t ≤ p n t := by
  have hkon := k.kon_pos.le
  have hoff := k.koff_nonneg
  induction n with
  | zero => intro t _; rw [h.zero, h'.zero]
  | succ n ih =>
    intro t ht
    have key := coupled_nonneg (X := fun r => q n r - q' n r) (U := fun r => p (n + 1) r - p' (n + 1) r)
      (K := k.kon * s + k.koff) (κ := k.kcat)
      (α := fun r => k.kon * (k.E - s * (q' n r - p' (n + 1) r)) + k.kon * s * (p n r - q n r) + k.koff)
      (β := fun r => k.kon * s * (p n r - q n r) + k.koff) k.kcat_pos.le
      (by rw [h.initq, h'.initq, sub_zero]) (by rw [h.initp, h'.initp, sub_zero])
      (fun r hr => (h.dq n r hr).fun_sub (h'.dq n r hr)) (fun r hr => (h.dp n r hr).fun_sub (h'.dp n r hr))
      (fun r hr => ?_) (fun r hr => ⟨?_, ?_⟩) (fun r hr => ?_) (fun r hr => ?_) ht
    · linarith [key.2]
    · have h1 := mul_le_mul_of_nonneg_right hss (sub_nonneg.2 (h'.p_le_q n r hr))
      have h2 := mul_nonneg hkon (by linarith [h'.C_le n r hr] : 0 ≤ k.E - s * (q' n r - p' (n + 1) r))
      have h3 := mul_nonneg (mul_nonneg hkon hs) (sub_nonneg.2 (h.q_le_p n r hr))
      linarith
    · have h3 := mul_nonneg (mul_nonneg hkon hs) (sub_nonneg.2 (h.q_le_p n r hr))
      linarith
    · have := mul_le_mul_of_nonneg_left (by linarith [h.le_one n hr, h.p_le_q n r hr, h.nonneg (n + 1) r hr] :
        p n r - q n r ≤ 1) (mul_nonneg hkon hs)
      linarith
    · have h1 := mul_le_mul_of_nonneg_right hss (sub_nonneg.2 (h'.p_le_q n r hr))
      have h2 := mul_nonneg (mul_nonneg hkon (sub_nonneg.2 (ih r hr)))
        (by linarith [h'.C_le n r hr] : 0 ≤ k.E - s * (q' n r - p' (n + 1) r))
      have h3 := mul_nonneg (mul_nonneg hkon (sub_nonneg.2 (h'.q_le_p n r hr))) (sub_nonneg.2 h1)
      linarith
    · linarith

/-! ## What the large-dose estimates use of a model -/

/-- Common bounds for the product `Y` after `n` stages at the dose `S0`, for a model that is governed by the law `g`.
For `t ≥ 0`, `Y` lies in `[0, S0]`, below every upper test function `Z n` and above every lower test function `Z n`.
The differences `Z i - Z (i + 1)` of the test functions are nonnegative. The derivatives of upper test functions
decrease in the index `i` and those of lower test functions increase. The conditions are for infinitely many stages
and all `t ≥ 0`. -/
structure Obeys (g : ℝ → ℝ) (S0 : ℝ) (n : ℕ) (Y : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ t → 0 ≤ Y t
  le_dose : ∀ t, 0 ≤ t → Y t ≤ S0
  super : ∀ Z Z' : ℕ → ℝ → ℝ, (∀ i t, 0 ≤ t → HasDerivAt (Z i) (Z' i t) t) → (∀ t, 0 ≤ t → S0 ≤ Z 0 t) →
    (∀ i, 0 ≤ Z i 0) → (∀ i t, 0 ≤ t → Z (i + 1) t ≤ Z i t) → (∀ i t, 0 ≤ t → Z' (i + 1) t ≤ Z' i t) →
    (∀ i t, 0 ≤ t → g (Z i t - Z (i + 1) t) ≤ Z' (i + 1) t) → ∀ t, 0 ≤ t → Y t ≤ Z n t
  sub : ∀ Z Z' : ℕ → ℝ → ℝ, (∀ i t, 0 ≤ t → HasDerivAt (Z i) (Z' i t) t) → (∀ t, 0 ≤ t → Z 0 t ≤ S0) →
    (∀ i, Z i 0 ≤ 0) → (∀ i t, 0 ≤ t → Z (i + 1) t ≤ Z i t) → (∀ i t, 0 ≤ t → Z' i t ≤ Z' (i + 1) t) →
    (∀ i t, 0 ≤ t → Z' (i + 1) t ≤ g (Z i t - Z (i + 1) t)) → ∀ t, 0 ≤ t → Z n t ≤ Y t

theorem FullChain.obeys {k : Kin} {S0 : ℝ} {A B : ℕ → ℝ → ℝ} (h : FullChain k S0 A B) (n : ℕ) :
    Obeys k.fTQ S0 n (A n) where
  nonneg := h.nonneg n
  le_dose := fun _ ht => h.le_dose n ht
  super := fun _ _ dZ h0 hi hu hu' hZ => h.le_of_super dZ h0 hi hu hu' hZ n
  sub := fun _ _ dZ h0 hi hu hu' hZ => h.ge_of_sub dZ h0 hi hu hu' hZ n

theorem RedChain.obeys {f : ℝ → ℝ} (hf : IsLaw f) {S0 : ℝ} {M : ℕ → ℝ → ℝ} (h : RedChain f S0 M) (n : ℕ) :
    Obeys f S0 n (M n) where
  nonneg := h.nonneg n
  le_dose := fun _ ht => h.le_dose n ht
  super := fun _ Z' dZ h0 hi _ _ hZ => h.le_of_super hf.strictMonoOn.monotoneOn
    (Z' := fun i => Z' (i + 1)) (fun i => dZ (i + 1)) h0 (fun i => hi (i + 1)) hZ n
  sub := fun _ Z' dZ h0 hi hu _ hZ => h.ge_of_sub hf.strictMonoOn.monotoneOn
    (Z' := fun i => Z' (i + 1)) (fun i => dZ (i + 1)) h0 (fun i => hi (i + 1)) hu hZ n

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
