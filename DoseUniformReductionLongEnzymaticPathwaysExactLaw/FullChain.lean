/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Defs
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Ode
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# The full model in cumulative variables

`A L` is the product of a pathway with `L` enzymes and `B L` is that amount for `L + 1` enzymes plus the bound enzyme
of the last step. These variables solve one infinite system for all pathway lengths. The file constructs a solution,
with its bounds and with a bound on the tail in `L`.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- The infinite system for the full model, with dose `S0`, for times `t ≥ 0`, together with the order of its
variables. The amount of bound enzyme in step `L + 1` is `B L - A (L + 1)`, and the intermediate `S_L` is `A L - B L`.
-/
structure FullChain (k : Kin) (S0 : ℝ) (A B : ℕ → ℝ → ℝ) : Prop where
  zero : ∀ t, A 0 t = S0
  initA : ∀ L, A (L + 1) 0 = 0
  initB : ∀ L, B L 0 = 0
  dA : ∀ L t, 0 ≤ t → HasDerivAt (A (L + 1)) (k.kcat * (B L t - A (L + 1) t)) t
  dB : ∀ L t, 0 ≤ t → HasDerivAt (B L) (k.kon * (A L t - B L t) * (k.E - (B L t - A (L + 1) t)) -
    k.koff * (B L t - A (L + 1) t)) t
  nonneg : ∀ L t, 0 ≤ t → 0 ≤ A L t
  A_le_B : ∀ L t, 0 ≤ t → A (L + 1) t ≤ B L t
  B_le_A : ∀ L t, 0 ≤ t → B L t ≤ A L t
  C_le : ∀ L t, 0 ≤ t → B L t - A (L + 1) t ≤ k.E

/-- What a function must satisfy to drive the next step of a chain. -/
def IsDrive (S0 : ℝ) (a : ℝ → ℝ) : Prop :=
  Continuous a ∧ ∃ a' : ℝ → ℝ, ∀ t, 0 ≤ t → HasDerivAt a (a' t) t ∧ 0 ≤ a' t ∧ 0 ≤ a t ∧ a t ≤ S0

theorem isDrive_const {S0 : ℝ} (h : 0 ≤ S0) : IsDrive S0 fun _ => S0 :=
  ⟨continuous_const, fun _ => 0, fun t _ => ⟨hasDerivAt_const t S0, le_rfl, h, le_rfl⟩⟩

/-- The vector field of one step, with its arguments clamped. -/
noncomputable def stepField (k : Kin) (S0 : ℝ) (a : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (k.kcat * clamp k.E (x.2 - x.1),
    k.kon * clamp S0 (a t - x.2) * (k.E - clamp k.E (x.2 - x.1)) - k.koff * clamp k.E (x.2 - x.1))

theorem exists_step (k : Kin) {S0 : ℝ} (hS0 : 0 ≤ S0) {a : ℝ → ℝ} (ha : IsDrive S0 a) :
    ∃ A B : ℝ → ℝ, IsDrive S0 A ∧ A 0 = 0 ∧ B 0 = 0 ∧ ∀ t, 0 ≤ t →
      HasDerivAt A (k.kcat * (B t - A t)) t ∧
      HasDerivAt B (k.kon * (a t - B t) * (k.E - (B t - A t)) - k.koff * (B t - A t)) t ∧
      A t ≤ B t ∧ B t ≤ a t ∧ B t - A t ≤ k.E := by
  obtain ⟨hac, a', ha'⟩ := ha
  have hkc := k.kcat_pos.le
  have hkon := k.kon_pos.le
  have hE := k.E_pos.le
  have hoff := k.koff_nonneg
  have hcE : ∀ x, 0 ≤ clamp k.E x ∧ clamp k.E x ≤ k.E := fun x => ⟨clamp_nonneg _ _, clamp_le hE x⟩
  have hcS : ∀ x, 0 ≤ clamp S0 x ∧ clamp S0 x ≤ S0 := fun x => ⟨clamp_nonneg _ _, clamp_le hS0 x⟩
  set K : ℝ := 2 * k.kcat + (k.kon * k.E + 2 * k.kon * S0 + 2 * k.koff) with hKd
  have hK0 : 0 ≤ K := by positivity
  have hLip : ∀ t, LipschitzWith ⟨K, hK0⟩ (stepField k S0 a t) := fun t => by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Prod.dist_eq (x := stepField k S0 a t x)]
    set d := dist x y with hd
    have hd0 : 0 ≤ d := dist_nonneg
    have h1 : |x.1 - y.1| ≤ d := by rw [hd, Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have h2 : |x.2 - y.2| ≤ d := by rw [hd, Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    set c := clamp k.E (x.2 - x.1)
    set c' := clamp k.E (y.2 - y.1)
    set s := clamp S0 (a t - x.2)
    set s' := clamp S0 (a t - y.2)
    have h3 : |c - c'| ≤ 2 * d := by
      refine (abs_clamp_sub_le _ _ _).trans ?_
      have e : x.2 - x.1 - (y.2 - y.1) = (x.2 - y.2) - (x.1 - y.1) := by ring
      rw [e]; exact (abs_sub _ _).trans (by linarith)
    have h4 : |s - s'| ≤ d := by
      refine (abs_clamp_sub_le _ _ _).trans ?_
      have e : a t - x.2 - (a t - y.2) = -(x.2 - y.2) := by ring
      rw [e, abs_neg]; exact h2
    have hs' := hcS (a t - y.2)
    have hc := hcE (x.2 - x.1)
    refine max_le ?_ ?_
    · change |k.kcat * c - k.kcat * c'| ≤ K * d
      rw [← mul_sub, abs_mul, abs_of_nonneg hkc]
      have h5 := mul_le_mul_of_nonneg_left h3 hkc
      have h6 : 0 ≤ (k.kon * k.E + 2 * k.kon * S0 + 2 * k.koff) * d := by positivity
      rw [hKd]; linarith
    · change |k.kon * s * (k.E - c) - k.koff * c - (k.kon * s' * (k.E - c') - k.koff * c')| ≤ K * d
      have e : k.kon * s * (k.E - c) - k.koff * c - (k.kon * s' * (k.E - c') - k.koff * c') =
          k.kon * (k.E - c) * (s - s') - (k.kon * s' + k.koff) * (c - c') := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have g1 : 0 ≤ k.kon * (k.E - c) := mul_nonneg hkon (sub_nonneg.2 hc.2)
      have g2 : 0 ≤ k.kon * s' + k.koff := add_nonneg (mul_nonneg hkon hs'.1) hoff
      rw [abs_mul (k.kon * (k.E - c)), abs_mul (k.kon * s' + k.koff), abs_of_nonneg g1, abs_of_nonneg g2]
      have h5 := mul_le_mul_of_nonneg_left h4 g1
      have h6 := mul_le_mul_of_nonneg_left h3 g2
      have h7 : k.kon * (k.E - c) * d ≤ k.kon * k.E * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hc.1]) hkon) hd0
      have h8 : (k.kon * s' + k.koff) * (2 * d) ≤ (k.kon * S0 + k.koff) * (2 * d) :=
        mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hs'.2 hkon]) (by positivity)
      have h9 : 0 ≤ 2 * k.kcat * d := by positivity
      rw [hKd]; linarith
  have hcont : ∀ x, Continuous fun t => stepField k S0 a t x := fun x => by
    have h1 : Continuous fun t => clamp S0 (a t - x.2) := (continuous_clamp S0).comp (hac.sub continuous_const)
    unfold stepField
    fun_prop
  set C : ℝ := k.kcat * k.E + (k.kon * S0 * k.E + k.koff * k.E) with hCd
  have hC0 : 0 ≤ C := by positivity
  have hbd : ∀ t x, ‖stepField k S0 a t x‖ ≤ (⟨C, hC0⟩ : ℝ≥0) := fun t x => by
    rw [Prod.norm_def]
    have hc := hcE (x.2 - x.1)
    have hs := hcS (a t - x.2)
    refine max_le ?_ ?_
    · change |k.kcat * clamp k.E (x.2 - x.1)| ≤ C
      rw [abs_of_nonneg (mul_nonneg hkc hc.1)]
      have h5 := mul_le_mul_of_nonneg_left hc.2 hkc
      have h6 : 0 ≤ k.kon * S0 * k.E + k.koff * k.E := by positivity
      rw [hCd]; linarith
    · change |k.kon * clamp S0 (a t - x.2) * (k.E - clamp k.E (x.2 - x.1)) - k.koff * clamp k.E (x.2 - x.1)| ≤ C
      have h1 : 0 ≤ k.kon * clamp S0 (a t - x.2) * (k.E - clamp k.E (x.2 - x.1)) :=
        mul_nonneg (mul_nonneg hkon hs.1) (sub_nonneg.2 hc.2)
      have h2 : k.kon * clamp S0 (a t - x.2) * (k.E - clamp k.E (x.2 - x.1)) ≤ k.kon * S0 * k.E :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs.2 hkon) (by linarith [hc.1]) (sub_nonneg.2 hc.2) (by positivity)
      have h3 := mul_nonneg hoff hc.1
      have h4 := mul_le_mul_of_nonneg_left hc.2 hoff
      have h5 : 0 ≤ k.kcat * k.E := by positivity
      rw [abs_le, hCd]
      constructor <;> linarith
  obtain ⟨y, hy0, hy⟩ := exists_global_solution hLip hcont hbd (0, 0)
  set A : ℝ → ℝ := fun t => (y t).1 with hA
  set B : ℝ → ℝ := fun t => (y t).2 with hB
  have hA0 : A 0 = 0 := by simp only [hA, hy0]
  have hB0 : B 0 = 0 := by simp only [hB, hy0]
  have hdA : ∀ t, HasDerivAt A (k.kcat * clamp k.E (B t - A t)) t := fun t => (hy t).fst
  have hdB : ∀ t, HasDerivAt B (k.kon * clamp S0 (a t - B t) * (k.E - clamp k.E (B t - A t)) -
      k.koff * clamp k.E (B t - A t)) t := fun t => (hy t).snd
  have hAB : ∀ t, 0 ≤ t → A t ≤ B t := fun t ht => by
    refine sub_nonpos.1 (nonpos_of_deriv' (u := fun t => A t - B t) (by simp only [hA0, hB0, sub_self, le_refl])
      (fun s _ => (hdA s).sub (hdB s)) (fun s _ hs => ?_) ht)
    rw [clamp_of_neg (by linarith : B s - A s ≤ 0)]
    have := mul_nonneg (mul_nonneg hkon (hcS (a s - B s)).1) hE
    linarith
  have hCE : ∀ t, 0 ≤ t → B t - A t ≤ k.E := fun t ht => by
    refine sub_nonpos.1 (nonpos_of_deriv' (u := fun t => B t - A t - k.E) (by simp only [hA0, hB0]; linarith)
      (fun s _ => ((hdB s).sub (hdA s)).sub_const k.E) (fun s _ hs => ?_) ht)
    rw [clamp_of_ge hE (by linarith : k.E ≤ B s - A s)]
    have h1 := mul_nonneg hoff hE
    have h2 := mul_nonneg hkc hE
    rw [sub_self, mul_zero]; linarith
  have hBa : ∀ t, 0 ≤ t → B t ≤ a t := fun t ht => by
    refine sub_nonpos.1 (nonpos_of_deriv' (u := fun t => B t - a t) (by
      have := (ha' 0 le_rfl).2.2.1
      simp only [hB0]; linarith)
      (fun s hs => (hdB s).sub (ha' s hs).1) (fun s hs0 hs => ?_) ht)
    rw [clamp_of_neg (by linarith : a s - B s ≤ 0)]
    have h1 := mul_nonneg hoff (hcE (B s - A s)).1
    have h2 := (ha' s hs0).2.1
    rw [mul_zero, zero_mul]; linarith
  have hdA' : ∀ t, 0 ≤ t → HasDerivAt A (k.kcat * (B t - A t)) t := fun t ht => by
    have := hdA t
    rwa [clamp_of_mem (sub_nonneg.2 (hAB t ht)) (hCE t ht)] at this
  have hA_nonneg : ∀ t, 0 ≤ t → 0 ≤ A t := fun t ht => by
    have := monotoneOn_of_hasDerivAt hdA' (fun s hs => mul_nonneg hkc (sub_nonneg.2 (hAB s hs)))
      (self_mem_Ici : (0 : ℝ) ∈ Ici 0) ht ht
    rwa [hA0] at this
  refine ⟨A, B, ⟨?_, fun t => k.kcat * (B t - A t), fun t ht => ⟨hdA' t ht,
    mul_nonneg hkc (sub_nonneg.2 (hAB t ht)), hA_nonneg t ht, ?_⟩⟩, hA0, hB0, fun t ht => ⟨hdA' t ht, ?_, hAB t ht,
    hBa t ht, hCE t ht⟩⟩
  · exact continuous_iff_continuousAt.2 fun t => (hdA t).continuousAt
  · exact (hAB t ht).trans ((hBa t ht).trans (ha' t ht).2.2.2)
  · have := hdB t
    rwa [clamp_of_mem (sub_nonneg.2 (hAB t ht)) (hCE t ht), clamp_of_mem (sub_nonneg.2 (hBa t ht))
      (by linarith [(ha' t ht).2.2.2, hA_nonneg t ht, hAB t ht])] at this

theorem exists_fullChain (k : Kin) {S0 : ℝ} (hS0 : 0 ≤ S0) : ∃ A B, FullChain k S0 A B := by
  choose nA nB hN using fun a : {a // IsDrive S0 a} => exists_step k hS0 a.2
  let next : {a // IsDrive S0 a} → {a // IsDrive S0 a} := fun a => ⟨nA a, (hN a).1⟩
  let D : ℕ → {a // IsDrive S0 a} := fun n => next^[n] ⟨fun _ => S0, isDrive_const hS0⟩
  have hD : ∀ L, (D (L + 1)).1 = nA (D L) := fun L => by
    simp only [D, Function.iterate_succ_apply']; rfl
  refine ⟨fun L => (D L).1, fun L => nB (D L), ?_⟩
  exact
    { zero := fun t => rfl
      initA := fun L => by rw [hD]; exact (hN (D L)).2.1
      initB := fun L => (hN (D L)).2.2.1
      dA := fun L t ht => by rw [hD]; exact ((hN (D L)).2.2.2 t ht).1
      dB := fun L t ht => by rw [hD]; exact ((hN (D L)).2.2.2 t ht).2.1
      nonneg := fun L t ht => by
        obtain ⟨-, a', h⟩ := (D L).2
        exact (h t ht).2.2.1
      A_le_B := fun L t ht => by rw [hD]; exact ((hN (D L)).2.2.2 t ht).2.2.1
      B_le_A := fun L t ht => ((hN (D L)).2.2.2 t ht).2.2.2.1
      C_le := fun L t ht => by rw [hD]; exact ((hN (D L)).2.2.2 t ht).2.2.2.2 }

/-! ## The tail -/

/-- A factorial bound for any chain with `a 0 t ≤ S0`, zero start of all later variables, and
`a (n + 1)' ≤ K a n` with `K ≥ 0`, for times `t ≥ 0`. -/
theorem tail_bound {a : ℕ → ℝ → ℝ} {S0 K : ℝ} (hK : 0 ≤ K) (h0 : ∀ t, 0 ≤ t → a 0 t ≤ S0)
    (hi : ∀ n, a (n + 1) 0 = 0) (hd : ∀ n t, 0 ≤ t → ∃ d, HasDerivAt (a (n + 1)) d t ∧ d ≤ K * a n t) (n : ℕ) :
    ∀ t, 0 ≤ t → a n t ≤ S0 * ((K * t) ^ n / (n.factorial : ℝ)) := by
  induction n with
  | zero => intro t ht; simpa using h0 t ht
  | succ n ih =>
    intro t ht
    choose! d hd1 hd2 using hd n
    have hb : ∀ s : ℝ, HasDerivAt (fun s => S0 * ((K * s) ^ (n + 1) / ((n + 1).factorial : ℝ)))
        (K * (S0 * ((K * s) ^ n / (n.factorial : ℝ)))) s := fun s => by
      have h1 : HasDerivAt (fun s : ℝ => K * s) K s := by simpa using (hasDerivAt_id s).const_mul K
      refine (((h1.fun_pow (n + 1)).div_const ((n + 1).factorial : ℝ)).const_mul S0).congr_deriv ?_
      rw [Nat.factorial_succ]
      have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
      have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    refine sub_nonpos.1 (nonpos_of_deriv' (u := fun s => a (n + 1) s - S0 * ((K * s) ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (by simp [hi]) (fun s hs => (hd1 s hs).sub (hb s)) (fun s hs _ => ?_) ht)
    have h4 := hd2 s hs
    have h5 := mul_le_mul_of_nonneg_left (ih s hs) hK
    linarith

theorem tail_small {a : ℕ → ℝ → ℝ} {S0 K : ℝ} (hS0 : 0 ≤ S0) (hK : 0 ≤ K) (h0 : ∀ t, 0 ≤ t → a 0 t ≤ S0)
    (hi : ∀ n, a (n + 1) 0 = 0) (hd : ∀ n t, 0 ≤ t → ∃ d, HasDerivAt (a (n + 1)) d t ∧ d ≤ K * a n t) {T e : ℝ}
    (he : 0 < e) : ∃ n0, ∀ n, n0 ≤ n → ∀ t ∈ Icc 0 T, a n t ≤ e := by
  have h1 : Tendsto (fun n : ℕ => S0 * ((K * T) ^ n / (n.factorial : ℝ))) atTop (𝓝 (S0 * 0)) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (K * T)).const_mul S0
  rw [mul_zero] at h1
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds he))
  refine ⟨n0, fun n hn t ht => (tail_bound hK h0 hi hd n t ht.1).trans (le_trans ?_ (hn0 n hn).le)⟩
  have : (K * t) ^ n ≤ (K * T) ^ n :=
    pow_le_pow_left₀ (mul_nonneg hK ht.1) (mul_le_mul_of_nonneg_left ht.2 hK) n
  gcongr

namespace FullChain

variable {k : Kin} {S0 : ℝ} {A B : ℕ → ℝ → ℝ}

theorem anti_succ (h : FullChain k S0 A B) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) : A (L + 1) t ≤ A L t :=
  (h.A_le_B L t ht).trans (h.B_le_A L t ht)

theorem anti (h : FullChain k S0 A B) {t : ℝ} (ht : 0 ≤ t) : Antitone fun L => A L t :=
  antitone_nat_of_succ_le fun L => h.anti_succ L ht

theorem le_dose (h : FullChain k S0 A B) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) : A L t ≤ S0 := by
  rw [← h.zero t]; exact h.anti ht (Nat.zero_le L)

theorem mono (h : FullChain k S0 A B) (L : ℕ) : MonotoneOn (A L) (Ici 0) := by
  cases L with
  | zero => intro s _ t _ _; rw [h.zero, h.zero]
  | succ L => exact monotoneOn_of_hasDerivAt (h.dA L) fun t ht =>
      mul_nonneg k.kcat_pos.le (sub_nonneg.2 (h.A_le_B L t ht))

theorem small (h : FullChain k S0 A B) (hS0 : 0 ≤ S0) {T e : ℝ} (he : 0 < e) :
    ∃ n0, ∀ n, n0 ≤ n → ∀ t ∈ Icc 0 T, A n t ≤ e :=
  tail_small hS0 k.kcat_pos.le (fun t _ => (h.zero t).le) h.initA (fun n t ht => ⟨_, h.dA n t ht, by
    refine mul_le_mul_of_nonneg_left ?_ k.kcat_pos.le
    linarith [h.B_le_A n t ht, h.nonneg (n + 1) t ht]⟩) he

end FullChain

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
