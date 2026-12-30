/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Ode
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# An almost linear chain and its characteristic function

`TransportData` describes a chain of pairs `(χ (L+1), ω L)` that obeys a linear system with errors `e1 L` and `e2 L`.
Over `[0, T]` and any finite number of first pairs, with constants that do not depend on this number or on `T`, the
time integral of the sum of `|(p + q) e1 L + κ e2 L|` is at most `ε √T + K` for every `ε > 0`, with `K` depending on
`ε`, and that of the sum of `|e1 L|` is at most `K (√T + 1)`. For a stage `n`, the numbers `(χ L - χ (L+1))/χ0` for
`L < n`, at the positions `L + 1`, and `χ n/χ0`, at the position `n + 1`, are the weights of a probability law at each
time `T ≥ 0`. The theorem `transport_charFun` in the next module compares the transform `weightSum`, which is `χ0`
times the transform of this law, at the frequency `u/√T` and for a suitable `n`, with `χ0` times the characteristic
function of the normal law with mean `V T` and variance `2 D T`. It replaces the comparison functions in the proof of
Proposition A of the written proof.
-/

@[expose] public section

open Set Filter Topology Finset

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-- A chain of pairs with rates `p, q, κ`, start value `χ0`, and errors `e1`, `e2`, for times `t ≥ 0`. A bound on a
time integral up to `T` is expressed by a function `b` whose derivative dominates the integrand. -/
structure TransportData (p q κ χ0 : ℝ) (χ ω e1 e2 : ℕ → ℝ → ℝ) : Prop where
  p_pos : 0 < p
  q_nonneg : 0 ≤ q
  κ_pos : 0 < κ
  χ0_pos : 0 < χ0
  zero : ∀ t, χ 0 t = χ0
  initχ : ∀ L, χ (L + 1) 0 = 0
  initω : ∀ L, ω L 0 = 0
  dχ : ∀ L t, 0 ≤ t → HasDerivAt (χ (L + 1)) (κ * (ω L t - χ (L + 1) t) + e1 L t) t
  dω : ∀ L t, 0 ≤ t → HasDerivAt (ω L) (p * (χ L t - ω L t) + q * (χ (L + 1) t - ω L t) + e2 L t) t
  nonneg : ∀ L t, 0 ≤ t → 0 ≤ χ L t
  χ_le_ω : ∀ L t, 0 ≤ t → χ (L + 1) t ≤ ω L t
  ω_le_χ : ∀ L t, 0 ≤ t → ω L t ≤ χ L t
  small : ∀ T e : ℝ, 0 < e → ∃ n0, ∀ n, n0 ≤ n → ∀ t ∈ Icc 0 T, χ n t ≤ e
  err_main : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ T : ℝ, 0 ≤ T → ∀ n : ℕ, ∃ b b' : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t) ∧
    (∀ t ∈ Icc 0 T, ∑ L ∈ range n, |(p + q) * e1 L t + κ * e2 L t| ≤ b' t) ∧ b T - b 0 ≤ ε * Real.sqrt T + K
  err_one : ∃ K : ℝ, ∀ T : ℝ, 0 ≤ T → ∀ n : ℕ, ∃ b b' : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t) ∧
    (∀ t ∈ Icc 0 T, ∑ L ∈ range n, |e1 L t| ≤ b' t) ∧ b T - b 0 ≤ K * (Real.sqrt T + 1)

/-- The speed `V = p κ / (p + q + κ)`. -/
noncomputable def speed (p q κ : ℝ) : ℝ := p * κ / (p + q + κ)

/-- The spreading rate `D = (p κ / 2 - V²) / (p + q + κ)`. -/
noncomputable def spread (p q κ : ℝ) : ℝ := (p * κ / 2 - speed p q κ ^ 2) / (p + q + κ)

theorem speed_mul {p q κ : ℝ} (h : 0 < p + q + κ) : speed p q κ * (p + q + κ) = p * κ := div_mul_cancel₀ _ h.ne'

theorem spread_mul {p q κ : ℝ} (h : 0 < p + q + κ) :
    spread p q κ * (p + q + κ) = p * κ / 2 - speed p q κ ^ 2 := div_mul_cancel₀ _ h.ne'

theorem speed_pos {p q κ : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hκ : 0 < κ) : 0 < speed p q κ := by
  unfold speed; positivity

theorem spread_pos {p q κ : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hκ : 0 < κ) : 0 < spread p q κ := by
  refine div_pos ?_ (by positivity)
  rw [speed, div_pow, sub_pos, div_lt_div_iff₀ (by positivity) two_pos]
  have h1 := mul_pos hp hκ
  have h2 : 2 * (p * κ) < (p + q + κ) ^ 2 := by nlinarith [sq_nonneg (p - κ), mul_nonneg hq hp.le, mul_nonneg hq hκ.le]
  nlinarith

open Complex in
/-- The symbol `V i θ - D θ²`. -/
noncomputable def symb (p q κ θ : ℝ) : ℂ := (speed p q κ : ℂ) * (θ * I) + (spread p q κ : ℂ) * (θ * I) ^ 2

/-- The sum `∑ e^{iθ(L+1)} (χ L - χ (L+1)) + e^{iθ(n+1)} χ n` over `L < n` at time `t`, for `e = e^{iθ}`. It is `χ0`
times the transform of the weights. -/
noncomputable def weightSum (χ : ℕ → ℝ → ℝ) (n : ℕ) (e : ℂ) (t : ℝ) : ℂ :=
  ∑ L ∈ range n, e ^ (L + 1) * ((χ L t - χ (L + 1) t : ℝ) : ℂ) + e ^ (n + 1) * ((χ n t : ℝ) : ℂ)

section

variable {p q κ χ0 : ℝ} {χ ω e1 e2 : ℕ → ℝ → ℝ}

theorem symb_norm_le {p q κ : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hκ : 0 < κ) {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖symb p q κ θ‖ ≤ (speed p q κ + spread p q κ) * |θ| := by
  have hV := (speed_pos hp hq hκ).le
  have hD := (spread_pos hp hq hκ).le
  have h1 : ‖((θ : ℂ) * Complex.I)‖ = |θ| := by simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (speed p q κ : ℂ), norm_mul (spread p q κ : ℂ), norm_pow, h1, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hV, Real.norm_of_nonneg hD]
  have h2 : |θ| ^ 2 ≤ |θ| := by nlinarith [abs_nonneg θ]
  have := mul_le_mul_of_nonneg_left h2 hD
  linarith

theorem symb_re (p q κ θ : ℝ) : (symb p q κ θ).re = -(spread p q κ * θ ^ 2) := by
  have e : symb p q κ θ = ((-(spread p q κ * θ ^ 2) : ℝ) : ℂ) + ((speed p q κ * θ : ℝ) : ℂ) * Complex.I := by
    rw [symb, mul_pow, Complex.I_sq]; push_cast; ring
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

/-- The defect of the symbol in the characteristic equation is of third order. -/
theorem symb_defect {p q κ : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, |θ| ≤ 1 → ‖((κ * p : ℝ) : ℂ) * (Complex.exp (θ * Complex.I) - 1) -
      symb p q κ θ * ((p + q + κ : ℝ) : ℂ) - symb p q κ θ ^ 2‖ ≤ C * |θ| ^ 3 := by
  have hV := (speed_pos hp hq hκ).le
  have hD := (spread_pos hp hq hκ).le
  have hP : 0 < p + q + κ := by positivity
  set V := speed p q κ with hVd
  set D := spread p q κ with hDd
  refine ⟨κ * p + 2 * V * D + D ^ 2, by positivity, fun θ hθ => ?_⟩
  set s : ℂ := θ * Complex.I with hs
  have hsn : ‖s‖ = |θ| := by rw [hs]; simp
  have h1 := Complex.exp_bound (x := s) (by rw [hsn]; exact hθ) (n := 3) (by norm_num)
  rw [hsn] at h1
  have e2 : ∑ m ∈ range 3, s ^ m / (m.factorial : ℂ) = 1 + s + s ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e2] at h1
  have h2 : ‖Complex.exp s - (1 + s + s ^ 2 / 2)‖ ≤ |θ| ^ 3 := by
    refine h1.trans ?_
    have h3 : (0 : ℝ) ≤ |θ| ^ 3 := by positivity
    norm_num [Nat.factorial]
    linarith
  have hV2 : ((V : ℂ)) * ((p + q + κ : ℝ) : ℂ) = ((p * κ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hVd, speed_mul hP]
  have hD2 : ((D : ℂ)) * ((p + q + κ : ℝ) : ℂ) = ((p * κ / 2 - V ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hDd, spread_mul hP]
  have e : ((κ * p : ℝ) : ℂ) * (Complex.exp s - 1) - symb p q κ θ * ((p + q + κ : ℝ) : ℂ) - symb p q κ θ ^ 2 =
      ((κ * p : ℝ) : ℂ) * (Complex.exp s - (1 + s + s ^ 2 / 2)) - ((2 * V * D : ℝ) : ℂ) * s ^ 3 -
        ((D ^ 2 : ℝ) : ℂ) * s ^ 4 := by
    rw [symb, ← hs, ← hVd, ← hDd]
    push_cast at hV2 hD2 ⊢
    linear_combination -s * hV2 - s ^ 2 * hD2
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hsn, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h4 : |θ| ^ 4 ≤ |θ| ^ 3 := pow_le_pow_of_le_one (abs_nonneg θ) hθ (by norm_num)
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ κ * p)
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ D ^ 2)
  linarith

theorem sum_shift (χ : ℕ → ℂ) (e : ℂ) (n : ℕ) :
    ∑ L ∈ range n, e ^ (L + 1) * χ L = e * (χ 0 + ∑ L ∈ range n, e ^ (L + 1) * χ (L + 1) - e ^ n * χ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

theorem sum_diff_le {χ : ℕ → ℝ → ℝ} (n : ℕ) (t : ℝ) :
    ∑ L ∈ range n, (χ L t - χ (L + 1) t) = χ 0 t - χ n t := Finset.sum_range_sub' (fun L => χ L t) n

theorem weightSum_eq (χ : ℕ → ℝ → ℝ) (n : ℕ) (e : ℂ) (t : ℝ) :
    weightSum χ n e t = (e - 1) * ∑ L ∈ range n, e ^ (L + 1) * ((χ (L + 1) t : ℝ) : ℂ) + e * ((χ 0 t : ℝ) : ℂ) := by
  have h := sum_shift (fun L => ((χ L t : ℝ) : ℂ)) e n
  rw [weightSum]
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h]
  ring

namespace TransportData

variable (h : TransportData p q κ χ0 χ ω e1 e2)
include h

theorem anti {t : ℝ} (ht : 0 ≤ t) : Antitone fun L => χ L t :=
  antitone_nat_of_succ_le fun L => (h.χ_le_ω L t ht).trans (h.ω_le_χ L t ht)

theorem le_start (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : χ n t ≤ χ0 := by
  rw [← h.zero t]; exact h.anti ht (Nat.zero_le n)

theorem weightSum_norm_le (n : ℕ) {e : ℂ} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 ≤ t) : ‖weightSum χ n e t‖ ≤ χ0 := by
  rw [weightSum]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖∑ L ∈ range n, e ^ (L + 1) * ((χ L t - χ (L + 1) t : ℝ) : ℂ)‖ ≤ ∑ L ∈ range n, (χ L t - χ (L + 1) t) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => ?_)
    rw [norm_mul, norm_pow, he, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg]
    exact sub_nonneg.2 (h.anti ht (Nat.le_succ L))
  have h2 : ‖e ^ (n + 1) * ((χ n t : ℝ) : ℂ)‖ = χ n t := by
    rw [norm_mul, norm_pow, he, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg (h.nonneg n t ht)]
  rw [h2]
  rw [sum_diff_le, h.zero] at h1
  linarith

theorem sum_gap_le (n : ℕ) {e : ℂ} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖∑ L ∈ range n, e ^ (L + 1) * ((ω L t : ℝ) : ℂ) - ∑ L ∈ range n, e ^ (L + 1) * ((χ (L + 1) t : ℝ) : ℂ)‖ ≤ χ0 := by
  rw [← Finset.sum_sub_distrib]
  have h1 : ∑ L ∈ range n, ‖e ^ (L + 1) * ((ω L t : ℝ) : ℂ) - e ^ (L + 1) * ((χ (L + 1) t : ℝ) : ℂ)‖ ≤
      ∑ L ∈ range n, (χ L t - χ (L + 1) t) := by
    refine Finset.sum_le_sum fun L _ => ?_
    rw [← mul_sub, norm_mul, norm_pow, he, one_pow, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 (h.χ_le_ω L t ht))]
    linarith [h.ω_le_χ L t ht]
  rw [sum_diff_le, h.zero] at h1
  exact (norm_sum_le _ _).trans (h1.trans (by linarith [h.nonneg n t ht]))

/-- The combination that is almost an eigenfunction. -/
theorem hasDerivAt_comb (n : ℕ) (e l : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t => (e - 1) * ((((p + q : ℝ) : ℂ) + l) * ∑ L ∈ range n, e ^ (L + 1) * ((χ (L + 1) t : ℝ) : ℂ) +
        ((κ : ℝ) : ℂ) * ∑ L ∈ range n, e ^ (L + 1) * ((ω L t : ℝ) : ℂ)) +
          e * ((χ0 : ℝ) : ℂ) * (((p + q + κ : ℝ) : ℂ) + l))
      (l * ((e - 1) * ((((p + q : ℝ) : ℂ) + l) * ∑ L ∈ range n, e ^ (L + 1) * ((χ (L + 1) t : ℝ) : ℂ) +
        ((κ : ℝ) : ℂ) * ∑ L ∈ range n, e ^ (L + 1) * ((ω L t : ℝ) : ℂ)) +
          e * ((χ0 : ℝ) : ℂ) * (((p + q + κ : ℝ) : ℂ) + l)) +
        ((((κ * p : ℝ) : ℂ) * (e - 1) - l * ((p + q + κ : ℝ) : ℂ) - l ^ 2) * weightSum χ n e t -
          (e - 1) * ((κ * p : ℝ) : ℂ) * e ^ (n + 1) * ((χ n t : ℝ) : ℂ) +
          (e - 1) * (∑ L ∈ range n, e ^ (L + 1) * (((p + q) * e1 L t + κ * e2 L t : ℝ) : ℂ) +
            l * ∑ L ∈ range n, e ^ (L + 1) * ((e1 L t : ℝ) : ℂ)))) t := by
  have h1 : HasDerivAt (fun t => ∑ L ∈ range n, e ^ (L + 1) * ((χ (L + 1) t : ℝ) : ℂ))
      (∑ L ∈ range n, e ^ (L + 1) * ((κ * (ω L t - χ (L + 1) t) + e1 L t : ℝ) : ℂ)) t :=
    HasDerivAt.fun_sum fun L _ => (h.dχ L t ht).ofReal_comp.const_mul _
  have h2 : HasDerivAt (fun t => ∑ L ∈ range n, e ^ (L + 1) * ((ω L t : ℝ) : ℂ))
      (∑ L ∈ range n, e ^ (L + 1) * ((p * (χ L t - ω L t) + q * (χ (L + 1) t - ω L t) + e2 L t : ℝ) : ℂ)) t :=
    HasDerivAt.fun_sum fun L _ => (h.dω L t ht).ofReal_comp.const_mul _
  refine ((((h1.const_mul (((p + q : ℝ) : ℂ) + l)).add (h2.const_mul ((κ : ℝ) : ℂ))).const_mul (e - 1)).add_const
    (e * ((χ0 : ℝ) : ℂ) * (((p + q + κ : ℝ) : ℂ) + l))).congr_deriv ?_
  rw [weightSum_eq, h.zero]
  have h3 := sum_shift (fun L => ((χ L t : ℝ) : ℂ)) e n
  rw [h.zero] at h3
  have e3 : ∑ L ∈ range n, e ^ (L + 1) * ((κ * (ω L t - χ (L + 1) t) + e1 L t : ℝ) : ℂ) =
      (κ : ℂ) * (∑ L ∈ range n, e ^ (L + 1) * ((ω L t : ℝ) : ℂ) - ∑ L ∈ range n, e ^ (L + 1) * ((χ (L + 1) t : ℝ) : ℂ)) +
        ∑ L ∈ range n, e ^ (L + 1) * ((e1 L t : ℝ) : ℂ) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L _ => ?_
    push_cast; ring
  have e4 : ∑ L ∈ range n, e ^ (L + 1) * ((p * (χ L t - ω L t) + q * (χ (L + 1) t - ω L t) + e2 L t : ℝ) : ℂ) =
      (p : ℂ) * (∑ L ∈ range n, e ^ (L + 1) * ((χ L t : ℝ) : ℂ) - ∑ L ∈ range n, e ^ (L + 1) * ((ω L t : ℝ) : ℂ)) +
      (q : ℂ) * (∑ L ∈ range n, e ^ (L + 1) * ((χ (L + 1) t : ℝ) : ℂ) - ∑ L ∈ range n, e ^ (L + 1) * ((ω L t : ℝ) : ℂ)) +
        ∑ L ∈ range n, e ^ (L + 1) * ((e2 L t : ℝ) : ℂ) := by
    simp only [mul_sub, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L _ => ?_
    push_cast; ring
  have e5 : ∑ L ∈ range n, e ^ (L + 1) * (((p + q) * e1 L t + κ * e2 L t : ℝ) : ℂ) =
      ((p : ℂ) + q) * ∑ L ∈ range n, e ^ (L + 1) * ((e1 L t : ℝ) : ℂ) +
        (κ : ℂ) * ∑ L ∈ range n, e ^ (L + 1) * ((e2 L t : ℝ) : ℂ) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L _ => ?_
    push_cast; ring
  rw [e3, e4, e5, h3]
  push_cast
  ring

end TransportData

end

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
