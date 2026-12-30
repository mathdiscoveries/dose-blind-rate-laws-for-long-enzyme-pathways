/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Compare
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.WellPosed

/-!
# The linear pathway

For dose `0` the system (2.2) of the written proof, in units of the dose, is linear. Its stage time is a sum of two
independent exponential times with the rates `ν₁, ν₂`, where `ν₁ + ν₂ = k_on E + k_off + k_cat` and
`ν₁ ν₂ = k_on E k_cat`. Accordingly the solution is read off from a linear chain with two stages per enzyme. By dose
monotonicity the product of the linear pathway bounds the products of the pathway at all doses. At large times it is
close to the normal distribution function, uniformly in the number of enzymes.
-/

@[expose] public section

open Set Filter Topology Finset

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem isLaw_linear {a : ℝ} (ha : 0 < a) :
    IsLaw (fun u => a * u) ∧ slope0 (fun u => a * u) = a ∧ curv0 (fun u => a * u) = 0 :=
  isLaw_of_hasDerivAt (f' := fun _ => a) (f'' := fun _ => 0) (mul_zero a)
    (fun u _ => by simpa using (hasDerivAt_id' u).const_mul a) (fun u _ => hasDerivAt_const u a) continuousOn_const
    fun _ _ => ha

/-- A chain with dose `1` whose stages may have different laws. -/
theorem exists_seqChain {f : ℕ → ℝ → ℝ} (hf : ∀ i, IsLaw (f i)) : ∃ M : ℕ → ℝ → ℝ, (∀ t, M 0 t = 1) ∧
    (∀ n, M (n + 1) 0 = 0) ∧ (∀ n t, 0 ≤ t → HasDerivAt (M (n + 1)) (f n (M n t - M (n + 1) t)) t) ∧
    (∀ n t, 0 ≤ t → 0 ≤ M n t) ∧ ∀ n t, 0 ≤ t → M (n + 1) t ≤ M n t := by
  choose nM hN using fun (n : ℕ) (a : {a // IsDrive 1 a}) => exists_redStep (hf n) zero_le_one a.2
  let D : ℕ → {a // IsDrive 1 a} := fun n =>
    Nat.rec ⟨fun _ => 1, isDrive_const zero_le_one⟩ (fun n a => ⟨nM n a, (hN n a).1⟩) n
  have hD : ∀ n, (D (n + 1)).1 = nM n (D n) := fun _ => rfl
  have h0 : ∀ n, (D (n + 1)).1 0 = 0 := fun n => by rw [hD]; exact (hN n (D n)).2.1
  have hd : ∀ n t, 0 ≤ t → HasDerivAt (D (n + 1)).1 (f n ((D n).1 t - (D (n + 1)).1 t)) t := fun n t ht => by
    rw [hD]; exact ((hN n (D n)).2.2 t ht).1
  exact ⟨fun n => (D n).1, fun _ => rfl, h0, hd, fun n t ht => by
    obtain ⟨-, a', h⟩ := (D n).2
    exact (h t ht).2.2.1, fun n t ht => by
    change (D (n + 1)).1 t ≤ (D n).1 t
    rw [hD]; exact ((hN n (D n)).2.2 t ht).2⟩

theorem exists_rates (k : Kin) : ∃ ν₁ ν₂ : ℝ, 0 < ν₁ ∧ 0 < ν₂ ∧ ν₂ ≤ k.kcat ∧
    ν₁ + ν₂ = k.kon * k.E + k.koff + k.kcat ∧ ν₁ * ν₂ = k.kon * k.E * k.kcat := by
  have h1 := k.kon_pos; have h2 := k.E_pos; have h3 := k.kcat_pos; have h4 := k.koff_nonneg
  have ha : 0 < k.kon * k.E := by positivity
  set a := k.kon * k.E
  set b := k.kcat
  set d := k.koff
  have hD : 0 ≤ (a + d + b) ^ 2 - 4 * (a * b) := by
    nlinarith [sq_nonneg (a - b), mul_nonneg h4 ha.le, mul_nonneg h4 h3.le, sq_nonneg d]
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg ((a + d + b) ^ 2 - 4 * (a * b))
  set s := Real.sqrt ((a + d + b) ^ 2 - 4 * (a * b))
  have hab : 0 < a * b := by positivity
  have hsm : s < a + d + b := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    linarith
  refine ⟨(a + d + b + s) / 2, (a + d + b - s) / 2, by positivity, by linarith, ?_, by ring, ?_⟩
  · have : a + d - b ≤ s := by
      rcases le_total (a + d - b) 0 with h | h
      · linarith
      · refine le_of_pow_le_pow_left₀ two_ne_zero hs0 ?_
        rw [hs]; nlinarith [mul_nonneg h4 h3.le]
    linarith
  · linear_combination -hs / 4

theorem exists_linChain (k : Kin) : ∃ p q, NormChain k 0 p q := by
  obtain ⟨ν₁, ν₂, h1, h2, h2b, hs, hp⟩ := exists_rates k
  have hb := k.kcat_pos
  obtain ⟨M, hMz, hMi, hMd, hMn, hMa⟩ := exists_seqChain
    (f := fun i => if i % 2 = 0 then fun u => ν₁ * u else fun u => ν₂ * u) (fun i => by
      split
      · exact (isLaw_linear h1).1
      · exact (isLaw_linear h2).1)
  have d1 : ∀ L t, 0 ≤ t → HasDerivAt (M (2 * L + 1)) (ν₁ * (M (2 * L) t - M (2 * L + 1) t)) t := fun L t ht => by
    have := hMd (2 * L) t ht
    rwa [ite_eq_left (by omega)] at this
  have d2 : ∀ L t, 0 ≤ t → HasDerivAt (M (2 * L + 2)) (ν₂ * (M (2 * L + 1) t - M (2 * L + 2) t)) t := fun L t ht => by
    have := hMd (2 * L + 1) t ht
    rwa [ite_eq_right (by omega)] at this
  have hr0 : 0 < ν₂ / k.kcat := by positivity
  have hr1 : ν₂ / k.kcat ≤ 1 := (div_le_one hb).2 h2b
  have m1 : ∀ L t, 0 ≤ t → M (2 * L + 1) t ≤ M (2 * L) t := fun L t ht => hMa _ t ht
  have m2 : ∀ L t, 0 ≤ t → M (2 * L + 2) t ≤ M (2 * L + 1) t := fun L t ht => hMa _ t ht
  refine ⟨fun L => M (2 * L), fun L t => M (2 * L + 2) t + ν₂ / k.kcat * (M (2 * L + 1) t - M (2 * L + 2) t), ?_⟩
  exact
    { zero := hMz
      initp := fun L => hMi (2 * L + 1)
      initq := fun L => by rw [hMi (2 * L + 1), hMi (2 * L)]; ring
      dp := fun L t ht => (d2 L t ht).congr_deriv (by
        change _ = k.kcat * (M (2 * L + 2) t + ν₂ / k.kcat * (M (2 * L + 1) t - M (2 * L + 2) t) - M (2 * L + 2) t)
        field_simp; ring)
      dq := fun L t ht => ((d2 L t ht).fun_add (((d1 L t ht).fun_sub (d2 L t ht)).const_mul (ν₂ / k.kcat))).congr_deriv (by
        change _ = k.kon * (M (2 * L) t - (M (2 * L + 2) t + ν₂ / k.kcat * (M (2 * L + 1) t - M (2 * L + 2) t))) *
          (k.E - 0 * (M (2 * L + 2) t + ν₂ / k.kcat * (M (2 * L + 1) t - M (2 * L + 2) t) - M (2 * L + 2) t)) -
          k.koff * (M (2 * L + 2) t + ν₂ / k.kcat * (M (2 * L + 1) t - M (2 * L + 2) t) - M (2 * L + 2) t)
        generalize M (2 * L) t = x0
        generalize M (2 * L + 1) t = x1
        generalize M (2 * L + 2) t = x2
        have e2 : ν₂ ^ 2 = (k.kon * k.E + k.koff + k.kcat) * ν₂ - k.kon * k.E * k.kcat := by rw [← hs, ← hp]; ring
        field_simp
        linear_combination k.kcat * (x0 - x1) * hp - k.kcat * (x1 - x2) * e2)
      nonneg := fun L t ht => hMn _ t ht
      p_le_q := fun L t ht => by
        change M (2 * L + 2) t ≤ _
        have := mul_nonneg hr0.le (sub_nonneg.2 (m2 L t ht)); linarith
      q_le_p := fun L t ht => by
        have h := mul_le_mul_of_nonneg_right hr1 (sub_nonneg.2 (m2 L t ht))
        linarith [m1 L t ht]
      C_le := fun L t _ => by rw [zero_mul]; exact k.E_pos.le }

namespace NormChain

variable {k : Kin} {p q : ℕ → ℝ → ℝ}

theorem transportData (h : NormChain k 0 p q) :
    TransportData (k.kon * k.E) k.koff k.kcat 1 p q (fun _ _ => 0) (fun _ _ => 0) where
  p_pos := mul_pos k.kon_pos k.E_pos
  q_nonneg := k.koff_nonneg
  κ_pos := k.kcat_pos
  χ0_pos := one_pos
  zero := h.zero
  initχ := h.initp
  initω := h.initq
  dχ := fun L t ht => (h.dp L t ht).congr_deriv (by ring)
  dω := fun L t ht => (h.dq L t ht).congr_deriv (by ring)
  nonneg := h.nonneg
  χ_le_ω := h.p_le_q
  ω_le_χ := h.q_le_p
  small := fun T e he => tail_small (S0 := 1) zero_le_one k.kcat_pos.le (fun t _ => (h.zero t).le) h.initp
    (fun n t ht => ⟨_, h.dp n t ht, by
      refine mul_le_mul_of_nonneg_left ?_ k.kcat_pos.le
      linarith [h.q_le_p n t ht, h.nonneg (n + 1) t ht]⟩) he
  err_main := fun ε _ => ⟨0, fun T _ n => ⟨fun _ => 0, fun _ => 0, fun t _ => hasDerivAt_const t _,
    fun t _ => by simp, by
      have := Real.sqrt_nonneg T
      simp only [sub_self, add_zero]; positivity⟩⟩
  err_one := ⟨0, fun T _ n => ⟨fun _ => 0, fun _ => 0, fun t _ => hasDerivAt_const t _, fun t _ => by simp, by simp⟩⟩

theorem uniform (h : NormChain k 0 p q) {ε : ℝ} (hε : 0 < ε) : ∃ T0 : ℝ, 0 < T0 ∧ ∀ t, T0 ≤ t → ∀ L : ℕ,
    |p L t - Phi ((k.c * t - L) / Real.sqrt (k.c / k.rsq * t))| ≤ ε := by
  have := h.transportData.uniform hε
  rw [k.speed_eq, k.two_spread_eq] at this
  simpa only [div_one] using this

end NormChain

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
