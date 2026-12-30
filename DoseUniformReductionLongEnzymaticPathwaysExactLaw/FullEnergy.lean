/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.FullChain
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Decay
public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.Psi

/-!
# Energy decay for the full model

For the first `n` steps of the full model the energy is the sum of `∫₀^{S_j} m` and `C_{j+1}² / 2`, where
`m(s) = E s / (K_M + s)` is the quasi-steady-state value of the complex. Its derivative is at most `-(k_cat / 6)`
times the sum of the squares of `d_j = m(S_j) - C_{j+1}` and `C_{j+1} - C_j`. All constants are independent of `n`.
-/

@[expose] public section

open Set Filter Topology Finset

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem Kin.KM_pos (k : Kin) : 0 < k.KM := div_pos (add_pos_of_nonneg_of_pos k.koff_nonneg k.kcat_pos) k.kon_pos

theorem Kin.kon_mul_KM (k : Kin) : k.kon * k.KM = k.koff + k.kcat := mul_div_cancel₀ _ k.kon_pos.ne'

/-- The quasi-steady-state value `m(s) = E s / (K_M + s)` of a complex. -/
noncomputable def Kin.qss (k : Kin) (s : ℝ) : ℝ := k.E * s / (k.KM + s)

namespace Kin

variable (k : Kin)

theorem qss_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ k.qss s := by
  have := k.KM_pos; have := k.E_pos; unfold qss; positivity

theorem qss_le {s : ℝ} (hs : 0 ≤ s) : k.qss s ≤ k.E := by
  have := k.KM_pos; have := k.E_pos
  rw [qss, div_le_iff₀ (by positivity)]; nlinarith

theorem qss_le_mul {s : ℝ} (hs : 0 ≤ s) : k.qss s ≤ k.E / k.KM * s := by
  have := k.KM_pos; have := k.E_pos
  rw [qss, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) k.KM_pos (by linarith)

theorem le_qss {s U : ℝ} (hs : 0 ≤ s) (hU : s ≤ U) : s ≤ (k.KM + U) / k.E * k.qss s := by
  have h1 := k.KM_pos; have h2 := k.E_pos
  have e : (k.KM + U) / k.E * k.qss s = (k.KM + U) / (k.KM + s) * s := by rw [qss]; field_simp
  rw [e]
  exact le_mul_of_one_le_left hs ((one_le_div (by positivity)).2 (by linarith))

theorem continuousOn_qss : ContinuousOn k.qss (Ici 0) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
  have := k.KM_pos
  have : (0 : ℝ) ≤ s := hs
  positivity

end Kin

/-- The free intermediate `S_j = A_j - B_j`. -/
noncomputable def subs (A B : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ := A j t - B j t

/-- The complexes `C_1, C_2, …`, with `C_0 = 0`. -/
noncomputable def cplx (A B : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j + 1, t => B j t - A (j + 1) t

/-- The distance `d_j = m(S_j) - C_{j+1}` of a complex from its quasi-steady-state value. -/
noncomputable def offs (k : Kin) (A B : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ := k.qss (subs A B j t) - cplx A B (j + 1) t

/-- The energy of the first `n` steps. -/
noncomputable def fullH (k : Kin) (A B : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range n, (prim k.qss (subs A B j t) + cplx A B (j + 1) t ^ 2 / 2)

/-- The dissipation of the first `n` steps. -/
noncomputable def fullY (k : Kin) (A B : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range n, (offs k A B j t ^ 2 + (cplx A B (j + 1) t - cplx A B j t) ^ 2)

namespace FullChain

variable {k : Kin} {S0 : ℝ} {A B : ℕ → ℝ → ℝ} (h : FullChain k S0 A B)
include h

theorem subs_nonneg (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ subs A B j t := sub_nonneg.2 (h.B_le_A j t ht)

theorem subs_le (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : subs A B j t ≤ S0 := by
  have h1 := h.le_dose j ht
  have h2 := h.nonneg (j + 1) t ht
  have h3 := h.A_le_B j t ht
  unfold subs; linarith

theorem cplx_nonneg (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cplx A B j t := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact sub_nonneg.2 (h.A_le_B j t ht)

theorem cplx_le (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : cplx A B j t ≤ k.E := by
  cases j with
  | zero => exact k.E_pos.le
  | succ j => exact h.C_le j t ht

theorem mass (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ∑ j ∈ range n, (subs A B j t + cplx A B (j + 1) t) ≤ S0 := by
  have : ∑ j ∈ range n, (subs A B j t + cplx A B (j + 1) t) = A 0 t - A n t := by
    rw [← Finset.sum_range_sub' (fun j => A j t)]
    exact Finset.sum_congr rfl fun j _ => by simp only [subs, cplx]; ring
  rw [this, h.zero]
  linarith [h.nonneg n t ht]

theorem mass_cplx (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ∑ j ∈ range n, cplx A B (j + 1) t ≤ S0 :=
  (Finset.sum_le_sum fun j _ => by linarith [h.subs_nonneg j ht]).trans (h.mass n ht)

theorem hasDerivAt_cplx (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (cplx A B (j + 1))
    (k.kon * (subs A B j t + k.KM) * offs k A B j t) t := by
  refine ((h.dB j t ht).fun_sub (h.dA j t ht)).congr_deriv ?_
  have h1 := k.kon_mul_KM
  have h2 := h.subs_nonneg j ht
  have h3 : k.KM + subs A B j t ≠ 0 := by have := k.KM_pos; positivity
  have h4 : (subs A B j t + k.KM) * k.qss (subs A B j t) = k.E * subs A B j t := by rw [Kin.qss]; field_simp; ring
  simp only [offs, subs, cplx] at h4 ⊢
  linear_combination (-k.kon) * h4 + (B j t - A (j + 1) t) * h1

theorem hasDerivAt_subs (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (subs A B j)
    (k.kcat * cplx A B j t - (k.kon * (subs A B j t + k.KM) * offs k A B j t + k.kcat * cplx A B (j + 1) t)) t := by
  have h1 := k.kon_mul_KM
  have h2 := h.subs_nonneg j ht
  have h3 : k.KM + subs A B j t ≠ 0 := by have := k.KM_pos; positivity
  have h4 : (subs A B j t + k.KM) * k.qss (subs A B j t) = k.E * subs A B j t := by rw [Kin.qss]; field_simp; ring
  have hB := h.dB j t ht
  cases j with
  | zero =>
    have hA : HasDerivAt (A 0) 0 t := by
      have : A 0 = fun _ => S0 := funext h.zero
      rw [this]; exact hasDerivAt_const t S0
    refine (hA.fun_sub hB).congr_deriv ?_
    simp only [offs, subs, cplx] at h4 ⊢
    linear_combination k.kon * h4 - (B 0 t - A (0 + 1) t) * h1
  | succ j =>
    refine ((h.dA j t ht).fun_sub hB).congr_deriv ?_
    simp only [offs, subs, cplx] at h4 ⊢
    linear_combination k.kon * h4 - (B (j + 1) t - A (j + 1 + 1) t) * h1

theorem hasDerivAt_fullH (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fullH k A B n)
    (∑ j ∈ range n, (-(k.kon * (subs A B j t + k.KM) * offs k A B j t ^ 2) -
      k.kcat * (cplx A B (j + 1) t + offs k A B j t) * (cplx A B (j + 1) t - cplx A B j t))) t := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h1 := (hasDerivAt_prim k.continuousOn_qss (h.subs_nonneg j ht)).comp t (h.hasDerivAt_subs j ht)
  have h2 := ((h.hasDerivAt_cplx j ht).fun_pow 2).div_const 2
  refine (h1.add h2).congr_deriv ?_
  have e : k.qss (subs A B j t) = cplx A B (j + 1) t + offs k A B j t := by rw [offs]; ring
  rw [e]
  push_cast
  ring

theorem fullH_deriv_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ range n, (-(k.kon * (subs A B j t + k.KM) * offs k A B j t ^ 2) -
      k.kcat * (cplx A B (j + 1) t + offs k A B j t) * (cplx A B (j + 1) t - cplx A B j t)) ≤
        -(k.kcat / 6 * fullY k A B n t) := by
  have hkc := k.kcat_pos
  have h1 := half_sum_le (C := fun j => cplx A B j t) rfl n
  have h2 : ∑ j ∈ range n, (-(k.kon * (subs A B j t + k.KM) * offs k A B j t ^ 2) -
      k.kcat * (cplx A B (j + 1) t + offs k A B j t) * (cplx A B (j + 1) t - cplx A B j t)) ≤
      ∑ j ∈ range n, (-(k.kcat * (offs k A B j t ^ 2 + offs k A B j t * (cplx A B (j + 1) t - cplx A B j t))) -
        k.kcat * (cplx A B (j + 1) t * (cplx A B (j + 1) t - cplx A B j t))) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 : k.kcat ≤ k.kon * (subs A B j t + k.KM) := by
      have := k.kon_mul_KM; have := k.koff_nonneg; have := mul_nonneg k.kon_pos.le (h.subs_nonneg j ht)
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (offs k A B j t))
    linarith
  refine h2.trans ?_
  rw [Finset.sum_sub_distrib]
  have h3 := mul_le_mul_of_nonneg_left h1 hkc.le
  have h4 : ∑ j ∈ range n, -(k.kcat * (offs k A B j t ^ 2 + offs k A B j t * (cplx A B (j + 1) t - cplx A B j t))) ≤
      ∑ j ∈ range n, (-(k.kcat / 6 * (offs k A B j t ^ 2 + (cplx A B (j + 1) t - cplx A B j t) ^ 2)) +
        k.kcat * (1 / 2 * (cplx A B (j + 1) t - cplx A B j t) ^ 2)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    set d := offs k A B j t
    set D := cplx A B (j + 1) t - cplx A B j t
    have : 0 ≤ k.kcat * (5 / 6 * d ^ 2 + d * D + 1 / 3 * D ^ 2) :=
      mul_nonneg hkc.le (by nlinarith [sq_nonneg (d + 3 / 5 * D), sq_nonneg D])
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib (f := fun j => k.kcat / 6 * _), ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at h4
  have h5 : ∑ j ∈ range n, k.kcat * (cplx A B (j + 1) t * (cplx A B (j + 1) t - cplx A B j t)) =
      k.kcat * ∑ j ∈ range n, cplx A B (j + 1) t * (cplx A B (j + 1) t - cplx A B j t) := by rw [Finset.mul_sum]
  unfold fullY
  linarith

omit h in
theorem fullY_nonneg (n : ℕ) (t : ℝ) : 0 ≤ fullY k A B n t :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem prim_qss_nonneg (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ prim k.qss (subs A B j t) :=
  le_prim (G := fun _ => 0) (G' := fun _ => 0) k.continuousOn_qss le_rfl (fun s _ => hasDerivAt_const s 0)
    (fun _ hs => k.qss_nonneg hs.1) ⟨h.subs_nonneg j ht, le_rfl⟩

theorem prim_qss_le (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : prim k.qss (subs A B j t) ≤ k.E / k.KM / 2 * subs A B j t ^ 2 :=
  prim_le (G := fun s => k.E / k.KM / 2 * s ^ 2) (G' := fun s => k.E / k.KM * s) k.continuousOn_qss (by simp)
    (fun s _ => ((hasDerivAt_pow 2 s).const_mul (k.E / k.KM / 2)).congr_deriv (by push_cast; ring))
    (fun _ hs => k.qss_le_mul hs.1) ⟨h.subs_nonneg j ht, le_rfl⟩

theorem fullH_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fullH k A B n t :=
  Finset.sum_nonneg fun j _ => add_nonneg (h.prim_qss_nonneg j ht) (by positivity)

theorem sum_sq_le_fullH (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ range n, cplx A B (j + 1) t ^ 2 ≤ 2 * fullH k A B n t := by
  rw [fullH, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by linarith [h.prim_qss_nonneg j ht]

theorem sum_sq_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : ∑ j ∈ range n, cplx A B (j + 1) t ^ 2 ≤ k.E * S0 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.mass_cplx n ht) k.E_pos.le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h.cplx_le _ ht) (h.cplx_nonneg _ ht)

theorem fullH_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : fullH k A B n t ≤ (k.E / k.KM / 2 * S0 + k.E / 2) * S0 := by
  have hKM := k.KM_pos
  have hE := k.E_pos
  have hS : 0 ≤ S0 := (h.subs_nonneg 0 ht).trans (h.subs_le 0 ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.mass n ht) (by positivity))
  rw [fullH, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := h.prim_qss_le j ht
  have h2 : subs A B j t ^ 2 ≤ S0 * subs A B j t := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (h.subs_le j ht) (h.subs_nonneg j ht)
  have h3 : cplx A B (j + 1) t ^ 2 ≤ k.E * cplx A B (j + 1) t := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (h.cplx_le _ ht) (h.cplx_nonneg _ ht)
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ k.E / k.KM / 2)
  have h5 : 0 ≤ k.E / k.KM / 2 * S0 * cplx A B (j + 1) t := mul_nonneg (by positivity) (h.cplx_nonneg _ ht)
  have h6 : 0 ≤ k.E / 2 * subs A B j t := mul_nonneg (by positivity) (h.subs_nonneg j ht)
  linarith

theorem sum_offs_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ range n, offs k A B j t ^ 2 ≤ 2 * k.E * (k.E / k.KM + 1) * S0 := by
  have hKM := k.KM_pos
  have hE := k.E_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.mass n ht) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hs := h.subs_nonneg j ht
  have h1 := k.qss_nonneg hs
  have h2 := k.qss_le hs
  have h3 := k.qss_le_mul hs
  have h4 := h.cplx_nonneg (j + 1) ht
  have h5 := h.cplx_le (j + 1) ht
  have h6 : offs k A B j t ^ 2 ≤ k.E * (k.qss (subs A B j t) + cplx A B (j + 1) t) := by
    unfold offs
    nlinarith [mul_nonneg h1 h4, mul_nonneg h1 (sub_nonneg.2 h2), mul_nonneg h4 (sub_nonneg.2 h5)]
  have h7 := mul_le_mul_of_nonneg_left h3 hE.le
  have h8 : 0 ≤ k.E * (k.E / k.KM * cplx A B (j + 1) t) := by positivity
  have h9 : 0 ≤ k.E * (k.E / k.KM * subs A B j t) := by positivity
  have h10 : 0 ≤ k.E * cplx A B (j + 1) t := by positivity
  have h11 : 0 ≤ k.E * subs A B j t := by positivity
  linarith

omit h in
/-- The energy is controlled by the dissipation, with a constant independent of `n` and `t`. -/
theorem exists_fullH_cube_le (k : Kin) (S0 : ℝ) (hS0 : 0 < S0) : ∃ M : ℝ, 0 < M ∧ ∀ A B : ℕ → ℝ → ℝ, FullChain k S0 A B →
    ∀ (n : ℕ) (t : ℝ), 0 ≤ t → fullH k A B n t ^ 3 ≤ M * fullY k A B n t := by
  have hKM := k.KM_pos
  have hE := k.E_pos
  set a : ℝ := k.E / k.KM / 2 * ((k.KM + S0) / k.E) ^ 2 * 2 + 1 / 2 with ha
  set Q : ℝ := 2 * k.E * (k.E / k.KM + 1) * S0 with hQ
  refine ⟨a ^ 3 * (4 * (4 * S0 ^ 4 + Q ^ 2)), by positivity, fun A B h n t ht => ?_⟩
  set X := ∑ j ∈ range n, cplx A B (j + 1) t ^ 2 with hX
  set Z := ∑ j ∈ range n, offs k A B j t ^ 2 with hZ
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hYZ : Z ≤ fullY k A B n t := Finset.sum_le_sum fun j _ => by linarith [sq_nonneg (cplx A B (j + 1) t - cplx A B j t)]
  have h1 : fullH k A B n t ≤ a * (X + Z) := by
    rw [hX, hZ, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hs := h.subs_nonneg j ht
    have h2 := h.prim_qss_le j ht
    have h3 := k.le_qss hs (h.subs_le j ht)
    have h4 : subs A B j t ^ 2 ≤ ((k.KM + S0) / k.E * k.qss (subs A B j t)) ^ 2 := pow_le_pow_left₀ hs h3 2
    have h5 : k.qss (subs A B j t) ^ 2 ≤ 2 * (cplx A B (j + 1) t ^ 2 + offs k A B j t ^ 2) := by
      have e : k.qss (subs A B j t) = cplx A B (j + 1) t + offs k A B j t := by rw [offs]; ring
      rw [e]; nlinarith [sq_nonneg (cplx A B (j + 1) t - offs k A B j t)]
    rw [mul_pow] at h4
    have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg _))
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ k.E / k.KM / 2)
    have h8 := sq_nonneg (offs k A B j t)
    rw [ha]
    linarith
  have h2 : X ^ 3 ≤ 4 * S0 ^ 4 * fullY k A B n t := by
    refine (sum_sq_cube_le (C := fun j => cplx A B j t) rfl (fun j => h.cplx_nonneg j ht) n (h.mass_cplx n ht)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun j _ => by linarith [sq_nonneg (offs k A B j t)]
  have h3 : Z ^ 3 ≤ Q ^ 2 * fullY k A B n t := by
    have h4 := h.sum_offs_le n ht
    calc Z ^ 3 = Z ^ 2 * Z := by ring
      _ ≤ Q ^ 2 * fullY k A B n t := mul_le_mul (pow_le_pow_left₀ hZ0 h4 2) hYZ hZ0 (by positivity)
  have h4 : (X + Z) ^ 3 ≤ 4 * (X ^ 3 + Z ^ 3) := by nlinarith [mul_nonneg (add_nonneg hX0 hZ0) (sq_nonneg (X - Z))]
  calc fullH k A B n t ^ 3 ≤ (a * (X + Z)) ^ 3 := pow_le_pow_left₀ (h.fullH_nonneg n ht) h1 3
    _ = a ^ 3 * (X + Z) ^ 3 := mul_pow _ _ _
    _ ≤ a ^ 3 * (4 * ((4 * S0 ^ 4 + Q ^ 2) * fullY k A B n t)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by ring

omit h in
/-- The sums that bound the linearisation errors have small time integrals. -/
theorem exists_antideriv_sum (k : Kin) (S0 : ℝ) (hS0 : 0 < S0) : ∃ K0 h0 : ℝ, 0 ≤ K0 ∧ 0 ≤ h0 ∧ ∀ A B : ℕ → ℝ → ℝ,
    FullChain k S0 A B → ∀ (n : ℕ) (η K T : ℝ), 0 ≤ η → 0 ≤ K → 0 ≤ T → ∃ b b' : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, HasDerivAt b (b' t) t) ∧
      (∀ t ∈ Icc 0 T, η * ∑ j ∈ range n, cplx A B (j + 1) t ^ 2 + K * fullY k A B n t ≤ b' t) ∧
      b T - b 0 ≤ K0 * η * (Real.sqrt T + 1) + K * h0 := by
  have hKM := k.KM_pos
  have hE := k.E_pos
  have hkc := k.kcat_pos
  obtain ⟨M, hM, hcube⟩ := exists_fullH_cube_le k S0 hS0
  set h0 : ℝ := (k.E / k.KM / 2 * S0 + k.E / 2) * S0 with hh0
  obtain ⟨K0, hK0, key⟩ := exists_antideriv (κ := k.kcat / 6) (a := 2) (M := M) (h0 := h0) (by positivity) (by norm_num) hM
  refine ⟨K0, h0 / (k.kcat / 6), hK0, by positivity, fun A B h n η K T hη hK hT => ?_⟩
  obtain ⟨b, b', h1, h2, h3⟩ := key (fullH k A B n) _ (fun t => ∑ j ∈ range n, cplx A B (j + 1) t ^ 2) (fullY k A B n)
    (fun t ht => h.hasDerivAt_fullH n ht) (fun t ht => h.fullH_nonneg n ht) (fun t ht => h.fullH_deriv_le n ht)
    (fun t ht => hcube A B h n t ht) (fun t ht => h.sum_sq_le_fullH n ht) (h.fullH_le n le_rfl) η K T hη hK hT
  exact ⟨b, b', h1, h2, h3.trans (le_of_eq (by ring))⟩

end FullChain

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
