/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DoseUniformReductionLongEnzymaticPathwaysExactLaw.UniformExactness

/-!
# The main result

Parts VI and VII of the written proof and the last statement of part (3). For a stage plan of density `ρ > 0` the law
`f_tQ(Λ ρ u)/Λ` has the least uniform error. The parts are put together in `dose_uniform_reduction` and
`exact_reduction`.
-/

@[expose] public section

open Set Filter Topology Asymptotics Pointwise

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

theorem IsLaw.const_mul {f : ℝ → ℝ} (hf : IsLaw f) {a : ℝ} (ha : 0 < a) :
    IsLaw (fun u => a * f u) ∧ slope0 (fun u => a * f u) = a * slope0 f ∧ curv0 (fun u => a * f u) = a * curv0 f := by
  have h1 : ∀ u, 0 ≤ u → derivWithin (fun u => a * f u) (Ici 0) u = a * derivWithin f (Ici 0) u := fun u hu =>
    derivWithin_const_mul a (hf.hasDeriv hu).differentiableWithinAt
  refine ⟨⟨contDiffOn_const.mul hf.1, by simp [hf.2.1], fun u hu => ?_⟩, h1 0 le_rfl,
    iteratedDerivWithin_const_mul (self_mem_Ici) (uniqueDiffOn_Ici 0) a (hf.1 0 self_mem_Ici)⟩
  rw [h1 u hu]; exact mul_pos ha (hf.2.2 u hu)

variable {k : Kin} {f : ℝ → ℝ} {N : ℕ → ℕ} {ρ : ℝ}

theorem Lam_pos (hρ : 0 < ρ) : 0 < Lam k ρ := by
  rw [Lam_eq_best hρ]; exact best_pos (div_pos (one_pos.trans k.one_lt_rsq) hρ)

theorem Lam_rsq (k : Kin) : Lam k k.rsq = 1 := by rw [Lam, ite_eq_left rfl]

/-- The value of the bracket in Part VI of the written proof. -/
theorem one_sub_min_Lam (hρ : 0 < ρ) : 1 - min (Lam k ρ) (1 / Lam k ρ) = W (ρ / k.rsq) := by
  have hr := one_pos.trans k.one_lt_rsq
  rcases lt_trichotomy ρ k.rsq with h | h | h
  · have h1 : 1 < k.rsq / ρ := (one_lt_div hρ).2 h
    have h2 := one_lt_lam h1
    rw [W_density hρ, W_of_one_lt h1, Lam, ite_eq_right h.ne, ite_eq_left h, min_eq_right]
    exact ((div_le_one (one_pos.trans h2)).2 h2.le).trans h2.le
  · rw [h, Lam_rsq, div_self hr.ne', W_one]; norm_num
  · have h1 : 1 < ρ / k.rsq := (one_lt_div hr).2 h
    have h2 := one_lt_lam h1
    rw [W_of_one_lt h1, Lam, ite_eq_right h.ne', ite_eq_right h.le.not_gt, one_div_one_div, min_eq_left]
    exact ((div_le_one (one_pos.trans h2)).2 h2.le).trans h2.le

/-- The law `f_tQ(Λ ρ u)/Λ` belongs to the class `F`, is concave, and has the slope and the curvature at `0` of a best
law for fixed doses. -/
theorem bestLaw_spec (hρ : 0 < ρ) : IsLaw (fun u => k.fTQ (Lam k ρ * ρ * u) / Lam k ρ) ∧
    ConcaveOn ℝ (Ici 0) (fun u => k.fTQ (Lam k ρ * ρ * u) / Lam k ρ) ∧
    slope0 (fun u => k.fTQ (Lam k ρ * ρ * u) / Lam k ρ) = ρ * k.c ∧
    curv0 (fun u => k.fTQ (Lam k ρ * ρ * u) / Lam k ρ) = Lam k ρ * ρ ^ 2 * k.d2tQ := by
  have hΛ := Lam_pos (k := k) hρ
  set Λ := Lam k ρ
  have hs : 0 < Λ * ρ := by positivity
  obtain ⟨h1, h2, h3⟩ := k.fTQ_scaled hs
  obtain ⟨g1, g2, g3⟩ := h1.const_mul (one_div_pos.2 hΛ)
  have e : (fun u => k.fTQ (Λ * ρ * u) / Λ) = fun u => 1 / Λ * k.fTQ (Λ * ρ * u) := funext fun u => by ring
  rw [e]
  refine ⟨g1, ⟨convex_Ici 0, fun u hu v hv a b ha hb hab => ?_⟩, by rw [g2, h2]; field_simp, by rw [g3, h3]; field_simp⟩
  have hc := (strictConcaveOn_fTQ k).concaveOn.2 (mem_Ici.2 (mul_nonneg hs.le (mem_Ici.1 hu)))
    (mem_Ici.2 (mul_nonneg hs.le (mem_Ici.1 hv))) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have e2 : Λ * ρ * (a * u + b * v) = a * (Λ * ρ * u) + b * (Λ * ρ * v) := by ring
  rw [e2]
  have := mul_le_mul_of_nonneg_left hc (one_div_pos.2 hΛ).le
  linarith

theorem respSet_bestLaw (hρ : 0 < ρ) (θ : ℝ) :
    respSet (fun u => k.fTQ (Lam k ρ * ρ * u) / Lam k ρ) ρ θ = (1 / Lam k ρ) • respSet k.fTQ 1 θ := by
  have hΛ := Lam_pos (k := k) hρ
  set Λ := Lam k ρ
  ext y
  simp only [respSet, mem_smul_set, mem_ofPred_eq, smul_eq_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨_, ⟨Λ * w, by positivity, rfl⟩, ?_⟩
    have e : Λ * ρ * (w / ρ) = Λ * w := by field_simp
    rw [e, div_one]; field_simp
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨w / Λ, by positivity, ?_⟩
    have e : Λ * ρ * (w / Λ / ρ) = w := by field_simp
    rw [e, div_one]; field_simp

/-- The bracket in Part VI of the written proof, at each `θ > 1/c`. -/
theorem respGap_bestLaw (hρ : 0 < ρ) {θ : ℝ} (hθ : 1 / k.c < θ) :
    respGap k (fun u => k.fTQ (Lam k ρ * ρ * u) / Lam k ρ) ρ θ = W (ρ / k.rsq) := by
  have hΛ := Lam_pos (k := k) hρ
  have ha := aResp_pos hθ
  have hb : bResp (fun u => k.fTQ (Lam k ρ * ρ * u) / Lam k ρ) ρ θ = 1 / Lam k ρ * aResp k θ := by
    rw [bResp, respSet_bestLaw hρ, Real.sSup_smul_of_nonneg (one_div_pos.2 hΛ).le, smul_eq_mul, aResp]
  have hbd : BddAbove (respSet (fun u => k.fTQ (Lam k ρ * ρ * u) / Lam k ρ) ρ θ) := by
    rw [respSet_bestLaw hρ]; exact (bddAbove_respSet_fTQ k (theta_pos hθ).le).smul_of_nonneg (one_div_pos.2 hΛ).le
  rw [respGap, ite_eq_left hbd, hb, ← one_sub_min_Lam (k := k) hρ]
  congr 1
  rcases le_total (Lam k ρ) 1 with h | h
  · have h1 : 1 ≤ 1 / Lam k ρ := (one_le_div hΛ).2 h
    rw [min_eq_left (le_mul_of_one_le_left ha.le h1), max_eq_right (le_mul_of_one_le_left ha.le h1),
      min_eq_left (h.trans h1)]
    field_simp
  · have h1 : 1 / Lam k ρ ≤ 1 := (div_le_one hΛ).2 h
    rw [min_eq_right (mul_le_of_le_one_left ha.le h1), max_eq_left (mul_le_of_le_one_left ha.le h1),
      min_eq_right (h1.trans h)]
    field_simp

/-- Part VI of the written proof, the value of the uniform error. -/
theorem uErr_bestLaw (hρ : 0 < ρ) (hN : IsPlan N) (hd : HasDensity N ρ) :
    uErr k (fun u => k.fTQ (Lam k ρ * ρ * u) / Lam k ρ) N = W (ρ / k.rsq) := by
  obtain ⟨h1, h2, h3, h4⟩ := bestLaw_spec (k := k) hρ
  rw [uErr_eq_max hρ hN hd h1 h2 h3, (W_le_eFix_and hρ hN hd h1).2.2 ⟨h3, h4⟩]
  refine max_eq_left ((gapMax_isLUB hρ h1 h3).2 ?_)
  rintro _ ⟨θ, hθ, rfl⟩
  exact (respGap_bestLaw hρ hθ).le

/-- The last statement of part (3), the paragraph "Consequence" in Part V of the written proof. -/
theorem uErr_eq_W_iff (hρ : 0 < ρ) (hN : IsPlan N) (hd : HasDensity N ρ) (hf : IsLaw f) (hc : ConcaveOn ℝ (Ici 0) f)
    (hs : slope0 f = ρ * k.c) : uErr k f N = W (ρ / k.rsq) ↔
      curv0 f = Lam k ρ * ρ ^ 2 * curv0 k.fTQ ∧
      ∀ θ : ℝ, 1 / k.c < θ → BddAbove (respSet f ρ θ) ∧
        1 - W (ρ / k.rsq) ≤ bResp f ρ θ / aResp k θ ∧
        bResp f ρ θ / aResp k θ ≤ 1 / (1 - W (ρ / k.rsq)) := by
  obtain ⟨h1, h2⟩ := W_le_eFix_and hρ hN hd hf
  have hW : 0 < 1 - W (ρ / k.rsq) := sub_pos.2 (W_lt_one (div_pos hρ (one_pos.trans k.one_lt_rsq)))
  have hgap : ∀ θ : ℝ, 1 / k.c < θ → (respGap k f ρ θ ≤ W (ρ / k.rsq) ↔ BddAbove (respSet f ρ θ) ∧
      1 - W (ρ / k.rsq) ≤ bResp f ρ θ / aResp k θ ∧ bResp f ρ θ / aResp k θ ≤ 1 / (1 - W (ρ / k.rsq))) := fun θ hθ => by
    rw [respGap]
    split_ifs with hbd
    · have ha := aResp_pos hθ
      have hb := bResp_pos hρ hθ hf hs hbd
      have hw0 : 0 ≤ W (ρ / k.rsq) := W_nonneg (div_pos hρ (one_pos.trans k.one_lt_rsq))
      set w := W (ρ / k.rsq)
      rw [sub_le_comm, le_div_iff₀ (lt_max_of_lt_left ha), le_div_iff₀ ha, div_le_div_iff₀ ha hW, one_mul]
      simp only [hbd, true_and]
      constructor
      · intro h
        exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) hW.le).trans (h.trans (min_le_right _ _)), by
          rw [mul_comm]; exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hW.le).trans (h.trans (min_le_left _ _))⟩
      · rintro ⟨g1, g2⟩
        rw [mul_max_of_nonneg _ _ hW.le]
        refine max_le (le_min ?_ g1) (le_min (by rwa [mul_comm]) ?_) <;> nlinarith
    · simp only [hbd, false_and, iff_false, not_le]; linarith
  rw [uErr_eq_max hρ hN hd hf hc hs, k.isLaw_fTQ.2.2]
  constructor
  · intro h
    have h3 : eFix k f N = W (ρ / k.rsq) := le_antisymm (h ▸ le_max_left _ _) h1
    exact ⟨(h2.1 h3).2, fun θ hθ => (hgap θ hθ).1
      (((gapMax_isLUB hρ hf hs).1 ⟨θ, hθ, rfl⟩).trans (h ▸ le_max_right _ _))⟩
  · rintro ⟨h3, h4⟩
    rw [h2.2 ⟨hs, h3⟩]
    refine max_eq_left ((gapMax_isLUB hρ hf hs).2 ?_)
    rintro _ ⟨θ, hθ, rfl⟩
    exact (hgap θ hθ).2 (h4 θ hθ)

theorem tendsto_err_of_worstErr (hf : IsLaw f) (hN : IsPlan N) (h : Tendsto (fun L => worstErr k f L (N L)) atTop (𝓝 0))
    {S0 : ℝ} (hS0 : 0 < S0) : Tendsto (fun L => err k f L (N L) S0) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun L => err_nonneg k f L (N L) hS0)
    ((eventually_ge_atTop 1).mono fun L hL => err_le_worstErr hf hL (hN L hL) hS0)

/-- The "if" half of part (1), for the law `f_tQ(r² u)` itself. -/
theorem tendsto_worstErr_fTQ (hN : IsPlan N) (hd : HasDensity N k.rsq) :
    Tendsto (fun L => worstErr k (fun u => k.fTQ (k.rsq * u)) L (N L)) atTop (𝓝 0) := by
  have hr := one_pos.trans k.one_lt_rsq
  have hf := (k.fTQ_scaled hr).1
  have h := uErr_bestLaw (k := k) hr hN hd
  rw [Lam_rsq, div_self hr.ne', W_one] at h
  simp only [one_mul, div_one] at h
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun L => ha.trans_le (worstErr_nonneg k _ L (N L)),
    fun a ha => eventually_lt_of_limsup_lt (lt_of_eq_of_lt h ha) (isBoundedUnder_of_eventually
      (worstErr_eventually_le_one hf hN))⟩

theorem IsRed.congr {f g : ℝ → ℝ} (h : ∀ u, 0 ≤ u → f u = g u) {n : ℕ} {S0 : ℝ} {x : ℕ → ℝ → ℝ} (hx : IsRed f n S0 x) :
    IsRed g n S0 x where
  init0 := hx.init0
  init := hx.init
  nonneg := hx.nonneg
  d0 := fun t ht => by rw [← h _ (hx.nonneg 0 (Nat.zero_le n) t ht)]; exact hx.d0 t ht
  dx := fun i hi hin t ht => by
    rw [← h _ (hx.nonneg (i - 1) (by omega) t ht), ← h _ (hx.nonneg i hin.le t ht)]; exact hx.dx i hi hin t ht
  dn := fun t ht => by rw [← h _ (hx.nonneg (n - 1) (Nat.sub_le n 1) t ht)]; exact hx.dn t ht

/-- The errors depend only on the values of the law on `[0, ∞)`. -/
theorem worstErr_congr (k : Kin) {f g : ℝ → ℝ} (h : ∀ u, 0 ≤ u → f u = g u) (L n : ℕ) :
    worstErr k f L n = worstErr k g L n := by
  have h1 : ∀ S0 x, IsRed f n S0 x ↔ IsRed g n S0 x := fun S0 x =>
    ⟨fun hx => hx.congr h, fun hx => hx.congr fun u hu => (h u hu).symm⟩
  simp only [worstErr, err, h1]

/-- The main result.

For `x > 1` the number `lam x` is the only solution in `(1, ∞)` of the equation in `IsLam`. For all kinetic constants
`k`:

1. Uniform exactness. For a law `f` of the class `F` and any stage plan `N`, the worst error over all doses tends to
   `0` as `L → ∞` if and only if `N L = r² L + o(√L)` and `f(u) = f_tQ(r² u)` for all `u ≥ 0`.
2. Uniformity over the doses costs nothing. For `ρ > 0` and any stage plan with `N L = ρ L + o(√L)`, the least value
   of the uniform error `U(f, N)` over all laws of the class `F` is `W(ρ/r²)`. This is also the least value of the
   fixed-dose error `e(f, N)`. The law `f(u) = f_tQ(Λ ρ u) / Λ` belongs to the class `F` and attains the least uniform
   error.
3. Concave laws. Let `ρ` and `N` be as in 2, and let `f` be a law of the class `F` that is concave on `[0, ∞)`, with
   `f'(0) = ρ c`. Then `U(f, N)` is the maximum of `e(f, N)` and of the supremum over `θ > 1/c` of the large-dose
   mismatch `1 - min(a(θ), b_f(θ)) / max(a(θ), b_f(θ))`, which is read as `1` if `b_f(θ) = +∞`. Such a law attains the
   minimum in 2 if and only if `f''(0) = Λ ρ² f_tQ''(0)` and, for all `θ > 1/c`, `b_f(θ)` is finite and
   `1 - W(ρ/r²) ≤ b_f(θ) / a(θ) ≤ 1 / (1 - W(ρ/r²))`. -/
theorem dose_uniform_reduction :
    (∀ x : ℝ, 1 < x → IsLam x (lam x) ∧ ∀ l, IsLam x l → l = lam x) ∧
    ∀ k : Kin,
      (∀ (f : ℝ → ℝ) (N : ℕ → ℕ), IsLaw f → IsPlan N →
        (Tendsto (fun L => worstErr k f L (N L)) atTop (𝓝 0) ↔
          HasDensity N k.rsq ∧ ∀ u, 0 ≤ u → f u = k.fTQ (k.rsq * u))) ∧
      ∀ (ρ : ℝ) (N : ℕ → ℕ), 0 < ρ → IsPlan N → HasDensity N ρ →
        IsLeast {y | ∃ f, IsLaw f ∧ y = uErr k f N} (W (ρ / k.rsq)) ∧
        IsLeast {y | ∃ f, IsLaw f ∧ y = eFix k f N} (W (ρ / k.rsq)) ∧
        IsLaw (fun u => k.fTQ (Lam k ρ * ρ * u) / Lam k ρ) ∧
        uErr k (fun u => k.fTQ (Lam k ρ * ρ * u) / Lam k ρ) N = W (ρ / k.rsq) ∧
        ∀ f, IsLaw f → ConcaveOn ℝ (Ici 0) f → slope0 f = ρ * k.c →
          uErr k f N = max (eFix k f N) (sSup {y | ∃ θ : ℝ, 1 / k.c < θ ∧ y = respGap k f ρ θ}) ∧
          (uErr k f N = W (ρ / k.rsq) ↔
            curv0 f = Lam k ρ * ρ ^ 2 * curv0 k.fTQ ∧
            ∀ θ : ℝ, 1 / k.c < θ → BddAbove (respSet f ρ θ) ∧
              1 - W (ρ / k.rsq) ≤ bResp f ρ θ / aResp k θ ∧
              bResp f ρ θ / aResp k θ ≤ 1 / (1 - W (ρ / k.rsq))) := by
  refine ⟨fun x hx => ⟨isLam_lam hx, fun l hl => isLam_unique hx hl (isLam_lam hx)⟩, fun k => ⟨fun f N hf hN => ?_,
    fun ρ N hρ hN hd => ?_⟩⟩
  · constructor
    · intro h
      have hd := (density_of_tendsto_zero hN hf one_pos (tendsto_err_of_worstErr hf hN h one_pos)).1
      exact ⟨hd, fun u hu => eq_fTQ_of_exact hN hf hd h hu⟩
    · rintro ⟨hd, h⟩
      exact (tendsto_worstErr_fTQ hN hd).congr fun L => (worstErr_congr k h L (N L)).symm
  · obtain ⟨h1, h2, h3, h4⟩ := bestLaw_spec (k := k) hρ
    have h5 := (W_le_eFix_and hρ hN hd h1).2.2 ⟨h3, h4⟩
    have h6 := uErr_bestLaw (k := k) hρ hN hd
    refine ⟨⟨⟨_, h1, h6.symm⟩, ?_⟩, ⟨⟨_, h1, h5.symm⟩, ?_⟩, h1, h6, fun f hf hc hs =>
      ⟨uErr_eq_max hρ hN hd hf hc hs, uErr_eq_W_iff hρ hN hd hf hc hs⟩⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact (W_le_eFix_and hρ hN hd hf).1.trans (eFix_le_uErr hf hN)
    · rintro _ ⟨f, hf, rfl⟩
      exact (W_le_eFix_and hρ hN hd hf).1

/-- An exact reduction exists for all kinetic constants: the law `f(u) = f_tQ(r² u)` belongs to the class `F`, the
stage numbers `N L = ⌈r² L⌉` form a stage plan with `N L = r² L + o(√L)`, and the worst error over all doses of this
chain tends to `0` as `L → ∞`. -/
theorem exact_reduction (k : Kin) :
    IsLaw (fun u => k.fTQ (k.rsq * u)) ∧ IsPlan (fun L => ⌈k.rsq * L⌉₊) ∧ HasDensity (fun L => ⌈k.rsq * L⌉₊) k.rsq ∧
    Tendsto (fun L : ℕ => worstErr k (fun u => k.fTQ (k.rsq * u)) L ⌈k.rsq * L⌉₊) atTop (𝓝 0) := by
  have hr := one_pos.trans k.one_lt_rsq
  exact ⟨(k.fTQ_scaled hr).1, isPlan_ceil k, hasDensity_ceil hr.le,
    tendsto_worstErr_fTQ (isPlan_ceil k) (hasDensity_ceil hr.le)⟩

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
