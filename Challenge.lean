/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Dose-uniform reduction of long enzymatic pathways

A pathway of `L ≥ 1` identical irreversible Michaelis–Menten steps starts with the dose `S0 > 0` at the first step. It
is compared with a chain of `N L ≥ 1` stages with one variable each and one rate law `f`, the same for all stages. The
law belongs to the class `F`: it is `C²` on `[0, ∞)`, `f 0 = 0`, and its derivative is positive on `[0, ∞)`. The law
and the stage numbers may depend on the kinetic constants. They do not depend on the dose, and `f` does not depend on
`L`. The kinetic constants satisfy `k_on, k_cat, E > 0` and `k_off ≥ 0`.

The error `err` is the supremum over all times `t ≥ 0` of the absolute difference of the two final products, divided
by the dose. The uniform error `uErr` takes the supremum over all doses first and then the upper limit `L → ∞`. The
fixed-dose error `eFix` takes the upper limit first, at a fixed dose. A plan has stage density `ρ` when
`N L = ρ L + o(√L)`. The number `r²` is `Kin.rsq`, and `f_tQ` is the total quasi-steady-state law `Kin.fTQ`.

* `dose_uniform_reduction`: the main result, parts (1), (2) and (3).
* `exact_reduction`: an explicit chain whose error tends to `0` uniformly over all doses.
* `kernel_theorem`: part (0), on the equation that defines `λ_x` and the function `W`.
* `constants`: the range of `r²`, and the total quasi-steady-state law with its first two derivatives at `0`.
* `models_well_posed`: both models have exactly one solution, and `err` is a least upper bound over the times `t ≥ 0`
  for these solutions.
* `errors_well_defined`: the worst error over the doses and `eFix` are least upper bounds, and `0 ≤ eFix ≤ uErr ≤ 1`.
* `responses_well_defined`: for `θ > 1/c` the large-dose response `a(θ)` is a finite least upper bound and positive.
  For `ρ > 0` and a law with `f'(0) = ρ c`, the same holds for `b_f(θ)` if its terms are bounded above. The mismatch
  `respGap` is `1` if they are not.

The proofs in this file are placeholders.
-/

@[expose] public section

open Filter Topology Asymptotics Set

noncomputable section

namespace DoseUniformReductionLongEnzymaticPathwaysExactLaw

/-! ## Kinetic constants -/

/-- The kinetic constants of one enzyme step: `k_on, k_cat, E > 0` and `k_off ≥ 0`. -/
structure Kin where
  /-- The binding rate constant `k_on`. -/
  kon : ℝ
  /-- The catalytic rate constant `k_cat`. -/
  kcat : ℝ
  /-- The total amount `E` of the enzyme of one step. -/
  E : ℝ
  /-- The unbinding rate constant `k_off`. -/
  koff : ℝ
  kon_pos : 0 < kon
  kcat_pos : 0 < kcat
  E_pos : 0 < E
  koff_nonneg : 0 ≤ koff

/-- The Michaelis constant `K_M = (k_off + k_cat) / k_on`. -/
def Kin.KM (k : Kin) : ℝ := (k.koff + k.kcat) / k.kon

/-- The constant `c = k_cat E / (K_M + E)`. -/
def Kin.c (k : Kin) : ℝ := k.kcat * k.E / (k.KM + k.E)

/-- The number `r² = 1 / (1 - 2 k_cat E / (k_on (E + K_M)²))`. -/
def Kin.rsq (k : Kin) : ℝ := 1 / (1 - 2 * k.kcat * k.E / (k.kon * (k.E + k.KM) ^ 2))

/-- The total quasi-steady-state law `f_tQ(u) = (k_cat / 2) (E + K_M + u - √((E + K_M + u)² - 4 E u))`. -/
def Kin.fTQ (k : Kin) (u : ℝ) : ℝ :=
  k.kcat / 2 * (k.E + k.KM + u - Real.sqrt ((k.E + k.KM + u) ^ 2 - 4 * k.E * u))

/-! ## Rate laws -/

/-- The class `F` of admissible rate laws: `f` is `C²` on `[0, ∞)`, `f 0 = 0`, and `f' > 0` on `[0, ∞)`. At `0` the
derivative is the one from the right. The values of `f` at negative arguments play no role. -/
def IsLaw (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Ici 0) ∧ f 0 = 0 ∧ ∀ u, 0 ≤ u → 0 < derivWithin f (Ici 0) u

/-- The slope `f'(0)`, taken from the right. -/
def slope0 (f : ℝ → ℝ) : ℝ := derivWithin f (Ici 0) 0

/-- The second derivative `f''(0)`, taken from the right. -/
def curv0 (f : ℝ → ℝ) : ℝ := iteratedDerivWithin 2 f (Ici 0) 0

/-! ## The two models -/

/-- The net binding rate `v_i = k_on S_{i-1} (E - C_i) - k_off C_i` of step `i ≥ 1` at time `t`. -/
def flux (k : Kin) (S C : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  k.kon * S (i - 1) t * (k.E - C i t) - k.koff * C i t

/-- The functions `S_0, …, S_L` and `C_1, …, C_L` solve the full mass-action model of a pathway with `L ≥ 1`
enzymes and dose `S0` at all times `t ≥ 0`. At `t = 0` all variables other than `S_0` are `0`. Entries of `S` and
`C` with other indices play no role. -/
structure IsFull (k : Kin) (L : ℕ) (S0 : ℝ) (S C : ℕ → ℝ → ℝ) : Prop where
  init0 : S 0 0 = S0
  initS : ∀ i, 1 ≤ i → i ≤ L → S i 0 = 0
  initC : ∀ i, 1 ≤ i → i ≤ L → C i 0 = 0
  dS0 : ∀ t, 0 ≤ t → HasDerivWithinAt (S 0) (-(flux k S C 1 t)) (Ici 0) t
  dS : ∀ i, 1 ≤ i → i < L → ∀ t, 0 ≤ t →
    HasDerivWithinAt (S i) (k.kcat * C i t - flux k S C (i + 1) t) (Ici 0) t
  dSL : ∀ t, 0 ≤ t → HasDerivWithinAt (S L) (k.kcat * C L t) (Ici 0) t
  dC : ∀ i, 1 ≤ i → i ≤ L → ∀ t, 0 ≤ t →
    HasDerivWithinAt (C i) (flux k S C i t - k.kcat * C i t) (Ici 0) t

/-- The functions `x_0, …, x_n` solve the reduced chain with `n ≥ 1` stages, rate law `f` and dose `S0` at all times
`t ≥ 0`. They are nonnegative, so that `f` is only used on `[0, ∞)`. At `t = 0` all variables other than `x_0` are
`0`. -/
structure IsRed (f : ℝ → ℝ) (n : ℕ) (S0 : ℝ) (x : ℕ → ℝ → ℝ) : Prop where
  init0 : x 0 0 = S0
  init : ∀ i, 1 ≤ i → i ≤ n → x i 0 = 0
  nonneg : ∀ i, i ≤ n → ∀ t, 0 ≤ t → 0 ≤ x i t
  d0 : ∀ t, 0 ≤ t → HasDerivWithinAt (x 0) (-(f (x 0 t))) (Ici 0) t
  dx : ∀ i, 1 ≤ i → i < n → ∀ t, 0 ≤ t →
    HasDerivWithinAt (x i) (f (x (i - 1) t) - f (x i t)) (Ici 0) t
  dn : ∀ t, 0 ≤ t → HasDerivWithinAt (x n) (f (x (n - 1) t)) (Ici 0) t

/-! ## Errors and stage plans -/

/-- The error `E_L(f, n; S0) = sup_{t ≥ 0} |S_L(t) - x_n(t)| / S0`: the supremum over the times `t ≥ 0` of the
absolute difference of the final products of the pathway with `L` enzymes and of the reduced chain with `n` stages, as
a fraction of the dose. The theorem `models_well_posed` states that for `L, n ≥ 1`, `S0 > 0` and a law of the class
`F` both models have exactly one solution, so that this is the supremum over `t ≥ 0` for these two solutions. -/
def err (k : Kin) (f : ℝ → ℝ) (L n : ℕ) (S0 : ℝ) : ℝ :=
  sSup {y | ∃ (S C x : ℕ → ℝ → ℝ) (t : ℝ), IsFull k L S0 S C ∧ IsRed f n S0 x ∧ 0 ≤ t ∧
    y = |S L t - x n t| / S0}

/-- The worst error over the doses for a pathway with `L` enzymes and a chain with `n` stages:
`sup_{S0 > 0} E_L(f, n; S0)`. For `L, n ≥ 1` and a law of the class `F` it is a supremum of numbers in `[0, 1]`
(`errors_well_defined`). -/
def worstErr (k : Kin) (f : ℝ → ℝ) (L n : ℕ) : ℝ := sSup {y | ∃ S0 : ℝ, 0 < S0 ∧ y = err k f L n S0}

/-- The fixed-dose error `e(f, N) = sup_{S0 > 0} limsup_{L → ∞} E_L(f, N L; S0)`. The limit `L → ∞` is taken at a
fixed dose, before the supremum over the doses. For a law of the class `F` and a stage plan `N`, all errors with
`L ≥ 1` lie in `[0, 1]`, so the upper limit and the supremum are the usual ones. -/
def eFix (k : Kin) (f : ℝ → ℝ) (N : ℕ → ℕ) : ℝ :=
  sSup {y | ∃ S0 : ℝ, 0 < S0 ∧ y = limsup (fun L : ℕ => err k f L (N L) S0) atTop}

/-- The uniform error `U(f, N) = limsup_{L → ∞} sup_{S0 > 0} E_L(f, N L; S0)`. The supremum over the doses is taken
for each `L`, before the limit `L → ∞`, so the dose may grow with `L`. For a law of the class `F` and a stage plan
`N`, the numbers `worstErr k f L (N L)` with `L ≥ 1` lie in `[0, 1]`, so the upper limit is the usual one. -/
def uErr (k : Kin) (f : ℝ → ℝ) (N : ℕ → ℕ) : ℝ := limsup (fun L : ℕ => worstErr k f L (N L)) atTop

/-- A stage plan gives a positive number `N L` of stages for every pathway length `L ≥ 1`. The value `N 0` plays no
role. -/
def IsPlan (N : ℕ → ℕ) : Prop := ∀ L, 1 ≤ L → 1 ≤ N L

/-- The plan has `ρ` stages per enzyme: `N L = ρ L + o(√L)` as `L → ∞`. -/
def HasDensity (N : ℕ → ℕ) (ρ : ℝ) : Prop :=
  (fun L : ℕ => (N L : ℝ) - ρ * L) =o[atTop] fun L : ℕ => Real.sqrt L

/-! ## The mismatch function `W` -/

/-- The distribution function `Φ` of the standard normal law. -/
def Phi (z : ℝ) : ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

/-- `P(z, q) = (1/q) log(Φ(-z) + e^q Φ(z))` for `q ≠ 0`, and `P(z, 0) = Φ(z)`. -/
def P (z q : ℝ) : ℝ :=
  if q = 0 then Phi z else 1 / q * Real.log (Phi (-z) + Real.exp q * Phi z)

/-- For `x > 1`, the number `l` is a solution in `(1, ∞)` of the equation
`sup_{R > 0, z ∈ ℝ} (P(z, R) - P(z/√x, l R/x)) = 1 - 1/l`. The values of `P` here lie between `0` and `1`, so the
supremum is finite. -/
def IsLam (x l : ℝ) : Prop :=
  1 < l ∧ sSup {d | ∃ R z : ℝ, 0 < R ∧ d = P z R - P (z / Real.sqrt x) (l * R / x)} = 1 - 1 / l

open Classical in
/-- The solution `λ_x` of that equation for `x > 1`. The theorem `kernel_theorem` states that there is exactly one.
Where there is none the value is `1`. -/
def lam (x : ℝ) : ℝ := if h : ∃ l, IsLam x l then h.choose else 1

open Classical in
/-- The function `W` on `(0, ∞)`: `W(x) = 1 - 1/λ_x` for `x > 1`, `W(1) = 0`, and `W(x) = W(1/x)` for `0 < x < 1`. -/
def W (x : ℝ) : ℝ :=
  if x = 1 then 0 else if 1 < x then 1 - 1 / lam x else 1 - 1 / lam (1 / x)

/-- The number `D_0(x) = sup_{z ∈ ℝ} (Φ(z) - Φ(z/√x))`, used for `x > 1`. -/
def delta (x : ℝ) : ℝ := sSup {d | ∃ z : ℝ, d = Phi z - Phi (z / Real.sqrt x)}

/-- The number `λ_0(x) = 1 / (1 - D_0(x))`, used for `x > 1`. The theorem `kernel_theorem` states that then
`0 < D_0(x) < 1`. -/
def lam0 (x : ℝ) : ℝ := 1 / (1 - delta x)

open Classical in
/-- The factor `Λ` at the stage density `ρ > 0`:
`Λ = λ_{r²/ρ}` if `ρ < r²`, `Λ = 1` if `ρ = r²`, and `Λ = 1/λ_{ρ/r²}` if `ρ > r²`. -/
def Lam (k : Kin) (ρ : ℝ) : ℝ :=
  if ρ = k.rsq then 1 else if ρ < k.rsq then lam (k.rsq / ρ) else 1 / lam (ρ / k.rsq)

/-! ## The response to large doses -/

/-- The numbers `θ f(w/ρ) - w` for `w ≥ 0`. For a law `f` the choice `w = 0` gives the number `0`. -/
def respSet (f : ℝ → ℝ) (ρ θ : ℝ) : Set ℝ := {y | ∃ w : ℝ, 0 ≤ w ∧ y = θ * f (w / ρ) - w}

/-- The large-dose response `a(θ) = sup_{w ≥ 0} (θ f_tQ(w) - w)` of the full model. The theorem
`responses_well_defined` states that it is a finite supremum and positive for `θ > 1/c`. -/
def aResp (k : Kin) (θ : ℝ) : ℝ := sSup (respSet k.fTQ 1 θ)

/-- The large-dose response `b_f(θ) = sup_{w ≥ 0} (θ f(w/ρ) - w)` of the reduced chain with the law `f`, when this
supremum is finite. The supremum is `+∞` exactly when `respSet f ρ θ` is not bounded above. In `respGap` and in the
compared theorems the condition `BddAbove (respSet f ρ θ)` separates that case, and the value of `bResp` then plays no
role in them. -/
def bResp (f : ℝ → ℝ) (ρ θ : ℝ) : ℝ := sSup (respSet f ρ θ)

open Classical in
/-- The large-dose mismatch `1 - min(a(θ), b_f(θ)) / max(a(θ), b_f(θ))`, read as `1` if `b_f(θ) = +∞`. -/
def respGap (k : Kin) (f : ℝ → ℝ) (ρ θ : ℝ) : ℝ :=
  if BddAbove (respSet f ρ θ) then 1 - min (aResp k θ) (bResp f ρ θ) / max (aResp k θ) (bResp f ρ θ) else 1

/-! ## The main result -/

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
  sorry

/-- An exact reduction exists for all kinetic constants: the law `f(u) = f_tQ(r² u)` belongs to the class `F`, the
stage numbers `N L = ⌈r² L⌉` form a stage plan with `N L = r² L + o(√L)`, and the worst error over all doses of this
chain tends to `0` as `L → ∞`. -/
theorem exact_reduction (k : Kin) :
    IsLaw (fun u => k.fTQ (k.rsq * u)) ∧ IsPlan (fun L => ⌈k.rsq * L⌉₊) ∧ HasDensity (fun L => ⌈k.rsq * L⌉₊) k.rsq ∧
    Tendsto (fun L : ℕ => worstErr k (fun u => k.fTQ (k.rsq * u)) L ⌈k.rsq * L⌉₊) atTop (𝓝 0) := by
  sorry

/-! ## Part (0): the kernel theorem -/

/-- Part (0). Let `x > 1`. Then `0 < D_0(x) < 1`. The equation that defines `λ_x` has exactly one solution in
`(1, ∞)`, and `lam x` is this solution. It satisfies `λ_x > λ_0(x)`, and `W(x) > D_0(x)`. For every `l ≥ λ_0(x)` the
supremum of `P(z/√x, l R/x) - P(z, R)` over all `R > 0` and all real `z` is `1 - 1/l`. -/
theorem kernel_theorem (x : ℝ) (hx : 1 < x) :
    (0 < delta x ∧ delta x < 1) ∧ (∃! l, IsLam x l) ∧ IsLam x (lam x) ∧ lam0 x < lam x ∧ delta x < W x ∧
    ∀ l : ℝ, lam0 x ≤ l →
      IsLUB {d | ∃ R z : ℝ, 0 < R ∧ d = P (z / Real.sqrt x) (l * R / x) - P z R} (1 - 1 / l) := by
  sorry

/-! ## The constants, the two models and the errors -/

/-- The constants, for all kinetic constants: `1 < r² ≤ 2`, and the total quasi-steady-state law belongs to the class
`F` and is strictly concave on `[0, ∞)`, with `f_tQ'(0) = c` and `f_tQ''(0) = -2 c K_M / (K_M + E)²`. -/
theorem constants (k : Kin) :
    (1 < k.rsq ∧ k.rsq ≤ 2) ∧ IsLaw k.fTQ ∧ StrictConcaveOn ℝ (Ici 0) k.fTQ ∧ slope0 k.fTQ = k.c ∧
    curv0 k.fTQ = -(2 * k.c * k.KM) / (k.KM + k.E) ^ 2 := by
  sorry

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
  sorry

/-- For a law `f` of the class `F` the errors are what their definitions name. For `L, n ≥ 1` the number
`worstErr k f L n` is the least upper bound of `|S_L(t) - x_n(t)| / S0` over all doses `S0 > 0` and all times `t ≥ 0`,
and it lies in `[0, 1]`. For every stage plan `N` the number `e(f, N)` is the least upper bound over all doses
`S0 > 0` of the upper limits, and `0 ≤ e(f, N) ≤ U(f, N) ≤ 1`. -/
theorem errors_well_defined (k : Kin) (f : ℝ → ℝ) (hf : IsLaw f) :
    (∀ L n : ℕ, 1 ≤ L → 1 ≤ n →
      IsLUB {y | ∃ (S0 : ℝ) (S C x : ℕ → ℝ → ℝ) (t : ℝ), 0 < S0 ∧ IsFull k L S0 S C ∧ IsRed f n S0 x ∧ 0 ≤ t ∧
        y = |S L t - x n t| / S0} (worstErr k f L n) ∧
      worstErr k f L n ∈ Icc (0 : ℝ) 1) ∧
    ∀ N : ℕ → ℕ, IsPlan N →
      IsLUB {y | ∃ S0 : ℝ, 0 < S0 ∧ y = limsup (fun L : ℕ => err k f L (N L) S0) atTop} (eFix k f N) ∧
      0 ≤ eFix k f N ∧ eFix k f N ≤ uErr k f N ∧ uErr k f N ≤ 1 := by
  sorry

/-- The large-dose responses, for all kinetic constants. For `θ > 1/c` the number `a(θ)` is a finite least upper bound
and positive. If also `ρ > 0` and `f` is a law of the class `F` with `f'(0) = ρ c`, then `b_f(θ)` is positive whenever
it is finite, and the large-dose mismatch lies in `[0, 1]`. -/
theorem responses_well_defined (k : Kin) (θ : ℝ) (hθ : 1 / k.c < θ) :
    IsLUB (respSet k.fTQ 1 θ) (aResp k θ) ∧ 0 < aResp k θ ∧
    ∀ (ρ : ℝ) (f : ℝ → ℝ), 0 < ρ → IsLaw f → slope0 f = ρ * k.c →
      (BddAbove (respSet f ρ θ) → IsLUB (respSet f ρ θ) (bResp f ρ θ) ∧ 0 < bResp f ρ θ) ∧
      respGap k f ρ θ ∈ Icc (0 : ℝ) 1 := by
  sorry

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
