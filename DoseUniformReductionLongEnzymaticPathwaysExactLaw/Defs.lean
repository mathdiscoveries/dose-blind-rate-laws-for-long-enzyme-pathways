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
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Definitions

The same definitions as in `Challenge.lean`: the kinetic constants of one enzyme step, the full mass-action model of a
pathway, the reduced chain of one-variable stages, the errors, the mismatch function `W` and the large-dose responses.
Two more numbers, `Kin.d2tQ` and `Kin.R`, are used in the proofs only.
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

/-! ## Two numbers used in the proofs -/

/-- The number `-2 c K_M / (K_M + E)²`. The theorem `Kin.isLaw_fTQ` states that it is the second derivative of the
total quasi-steady-state law at `0`. -/
def Kin.d2tQ (k : Kin) : ℝ := -(2 * k.c * k.KM) / (k.KM + k.E) ^ 2

/-- The rescaled dose `R = 2 r² K_M S0 / (K_M + E)²`. -/
def Kin.R (k : Kin) (S0 : ℝ) : ℝ := 2 * k.rsq * k.KM * S0 / (k.KM + k.E) ^ 2

end DoseUniformReductionLongEnzymaticPathwaysExactLaw
