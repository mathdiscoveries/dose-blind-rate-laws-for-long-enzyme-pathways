# The Lean proof beside the written proof

This file goes through `proof.md` from its opening paragraphs to Part VII. For each lemma or separate argument it names the Lean
theorem that proves it, or the one that replaces it. "Replaced" means that Lean proves something else that is enough for the same
purpose, and the entry says what. All names are in the namespace `DoseUniformReductionLongEnzymaticPathwaysExactLaw`. The last
column gives the file in the folder of the same name.

**Setting.** `k` is any set of kinetic constants (`Kin`), and times satisfy `t ≥ 0`. A law is a function of the class F (`IsLaw f`).
A plan of density `ρ` is a stage plan `N` with `N_L = ρL + o(√L)` and `ρ > 0`. The entries are stated for these objects unless they
say otherwise.

**Notation.** `Phi`, `phi`, `P`, `W` are `Φ`, `φ`, `P`, `W`, and `P*(z,q)` is written `P z (-q)`. `haz` is the function `h` of Part I,
`mu z` is `φ(z)/(Φ(z)Φ(-z))`, and `kl a v` is `kl(a|v)`. `delta x`, `lam0 x`, `lam x` are `D_0`, `λ_0`, `λ_x`. `gapSup x l` is `m_+(l)`, and
`gap x l z R` is the difference `P(z,R) - P(z/√x, lR/x)` whose supremum it is. `errSup x l` is the supremum of
`|P(z,R) - P(z/√x, lR/x)|` over `R > 0` and real `z`, and `best x` is `λ_x` for `x > 1`, `1` for `x = 1` and `1/λ_{1/x}` for `0 < x < 1`.
`slope0 f` and `curv0 f` are `f'(0)` and `f''(0)`, and `k.d2tQ` is the number `f_tQ''(0)`. `k.beta` is `r²κ`, so `k.R S0 = k.beta * S0` is `R`,
and `redBeta f` is `-f''(0)/f'(0)`. `FullChain k S0 A B` is the system (2.2) for infinitely many stages, with `A L = G_L` and
`B L = A_{L+1}`, and `RedChain f S0 M` is the system (2.1), with `M n = G_n`. `prodS k S0 L t` is `S_L(t)` and `prodR f S0 n t` is
`x_n(t)`. `front g m t` is `B_g(t;m)`, and `gapMax k f ρ` is the supremum `Br` of the bracket.
`psi β u` is `(1 - e^{-βu})/β` for `β ≠ 0` and `u` for `β = 0`. Lean states a bound for a time integral over `[0,T]` by a function `b`
whose derivative is at least the integrand on `[0,T]`, with a bound for `b(T) - b(0)`.

## Where the routes differ

1. **Proposition A.** The written proof builds comparison functions from an explicit solution of (3.1) and keeps track of the dose.
   Lean proves the limit at one dose at a time. At a fixed dose the pathway, and a chain with any law, are each a linear chain of pairs
   with small errors (`TransportData`). In the variable `χ = psi β` of that chain, with the start value `χ_0 > 0`, cut the chain at a
   stage `n`. At a fixed time the numbers `(χ_L - χ_{L+1})/χ_0` for `L < n`, together with `χ_n/χ_0`, are the weights of a probability
   law, and Mathlib's continuity theorem for characteristic functions gives its normal limit.
2. **Bounded doses.** In units of the dose, the products of the pathway and of a chain with a concave law do not increase with the
   dose, and each lies below the product of its linear system. So finitely many doses and the linear system give all doses in `(0,K]`
   at once (`uniform_of_antitone`). For the chain Lean proves this for concave laws with `f''(0) < 0`. Uniformity over bounded doses is
   used only for such laws, in Case 3 of Part V.
3. **The comparison for the full model.** The test functions of Lemma 8 have a free second component. Lean takes the
   quasi-steady-state value for it. This is admissible when the derivatives of the test functions are monotone in the stage.
4. **Large doses.** The smoothed minimum of Lemma 9 and the function `Th` of Lemma 10(b) are replaced by exponential test functions.
   One theorem on functions `Y` with `Obeys g S0 n Y` then covers the chain and the pathway. The loss in the lower bound does not grow with `t`.
5. **The kernel theorem.** The equation for `λ_x` is solved on `[1,x]`. The limit `R → ∞` is replaced by explicit pairs `z, R` and by a
   bound `K/R`.
6. **No subsequences in Part VII.** If the error tends to `0` at one dose, then the stage plan has the density `r²` and `f'(0) = r²c`.

## Opening paragraphs

| Written proof | Lean | Status | File |
|---|---|---|---|
| (0.1) | `P_neg`: `P(z,-q) = 1 - P(-z,q)` for all real `z` and `q` | proved | `Entropy.lean` |
| `P(z,·)` is strictly increasing | `P_strictMono_right`, on the whole real line. It comes from `log_mix_eq` and not from the convexity of `K_z` | proved another way | `Entropy.lean` |
| `K_z` is strictly convex with `0 < K_z'' ≤ 1/4`, and `dP/dq ≤ 1/8` | `mul_P_le`: `q'P(z,q') ≤ qP(z,q) + (q'-q)`, and `P_sub_le`: `P(z,q') - P(z,q) ≤ 1 - q/q'`, both for `0 < q ≤ q'`. `P_le_add`: `P(z,q) ≤ Φ(z) + q` for `0 < q ≤ 1`. These bounds are used in place of `1/8` | replaced | `Normal.lean`, `Entropy.lean` |
| `P` and `P*` increase in `z` with limits `0` and `1` | `P_strictMono_left'`, `tendsto_P_atBot`, `tendsto_P_atTop`, for every real `q` | proved | `Entropy.lean`, `UniformLimit.lean`, `LimitArg.lean` |

## Part I

| Written proof | Lean | Status | File |
|---|---|---|---|
| `D_0` is attained at some `z0 > 0` with `φ(z0/√x) = √x φ(z0)` | `exists_delta_eq`, for `x > 1`, with `z0 = √x y` and `y > 0`. That `z0` is the only maximiser, and the sign of `D` for `y < 0`, are not needed: one maximiser is enough for Lemma 2 | replaced | `Overshoot.lean` |
| `0 < D_0 < 1` and `λ_0 > 1` | `delta_pos` for `x > 1`, `delta_le_half`: `D_0 ≤ 1/2` for `x ≥ 1`, and `one_lt_lam0` for `x > 1` | proved | `Overshoot.lean`, `Kernel.lean` |
| `h(y) < y + 1/y` and `(h(y)/y)' < 0` for `y > 0` | `mul_haz_lt`: `v h(v) < 1 + v²` for every real `v`, and `haz_div_strictAntiOn`: `h(v)/v` is strictly decreasing for `v > 0`. The negative derivative is a step in its proof | proved | `Density.lean` |
| (1.1) | `haz_le_sqrt_mul` for `x ≥ 1` and every real `z`. The strict form is `haz_mul_lt`: `h(sv) < s h(v)` for `s > 1` and `v > 0` | proved | `Kernel.lean`, `Density.lean` |
| Lemma 1, `m_+` is nonincreasing and continuous | `gapSup_anti` for `0 < l ≤ l'`; `gapSup_le_add`: `m_+(l) ≤ m_+(l') + 1 - l/l'` for `0 < l ≤ l'`, in place of the bound with logarithms; `continuousOn_gapSup'` on `[1,∞)` | proved | `Solvable.lean`, `Overshoot.lean` |
| Lemma 1, `m_+(1) ≥ D_0` | `delta_le_gapSup`: `m_+(l) ≥ D_0` for `x > 1` and `l > 0` | proved | `Overshoot.lean` |
| Lemma 1, the bound for large `λ` | `gapSup_self_lt`: `m_+(x) < 1 - 1/x` for `x > 1`. So `exists_isLam` finds a solution in `(1,x)` by the intermediate value theorem on `[1,x]`. `gapSup_two_le`: `m_+(2) ≤ 1/2`, which gives `λ_x ≤ 2` in `lam_le_two` | replaced | `Overshoot.lean` |
| Lemma 1, the statement | `existsUnique_isLam`, and `isLam_lam` for the number `lam x`, both for `x > 1` | proved | `Overshoot.lean` |
| Lemma 2, `m_+(λ_0) > D_0` | `delta_lt_gapSup`: `m_+(l) > D_0` for `x > 1`, `l > 0` and `l(1-D_0) ≤ 1`. The expansion for `R → 0` is `tendsto_P_slope` | proved | `Overshoot.lean`, `Entropy.lean` |
| Lemma 2, the statement | `delta_lt_W`: `W(x) > D_0`, and `kernel_theorem` for `λ_x > λ_0` | proved | `Overshoot.lean`, `Kernel.lean` |
| Lemma 3 | `kl_undershoot`: `x kl(p + 1 - 1/l \| Φ(-v)) ≥ l kl(p \| Φ(-√x v))` for `1 < l ≤ x`, `v > 0` and `Φ(-√x v) ≤ p ≤ 1/l`, if `Φ(z) - Φ(z/√x) ≤ 1 - 1/l` for all real `z`. With `y = √x v` and `l = λ_0` this is the written inequality for `y > 0`. It has the parameter `l` in place of `λ_0`, so that Lemma 4 follows for all `l` up to `x` at once. The case `y ≤ 0` is not needed, because `undershoot_le` treats `z ≥ 0` directly | replaced | `Undershoot.lean` |
| Lemma 3, the sign of `H'` for y > 0 | `undershoot_slope` | proved in this range, as above | `Undershoot.lean` |
| The Gibbs variational formula | `log_mix_eq`: `log(Φ(-z) + e^qΦ(z)) = qp - kl(p\|Φ(z)) + kl(p\|tilt z q)` for all real `z, q, p`, where `tilt z q` is the maximiser. `log_mix_ge` is the inequality for `0 ≤ p ≤ 1`, and `log_mix_tilt` is the case of equality | proved | `Entropy.lean` |
| Lemma 4, `M(R) ≥ 0`, (1.2) and the upper bound for `λ = λ_0` | `undershoot_le`: `P(z/√x, lR/x) - P(z,R) ≤ 1 - 1/l` for `R > 0`, all real `z` and `1 < l ≤ x`, if `Φ(z) - Φ(z/√x) ≤ 1 - 1/l` for all real `z`. For `z < 0` the two choices of `a` in (1.2) are made at the minimiser `b` only, which is the tilted probability `tilt (z/√x) (lR/x)`. For `z ≥ 0` the bound follows from the monotonicity of `P` and `P_sub_le` | proved | `Undershoot.lean`, `Normal.lean` |
| Lemma 4, the upper bound for `λ > λ_0` | `kernel_upper`, for `x > 1` and every `l ≥ λ_0(x)`. For `l > x` it uses the case `l = x` and `mul_P_le`, the integrated form of the bound for `Gm'` | proved | `Kernel.lean`, `Normal.lean` |
| Lemma 4, the statement | The last part of `kernel_theorem`, as a least upper bound | proved | `Kernel.lean` |
| Lemma 5, `z ≥ 0` | `one_sub_P_zero_le`: `1 - P(0,q) ≤ (log 2)/q` for `q > 0` | proved | `Attain.lean` |
| Lemma 5, `z ≤ 0` | `log_Phi_neg_ge`: `log Φ(-v) ≥ -(v+1)²/2 - log √(2π)`, and `log_Phi_neg_le`: `log Φ(-v) ≤ -v²/2`, for `v ≥ 0`. They are used directly in the next two entries. The limit of `P(z,R)` is not stated | replaced | `Undershoot.lean` |
| (1.3) | `exists_gap_le_div`: for `x, l > 1` there is `K` with `P(z,R) - P(z/√x, lR/x) ≤ K/R` for all real `z` and `R > 0`. This is the use of (1.3) in Lemma 6. The case `z < 0` is `mul_gap_le_of_neg` | replaced | `Attain.lean` |
| (1.4) | `exists_undershoot`: for `x, l, e > 0` some `z` and `R > 0` have `P(z/√x, lR/x) - P(z,R) > 1 - 1/l - e`. `exists_overshoot`: for `x, g, e > 0` some `z` and `R > 0` have `P(z,R) - P(z/√x, gR/x) > 1 - g - e` | replaced | `Undershoot.lean`, `Kernel.lean` |
| Lemma 6, the supremum is attained | `exists_gapSup_eq`, for `x, l > 1` with `D_0 < m_+(l)` | proved | `Attain.lean` |
| Lemma 6, the statement | `W_lt_gapSup`, for `x > 1` and every real `l < λ_x` | proved | `Kernel.lean` |

## Part II

| Written proof | Lean | Status | File |
|---|---|---|---|
| (2.1) | `RedChain`, with `exists_redChain` for `S0 ≥ 0`. `RedChain.isRed`: for `n ≥ 1` it gives a solution of the reduced chain with `n` stages | proved | `RedChain.lean`, `WellPosed.lean` |
| (2.2) | `FullChain`, with `exists_fullChain` for `S0 ≥ 0`. `FullChain.isFull`: for `L ≥ 1` it gives a solution of the pathway with `L` enzymes | proved | `FullChain.lean`, `WellPosed.lean` |
| Solutions exist for all times and are unique, used without comment | `exists_global_solution`, `IsFull.unique` for `L ≥ 1`, `IsRed.unique` for `n ≥ 1`; the compared theorem is `models_well_posed` | proved | `Ode.lean`, `WellPosed.lean` |
| `S_i ≥ 0`, `0 ≤ C_i < E` | The fields `B_le_A`, `A_le_B` and `C_le` of `FullChain`: `0 ≤ C_i ≤ E`. The strict bound is not needed | replaced | `FullChain.lean` |
| `G_i` is nondecreasing in `t`, `0 ≤ G_i ≤ S0` | `FullChain.mono`, `FullChain.le_dose`, `RedChain.mono`, `RedChain.le_dose`, and the fields `nonneg` | proved | `FullChain.lean`, `RedChain.lean`, `LimitArg.lean` |
| `C_*(U) = f_tQ(U)/k_cat` is the root of `g(U,·)` | `Kin.bind` is `C_*`. `Kin.kcat_mul_bind`, `Kin.bind_eq`, which is `g(U,C_*) = 0` divided by `k_on`, and `Kin.flux_bind`: the binding flux at `C_*(U)` is `f_tQ(U)` | proved | `TqLaw.lean` |
| `0 ≤ C_* < E`, `C_*(U) ≤ U`, `C_*' ≤ c/k_cat` | `Kin.bind_nonneg` and `Kin.bind_le` for `U ≥ 0`, `Kin.bind_lt`, and `Kin.hasDerivAt_bind` for the derivative. In place of its bound `Kin.dTQ_pos` is used, that the derivative is positive | replaced | `TqLaw.lean` |
| `∂g/∂C ≤ -k` | `coupled_nonneg`: if `X' ≥ -αX + βU` and `U' ≥ κ(X - U)` with functions `α ≥ 0` and `0 ≤ β ≤ K` and constants `K` and `κ ≥ 0`, and `X` and `U` are nonnegative at time `0`, then both stay nonnegative. It replaces the use of this bound and the first contact time | replaced | `Compare.lean` |
| Lemma 7 | `RedChain.le_of_super` for (a) and `RedChain.ge_of_sub` for (b), for test functions of all stages on `[0,∞)`, any law that is nondecreasing on `[0,∞)`, and inequalities that need not be strict. In (a) Lean asks for `f(Z_{i-1} - Z_i) ≤ Z_i'` at all times | replaced | `Compare.lean` |
| Lemma 8 | `FullChain.le_of_super` for (a) and `FullChain.ge_of_sub` for (b), with `Cb_i = C_*(U_i)`, for test functions `Z_0, Z_1, …` on `[0,∞)` with `Z_i ≤ Z_{i-1}` whose derivatives are nonincreasing in `i` for (a) and nondecreasing in `i` for (b). The initial conditions at a later time `T2` are not needed | replaced | `Compare.lean` |

`Obeys g S0 n Y` says that `0 ≤ Y(t) ≤ S0` for `t ≥ 0` and that `Y` satisfies both comparisons of the last entry with the law `g`.
`FullChain.obeys` gives it for the pathway with `g = f_tQ`, and `RedChain.obeys` for the chain with any law `g` of the class F.

## Part III

| Written proof | Lean | Status | File |
|---|---|---|---|
| (3.1) and (3.2), the functions `Q` and `psi` | `psi_P`: `psi β` turns the profile `S0 P(z,-βS0)` into `psi(β,S0) Φ(z)`. No comparison functions are built | replaced | `Psi.lean` |
| Proposition A, the chain, upper and lower bound | `RedChain.transportData`: in the variable `psi β` with `β = redBeta f`, pairs of neighbouring stages satisfy `TransportData`. The errors come from `IsLaw.sub_psi_le`: for all `U, ε > 0` there is `K` with `\|f(x) - f'(0) psi(β,x)\| ≤ εx² + Kx⁴` on `[0,U]`. Their sums have small time integrals by `RedChain.exists_antideriv_sum` and `RedChain.err_sum` | replaced | `RedLinear.lean`, `Psi.lean`, `Transport.lean` |
| (3.3) and the choice of `Dc` and `κ` | `Kin.beta_cancel`: the identity for `β = k.beta` by which the quadratic terms of `(k_on E + k_off) fullE1 + k_cat fullE2` cancel on the line `S = (K_M/E) C`. `Kin.lin_err` bounds what is left. `Kin.speed_eq` and `Kin.two_spread_eq`: the speed is `c` and twice the spreading rate is `c/r²` | replaced | `FullLinear.lean`, `UniformLimit.lean` |
| Proposition A, the full model, upper and lower bound | `FullChain.transportData`: in the variable `psi β` the full model satisfies `TransportData`. The bounds for the errors are `FullChain.main_err_le` and `FullChain.one_err_le`, and `FullChain.exists_antideriv_sum` bounds the time integrals of their sums | replaced | `FullLinear.lean`, `FullEnergy.lean`, `Decay.lean`, `Transport.lean` |
| The normal limit of both models | `TransportData.transport_charFun`, `TransportData.tendsto_seq` and `TransportData.uniform`: for a chain with `TransportData`, `χ_L(T)/χ_0` is close to `Φ((VT - L)/√(2DT))` for large times `T`, uniformly in the stage `L`, with `V = speed p q κ` and `D = spread p q κ` | replaced | `TransportLimit.lean`, `WeightLaw.lean`, `Transport.lean` |
| Proposition A at one dose | `FullChain.unifLim`: `S_L(t)/S0 - P((ct-L)/√(ct/r²), -R) → 0` as `t → ∞`, uniformly in `L`, for `S0 > 0`. `RedChain.unifLim`: `x_n(t)/S0 - P((f'(0)t-n)/√(f'(0)t), -(redBeta f * S0)) → 0` as `t → ∞`, uniformly in `n`, for any law `f` and `S0 > 0` | proved another way | `UniformLimit.lean` |
| Proposition A, uniformly over the doses in `(0,M]` | `prodS_uniform` for the pathway, and `prodR_uniform` for concave laws with `f''(0) < 0`, both for all `t ≥ T0`, all stages and all doses in `(0,K]`. For `0 ≤ t ≤ T0` and any `ε > 0` both products are at most `εS0` for all large stages and all doses by `small_of_obeys`. The linear pathway is `NormChain.uniform`, the monotonicity in the dose is `NormChain.anti` for the pathway and `IsLaw.div_anti` for the law of the chain. For other laws the uniform statement is not needed, and Lean has the limit at each dose | replaced | `BoundedDose.lean`, `LinearPathway.lean`, `Compare.lean`, `ConcaveLaw.lean` |
| Corollary A, `f'(0) = ρc` | `err_tendsto_dev`, collected in `limit_law`: for a plan of density `ρ` and each dose `S0 > 0` the error tends to the supremum over `z` of `\|P(z,R) - P(z/√x, γR/x)\|` with `x = r²/ρ` and `γ = f''(0)/(ρ² f_tQ''(0))`. Then `eFix_eq_errSup`: `e(f,N) = errSup x γ` | proved at each dose | `LimitLaw.lean`, `FixedDose.lean` |
| Corollary A, uniformly over bounded doses | `eventually_err_le_of_le`: for concave laws with `f''(0) < 0`, a stage plan with `N_L → ∞`, every `K` and `ε > 0`, the errors at all doses in `(0,K]` are at most `e(f,N) + ε` for all large `L`. This is the use in Part V | replaced | `BoundedError.lean` |
| Corollary A, `f'(0) ≠ ρc` | `err_tendsto_one` and `eFix_eq_one`, for a plan of density `ρ` | proved | `LimitLaw.lean`, `FixedDose.lean` |
| Proposition B0, `γ ≤ 0` | `errSup_of_nonpos`: `errSup x g = 1` for `x > 0` and `g ≤ 0` | proved | `Kernel.lean` |
| Proposition B0, `x > 1` | `errSup_lam`, and `W_lt_errSup` for every real `l ≠ λ_x` | proved | `ErrSup.lean` |
| Proposition B0, `x < 1` | `errSup_inv`: `errSup (1/x) (1/l) = errSup x l` for `x, l > 0`. Then `errSup_best` and `W_lt_errSup_of_pos` | proved | `ErrSup.lean` |
| Proposition B0, `x = 1` | `errSup_one_one`, and `errSup_one_pos` for `l ≠ 1` | proved | `ErrSup.lean` |
| Proposition B0, the statement | `W_le_eFix_and`: for a plan of density `ρ` and any law, `e(f,N) ≥ W(ρ/r²)`, with equality if and only if `f'(0) = ρc` and `f''(0) = Λρ²f_tQ''(0)`. `Lam_eq_best` and `W_density` translate `Λ` and `W` | proved | `FixedDose.lean` |
| `U ≥ e` | `eFix_le_uErr`; the compared theorem is `errors_well_defined` | proved | `Errors.lean` |

## Part IV

| Written proof | Lean | Status | File |
|---|---|---|---|
| `B_f` is nondecreasing in `t` and nonincreasing in `n` | `front_mono`, for a nonnegative bounded law, `t ≥ 0` and `n ≥ 0` | proved | `LargeUpper.lean` |
| `a(θ)L = B_{f_tQ}(θL;L)` and `b_f(θ)L = B_f(θL;ρL)` | `front_fTQ_eq` and `front_eq`, for `L ≥ 0` and `ρ > 0`. They are identities of the real numbers `front`, `aResp` and `bResp`, which are the suprema when these are finite. `frontSet_eq_smul` is the identity of the sets of terms behind them, and it needs no finite supremum | proved | `UniformError.lean` |
| Lemma 9 | `exists_lower`: for a concave law `f` with `f''(0) < 0` and `wb > 0` there is `α > 0` with `Y(t) ≥ min(S0, t f(w) - nw) - (log 2)/α` for all `0 < w ≤ wb`, `t ≥ 0` and all `Y` with `Obeys f S0 n Y`. The test function comes from `IsLaw.exists_exp_le`: on `[0,w]` the law lies above a multiple of `1 - e^{-αu}`. All uses of Lemma 9 are for laws with `f''(0) < 0` | replaced | `LargeDose.lean`, `ConcaveLaw.lean` |
| Lemma 10 | `Obeys.le_front`: `Y(t) ≤ B_g(t; n - D√n) + S0 e^{-D²/2}` for a bounded law `g`, `0 ≤ D < √n`, `S0 ≥ 0`, `t ≥ 0` and `Y` with `Obeys g S0 n Y`. The test function is in `Obeys.le_exp`. This covers (a) and the first bound of (b) | replaced | `LargeUpper.lean` |
| Lemma 10(b), `G_L(t) ≤ Vt` | `FullChain.le_mul`, for `L ≥ 1` | proved | `UniformError.lean` |
| Lemma 11, `μ min(w,w²) ≤ c'w - f(w) ≤ μ'w²` | `IsLaw.exists_defect`: for a concave law with `f''(0) < 0` and `wb > 0` there is `ν > 0` with `f(u) ≥ (u/w)f(w) + νu(w-u)` for `0 < w ≤ wb` and `0 ≤ u ≤ w` | replaced | `ConcaveLaw.lean` |
| Lemma 11, large `w` | `exists_scale`: for a bounded law and `0 < ε ≤ 1` there are `0 < wb ≤ w1` with `(1-2ε) t f(w) ≤ t f(wb) - n wb` whenever `w > w1`, `0 ≤ n ≤ 2n'`, `t ≥ 0` and `t f(w) - n'w ≥ 0` | replaced | `LargeDose.lean` |
| Lemma 11, bounded `w` | `exists_perturb_bounded`: for a concave bounded law with `f''(0) < 0`, `min(S0, t f(w) - m'w) ≤ B_f(t;m) + εS0` for `0 < w ≤ w1`, `t ≥ 0`, `0 ≤ m ≤ 2m'`, `m' ≥ m - D√m` and all large `S0`. The bound on `p²t'` is not needed, because the loss in `exists_lower` does not grow with `t` | replaced | `LargeDose.lean` |
| Proposition B | `exists_large`: for a concave bounded law `f` with `f''(0) < 0`, `D ≥ 0` and `ε > 0`, `\|Y(t) - min(S0, B_f(t;m))\| ≤ εS0` for all `t ≥ 0`, all large `S0` and `n`, all real `m` with `\|m-n\| ≤ D√n` and all `Y` with `Obeys f S0 n Y`. The lower bound is `exists_lower_front`. `exists_large_full` and `exists_large_red` are the cases of the pathway and of the chain with `N_L` stages and `m = ρL` | proved | `LargeDose.lean`, `UniformError.lean` |
| Proposition B, "Moreover" | `exists_perturb`: for `m' ≥ m - D√m` and all large `S0` and `m`, `min(S0, B_f(t;m')) ≤ min(S0, B_f(t;m)) + εS0`. Proposition B assumes `\|m' - m\| ≤ D√m`. Under this two-sided condition the other direction is the same statement with the roles of `m` and `m'` exchanged and a larger `D` | proved | `LargeDose.lean` |

## Part V

| Written proof | Lean | Status | File |
|---|---|---|---|
| The elementary fact | `abs_min_sub_min_le`: `\|min(S,A) - min(S,B)\| ≤ S(1 - min(A,B)/max(A,B))` for finite `A, B, S ≥ 0`. `abs_min_sub_min_eq`: equality at `S = max(A,B) > 0`. For `A = B = 0` the quotient is `0` in Lean and the bound is `S`. The case `B = ∞` is not needed, because Case 2 is treated directly | proved for finite `A`, `B` | `UniformError.lean` |
| Case 1 | A step of `uErr_eq_max`, from `eFix_eq_errSup` and `errSup_of_nonpos`. `IsLaw.curv0_nonpos`: a concave law has `f''(0) ≤ 0` | proved | `UniformError.lean`, `FixedDose.lean`, `Kernel.lean`, `ConcaveLaw.lean` |
| Case 2, `Br = 1` | `gapMax_of_unbounded` | proved | `UniformError.lean` |
| Case 2, `U = 1` | `uErr_of_unbounded`, with the dose `S0 = N_L p` and the time `2S0/f(p)` for a fixed large `p` | proved | `UniformError.lean` |
| Case 3, upper bound | `uErr_le_max`. For `θ ≤ 1/c` both responses vanish by `aResp_eq_zero` and `bResp_eq_zero`, which rest on `IsLaw.le_slope_mul`: `f(u) ≤ f'(0)u` for a concave law | proved | `UniformError.lean`, `ConcaveLaw.lean` |
| Case 3, `a(θ)` and `b_f(θ)` are finite and positive | For `θ > 1/c`: `aResp_pos` gives `a(θ) > 0`, and the compared theorem `responses_well_defined` also that `a(θ)` is a finite least upper bound. `bResp_pos` gives `b_f(θ) > 0` if `ρ > 0`, `f'(0) = ρc` and the set of the terms of `b_f(θ)` is bounded above. For a law `f ≤ V`, as in Case 3, the bound `θV` for this set is a step in the proof of `gapMax_le_uErr` | proved | `Response.lean`, `UniformError.lean` |
| Case 3, lower bound | `gapMax_le_uErr` | proved | `UniformError.lean` |
| The formula in part (3) | `uErr_eq_max` | proved | `UniformError.lean` |
| Consequence | `uErr_eq_W_iff`, with `W_lt_one` | proved | `Main.lean`, `FixedDose.lean` |

## Part VI

| Written proof | Lean | Status | File |
|---|---|---|---|
| `U ≥ e ≥ W(ρ/r²)` for every law | `eFix_le_uErr` and `W_le_eFix_and` | proved | `Errors.lean`, `FixedDose.lean` |
| The law `f_tQ(Λρu)/Λ`: class F, concave, `f'(0)`, `f''(0)` | `bestLaw_spec` | proved | `Main.lean` |
| `b_f(θ) = a(θ)/Λ` | `respSet_bestLaw`: the set of the numbers `θf(w/ρ) - w` is the set for `f_tQ` times `1/Λ` | proved | `Main.lean` |
| The bracket equals `1 - min(Λ,1/Λ) = W(ρ/r²)` | `respGap_bestLaw` for `θ > 1/c`, and `one_sub_min_Lam` | proved | `Main.lean` |
| `U(f,N) = W(ρ/r²)` | `uErr_bestLaw` | proved | `Main.lean` |

## Part VII

| Written proof | Lean | Status | File |
|---|---|---|---|
| "If" | `tendsto_worstErr_fTQ`, from `uErr_bestLaw` with `Lam_rsq` and `W_one`. `worstErr_congr`: the error depends only on the values of the law on `[0,∞)` | proved | `Main.lean`, `ErrSup.lean` |
| Steps 1 and 2 | `density_of_tendsto_zero`: if the error tends to `0` at one dose, then `N_L = r²L + o(√L)`, `f'(0) = r²c` and `f''(0) = r⁴f_tQ''(0)`. The profile of the chain at the times `(L + w√L)/c` converges for every real `w`, and `profile_rigid` identifies the constants. `tendsto_err_of_worstErr` passes from the worst error to one dose. `N_L → ∞` is `HasDensity.tendsto_atTop` | proved another way | `Exactness.lean`, `Main.lean`, `UniformError.lean` |
| Step 3 | `le_fTQ_of_exact`. `RedChain.affine_le` is the linear test function, and `fTQ_le_tangent` bounds the terms of `a(θ)` for `θ = 1/f_tQ'(p)` | proved | `UniformExactness.lean` |
| Step 4 | `eq_fTQ_of_exact`. `exists_strict_loss` replaces the limits in `L` and `K`: if `f(u) ≤ f_tQ(r²u)` for all `u ≥ 0`, as Step 3 gives, and `f(u0) < f_tQ(r²u0)` at some `u0 > 0`, then for `θ = 1/f_tQ'(r²u0)` the terms of `b_f(θ)` stay below `a(θ)` by a fixed amount, also for a slightly smaller density. Strict concavity enters as `fTQ_lt_tangent` | proved | `UniformExactness.lean` |

## Added in Lean

| No counterpart in the written proof | Lean | File |
|---|---|---|
| The constants of the setting | `Kin.one_lt_rsq`, `Kin.rsq_le_two_and`, `Kin.isLaw_fTQ`, `strictConcaveOn_fTQ`; the compared theorem is `constants` | `Constants.lean` |
| Further properties of `W` | `W_shape` and `errSup_eq_W_iff`, with `eventually_gapSup_lt`, `no_balance`, `one_sub_delta_pow_le` and the bounds in `Kappa.lean`: `W` is continuous on `(0,∞)`, strictly increasing on `[1,∞)`, and tends to `1/2` | `WShape.lean`, `ErrSup.lean`, `Increase.lean`, `NoBalance.lean`, `DeltaBound.lean`, `Kappa.lean` |
| Exactness at one dose | `exactness_criterion` | `Exactness.lean` |

## The compared theorems

| Theorem in `Challenge.lean` | File |
|---|---|
| `dose_uniform_reduction`, `exact_reduction` | `Main.lean` |
| `kernel_theorem` | `Kernel.lean` |
| `constants` | `Constants.lean` |
| `models_well_posed` | `WellPosed.lean` |
| `errors_well_defined` | `Errors.lean` |
| `responses_well_defined` | `Response.lean` |
