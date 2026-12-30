# Dose-blind rate laws for long enzyme pathways (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A pathway of `L ≥ 1` identical irreversible Michaelis–Menten enzymes turns a dose `S0 > 0` of substrate, present at the first
step at time `0`, into a final product `S_L`. The full model has the mass-action equations for `S_0, …, S_L` and for the
enzyme complexes `C_1, …, C_L`. One simplification is a chain of `n ≥ 1` stages with one variable each and one rate law `f`,

`x_0' = -f(x_0)`, `x_i' = f(x_{i-1}) - f(x_i)` for `1 ≤ i < n`, `x_n' = f(x_{n-1})`,

with `x_0(0) = S0` and all other variables `0` at time `0`. The law must not depend on the dose or on `L`. Which law and which number of
stages reproduce the final product for all doses at once, and how small can the error be for other numbers of stages?

## Setting

- The kinetic constants are `k_on, k_cat, E > 0` and `k_off ≥ 0`. Put `K_M = (k_off + k_cat)/k_on`, `c = k_cat E/(K_M + E)` and
  `r² = 1/(1 - 2 k_cat E/(k_on (E + K_M)²))`.
- `f_tQ(u) = (k_cat/2)(E + K_M + u - √((E + K_M + u)² - 4Eu))` is the total quasi-steady-state law.
- `F` is the class of all `f` that are `C²` on `[0,∞)` with `f(0) = 0` and `f' > 0` on `[0,∞)`. Derivatives at `0` are one-sided.
- `E_L(f,n;S0) = sup_{t ≥ 0} |S_L(t) - x_n(t)|/S0` is the error at the dose `S0`.
- A stage plan `N` gives a number `N_L ≥ 1` for each `L ≥ 1`. It has the density `ρ` if `N_L = ρL + o(√L)`.
- `e(f,N) = sup_{S0 > 0} limsup_{L → ∞} E_L(f,N_L;S0)` is the error at fixed doses, and
  `U(f,N) = limsup_{L → ∞} sup_{S0 > 0} E_L(f,N_L;S0)` is the uniform error.
- `Φ` is the standard normal distribution function. For `q ≠ 0`, `P(z,q) = (1/q) log(Φ(-z) + e^q Φ(z))`, and `P(z,0) = Φ(z)`.
- For `x > 1`, `λ_x` is the solution `λ` in `(1,∞)` of `sup_{R > 0, z ∈ ℝ} [P(z,R) - P(z/√x, λR/x)] = 1 - 1/λ`. Then `W(x) = 1 - 1/λ_x` for
  `x > 1`, `W(1) = 0`, and `W(x) = W(1/x)` for `0 < x < 1`.
- For `ρ > 0`, `Λ = λ_{r²/ρ}` if `ρ < r²`, `Λ = 1` if `ρ = r²`, and `Λ = 1/λ_{ρ/r²}` if `ρ > r²`.
- For `θ > 1/c`, `a(θ) = sup_{w ≥ 0} [θ f_tQ(w) - w]` and `b_f(θ) = sup_{w ≥ 0} [θ f(w/ρ) - w]`, which may be `+∞`.

## Results

All 7 theorems are proved in Lean without `sorry`, without `native_decide` and without a cited result as a hypothesis. They are
the theorems listed in `comparator.json`, in the namespace `DoseUniformReductionLongEnzymaticPathwaysExactLaw`. All but `kernel_theorem`, which
does not involve them, hold for all kinetic constants.

1. `dose_uniform_reduction`. The main statement. For every `x > 1` the equation for `λ_x` has exactly one solution in `(1,∞)`. Moreover:
   - **Uniform exactness.** For `f` in `F` and any stage plan `N`, `sup_{S0 > 0} E_L(f,N_L;S0) → 0` as `L → ∞` if and only if
     `N_L = r²L + o(√L)` and `f(u) = f_tQ(r²u)` for all `u ≥ 0`.
   - **Uniformity over the doses costs nothing.** For every stage plan of density `ρ > 0`, the least value of `U(f,N)` over all `f` in `F` is
     `W(ρ/r²)`. This is also the least value of `e(f,N)`. The law `f(u) = f_tQ(Λρu)/Λ` is in `F` and has `U(f,N) = W(ρ/r²)`.
   - **Concave laws.** Let `N` have the density `ρ > 0`, and let `f` in `F` be concave on `[0,∞)` with `f'(0) = ρc`. Then `U(f,N)` is the
     maximum of `e(f,N)` and `sup_{θ > 1/c} [1 - min(a(θ),b_f(θ))/max(a(θ),b_f(θ))]`, where the bracket is `1` if `b_f(θ) = +∞`. Such a law has
     `U(f,N) = W(ρ/r²)` if and only if `f''(0) = Λρ²f_tQ''(0)` and, for all `θ > 1/c`, `b_f(θ)` is finite and
     `1 - W(ρ/r²) ≤ b_f(θ)/a(θ) ≤ 1/(1 - W(ρ/r²))`.
2. `exact_reduction`. The law `f_tQ(r²u)` is in `F`, the numbers `N_L = ⌈r²L⌉` form a stage plan with `N_L = r²L + o(√L)`, and for them
   `sup_{S0 > 0} E_L(f,N_L;S0) → 0`.
3. `kernel_theorem`. Let `x > 1`, `D_0(x) = sup_z [Φ(z) - Φ(z/√x)]` and `λ_0(x) = 1/(1 - D_0(x))`. Then `0 < D_0(x) < 1`, the equation for `λ_x` has
   exactly one solution in `(1,∞)`, `λ_x > λ_0(x)`, and `W(x) > D_0(x)`. For every `λ ≥ λ_0(x)`,
   `sup_{R > 0, z ∈ ℝ} [P(z/√x, λR/x) - P(z,R)] = 1 - 1/λ`.
4. `constants`. `1 < r² ≤ 2`. The law `f_tQ` is in `F` and strictly concave on `[0,∞)`, with `f_tQ'(0) = c` and
   `f_tQ''(0) = -2cK_M/(K_M + E)²`.
5. `models_well_posed`. For `L, n ≥ 1`, `S0 > 0` and `f` in `F`, the full model with `L` enzymes and the reduced chain with `n` stages have
   exactly one solution for `t ≥ 0`. The error as defined in Lean is the least upper bound of `|S_L(t) - x_n(t)|/S0` over `t ≥ 0` for
   these solutions, and it is at most `1`.
6. `errors_well_defined`. Let `f` be in `F`. For `L, n ≥ 1` the worst error over the doses is the least upper bound of `|S_L(t) - x_n(t)|/S0`
   over all `S0 > 0` and `t ≥ 0`, and it lies in `[0,1]`. For every stage plan, `e(f,N)` is the least upper bound of the upper limits that define
   it, and `0 ≤ e(f,N) ≤ U(f,N) ≤ 1`.
7. `responses_well_defined`. For `θ > 1/c` the number `a(θ)` is a finite least upper bound and positive. If `ρ > 0` and `f` in `F` has
   `f'(0) = ρc`, then `b_f(θ)` is positive if it is finite, and the bracket above lies in `[0,1]`.

## What is not shown

The theorems give no rate of convergence in `L`. The formula for `U(f,N)` is for stage plans of density `ρ > 0` and concave
laws with `f'(0) = ρc`. For such a plan every law in `F` satisfies `W(ρ/r²) ≤ e(f,N) ≤ U(f,N) ≤ 1`, and a law with `f'(0) ≠ ρc` has
`e(f,N) = U(f,N) = 1`. For laws with `f'(0) = ρc` that are not concave the library has no formula for `U(f,N)`, so for `ρ ≠ r²` it does not
describe all laws that attain the least uniform error. `W` is defined by an equation and
has no closed form here. All enzymes of a pathway have the same kinetic constants, and all stages of a chain have the same law. See
`BARRIERS.md`.

## Files

- `Challenge.lean`: the definitions and the 7 statements, with placeholder proofs. `Solution.lean` imports the library, which
  proves them.
- `DoseUniformReductionLongEnzymaticPathwaysExactLaw/Defs.lean`: the same definitions for the library.
- `Ode.lean`, `FullChain.lean`, `RedChain.lean`, `WellPosed.lean`, `Errors.lean`, `Constants.lean`, `Response.lean`: both models have exactly one
  solution, the errors, the constants, and the large-dose responses.
- `Compare.lean`, `TqLaw.lean`, `ConcaveLaw.lean`: comparison with test functions, monotonicity in the dose, the law `f_tQ`, and
  concave laws.
- `Psi.lean`, `Decay.lean`, `FullEnergy.lean`, `FullLinear.lean`, `RedLinear.lean`, `Transport.lean`, `TransportLimit.lean`,
  `WeightLaw.lean`, `UniformLimit.lean`: the limit for long times at one dose, for both models.
- `LimitArg.lean`, `LimitLaw.lean`, `Exactness.lean`, `FixedDose.lean`: the limit of the error at each dose, and the fixed-dose error.
- `LinearPathway.lean`, `BoundedDose.lean`, `BoundedError.lean`: all bounded doses at once.
- `LargeUpper.lean`, `LargeDose.lean`: large doses.
- `Normal.lean`, `Density.lean`, `Entropy.lean`, `Kappa.lean`: the normal distribution, the kernel `P`, and relative entropies.
- `Solvable.lean`, `Undershoot.lean`, `Overshoot.lean`, `Attain.lean`, `ErrSup.lean`, `DeltaBound.lean`, `NoBalance.lean`,
  `Increase.lean`, `WShape.lean`, `Kernel.lean`: the equation for `λ_x`, the function `W`, and the kernel theorem.
- `UniformError.lean`: the uniform error of concave laws.
- `UniformExactness.lean`: a law whose worst error over all doses tends to `0` is `f_tQ(r²u)`.
- `Main.lean`: `dose_uniform_reduction` and `exact_reduction`.
- `Samples.lean`, `Sanity.lean`: `Sanity.lean` has 69 theorems. They give data that meet the hypotheses of the compared theorems
  and, for every definition in `Challenge.lean`, a statement that holds and one that fails.
- `Verify.lean`: prints the axioms of 757 declarations. These are all 698 public theorems of the library, `Samples.lean` and `Sanity.lean`
  included, and the 59 proof fields of its structures. Only `propext`, `Classical.choice` and `Quot.sound` occur.
- `sources/`: the statement in words, the written proof, the search log for earlier work, and `sources/lean-proof.md`, which
  matches the written proof with the Lean proof.

## Notes on the restatements in the [search log](sources/litsearch.md#restatements)

**Restatement A (cells).** With cells numbered from `0`, the output `x_n` collects all mass that has passed cell `n−1`,
from index `n` onward. The expression `θ f(w) − w` is the objective at unit stage density. For a stage plan of density
`ρ > 0`, the paper's large-dose estimate for the reduced chain gives

`x_{N_L}(θL) = min(S0, L sup_{w ≥ 0} [θ f(w/ρ) − w]) + o(S0)`

as `L` and `S0` tend to infinity, uniformly for `θ ≥ 0`. Here `f` is a bounded law in `F` with `f''(0) < 0` and
`f(u)/u` nonincreasing for `u > 0`. The Lean theorem `exists_large_red` proves this estimate for the concave laws in that class.

**Restatement B (sites).** Site `n` is absorbing. The product `x_n(t)` is the integrated current into site `n` across
the bond from `n−1` to `n` up to time `t`. For a Bernoulli variable `X` with parameter `Φ(z)`, the kernel satisfies
`q P(z,q) = log E[exp(qX)]` and `P(z,0) = Φ(z)`.

## Prior Work and Antecedents

The stage count `r²L` extends a known count for linear pathways. Under the moment-matching assumption of Korsbo and Jönsson below,
the effective length is the squared mean delay divided by its variance. The profiles `P` are integrated diffusion waves, with the Gaussian
cumulative distribution in the linear case. We claim no priority for these profiles taken alone. No theorem in this package assumes a result from any of these works.

- Niklas Korsbo, Henrik Jönsson, *[It's about time: Analysing simplifying assumptions for modelling multi-step pathways in systems biology](https://doi.org/10.1371/journal.pcbi.1007982)*, Equations (13) and (15). Under the assumption that delay and duration match, equation (13) gives the effective length of a simplified linear pathway as the squared mean delay divided by its variance. The stage count r^2 L in dose_uniform_reduction and exact_reduction extends this count to Michaelis-Menten pathways at all doses.
- David Aldous, Larry Shepp, *[The least variable phase type distribution is Erlang](https://zbmath.org/0635.60086)*, Review in zbMATH. For a time-homogeneous Markov chain in continuous time that starts at one of n transient states and ends in one absorbing state, the absorption time has a ratio of variance to squared mean of at least 1/n. Known here from its zbMATH review only.
- Justin Eilertsen, Santiago Schnell, Sebastian Walcher, *[The unreasonable effectiveness of the total quasi-steady state approximation, and its limitations](https://doi.org/10.1016/j.jtbi.2024.111770)*, Abstract. For one Michaelis-Menten reaction the total quasi-steady-state approximation cannot be assumed valid, even roughly, for all parameters when the initial substrate concentration is high. Known here from its abstract only.
- Ashutosh Kumar, Hiranmay Maity, Arti Dua, *[Parallel versus off-pathway Michaelis-Menten mechanism for single-enzyme kinetics of a fluctuating enzyme](https://doi.org/10.1021/acs.jpcb.5b03752)*, Introduction. States the least value 1/n of the ratio of variance to squared mean for n sequential steps, citing Aldous and Shepp. Read as arXiv:1501.06144.
- J. A. M. Borghans, R. J. de Boer, L. A. Segel, *[Extending the quasi-steady state approximation by changing variables](https://doi.org/10.1007/bf02458281)*, Equations (13a) and (15). The total quasi-steady-state law, with the total substrate as variable. The law `Kin.fTQ` is the rate law of this approximation. The authors name earlier users of equation (15).
- A. R. Tzafriri, *[Michaelis-Menten kinetics at high enzyme concentrations](https://doi.org/10.1016/S0092-8240(03)00059-4)*, Abstract. When the total quasi-steady-state approximation is valid. Known here from its abstract only.
- Justin Eilertsen, Santiago Schnell, *[The quasi-steady-state approximations revisited: Timescales, small parameters, singularities, and normal forms in enzyme kinetics](https://arxiv.org/abs/1911.03445)*, Section 2.5 and Section 6. Section 2.5 derives the total quasi-steady-state law for a single enzyme reaction (`Kin.fTQ`). The theorem `constants` proves properties of this law. The theorems `exact_reduction` and `dose_uniform_reduction` use rescaled forms of it. The proof uses no error bound from this paper. Also doi:10.1016/j.mbs.2020.108339.
- Bernhard Ørn Palsson, Hakon Palsson, Edwin N. Lightfoot Jr., *[Mathematical modelling of dynamics and control in metabolic networks. III. Linear reaction sequences](https://doi.org/10.1016/s0022-5193(85)80226-5)*, Abstract. Temporal moments of the linearized equations as a basis for model reduction. Known here from its abstract only.
- Chathranee Jayathilaka, Mark B. Flegg, *[Mathematical modeling of biochemical signal propagation in many-stage enzymatic pathways](https://arxiv.org/abs/2604.15716)*, Full text. Travelling waves in many-stage enzymatic pathways, with a heuristic change of the space variable. No theorem on the number of stages.
- Chathranee Jayathilaka, Mark B. Flegg, *[Multi-state nodes and the node reduction approximation](https://arxiv.org/abs/2612.16014)*, Abstract, introduction and limitations. When a node with many states can be replaced by a node with two forms. The number of nodes is not reduced.
- Ajit Kumar, Krešimir Josić, *[Reduced models of networks of coupled enzymatic reactions](https://arxiv.org/abs/1101.1104)*, Theorem 6. Reduction of enzyme networks when a parameter is small, after a fast transient. Also doi:10.1016/j.jtbi.2011.02.025.
- P. Kuzmic, *[Application of the Van Slyke-Cullen irreversible mechanism in the analysis of enzymatic progress curves](https://doi.org/10.1016/j.ab.2009.06.040)*, Abstract. A simplified mechanism for the progress curve of one enzyme reaction. Known here from its abstract only.
- I-Liang Chern, Tai-Ping Liu, *[Convergence to diffusion waves of solutions for viscous conservation laws](https://doi.org/10.1007/bf01212425)*, Abstract. Solutions tend to diffusion waves built from the heat equation and the Burgers equation. The [erratum](https://doi.org/10.1007/bf01225511) corrects the rate. Both are known here from their abstracts only.
- Eduard Harabetian, *[Rarefactions and large time behavior for parabolic equations and monotone schemes](https://doi.org/10.1007/BF01229452)*, Review in zbMATH. Large-time limits of parabolic equations and monotone difference schemes. Known here from its review only.
- Liviu I. Ignat, Alejandro Pozo, Enrique Zuazua, *[Large-time asymptotics, vanishing viscosity and numerics for 1-D scalar conservation laws](https://arxiv.org/abs/1306.4831)*, Theorem 1.1. The large-time behaviour of a numerical scheme depends on its numerical viscosity. Also doi:10.1090/S0025-5718-2014-02915-3.
- Michael G. Crandall, Pierre-Louis Lions, *[Two approximations of solutions of Hamilton-Jacobi equations](https://doi.org/10.2307/2007396)*, Review in zbMATH. Explicit error estimates for difference approximations. Known here from its review only. Also doi:10.1090/S0025-5718-1984-0744921-8.
- Vemuri Balakotaiah, Hsueh-Chia Chang, *[Dispersion of chemical solutes in chromatographs and reactors](https://doi.org/10.1098/rsta.1995.0025)*, Summary in zbMATH. Dispersion of a chemically active solute, by centre and invariant manifold theories. Known here from its summary only.
- K. Bajracharya, D. A. Barry, *[Mixing cell models for nonlinear equilibrium single species adsorption and transport](https://doi.org/10.1016/0169-7722(93)90009-h)*, Abstract. Mixing cell models for transport with a nonlinear adsorption isotherm. Known here from its abstract only.
- M. M. Hassan, A. I. Fatehi, K. F. Loughlin, *[Non-linear isothermal packed bed adsorbers: Comparison of Peclet and cell numbers](https://doi.org/10.1016/0950-4214(90)80027-i)*, Abstract. A numerical match of the number of cells to the Peclet number. Known here from its abstract only.
- Sadroddin Golshan-Shirazi, Georges Guiochon, *[Solutions of the equilibrium and semi-equilibrium models of chromatography](https://doi.org/10.1016/s0021-9673(01)91603-6)*, Abstract. Approximate solutions for a parabolic isotherm, among them the Houghton equation. Known here from its abstract only.
- Gerald Houghton, *[Band shapes in non-linear chromatography with axial dispersion](https://doi.org/10.1021/j100795a019)*, Not opened. Band shapes in nonlinear chromatography with axial dispersion. Known here from later accounts only, the report of Carnahan and Remer and the abstract of Golshan-Shirazi and Guiochon.
- C. L. Carnahan, J. S. Remer, *[Non-equilibrium and equilibrium sorption with a linear-sorption isotherm during mass transport through an infinite, porous medium: some analytical solutions](https://www.osti.gov/servlets/purl/6113800)*, Page 4. An account of analytical solutions of transport equations with sorption.
- Don DeVault, *[The theory of chromatography](https://doi.org/10.1021/ja01244a011)*, Not opened. The column balance for a single solute as a first-order equation. Known here from a later account only, the report of Forch.
- G. J. R. Forch, *[Het Cauchy-probleem voor hyperbolische systemen quasi-lineaire partiële differentiaalvergelijkingen van de eerste orde in twee onafhankelijke variabelen](https://ir.cwi.nl/pub/7914/7914D.pdf)*, Appendix on chromatography, pages 34 and 35. An account of the first-order equations of chromatography without diffusion.

Two related Lean packages by the same author treat the same models. `DoseBlindRateLawMinimaxAccuracy` has `L → ∞` at each fixed dose. Our
proofs of the limit at one dose, of the kernel bounds and of the least fixed-dose error are adapted from it.
`TwoSharpStageCountThresholdsDoseBlind` has chains whose stages may have different laws, chosen anew for each `L`. Our proofs on comparison and on
bounded and large doses are adapted from it. Most lemmas are taken over word for word, up to line breaks. The present package imports neither. Neither of the two is public yet.

## Verification

```sh
lake build DoseUniformReductionLongEnzymaticPathwaysExactLaw Solution
lake env lean DoseUniformReductionLongEnzymaticPathwaysExactLaw/Verify.lean
```

Companion archive page: https://mathdiscoveries.org/results/dose-blind-rate-laws-for-long-enzyme-pathways

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after the audit, with its Lean code unchanged, also carries its digest at the audit.
