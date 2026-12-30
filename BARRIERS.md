# Limits of this formalization

The notation is that of `README.md`: kinetic constants `k_on, k_cat, E > 0` and `k_off ≥ 0`, pathways of `L ≥ 1` identical enzymes, a dose
`S0 > 0`, reduced chains whose stages all have one law `f` of the class `F`, stage plans `N`, the error `e(f,N)` at fixed doses, the uniform
error `U(f,N)`, and the number `r²`. A stage plan has the density `ρ` if `N_L = ρL + o(√L)`.

## Nothing is assumed

No theorem in the library has a cited result as a hypothesis, and no claim of the finding was left out. The library has no
`sorry` and no `native_decide`. The proofs in `Challenge.lean` are placeholders by design. The proofs are in the library, which
`Solution.lean` imports.

## What was adapted

These sources are antecedents of the proof. None of them is a hypothesis of a theorem, and the package imports none of the two Lean
packages. Instead it contains the parts it needs. Of its 629 theorems outside `Sanity.lean`, 499 also occur in one of the two packages,
with the same name, statement and proof up to line breaks.

- **Borghans, de Boer and Segel (1996), [doi:10.1007/BF02458281](https://doi.org/10.1007/BF02458281).** Their equations (13a) and (15)
  give the total quasi-steady-state law, the function `Kin.fTQ`. They name earlier users of equation (15). The exact law and the best laws here are rescaled forms of it.
  The rescaled forms `f_tQ(r²u)` and `f_tQ(Λρu)/Λ` and the proof of accuracy at all doses are not from there. The library uses no theorem on
  the validity of their approximation.
- **Korsbo and Jönsson (2020), equations (13) and (15).** Their rule for linear pathways gives the number of steps and the common rate of a
  simplified chain from the mean and the variance of the delay. The stage count `r²L` extends this count to Michaelis-Menten pathways at all
  doses.
- **The Lean package `DoseBlindRateLawMinimaxAccuracy`.** The limits at one dose, the kernel bounds, the least error at fixed doses and the
  exactness at one dose are adapted from it.
- **The Lean package `TwoSharpStageCountThresholdsDoseBlind`.** The comparison with test functions, the monotonicity in the dose, the limit
  for all bounded doses and the approximation at large doses are adapted from it.

Both packages belong to separate works of the same author and are not yet public. `README.md` has an overview, and
`formalization.yaml` names the adapted theorems.

## What the theorems leave open

- **No rate.** The theorems do not say how fast the errors approach their limits as `L` grows.
- **Laws that are not concave.** The formula for `U(f,N)` and the criterion for attaining the least value are for concave laws with
  `f'(0) = ρc`. For a stage plan of density `ρ > 0` every law in `F` satisfies `W(ρ/r²) ≤ e(f,N) ≤ U(f,N) ≤ 1`, and a law with
  `f'(0) ≠ ρc` has `e(f,N) = U(f,N) = 1`. For laws with `f'(0) = ρc` that are not concave the library has no formula for `U(f,N)`. So the set
  of all laws that attain the least uniform error is not determined for `ρ ≠ r²`.
- **Other stage plans.** Parts 2 and 3 of `dose_uniform_reduction` need `N_L = ρL + o(√L)` with `ρ > 0`. Uniform exactness is proved for any
  stage plan.
- **The size of `W`.** `W` is defined by an equation for the normal distribution function. No closed form and no decimal values are given.
- **Identical enzymes, identical stages.** All steps of a pathway have the same kinetic constants, all stages of a chain have the same law,
  and the whole dose is present at the first step at time `0`. Only the final product is compared.
- **Laws without the dose.** Reduced models whose laws depend on the dose, or whose stages have more than one variable, are not covered.

## Where Lean takes another route

- The limit for long times is proved at one dose at a time, with characteristic functions, and not with explicit comparison functions.
  Monotonicity in the dose and a finite grid of doses then give all bounded doses at once.
- For the reduced chain, the limit that is uniform over bounded doses is proved for concave laws with `f''(0) < 0` only. For other laws Lean has
  the limit at each fixed dose. The proof needs no more.
- At large doses exponential test functions replace the smoothed minimum and the polynomial test functions.
- In the comparison for the full model, the bound enzyme of a test function is always the quasi-steady-state value.

The details are in `sources/lean-proof.md`.
