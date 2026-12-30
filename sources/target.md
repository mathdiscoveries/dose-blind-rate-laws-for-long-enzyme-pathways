# Target: dose-uniform reduction of long enzymatic pathways

## Summary

A long chain of identical enzymes is replaced by a chain with one variable per stage. We prove the self-posed conjecture on this reduction, so no counterexample exists. One rate law, the total quasi-steady-state law with rescaled argument, and one stage count r^2 L, up to o(sqrt(L)), reproduce the output uniformly over all doses. For other stage densities, the least worst-case error over all doses equals the least error at fixed doses.

The conjecture consists of parts (1), (2) and (3) of the theorem below. They hold for all kinetic constants k_on, k_cat, E > 0 and k_off >= 0. "Reproduce the output uniformly over all doses" means that the supremum over all doses S0 > 0 of the error E_L tends to 0 as L -> infinity. A stage density is a number rho > 0 with N_L = rho L + o(sqrt(L)). The "least" errors are minima over the rate laws f in the class F below. The worst-case error over all doses is U(f,N), and the error at fixed doses is e(f,N).

For all admissible kinetic constants, the law f(u) = f_tQ(r^2 u) belongs to F and the stage plan N_L = ceil(r^2 L) satisfies N_L = r^2 L + o(sqrt(L)). Together they reproduce the output uniformly over all doses.

## Setting

**Full model.** Fix k_on, k_cat, E > 0, k_off >= 0, and a dose S0 > 0. Put K_M = (k_off + k_cat)/k_on. For L >= 1 and 1 <= i <= L let v_i = k_on S_{i-1}(E - C_i) - k_off C_i. The pathway is
S_0' = -v_1; S_i' = k_cat C_i - v_{i+1} (1 <= i <= L-1); S_L' = k_cat C_L; C_i' = v_i - k_cat C_i (1 <= i <= L),
with S_0(0) = S0 and all other variables 0 at t = 0.

**Reduced model.** F is the set of C^2 functions f on [0,infinity) with f(0) = 0 and f'(u) > 0 for all u >= 0. For f in F and n >= 1 the chain is x_0' = -f(x_0); x_i' = f(x_{i-1}) - f(x_i) (1 <= i <= n-1); x_n' = f(x_{n-1}), with x_0(0) = S0 and other x_i(0) = 0. The law f may depend on the kinetic constants, not on S0 or L. A stage plan is a sequence N = (N_L) of positive integers, not depending on S0.

**Errors.** E_L(f,N;S0) = sup_{t>=0} |S_L(t) - x_{N_L}(t)|/S0, where the chain has n = N_L stages;
e(f,N) = sup_{S0>0} limsup_{L->inf} E_L(f,N;S0); U(f,N) = limsup_{L->inf} sup_{S0>0} E_L(f,N;S0).

**Constants.** c = k_cat E/(K_M+E); r^2 = 1/(1 - 2 k_cat E/(k_on (E+K_M)^2)), in (1,2];
f_tQ(u) = (k_cat/2)(E + K_M + u - sqrt((E+K_M+u)^2 - 4Eu)).
f_tQ is the total quasi-steady-state law. Then f_tQ is in F, is strictly concave, f_tQ'(0) = c, f_tQ''(0) = -2cK_M/(K_M+E)^2.

**Mismatch function.** Phi is the standard normal distribution function. For real z, P(z,q) = (1/q) log(Phi(-z) + e^q Phi(z)) for q != 0, and P(z,0) = Phi(z). For x > 1, lambda_x is the solution lambda in (1,inf) of
sup_{R>0, z real} [P(z,R) - P(z/sqrt(x), lambda R/x)] = 1 - 1/lambda.
W(x) = 1 - 1/lambda_x for x > 1; W(1) = 0; W(x) = W(1/x) for 0 < x < 1.
For rho > 0: Lambda = lambda_{r^2/rho} if rho < r^2; Lambda = 1 if rho = r^2; Lambda = 1/lambda_{rho/r^2} if rho > r^2.

**Large-dose response.** For theta > 1/c: a(theta) = sup_{w>=0}[theta f_tQ(w) - w] and b_f(theta) = sup_{w>=0}[theta f(w/rho) - w], possibly +infinity.

## Theorem

For x > 1 put D_0(x) = sup_z [Phi(z) - Phi(z/sqrt(x))] and lambda_0(x) = 1/(1 - D_0(x)).

**(0) Kernel theorem.** For every x > 1 the equation defining lambda_x has exactly one solution in (1,inf); it satisfies lambda_x > lambda_0(x), equivalently W(x) > D_0(x). For every lambda >= lambda_0(x),
sup_{R>0, z real} [P(z/sqrt(x), lambda R/x) - P(z,R)] = 1 - 1/lambda.

For all k_on, k_cat, E > 0 and k_off >= 0:

**(1) Uniform exactness.** For f in F and any stage plan N, sup_{S0>0} E_L(f,N;S0) -> 0 as L -> inf if and only if N_L = r^2 L + o(sqrt(L)) and f(u) = f_tQ(r^2 u) for every u >= 0.

**(2) Uniformity over doses costs nothing.** For every rho > 0 and every stage plan with N_L = rho L + o(sqrt(L)), min_{f in F} U(f,N) = W(rho/r^2), attained by f(u) = f_tQ(Lambda rho u)/Lambda.

**(3) Exact uniform error of concave laws.** Let N_L = rho L + o(sqrt(L)) and let f in F be concave with f'(0) = rho c. Then
U(f,N) = max{ e(f,N), sup_{theta>1/c} [1 - min(a(theta),b_f(theta))/max(a(theta),b_f(theta))] },
the bracket being read as 1 if b_f(theta) = +infinity. Such an f attains the minimum in (2) if and only if f''(0) = Lambda rho^2 f_tQ''(0) and 1 - W(rho/r^2) <= b_f(theta)/a(theta) <= 1/(1 - W(rho/r^2)) for every theta > 1/c.
