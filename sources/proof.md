# Proof

Notation. k = k_off + k_cat, K = K_M = k/k_on, V = k_cat E, Phib = 1 - Phi, phi = Phi'.
kappa = -f_tQ''(0)/c = 2K/(K+E)^2. Constants called C depend only on the kinetic constants, f, and parameters explicitly named. "sup" of a difference is over the indicated variables.

It is convenient to use P*(z,q) := P(z,-q) = -(1/q) log(1 - (1-e^{-q}) Phi(z)), P*(z,0) = Phi(z). Since log(Phib(z)+e^{-q}Phi(z)) = -q + log(Phi(z)+e^{q}Phib(z)), we have

(0.1) P*(z,q) = 1 - P(-z,q).

P(z,q) = K_z(q)/q with K_z(q) = log(Phib(z)+e^qPhi(z)), the cumulant generating function of a Bernoulli(Phi(z)) variable; K_z is strictly convex, K_z(0)=0 and 0<K_z''<=1/4. Hence q -> P(z,q) is strictly increasing, 0 < dP/dq <= 1/8, and P* is strictly decreasing in q. Both P and P* are increasing in z with limits 0, 1.

---
## Part I. The kernel theorem (0)

Fix x > 1. Put m_+(lam) = sup_{R>0,z}[P(z,R) - P(z/√x, lam R/x)] and m_-(lam) = sup_{R>0,z}[P(z/√x, lam R/x) - P(z,R)].
D(y) = Phi(y) - Phi(y/√x) = Phib(y/√x) - Phib(y); D_0 = max D, attained at the unique z0 > 0 with phi(z0/√x) = √x phi(z0) (D<0 for y<0). lam_0 = 1/(1-D_0) > 1. Let h = phi/Phib. For y > 0, Phib(y) > y phi(y)/(1+y^2), i.e. h(y) < y+1/y; as h' = h(h-y), this gives (h(y)/y)' < 0. Therefore

(1.1) h(z) <= √x h(z/√x) for all real z, strictly for z>0,

(for z <= 0: h is increasing, so h(z) <= h(z/√x) <= √x h(z/√x)).

**Lemma 1 (existence, uniqueness).** The equation m_+(lam) = 1-1/lam has exactly one solution in (1,inf).
*Proof.* P increases in its second variable, so m_+ is nonincreasing; 1-1/lam is strictly increasing: at most one solution. With q dP/dq = K'(q)-K(q)/q in [0,1) for q>=0, |m_+(lam)-m_+(lam')| <= |log lam - log lam'|, so m_+ is continuous. m_+(1) >= D_0 > 0 (let R->0). If lam >= x: for z<0, z<z/√x and R <= lam R/x, so the difference is <=0; for z>=0, P(z/√x,.)>=P(0,0)=1/2, so it is <=1/2. So m_+(lam) <= 1/2 for lam>=x, which is at most 1-1/lam once lam>=max(x,2). The intermediate value theorem applies. ∎

**Lemma 2 (lam_x > lam_0, i.e. W(x) > D_0).**
*Proof.* As R->0, P(z,R) = Phi(z) + (R/2)Phi(z)Phib(z) + O(R^2). Put v=Phib(z0), p=Phib(z0/√x), so p-v = D_0. The difference in m_+(lam_0) at z0 equals D_0 + (R/2)[v(1-v) - (lam_0/x)p(1-p)] + O(R^2). We show the bracket is positive. Since phi(z0)=phi(z0/√x)/√x,
x v/p = √x h(z0/√x)/h(z0) > 1 by (1.1). So x v(1-v)/(lam_0 p(1-p)) > (1-v)(1-D_0)/(1-p) = (1-p+D_0)(1-D_0)/(1-p) = 1 + D_0(p-D_0)/(1-p) = 1 + D_0 v/(1-p) > 1.
Hence m_+(lam_0) > D_0 = 1-1/lam_0. As m_+(lam)-(1-1/lam) is strictly decreasing and vanishes at lam_x, lam_x > lam_0. ∎

**Lemma 3 (relative-entropy inequality).** For a in [0,1], v in (0,1) let kl(a|v) = a log(a/v)+(1-a)log((1-a)/(1-v)). For every real y and every a with Phib(y) <= a <= 1/lam_0 (= 1-D_0),
 x kl(a+D_0 | Phib(y/√x)) >= lam_0 kl(a | Phib(y)).
*Proof.* Fix a in (0,1/lam_0] and let y_a be defined by Phib(y_a)=a; the constraint is y>=y_a. Let H(y) be left side minus right side. H(y_a) >= 0 because kl(a|a)=0. Put v=Phib(y), p=Phib(y/√x), b=a+D_0. Since d kl(b|p)/dp = (p-b)/(p(1-p)),
H'(y) = √x phi(y/√x)(b-p)/(p(1-p)) - lam_0 phi(y)(a-v)/(v(1-v)).
For fixed y the right side is affine in a, for a in [v,1/lam_0]; so it suffices to check the two ends.
 a=v: the second term is 0 and b-p = D_0-(p-v) >= 0.
 a=1/lam_0 (b=1): the expression is √x h(y/√x) - h(y)(1-lam_0 v)/(1-v). Here 0 <= 1-lam_0 v <= 1-v, so it is >= √x h(y/√x)-h(y) >= 0 by (1.1).
So H' >= 0 on [y_a,inf) and H >= 0. ∎

**Lemma 4.** m_-(lam) = 1-1/lam for every lam >= lam_0.
*Proof, upper bound for lam=lam_0.* Let y=-z, v=Phib(y)=Phi(z), p=Phib(y/√x)=Phi(z/√x), q=lam R/x. Then P(z,R)=(1/R)log(1-v+ve^R) and P(z/√x,q)=1+(1/q)log(p+(1-p)e^{-q}). Multiplying by lam R, the inequality P(z/√x,q)-P(z,R) <= 1-1/lam is equivalent to
 M(R) := lam log(1-v+ve^R) - x log(p+(1-p)e^{-lam R/x}) - R >= 0.
The Gibbs variational formula for a two-point space gives log(1-v+ve^R) = max_{a in[0,1]}[aR-kl(a|v)] and -log(p+(1-p)e^{-q}) = min_{b in [0,1]}[kl(b|p)+q(1-b)]. So M(R) >= 0 follows if for each b in [0,1] some a in [0,1] satisfies
 (1.2) x kl(b|p) - lam kl(a|v) + R(lam a + lam(1-b) - 1) >= 0.
Let lam=lam_0, so that lam D_0 = lam-1.
 If b <= D_0+v take a=v: the coefficient of R is lam v+lam-1-lam b >= lam-1-lam D_0 = 0, and kl(a|v)=0.
 If b > D_0+v take a=b-D_0, which lies in (v,1/lam_0]: the coefficient of R is lam(1-D_0)-1=0, and (1.2) is Lemma 3.
*Upper bound for lam>lam_0.* For fixed z,R let Gm(lam) = lam[P(z/√x,lam R/x)-P(z,R)-1]+1; the claim is Gm<=0. Now lam P(z/√x,lam R/x) = (x/R)K_{z/√x}(lam R/x) has derivative K' in (0,1), so Gm' = K'-P(z,R)-1 < 0 and Gm(lam)<=Gm(lam_0)<=0.
*Lower bound.* This is (1.4) below. ∎

**Lemma 5 (large R).** With C absolute, for R>=1: |P(z,R)-(1-z^2/(2R))^+| <= C(1+log(1+R))/R for z<=0, and the same bound holds with (.)^+ replaced by 1 for z>=0.
*Proof.* For z<=0, Phi(z)<=e^{-z^2/2}, so P <= (1/R)log(1+e^{R-z^2/2}) <= (1-z^2/2R)^+ + (log 2)/R. Conversely P>=0, and for |z|<=√(2R), Phi(z)>=c_0e^{-z^2/2}/(1+|z|) gives P >= (1/R)log(e^RPhi(z)) >= 1-z^2/(2R)-(C+log(1+√(2R)))/R. For z>=0, 1>=P(z,R)>=P(0,R)>=1-(log 2)/R. ∎

Thus for real gam>0 and z=-√(2R)s, s>=0 (note (z^2/x)/(2 gam R/x) = s^2/gam):
(1.3) P(z,R)-P(z/√x,gam R/x) -> (1-s^2)^+ - (1-s^2/gam)^+ as R->inf, uniformly in s>=0.
(1.4) Taking s=1 if gam>1, resp. s^2=gam if gam<1: sup_z[P(z/√x,gam R/x)-P(z,R)] has limit inferior >= 1-1/gam as R->inf for gam>1, and sup_z[P(z,R)-P(z/√x,gam R/x)] has limit inferior >= 1-gam for 0<gam<1. This holds for every x>0.

**Lemma 6 (strictness).** m_+(lam) > W(x) for every real lam < lam_x (for lam<=0 define m_+ by the same formula).
*Proof.* The function g(z,R)=P(z,R)-P(z/√x,lam_xR/x) has supremum W(x). Its limit superior is <=D_0 as R->0 (uniformly in z, since |P(z,q)-Phi(z)|<=q/8), <=0 as R->inf (by (1.3), as lam_x>1, and Lemma 5 for z>=0), and 0 as |z|->inf with R in a compact subset of (0,inf). As W>D_0>0 (Lemma 2), the supremum is attained at some (z*,R*) with 0<R*<inf. P is strictly increasing in its second argument, so for lam<lam_x, m_+(lam) >= P(z*,R*)-P(z*/√x,lam R*/x) > W(x). ∎

Lemmas 1, 2, 4 are part (0).

---
## Part II. Comparison principles

**Cumulative variables.** Chain: let G_0=S0 and, for i>=1, G_i(t)=int_0^t f(x_{i-1}). Then x_{i-1}=G_{i-1}-G_i>=0 for i<=n, x_n=G_n and
(2.1) G_i' = f(G_{i-1}-G_i), G_i(0)=0, 1<=i<=n.
Full: let G_0=S0, G_i=int k_cat C_i, A_i=int v_i. Then C_i=A_i-G_i, S_{i-1}=G_{i-1}-A_i (i<=L), S_L=G_L. The standard invariance argument gives S_i>=0, 0<=C_i<E. With h(s,C)=k_on s(E-C)-k_off C,
(2.2) A_i'=h(G_{i-1}-A_i, A_i-G_i), G_i'=k_cat(A_i-G_i), A_i(0)=G_i(0)=0.
In both models G_i is nondecreasing in t and 0<=G_i<=S0. With U_i=G_{i-1}-G_i=S_{i-1}+C_i put
g(U,C) = h(U-C,C)-k_cat C = k_on(U-C)(E-C)-kC.
For U>=0, C_*(U):=f_tQ(U)/k_cat is the root of g(U,.) in the closed interval [0,min(U,E)]. If U=0, this interval is {0} and C_*(0)=0. If U>0, then g(U,0)=k_onEU>0 and g(U,min(U,E))=-k min(U,E)<0, so 0<C_*(U)<min(U,E). Thus 0<=C_*(U)<=U and C_*(U)<E for every U>=0. C_* is smooth on a neighbourhood of [0,inf), because (E+K+U)^2-4EU=(U+K-E)^2+4EK>0, and C_*'<=c/k_cat. Also dg/dC = -k_on(E-C)-k_on(U-C)-k <= -k for C<=min(U,E).

**Lemma 7 (chain).** (a) Let differentiable H_i (0<=i<=n) on [0,T] satisfy H_0>=S0, H_i(0)>0 (i>=1), and H_i'>f(H_{i-1}-H_i) whenever H_{i-1}-H_i>=0. Then G_i<=H_i. (b) If H_0<=S0, H_i(0)<0, H_{i-1}-H_i>=0 and H_i'<f(H_{i-1}-H_i), then G_i>=H_i.
*Proof.* At a first time at which H_i=G_i for some i>=1, in (a) H_{i-1}-H_i>=G_{i-1}-G_i>=0, so H_i'>f(H_{i-1}-H_i)>=G_i', impossible since H_i-G_i>0 before. (b) is the same with signs reversed. ∎

**Lemma 8 (full).** Let differentiable H_i (0<=i<=L), Cb_i (1<=i<=L) be given, Ab_i=H_i+Cb_i, U_i=H_{i-1}-H_i.
(a) If H_0>=S0, H_i(0)>0, Ab_i(0)>0, H_i'>k_cat Cb_i, and Cb_i'>=g(U_i,Cb_i) at all times at which Cb_i<=U_i and Cb_i<E, then G_i<=H_i.
(b) If H_0<=S0, H_i(0)<0, Ab_i(0)<0, H_i'<k_cat Cb_i, Cb_i<=E and Cb_i'<=g(U_i,Cb_i), then G_i>=H_i.
The initial conditions may be replaced by strict inequalities with G_i(T2), A_i(T2) when comparing with the solution started at time T2.
*Proof.* (a) Consider a first time at which some G_i=H_i or A_i=Ab_i. If G_i=H_i, then H_i'>k_cat(Ab_i-H_i)>=k_cat(A_i-G_i)=G_i', impossible. If A_i=Ab_i (and no G_j=H_j, j>=1), let sb=H_{i-1}-Ab_i, s=G_{i-1}-A_i, C=A_i-G_i. Then sb>=s>=0 and Cb_i<=C<E, so Cb_i<=U_i, the hypothesis applies, and
Ab_i' > k_cat Cb_i+g(U_i,Cb_i) = h(sb,Cb_i) >= h(s,C) = A_i', impossible.
(b) Symmetric: now sb<=s and Cb_i>=C>=0, Cb_i<=E, so sb(E-Cb_i)<=s(E-Cb_i)<=s(E-C) and h(sb,Cb_i)<=h(s,C), while Ab_i'<h(sb,Cb_i). ∎

---
## Part III. Bounded doses

For n stages let (c',s_0) be (c,1/r) for the full model with n=L, and (f'(0),1) for the chain with law f; let kap' be kappa, resp. -f''(0)/f'(0) (any real number). Write G_n for the final product.

**Proposition A.** For each M, uniformly over S0 in (0,M],
sup_{t>0} | G_n(t)/S0 - P*( (c't-n)/(s_0√(c't)), kap' S0/s_0^2 ) | -> 0 as n->inf.

*Proof.* Put Dc=c's_0^2/2 and bet=kap'/s_0^2 = c'kap'/(2Dc). Let Q(x,tau)=Phi((c'tau-x)/√(2Dc tau)), which solves Q_t=-c'Q_x+Dc Q_xx, mu=1-e^{-bet S0} and
psi(x,tau) = -(1/bet)log(1-mu Q) (psi=S0Q if bet=0). Then psi/S0 is the P* expression, and
(3.1) psi_t = c'P - (c'kap'/2)P^2 + Dc psi_xx, P:=-psi_x>=0.
(Indeed w=e^{-bet psi} solves w_t=-c'w_x+Dc w_xx, and Dc bet=c'kap'/2.) For S0<=M, |mu/bet|<=C S0, 1-mu Q is bounded below, and d_x^jQ=O(tau^{-j/2}) for tau>=1, so by the equation for Q
(3.2) d_x^i d_t^j psi = O(S0 tau^{-(i+j)/2}), i+j>=1, uniformly in x, S0<=M; products of such terms add orders. Write O_3 for O(S0 tau^{-3/2}).
Differentiating (3.1), psi_tt=c'^2 psi_xx+O_3. Also U:=psi(x-1,tau)-psi(x,tau)=P+psi_xx/2+O_3 and U>=0.

*Chain, upper bound.* Let eta>0 and use psi with kap' replaced by kap'-eta. Since f is C^2 there is del>0 with f(U)<=c'U-(c'/2)(kap'-eta)U^2 on [0,del]. By (3.1) with Dc=c'/2, the right side at U=psi(i-1,tau)-psi(i,tau) equals psi_t(i,tau)+O_3. Let H_i(t)=psi(i,T1+t)+err(t), err'(t)=K1S0(T1+t)^{-3/2}, err(0)=K1S0T1^{-1/2}; so K1S0T1^{-1/2}<=err<=3K1S0T1^{-1/2}. For K1 large and then T1 large (depending on M, eta), U<=del and H_i'>f(H_{i-1}-H_i); H_i(0)>0; H_0>=S0 since S0-psi(0,tau)<=C S0Phib(√(c'tau)/s_0) is exponentially small. Lemma 7(a) yields G_i(t)<=psi(i,T1+t)+3K1S0T1^{-1/2} for all t>=0.

*Chain, lower bound.* Use kap'+eta and H_i(t)=psi(i,T1+t)-err(t), compared with the solution from a time T2 on. The differential inequality and H_0<=S0 hold as before. We need H_i(0)<G_i(T2) for all i. For i>I=I(T1), psi(i,T1)<err(0) uniformly in S0<=M, and H_i(0)<0. For i<=I we have H_i(0)<=(1-K1T1^{-1/2})S0, and f(u)>=m u on [0,M] with m>0, so (Lemma 7 type comparison with the linear chain) G_i(T2)>=S0 Pr(Poisson(mT2)>=i), which exceeds (1-K1T1^{-1/2})S0 for T2 large, uniformly. So G_i(T2+t)>=psi(i,T1+t)-3K1S0T1^{-1/2}.

*Full model.* Here s_0^2=1/r^2, c'=c, kap'=kappa. Let gm(x,tau)=psi_t/k_cat. We claim
(3.3) d_t gm - g(U,gm) = O_3.
Write b=k_onE+k=k_on(E+K), so c=k_onE k_cat/b. We have g(U,gm)=k_onE U-b gm-k_onU gm+k_on gm^2, U=P+psi_xx/2+O_3, gm=[cP-(c kappa/2)P^2+Dc psi_xx]/k_cat, d_t gm=c^2psi_xx/k_cat+O_3. The coefficients in (3.3) are:
 of P: -k_onE+bc/k_cat=0;
 of psi_xx: c^2/k_cat-k_onE/2+bDc/k_cat, which is 0 iff Dc=c/2-c^2/b=(c/2)(1-2k_cat E/(k_on(E+K)^2))=c/(2r^2), as is the case;
 of P^2: -b c kappa/(2k_cat)+k_on c/k_cat-k_on c^2/k_cat^2, which is 0 iff kappa=(2k_on/b)(1-c/k_cat)=2K/(E+K)^2, as is the case.
Upper bound: H_i=psi(i,T1+t)+err(t), Cb_i=gm(i,T1+t)+zet, zet=err'/(2k_cat)>0. Then H_i'=k_cat gm+err'>k_cat Cb_i. As U,gm,zet=O(S0T1^{-1/2}) are small, g(U,gm+zet)<=g(U,gm)-(k/2)zet, while zet'=-(3/2)zet/(T1+t); so by (3.3) Cb_i'>g(U_i,Cb_i) when K1, then T1, are large. H_i(0)>0 and Ab_i(0)>=err(0)-C S0/T1>0 (by (3.1), psi_t>=-C S0/tau, since P>=0 is small). H_0>=S0 as before. Lemma 8(a) applies.
Lower bound: H_i=psi-err, Cb_i=gm-zet, all inequalities reversed, Cb_i<E. For the initial condition note that for S0<=M, C_i<=Cmax<E with Cmax=k_onME/(k_onM+k), so A_i'>=k_on(E-Cmax)(G_{i-1}-A_i)-k_off(A_i-G_i). Comparison with the corresponding linear cooperative system gives G_i(T2)>=S0 Pr(Z_i<=T2), Z_i a sum of i independent copies of an a.s. finite waiting time, and Pr(Z_i<=T2)->1 as T2->inf for each i. We must check H_i(0)<G_i(T2) and Ab_i(0)<A_i(T2). By (3.2), |gm(i,T1)|<=C3S0T1^{-1/2} with C3 independent of K1; take K1>2C3. Choose I with psi(i,T1)+|gm(i,T1)|<err(0) for i>I, uniformly in S0<=M (after division by S0); then H_i(0)<0 and Ab_i(0)<0 for i>I. For i<=I both H_i(0) and Ab_i(0) are at most (1-(K1-C3)T1^{-1/2})S0, and for T2 large A_i(T2)>=G_i(T2) exceeds this number, uniformly in S0<=M. Lemma 8(b) applies.

*Conclusion.* Given eps, choose eta and T1 so that the errors 3K1T1^{-1/2} and |psi^{(kap'±eta)}-psi^{(kap')}|/S0<=C eta M (from dP/dq<=1/8) are <eps. Then G_n lies between psi(n,t+T1-T2)-2eps S0 (t>=T2) and psi(n,t+T1)+2eps S0. A bounded time shift changes psi(n,.)/S0 by o(1) uniformly: by (3.2) psi_t=O(S0n^{-1/2}) for tau>=n/(2c'), and psi(n,tau)/S0 is exponentially small for tau<=n/(2c')+T1+T2. For t<T2, G_n(t)<=G_n(T2) is also small. ∎

**Corollary A.** Let N_L=rho L+o(√L), f in F, f'(0)=rho c. Put x=r^2/rho, gam=-f''(0)/(rho^2 c kappa) = f''(0)/(rho^2f_tQ''(0)). Uniformly for S0 in (0,M], with R=r^2kappa S0,
E_L(f,N;S0) -> sup_z |P*(z,R)-P*(z/√x,gam R/x)|; hence e(f,N)=sup_{R>0,z}|P*(z,R)-P*(z/√x,gam R/x)|.
If f'(0)!=rho c, then e(f,N)=1.
*Proof.* For the full model bet S0=r^2kappa S0=R; for the chain kap'S0 = gam rho kappa S0 = gam R/x. Put ct=L+z√L/r. For |z|<=Z the first argument of P* is z+o(1) for the full model, and for the chain (rho ct-N_L)/√(rho ct)=(rho z√L/r+o(√L))/√(rho L)(1+o(1))=z√rho/r+o(1)=z/√x+o(1). P* is Lipschitz in z for bounded q, and for |z|>Z (monotonicity) both functions are within a small amount of 0 or both of 1. If f'(0)!=rho c, the transition times L/c and rho L/f'(0), with widths O(√L), differ by order L, so the error tends to 1. ∎

**Proposition B0 (value of the fixed-dose error).** With f'(0)=rho c: e(f,N)>=W(rho/r^2)=W(x), with equality if and only if gam=Lambda, i.e. f''(0)=Lambda rho^2f_tQ''(0). If gam<=0 then e(f,N)=1.
*Proof.* *gam<=0.* P* is decreasing in q, so for every gam' in (0,1) P*(z/√x,gam R/x)-P*(z,R)>=P*(z/√x,gam'R/x)-P*(z,R), and by (0.1) and (1.4) the supremum is >=1-gam'. Let gam'->0. As W<1 and Lambda>0, the claim holds.
*x>1, gam>0.* By (0.1), e=max(m_+(gam),m_-(gam)) (replace z by -z). At gam=lam_x=Lambda both equal W(x), by definition and Lemma 4 (with Lemma 2). If gam<lam_x, m_+(gam)>W by Lemma 6. If gam>lam_x, (1.4) gives m_-(gam)>=1-1/gam>W.
*x<1, gam>0.* Put xh=1/x, y=z/√x, R'=gam R/x, lamh=1/gam. Then z=y/√xh and R=lamh R'/xh, so e is the same expression for xh>1 with parameter lamh: e>=W(xh)=W(x), with equality iff 1/gam=lam_{xh}, i.e. gam=Lambda.
*x=1.* W=0, and e=0 iff P*(z,R)=P*(z,gam R) for all z,R iff gam=1=Lambda (strict monotonicity in q). ∎

Since U>=e always, U(f,N)>=W(rho/r^2) for **every** f in F when N_L=rho L+o(√L).

---
## Part IV. Large doses

For a law f put B_f(t;n)=sup_{w>=0}[t f(w)-nw] in [0,inf] (n>0 real). For the full model use f_tQ. B_f is nondecreasing in t and nonincreasing in n, and a(theta)L=B_{f_tQ}(theta L;L), b_f(theta)L=B_f(theta L;rho L).

**Lemma 9 (lower bound).** Let f in F be concave, p>0. There is C (depending on f'(0), resp. on the kinetic constants) such that for all S0, t, n: G_n(t) >= min(S0, t f(p)-np) - C p(1+√t), for the chain; the same holds for the full model with n=L, f=f_tQ.
*Proof.* Let sig=f(p)/p<=f'(0); by concavity f(u)>=sig u on [0,p]. Let m1(r)=r^+ for |r|>=1, (r+1)^2/4 for |r|<=1; m1 is C^1, r^+<=m1<=r^++1/4, 0<=m1'<=1, m1' has Lipschitz constant 1/2. For om=max(1,√t) let Psi(y)=S0-p om m1((S0/p-y)/om). Then min(S0,py)-p om/4<=Psi(y)<=min(S0,py), 0<=Psi'<=p, and Psi' has Lipschitz constant p/(2om). Let U(y)=Psi(y+1)-Psi(y) in [0,p]; |U-Psi'(y)|<=p/(4om).
*Chain.* H_i(s)=Psi(sig s-i)-E1 s-iota, E1=f'(0)p/om, iota>0 small: H_i'=sig Psi'-E1<sig U<=f(U), H_0<=S0, H_i(0)<0. Lemma 7(b), then iota->0.
*Full.* Let d=c^2p/(k k_cat om), E1=k_cat d+cp/om, H_i as above and Cb_i=C_*(U_i)-d, U_i=U(sig s-i). H_i'<f_tQ(U_i)-k_cat d=k_cat Cb_i. |U_i'|<=sig p/(2om), so Cb_i'<=(c/k_cat)c p/(2om)<=kd<=g(U_i,C_*(U_i)-d), because dg/dC<=-k for C<=C_*. Cb_i<E. Initially H_i(0)<0 and Ab_i(0)<Psi(-i)+C_*(U_i)<=-p+p=0. Lemma 8(b).
At i=n and s=t we have H_n(t)>=min(S0,t f(p)-np)-p om/4-C p t/om-iota, where om=max(1,√t). By comparison G_n(t)>=H_n(t) for every iota>0. Letting iota decrease to zero gives G_n(t)>=min(S0,t f(p)-np)-p om/4-C p t/om. ∎

**Lemma 10 (upper bounds).** (a) Chain, any f in F bounded, K>=1, n>=4K^2: G_n(t)<=B_f(t;n-K√n)+S0/K^2.
(b) Full model, L>=4K^2: G_L(t)<=B_{f_tQ}(t;L-K√L)+C S0 max(t,L)/(K^2L); also G_L(t)<=Vt.
*Proof.* (a) Let n1=n-K√n; as n>=4K^2, n1>=n/2>0. For t=0 the bound holds, since G_n(0)=0 and B_f(0;n1)=sup_{w>=0}[-n1w]=0. Now let t>0 and v=n1/t>0, f^*(v)=sup_w[f(w)-vw]<inf. Then G_i'<=v(G_{i-1}-G_i)+f^*(v), so Q_i(s)=G_i(s)-s f^*(v) satisfies Q_i'<=v(Q_{i-1}-Q_i), Q_0<=S0, Q_i(0)=0, and by linear comparison Q_n(t)<=S0Pr(Poisson(vt)>=n)<=S0 n1/(K^2n) (Chebyshev). Finally t f^*(v)=B_f(t;n1).
(b) G_L'=k_cat C_L<=V. Let om=K√L and first t>=(L-om)/c, v=(L-om)/t<=c. Let Th be the C^1 function equal to 0 for y<=0, 2y^2 on [0,1/2], 1-2(1-y)^2 on [1/2,1], 1 for y>=1 (Lipschitz constant of Th' is 4). Put
H_i(s)=S0Th(Y_i)+(f^*(v)+E2)s+iota, Y_i=1+(vs-i)/om, f=f_tQ; d=5c^2S0/(k k_cat om^2), E2=k_cat d+3cS0/om^2, Cb_i=C_*(U_i)+d.
Here U_i=S0[Th(Y_i+1/om)-Th(Y_i)]>=0, |U_i-S0Th'(Y_i)/om|<=2S0/om^2, |U_i'|<=4vS0/om^2. So H_i'>=vU_i-2vS0/om^2+f^*(v)+E2>f(U_i)+k_cat d=k_cat Cb_i. When Cb_i<=U_i and Cb_i<E (then U_i>=d>0, so times with U_i=0, where C_*(U_i)=0 and Cb_i=d>U_i, do not occur here), g(U_i,Cb_i)<=-kd, whereas Cb_i'>=-(c/k_cat)4cS0/om^2>-kd. H_0>=S0; H_i(0)>0, Ab_i(0)>0. Lemma 8(a) at i=L, s=t, where Y_L=0, gives G_L(t)<=t f^*(v)+E2 t (iota->0), and t f^*(v)=B(t;L-om). For t<(L-om)/c use G_L(t)<=G_L((L-om)/c), where B=0 since f_tQ(w)<=cw. ∎

**Lemma 11.** Let f in F be concave and bounded, f''(0)<0. For eps in (0,1) and K>=1 there are C, M such that for S0>=M, n>=M, t>=0 with s:=min(S0,B_f(t;n-K√n))>0 there are p in (0,C], t' in [0,t] with t'f(p)-np>=s-eps S0 and p^2t'<=C S0.
*Proof.* Let c'=f'(0), V'=f(inf). There are mu,mu'>0 with mu min(w,w^2)<=c'w-f(w)<=mu'w^2. Take n>=4K^2 and n1=n-K√n>=n/2. Put G1(w)=t f(w)-n1w, which is concave and tends to -inf, and let w>0 be the smallest number with G1(w)=s; G1 is increasing on [0,w]. Let A=tc'-n1>0.
Claim: t min(w,1)^2<=C1S0. If A^2>=4t mu's then G1(2s/A)>=2s-4t mu's^2/A^2>=s, so w<=2s/A<=(s/(t mu'))^{1/2}. If A^2<4t mu's then G1(w)>0 forces A>t mu min(w,1), so t min(w,1)^2<4mu's/mu^2.
Case w<1. Take p=w,t'=t: t f(p)-np=s-K√n w, and n<=2n1<2c't gives √n w<=√(2c'C1S0)<=eps S0/K for S0 large.
Case w>=1. Then t<=C1S0 and n<=2c't<=C2S0. Choose wb>=1 (depending on eps) with wb f'(wb)<=eps V'/8 and f(wb)>=(1-eps/4)V'; possible as wf'(w)/2<=f(w)-f(w/2)->0. If w<=wb take p=w, t'=t: the loss is K√n w<=K wb√(C2S0)<=eps S0. If w>wb then G1'(wb)>=0, so n/2<=n1<=t f'(wb), n wb<=eps tV'/4, and t f(wb)-n wb>=(1-eps/2)tV'>=(1-eps/2)s. Take p=wb and t'=min(t,(S0+n wb)/f(wb)); then t'f(p)-np>=min(S0,(1-eps/2)s)>=s-eps S0. In all these cases p<=wb and t'<=C1S0. ∎

**Proposition B.** Let f in F be concave and bounded with f''(0)<0. For every eps there is M such that for S0>=M, n>=M,
sup_t |G_n(t)-min(S0,B_f(t;n))|<=eps S0 for the chain; likewise for the full model with n=L, f=f_tQ. Moreover, for each K, |min(S0,B_f(t;n'))-min(S0,B_f(t;n))|<=eps S0 for all t if |n'-n|<=K√n and S0, n>=M(eps,K).
*Proof.* Let n1=n-K√n, which is positive for n>=M>=4K^2. First let t>=0 be such that min(S0,B_f(t;n1))=0. Then B_f(t;n1)=0, and as B_f is nonnegative and nonincreasing in n, B_f(t;n')=0 for every n'>=n1. So for such t the difference in the last statement is 0 for n' in [n1,n], and the lower bound G_n(t)>=0=min(S0,B_f(t;n)) is trivial, for the chain and for the full model. Lemma 11 is not needed here, and the upper bounds at the end of this proof hold for every t>=0. Now let min(S0,B_f(t;n1))>0. By Lemma 11, min(S0,B_f(t;n1))-eps S0<=t'f(p)-np<=B_f(t';n)<=B_f(t;n); as B_f(t;n)<=B_f(t;n1) this proves the last statement for n' in [n1,n], and the general case by exchanging roles (and enlarging K slightly). By Lemma 9 and monotonicity in t, G_n(t)>=G_n(t')>=min(S0,B_f(t;n1))-eps S0-C p(1+√t'), and p√t'<=√(C S0), p<=C, so the last term is <=eps S0 for S0 large. The upper bound for the chain is Lemma 10(a) with K^{-2}<=eps together with G_n<=S0. For the full model choose wb with f_tQ(wb)>=(1-eps/2)V and T>=1 with wb/T<=eps V/2. If t>TL then B(t;L)>=t(f_tQ(wb)-wb/T)>=(1-eps)Vt, so G_L(t)<=min(S0,Vt)<=min(S0,B(t;L))+eps S0. If t<=TL use Lemma 10(b) with K so large that C T/K^2<=eps. Replace eps by a fraction of itself. ∎

---
## Part V. Proof of (3)

Let f be concave, f'(0)=rho c, N_L=rho L+o(√L); let Br be the supremum of the bracket. Recall that E_L<=1, so U<=1, and U>=e.

*Elementary fact.* For A,B>=0 (B=inf allowed) and S>0: |min(S,A)-min(S,B)|/S <= 1-min(A,B)/max(A,B), with equality at S=max(A,B) if that is finite and positive (0/0 is read as 1, giving 0). For A<=B: if S>=B then (B-A)/S<=(B-A)/B; if A<=S<=B then (S-A)/S<=1-A/B.

*Case 1: f''(0)=0.* Then gam=0 and e=1 by Proposition B0; so U=1=max{e,Br}.

*Case 2: f''(0)<0, f unbounded.* For fixed w, b_f(theta)/a(theta)>=(theta f(w/rho)-w)/(V theta), so liminf_{theta->inf} b_f/a>=f(w/rho)/V for all w; so Br=1. We show U=1. Fix p,s>0, S0=sL, t=(S0+N_Lp)/f(p). Lemma 9 gives x_{N_L}(t)>=S0-O(√L), whereas S_L(t)<=Vt. Hence U>=1-V(s+rho p)/(s f(p)). Let s->inf, then p->inf.

*Case 3: f''(0)<0, f bounded.* Fix eps. Let M be as in Proposition B for both models, also covering the replacement of B_f(t;N_L) by B_f(t;rho L). For S0<=M, Corollary A gives E_L<=e+eps for L large, uniformly. For S0>=M and L large, Proposition B gives, with theta=t/L,
E_L<=3eps+sup_theta|min(S0,L a(theta))-min(S0,L b_f(theta))|/S0<=3eps+Br,
where for theta<=1/c both a and b_f are 0, as f_tQ(w)<=cw and f(w/rho)<=cw. So U<=max{e,Br}. Conversely fix theta>1/c; a(theta) and b_f(theta) are finite and positive. With S0=L max(a,b_f) and t=theta L, Proposition B gives E_L>=1-min(a,b_f)/max(a,b_f)-o(1). So U>=Br. This proves the formula.

*Consequence.* U=W iff e<=W and Br<=W (Part (2), proved next, identifies W as the minimum). By Proposition B0, e<=W iff f''(0)=Lambda rho^2f_tQ''(0); and, as W<1, Br<=W iff 1-W<=b_f/a<=1/(1-W) for all theta>1/c. ∎

## Part VI. Proof of (2)

U(f,N)>=e(f,N)>=W(rho/r^2) for all f in F: if f'(0)!=rho c then e=1 (Corollary A), otherwise use Proposition B0. Let f(u)=f_tQ(Lambda rho u)/Lambda. It belongs to F, is concave, f'(0)=rho c, f''(0)=Lambda rho^2f_tQ''(0), so e(f,N)=W. Substituting w'=Lambda w, b_f(theta)=sup_w[theta f_tQ(Lambda w)/Lambda-w]=a(theta)/Lambda. So the bracket equals 1-min(Lambda,1/Lambda)=W(rho/r^2) for each theta, and (3) gives U(f,N)=W. ∎

## Part VII. Proof of (1)

*If.* Take rho=r^2 in Part VI: Lambda=1, the law is f_tQ(r^2u) and U=W(1)=0.

*Only if.* Suppose sup_{S0}E_L->0.
*Step 1: N_L->inf.* Otherwise N_L is constant along a subsequence. For S0=1 the chain with that number of stages has product >=1/2 at some fixed time, while S_L(t)->0 at each fixed t (Proposition A), a contradiction.
*Step 2: N_L and f'(0).* Let c'=f'(0). Apply Proposition A to both models with S0=eta0 fixed; |P*(z,q)-Phi(z)|<=|q|/8 gives limsup_L sup_t|Phi((ct-L)r/√(ct))-Phi((c't-N_L)/√(c't))|<=C eta0 for every eta0>0, so the limit is 0. At t=L/c this gives (c'L/c-N_L)/√(c'L/c)->0, that is N_L=(c'/c)L+o(√L). At ct=L+√L/r the first argument tends to 1 and the second to (c'/(cr))/√(c'/c)=√(c'/c)/r; so c'=r^2c and N_L=r^2L+o(√L).
*Step 3: f(w/r^2)<=f_tQ(w).* Let rho=r^2, ft(w)=f(w/rho). Suppose ft(p)>f_tQ(p) for some p>0. Let theta=1/f_tQ'(p), so a(theta)=theta f_tQ(p)-p>0, and put u=p/rho, t=theta L, S0=f(u)t. The functions H_i(s)=f(u)s-ui satisfy H_i'=f(H_{i-1}-H_i), H_0(s)<=S0 for s<=t, H_i(0)<0 for i>=1; subtracting iota(1+s) and letting iota->0, Lemma 7(b) gives x_{N_L}(t)>=f(u)t-uN_L=L(theta ft(p)-p)+o(L). By Proposition B, S_L(t)<=L a(theta)+o(L). As S0=theta ft(p)L, liminf E_L>=(ft(p)-f_tQ(p))/ft(p)>0, a contradiction.
*Step 4: equality.* By Step 3 f is bounded, so Lemma 10(a) applies. Let w0>0, theta=1/f_tQ'(w0), t=theta L, S0=2a(theta)L. By Proposition B S_L(t)=L a(theta)+o(L), so x_{N_L}(t)=L a(theta)+o(L), and Lemma 10(a) gives, for each K, a(theta)<=limsup_L B_f(theta L;N_L-K√N_L)/L+2a(theta)/K^2. As f is bounded, only bounded w matter in B_f, so the limsup equals b_f(theta)=sup_w[theta ft(w)-w]. Let K->inf: b_f(theta)>=a(theta). By boundedness this supremum is attained at some w1, and a(theta)<=theta ft(w1)-w1<=theta f_tQ(w1)-w1<=a(theta). By strict concavity of f_tQ the last equality holds only for w1=w0, so ft(w0)=f_tQ(w0). As w0>0 is arbitrary, f(u)=f_tQ(r^2u) for all u>=0. ∎
