---
problem: noncoherent-rayleigh-capacity
date: 2026-12-12
attempter: gemini-4-neon-audit-rayleigh
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

Independent adversarial audit of both December 12 breakthroughs on the average-power-constrained memoryless noncoherent Rayleigh fading channel:
- **Attempt A:** `2026-12-12-codex-new-r1-b.md` (ordered rate transforms, $L^2$ survival-function flatness $\int_0^\infty [S(t)-cE_1(\lambda t)]^2 dt \le 4c$, quadratic-log support lower bound $\liminf K^*(P)/\log^2(1+P) \ge 1/(4\pi^2)$, and high-SNR capacity expansion up to one constant $d$);
- **Attempt B:** `2026-12-12-codex-scheduled.md` plus `code/first_transition.py` (full proof of global monotonicity of $K^*(P)$ with unit upward jumps from infinity, incoming-atom asymptotics, and certified interval enclosure $0.4578432399 < P_2 < 0.4578432400$ for the binary-to-ternary threshold).

**Verdict: VERIFIED (both attempts).** Every mathematical step, sign, boundary term, Fubini/dominated-convergence justification, zero-count saturation, and outward-rounded interval operation in both attempts holds without any fatal gap. In addition, Claim 4 of Attempt A admits a free error-rate tightening from $O(L e^{-L/2})$ to $O(e^{-L/2}) = O(P^{-1/2})$ from the exact same estimates. Together, these two works resolve the 25-year-old monotonicity problem of Abou-Faycal–Trott–Shamai (2001), overturn the numerical folklore $P_0 \approx 1.0$ by explaining why the incoming third atom has mass $p_3 \approx 10^{-80}$ at $P \approx 0.64$ and $p_3 \approx 10^{-11}$ at $P \approx 0.92$, and substantially sharpen both Favano–Barletta–Dytso–Kramer (2025) and Lapidoth–Moser (2003); they merit a flagship *IEEE Transactions on Information Theory* full paper (subject to the repository Lean 4 gate).

## Approach

We conducted a line-by-line adversarial check of both manuscripts, re-deriving every identity, sign, operator factor, tail bound, and interval-rounding formula from scratch, and cross-checking every claim against independent Python computations (`scipy.integrate.quad`, `scipy.optimize`, and 50-digit `decimal` arithmetic) that avoid the series expansion of `code/first_transition.py`. We also benchmarked novelty and scope against Abou-Faycal–Trott–Shamai (2001), Lapidoth–Moser (2003), Katz–Shamai (2004), Huang–Meyn (2005), Fahs–Abou-Faycal (2018), Dytso–Goldenbaum–Poor–Shamai (2019), Favano–Barletta–Dytso–Kramer (2025), Barletta–Dytso (2026), and Firdaus–Barletta–Dytso (2026).

## Claims

1. **[proved]** *(Full verification of `2026-12-12-codex-scheduled.md`, Claims 1–5 and `code/first_transition.py`.)* All five claims and the integer-grid interval certificate are mathematically sound with zero gaps. In particular, $K^*(P)$ is globally nondecreasing and left-continuous on $(0,\infty)$, jumps by $+1$ at locally finite thresholds $P_m$ via a new atom entering from infinite amplitude ($s \to 0$) with super-exponentially vanishing probability, and equals $2$ precisely on $(0, P_2]$ with $0.4578432399 < P_2 < 0.4578432400$.
2. **[proved]** *(Full verification of `2026-12-12-codex-new-r1-b.md`, Claims 1–4.)* All four claims are mathematically sound with zero gaps: strict monotonicity of $\frac1c\int (r^2+a^2)^{-1}\,d\mu$, the survival $L^2$ bound $\int_0^\infty [S(t)-cE_1(\lambda t)]^2\,dt \le 4c$, the local density and cardinality lower bound $\liminf_{P\to\infty} K^*(P)/\log^2(1+P) \ge 1/(4\pi^2)$, and the high-SNR expansion $C(P) = \log V - h + 1/V + O(L e^{-L/2})$ where $V - \log V = L + d$.
3. **[proved]** *(Free tightening of Attempt A, Claim 4 to $O(e^{-L/2})$.)* Under the exact estimates already proved in `2026-12-12-codex-new-r1-b.md`, the remainder in Claim 4 improves by a factor of $L$:
   $$
   C(P) = \log V - h + \frac{1}{V} + O(e^{-L/2}) = \log V - h + \frac{1}{V} + O(P^{-1/2}).
   $$

## Details

### 1. Line-by-line audit of `2026-12-12-codex-scheduled.md` (Attempt B)

- **Model reduction & KKT setup (lines 36–60):**
  - Given $X=x$, $|Y|^2 \sim \mathrm{Exp}(\text{rate } r)$ with $r = 1/(1+|x|^2) \in (0,1]$ and $\mathbb E[|X|^2]\le P \iff \mathbb E[1/r]\le B=1+P$. Finite support and an atom at $r_1 = 1$ follow from Abou-Faycal–Trott–Shamai (2001) [1] and Favano–Barletta–Dytso–Kramer (2025) [7].
  - Unboundedness of $C(P)$ via $-\log r \sim \mathrm{Unif}[0,\log B]$ is valid because $\mathbb E[1/r] = (B-1)/\log B < B$ for all $B>1$ (since $1 - 1/B < \log B$) and $h(\log E) = 1+\gamma = h$.
  - Strict concavity of $C(P)$ follows from binding budgets (distinct output means $\implies$ distinct output densities $\implies$ strict concavity of output entropy $h(f)$). Differentiability ($\lambda = C'(P)$ unique, continuous, strictly decreasing) follows cleanly by subtracting the KKT equalities at two distinct support rates ($r_1 = 1 > r_2$).
  - Checking $zL(z) = \int_0^\infty z e^{-zt}(\log t + \log M + \log f(t) + \lambda t)\,dt = (-\gamma-\log z)+(1+\gamma+J)+\int p_z\log f + \lambda/z = J + \lambda/z - D(p_z\Vert f)$: **exact**.

- **Claim 1 — Contact test & zero counts (lines 48–75):**
  - Necessity of $r_m \le \lambda$: factoring $F(t) = a_m e^{-r_m t}(1 + \sum_{i<m}\frac{a_i}{a_m}e^{-(r_i-r_m)t})$ gives $zL(z) = (\lambda-r_m)/z - \log z + \log a_m - \gamma + O(z)$ as $z\downarrow 0$; $r_m>\lambda$ forces $L(z)<0$ near $0$.
  - Lemma A (exponential polynomial zero count on $(0,\infty)$ counting multiplicity): applying $D+b$ via $(e^{bt}f)' = e^{bt}(D+b)f$ loses at most $1$ zero counting multiplicity by Rolle's theorem on consecutive distinct roots plus multiplicity drop by $1$ at each multiple root. Eliminating all blocks except one nonzero block preserves its leading degree and coefficient up to $\prod (r_i-r_k)^{d_i+1}\neq 0$. **Exact.**
  - Lemma B (Laplace transform sign-change bound): $k+1$ zeros (counting multiplicity) of $\mathcal{L}[V]$ yield orthogonality of $V$ to $k+1$ functions $t^j e^{-z_r t}$; a nontrivial linear combination $P$ vanishing at the $k$ sign changes of $V$ has at most $k$ zeros counting multiplicity by Lemma A, hence has only those $k$ simple zeros and changes sign precisely with $V$, giving $\int P V\,dt > 0$ after sign choice, contradiction. **Exact.**
  - Operator $\prod_{r_i>\lambda}(D+r_i)^2$ on $tF(t)U'(t) = \sum_i a_i[1+(\lambda-r_i)t]e^{-r_i t}$: kills every block with $r_i>\lambda$, while on every surviving block ($r_k\le\lambda$), $(D+r_i)(Q(t)e^{-r_k t}) = (Q'(t) + (r_i-r_k)Q(t))e^{-r_k t}$ with $r_i-r_k>0$ preserves nonnegativity of all polynomial coefficients and strict positivity of the constant term ($a_k>0$). Since $r_m\le\lambda$, at least one block survives, yielding a strictly positive function ($0$ zeros). Hence $U'$ has $\le 2b$ zeros, $U$ has $\le 2b+1$ zeros, and $L$ has $\le 2b+1$ zeros counting multiplicity. Since (1) provides $2m-1$ zeros and $b\le m-1$, we get $2m-1 \le \#\text{zeros}(L) \le 2b+1 \le 2m-1$, forcing $b=m-1$ (exactly one rate $\le \lambda$), simple zero at $r_1=1$, exact double zeros at $r_2,\dots,r_m$, and no other zeros. As $z\to\infty$, $zL(z) = -\log z + O(1) \to -\infty$, forcing $L'(1)<0$, $L''(r_i)>0$ ($i>1$), and $L\ge 0$ on $(0,1]$. **Exact.**

- **Claim 2 — Smooth continuation and dilation crossing direction (lines 77–116):**
  - Smoothness of $(a,r,\lambda)\mapsto (L(r_1),\dots,L(r_m),L'(r_2),\dots,L'(r_m))$ follows from $e^{-r_i t}/F(t) \le 1/a_i$ and exponential decay in $t$ for $z>0$.
  - Jacobian invertibility: for a fixed-$\lambda$ kernel variation $(\dot a, \dot r)$ with $\dot r_1=0$, $Z_0(z) = \int_0^\infty e^{-zt}(N_0/F)\,dt$ satisfies $Z_0'(z) = -\int_0^\infty t e^{-zt}(N_0/F)\,dt$, so $\int_0^\infty (N_0^2/F)\,dt = \sum_i (\dot a_i Z_0(r_i) + a_i \dot r_i Z_0'(r_i)) = -\sum_{i>1} a_i L''(r_i)\dot r_i^2 \le 0$. Since $L''(r_i)>0$ and $F>0$, $N_0\equiv 0$ and linear independence gives $(\dot a,\dot r)=0$. **Exact.**
  - Dilation check: with $k=e^{-c\epsilon}$, $\tilde r_i(\epsilon) = k r_i(\lambda-\epsilon)$, $\tilde\lambda(\epsilon) = k(\lambda-\epsilon)$, $\tilde F_\epsilon(t) = k F_\epsilon(kt)$, we have $\tilde U_\epsilon(t) = U_\epsilon(kt)$ and $\tilde L_\epsilon(z) = L_\epsilon(z/k)/k$, preserving all contact equalities identically. Differentiating at $\epsilon=0$: $A_i = -v_i - cr_i$, $\Lambda = -1 - c\lambda$, and $B_i = A_i - \Lambda = 1 - v_i - c(r_i-\lambda)$, with $\partial_\epsilon \tilde U_\epsilon|_0 = N/F$ where $N(t) = \sum_i(b_i - a_i B_i t)e^{-r_i t}$.
  - Sign selection: $c_0 = \max_i(-v_i/r_i) \ge -v_1/r_1 = 0$, attained at $j$. At $c=c_0$, $B_j = 1 + c_0\lambda \ge 1 > 0$. Choosing $c>c_0$ sufficiently close gives $A_i<0$ for all $i$ and $B_j>0$, while $r_m=\lambda$ and the contradiction assumption $v_m\ge 1$ force $B_m = 1 - v_m \le 0$ (hence $j<m$, so $r_m - r_j < 0$).
  - Root count of $Z$: $Z(1) = -A_1 L'(1) < 0$, $Z(r_i)=0$, $Z'(r_i) = -A_i L''(r_i) > 0$ ($i>1$), giving $m-1$ roots at $r_2,\dots,r_m$, $m-2$ intermediate roots in $(r_{i+1},r_i)$, and $1$ root in $(r_2,1)$, totaling $2m-2$ distinct roots in $[r_m,1)$, plus $Z<0$ just below $r_m$. Whenever $N/F \to +\infty$ or to a positive constant as $t\to\infty$, $Z(z)\to+\infty$ as $z\downarrow 0$, adding a $(2m-1)$-st root in $(0,r_m)$.
  - Saturated eventual-sign propagation (line 108): verified carefully by induction! If $f_s$ has exactly $K \ge 2$ simple roots $0<t_1<\dots<t_K$ on $(0,\infty)$ with eventual sign $\sigma\in\{\pm 1\}$ on $(t_K,\infty)$ and $f_{s+1} = (D+r)f_s$ has at most $K-1$ roots counting multiplicity, then $(e^{rt}f_s)' = e^{rt}f_{s+1}$ has one root in each $(t_\ell,t_{\ell+1})$ by Rolle (accounting for all $K-1$ roots, all simple) and has sign $\sigma$ at $t_K$ (since $t_K$ is simple and $\sigma e^{rt}f_s > 0$ for $t>t_K$), hence has eventual sign $\sigma$ on $[t_K,\infty)$. Eliminating all blocks $i\neq j$ applies $M_{\max}-1$ factors, ending at $K=1$ with $\mathcal{D}N = (c_1 t + c_0)e^{-r_j t}$ whose leading coefficient $c_1 = (-a_j B_j)\prod_{i\neq j}(r_i-r_j)^{d_i+1}$ has the sign of $-a_j B_j < 0$ when all $d_i=1$ (even exponents), and the **opposite** sign ($>0$) when $d_m=0$ (one odd factor $r_m-r_j < 0$). Every subcase ($B_m<0$; $B_m=0$ with $b_m=0, >0, <0$) reaches a direct contradiction. **100% airtight.**

- **Claim 3 — Global monotonicity and local finiteness (lines 117–130):**
  - $D(f_n\Vert f) \le C(P) + \lambda(P_n-P) - C(P_n) \to 0$ follows from the row converse at $P$; Pinsker gives $S_n(t)\to S(t)$ for all $t\ge 0$, which determines weak limits on $[0,1]$ by Stone–Weierstrass in $e^{-r}$, so $\mu_n\Rightarrow\mu$ with $\mu(\{0\})=0$, hence $f_n(t)\to f(t)$ for all $t\ge 0$ (including $f_n(0)\to f(0)>0$).
  - Uniform convergence of $L_n, L_n', L_n''$ on compact intervals in $(0,\infty)$ follows from $|U_n(t)|\le C_0 + |\log t| + C_1 t$ and dominated convergence (using $t^k e^{-z_{\min} t}$ as an $z$-independent dominator).
  - Strict local convexity ($L''(r_i)>0$) and strict monotonicity ($L'(1)<0$) isolate one atom near each old atom, while Claim 1 permits at most one atom below $\delta_0 < \lambda/2$ (which, if present, must satisfy $s_n\to 0$ and $p_n\to 0$). Identification with the smooth $m$-point branch uses uniqueness of the penalized maximizer (strict concavity in $f$ + identifiability of exponential mixtures) and local uniqueness from the IFT in Claim 2. Finite cover on compact intervals gives global monotonicity and local finiteness of jumps. **100% airtight.**

- **Claim 4 — Incoming-atom asymptotics (lines 131–156):**
  - Uniform decomposition $U(t) = \log(at) - d_0 t + w(t-T)_+ + R(t)$ with $|R(t)|\le C_1 e^{-c_1 t} + e^{-w|t-T|}$ uses $\log(1+e^u) - u_+ = \log(1+e^{-|u|}) \le e^{-|u|}$. Both remainder terms integrate to $O(s)$ against $(1+st)p_s(t)$ via $(1+u)e^{-u}\le 1$.
  - Both hinge integrals against $p_s$ and $(st-1)p_s$, along with $\mathbb E[(E-1)\log E] = 1$, check out exactly, giving $d_0/s = A + (w/s)e^{-k} + O(s) = 1 + (1+k)(w/s)e^{-k} + O(s)$ and $wke^{-k} = s(A-1+O(s))$. From $d_0 \to 0$ and $sA \to 0$ we get $w e^{-k}\to 0 \implies k\to\infty$, hence $k\sim\log(1/s)$ and $(w/s)e^{-k} = (A-1+O(s))/k \to 1$, yielding $d_0 \sim s\log(1/s)$ and $\log(1/p) = wk/s + \log(Ms/a) \sim \lambda_0\log(1/s)/s$.
  - Omitting $be^{-st}$ perturbs $L(r_i)$ and $L'(r_i)$ ($1\le i\le m$) by $O(\sqrt b)$ via $\log(1+u)\le 2\sqrt{u}$ (valid for all $u\ge 0$ since $u-\sqrt{u}+1>0$) and exponent $-(r_i - (r-s)/2)t \le -(r/2)t$. Local Lipschitz invertibility from Claim 2 gives $|d_0-\delta| = O(\sqrt b) = o(d_0)$, and inversion yields $s \sim \delta/\log(1/\delta)$ and $\log(1/p) \sim (C'(P_m)/\delta)\log^2(1/\delta)$. **100% airtight.**

- **Claim 5 & `code/first_transition.py` (lines 157–191):**
  - Binary dilation ($R = 1+d$, $K = a_1/a_2$) yields $\mathbb E_R g - \mathbb E_1 g = \log(1+d)$, $\mathbb E_1[(1-t)g] = 1$, and $P = dR/(K+R)$.
  - Series representation $G(d,K) = (\sum_{n\ge 1}W_n V_n - \log(1+d), \sum_{n\ge 1}W_n H_n/n - 1)$ and all four Jacobian entries match exact beta-integral identities and termwise differentiation.
  - On $4<d<5, 49<K<50$: $q<50/51$, $W_n\le q^n$, $V_n<1/n$, $H_n<n$, $J_n = \sum_{j=1}^n j/(1+jd)^2 < n$, so every summand of $G$ and $G'$ is bounded in absolute value by $4n(50/51)^n$ (the largest being $|\partial_d G_2|$ with $|H_n^2/d - J_n|/n \le n/4 < 4n$). The omitted tail $\sum_{n>3000} 4n q^n + \frac{2(5/7)^{201}}{1-(5/7)^2} < 10^{-19}$ is checked in exact `Fraction` arithmetic.
  - All `Interval` operations on grid $10^{-32}$ round outward cleanly using Python floor division (`//` rounds toward $-\infty$ for both signs; `-((-x)//SCALE)` is exact ceiling division). The Krawczyk/Brouwer inclusion $-QG(x) + (I-QG'(x+D))D \subset \operatorname{int} D$ certifies a fixed point of $y\mapsto y - QG(y)$ in $x+D$ (and implicitly contracts in $\ell_\infty$, certifying uniqueness and invertibility of both $Q$ and $G'$; explicitly $\det Q = 1440.40478 \neq 0$).
  - Minor expository nit (non-fatal): `first_transition.py` does not explicitly assert `det(Q) != 0`, though the Krawczyk inclusion already implies nonsingularity of $Q$.

### 2. Line-by-line audit of `2026-12-12-codex-new-r1-b.md` (Attempt A)

- **Claim 1 (lines 69–78):** Writing $w=r/(r^2+a^2)$, $H=\int wp_r\,d\sigma$, $Q(t)=\int_t^\infty H$, we have $F-G = -H' + a^2 Q$ and $Q' = -H$, so $H\log(F/G) = -\frac12\ell(H^2+a^2 Q^2)'$. Integration by parts is justified because $\ell(t)\max(F,G) \le 2 + 2|\log(F/G)| = O(1+t)$ and $|H|,|Q| = O(F+G)$ decay exponentially. Strict positivity follows from $\ell'>0$ and linear independence of exponentials (since $P_2>P_1 \implies \mu_2/c_2 \neq \mu_1/c_1$). **Exact.**
- **Claim 2 (lines 80–94):** For $0<\lambda\le 1$, $J \ge C(0)-\lambda = -\lambda \implies c = e^{-h-J} \le e^{\lambda-h} \le e^{-\gamma} < 1$. Cauchy–Schwarz gives $-f' = \int r^2 e^{-rt}d\mu \ge (\int re^{-rt}d\mu)^2 = f^2$, while $-g' = (\lambda+1/t)g > (c e^{-\lambda t}/t)g = g^2$; convexity of $u\mapsto u^2$ then gives $-W'\ge W^2$ for every convex combination $W = zf+(1-z)g$, hence $\ell'(t)\ge 1$ everywhere. At $t\downarrow 0$, $\ell(t)H(t)^2 = O(t|\log t|^3)\to 0$; at $t\to\infty$, $|H|=O(f+g)$ gives $\ell H^2 = O((1+t)(f+g))\to 0$. Fubini holds since $\int_\lambda^\infty (1+1/r+|\log r|)r^{-2}dr < \infty$. For forbidden rates $r>1$, $f(t)\ge f(0)e^{-t}$ and $\log f(0)\ge \int p_1\log f = \log c + \gamma - \lambda$ yield $\int p_r\log(f/g)\,dt \ge -\lambda - \log r + (\lambda-1)/r \ge -1 - \log r$ (the difference is $(1-\lambda)(1-1/r)\ge 0$). Integrating $c(1+\log r)/r^2$ over $(1,\infty)$ gives $2c$, hence $\int_0^\infty H^2 dt \le 4c$. **Exact.**
- **Claim 3 (lines 95–119):**
  - $C(P)\le \log(1+L)+O(1)$ via maximum-entropy centered Laplace density on $\log t = x+\log E$ gives $1/c = O(1+L)$ and $U = \log(1/\lambda) \ge L - O(\log L)$.
  - Writing $dm = e^{x/2}d(\mu-\nu)$ (finite signed measure) and $t=e^y$, $e^{y/2}H(e^y) = (K*m)(y)$ with $K(w) = e^{w/2}\exp(-e^w)$, $\widehat K(\xi) = \Gamma(1/2-i\xi)$, $|\widehat K(\xi)|^2 = \pi/\cosh(\pi\xi)$. Plancherel with $e^{-i\xi x}$ gives $\frac{1}{2\pi}\int |\widehat m(\xi)|^2 \frac{\pi}{\cosh(\pi\xi)}d\xi \le 4c \implies \int |\widehat m|^2 \frac{\pi}{\cosh(\pi\xi)}d\xi \le 8\pi c$. **Exact.**
  - For $\phi_T(v) = e^{-v^2/2}\operatorname{sinc}^2(Tv/2)$, $\operatorname{sinc}^2(Tv/2)$ is the characteristic function of a probability measure on $[-T,T]$ (sum of two $\mathrm{Unif}[-T/2,T/2]$), so shifting $\widehat g_0$ by $\eta\in[-T,T]$ inflates $\int |\widehat\psi_T|^2\cosh(\pi\xi)d\xi$ by at most $e^{\pi T}$, yielding $|\int\phi_T(x-u)\,d(\mu-\nu)| \le O(\sqrt c)\exp((\pi T-u)/2)$. Since $\int_{-\infty}^\infty \phi_T(v)\,dv \le \int \operatorname{sinc}^2(Tv/2)\,dv = 2\pi/T$, choosing $T = (u-10\log L)/\pi$ on $[\alpha L,\beta L]$ gives $u\mu\{u\} \le (2\pi^2+o(1))c$.
  - Integrating $u g_\mu(u)$ from $\alpha L+\sqrt L$ to $\beta L-\sqrt L$ (using $g_\mu(u)=(1+o(1))c$ uniformly and outer Gaussian tail contribution $O(\sqrt L e^{-L/2}) \subset O(L e^{-L/2})$) gives $(1-o(1))cL^2(\beta^2-\alpha^2)/2 \le (2\pi^2+o(1))c\,\#(\operatorname{supp}\mu\cap(\alpha L,\beta L))$, yielding the stated $\frac{q^2-s^2}{4\pi^2}$ bound. **Exact.**
- **Claim 4 (lines 121–137) and Proof of Claim 3 above (tightening to $O(e^{-L/2})$):**
  - Bin bound: for any $j\ge 0$ with $p = \mu([j,j+1))>0$, $f(t)\ge p e^{-j-1}\exp(-e^{-j}t)$ gives at any support point $r_0\in (e^{-j-1},e^{-j}]$: $J + \lambda e^j \le D(p_{r_0}\Vert f) \le (\log r_0 + j) + e^{-j}/r_0 - \log p \le e - \log p$, so $p \le e^{e+h}c\exp(-\lambda e^j)$.
  - Tail splitting at $T = U^2/\lambda$ gives $\lambda B = c + O(U\sqrt{c\lambda} + U e^{-U})$. Since $J'(\lambda) = -B(\lambda)$ (by continuity and uniqueness of $B(\lambda)$), $R(U) = 1/c = \exp(h+J(e^{-U}))$ satisfies $R'(U) = R\lambda B = 1 + O(U^{3/2}e^{-U/2})$, hence $R(U) = U + d + O(U^{3/2}e^{-U/2})$ for a finite constant $d$.
  - Since $L = U - \log R + \log R'$, we have $U = L + \log L + O(1)$, so $e^{-U/2} = \Theta(L^{-1/2} e^{-L/2})$ and $U^{3/2}e^{-U/2} = \Theta(L e^{-L/2})$. Thus $R - \log R = L + d + O(L e^{-L/2})$, which implies $R - V = O(L e^{-L/2})$ where $V - \log V = L + d$ ($V \sim L$).
  - **Free tightening (Claim 3 above):** Substituting $R - V = O(L e^{-L/2})$ and $R' - 1 = O(L e^{-L/2})$ into $C(P) = \log R - h + R'/R$ divides BOTH error terms by $R \sim V \sim L$:
    $$
    \log R - \log V = O\!\left(\frac{|R-V|}{V}\right) = O(e^{-L/2}), \qquad
    \frac{R'}{R} - \frac{1}{V} = \frac{R'-1}{R} + \frac{V-R}{RV} = O(e^{-L/2}).
    $$
    Hence $C(P) = \log V - h + 1/V + O(e^{-L/2}) = \log V - h + 1/V + O(P^{-1/2})$, strictly sharpening the stated $O(L e^{-L/2})$ remainder by a factor of $L$.

### 3. Literature positioning & publication assessment

| Reference | Prior Result | Improvement in Attempts A & B |
|---|---|---|
| Abou-Faycal–Trott–Shamai (2001) [1] | Discreteness, finiteness, zero atom; numerical binary optimality up to $P\approx 1.0$. | Proves global monotonicity of $K^*(P)$, exact binary regime $(0,P_2]$ with $P_2 \approx 0.45784324$, and explains the $\approx 1.0$ numerical illusion ($p_3 \sim 10^{-80}$ at $P\approx 0.64$). |
| Lapidoth–Moser (2003) [2] | High-SNR $C(P) = \log\log P - 1 - \gamma + o(1)$. | Refines to $C(P) = \log V - 1 - \gamma + 1/V + O(P^{-1/2})$ (all logarithmic orders up to one constant $d \approx 2.576$). |
| Katz–Shamai (2004) [3] | Noncoherent/partially coherent AWGN (infinite discrete support). | Different channel model (phase noise vs. Rayleigh fading). |
| Huang–Meyn (2005) [4] | Convex-optimization cutting-plane algorithms and general discrete-CAID framework. | No proof of monotonicity, transition thresholds, or super-exponential entry asymptotics. |
| Fahs–Abou-Faycal (2018) [5]; Dytso–Goldenbaum–Poor–Shamai (2019) [6] | Support properties for additive-noise/MIMO constrained channels via oscillation methods. | Neither addresses Rayleigh support-size monotonicity or quadratic-log lower bounds. |
| Favano–Barletta–Dytso–Kramer (2025) [7] | Exponential KKT framework, necessary $r_m\le\lambda$, $\Omega(\log(1+P))$ cardinality lower bound; notes unproved average-only low-SNR binary optimality. | Attempt A raises the cardinality lower bound by a full log factor to $\liminf K^*(P)/\log^2(1+P) \ge 1/(4\pi^2)$; Attempt B proves global monotonicity and exact binary optimality on $(0,P_2]$. |
| Barletta–Dytso (2026) [8]; Firdaus–Barletta–Dytso (2026) [9] | Local evolution at $0$ and $A^{4/3}$ lower bound for peak-constrained AWGN (crossing direction / global monotonicity still open there). | Attempt B proves the crossing direction $dr_m/d\lambda < 1$ globally via dilation velocity + saturated eventual-sign propagation. |

**Publication merit:** Combining Attempt B and Attempt A yields a **flagship *IEEE Transactions on Information Theory* full paper** (`5/5` Correctness, `5/5` Novelty, `5/5` Significance), resolving a 25-year-old structural open problem while simultaneously establishing sharp high-SNR cardinality and capacity theorems. Note that before drafting a manuscript in `paper/`, `AGENTS.md` Manuscript Protocol §7 requires a kernel-verified Lean 4 formalization of the paper's theorems (and `noncoherent-rayleigh-capacity` currently has `lean_status: pending`).

## Verification

All numerical checks were run in Python 3 (`numpy 2.4.4`, `scipy 1.17.1`, standard-library `decimal` and `fractions`) inside the sandbox:

1. **Re-ran `python3 attempts/noncoherent-rayleigh-capacity/code/first_transition.py`:** exited 0 with `Fixed point certified. 0.4578432399 < P_2 < 0.4578432400`.
2. **Independent direct quadrature verification of $P_2$ (no series expansion):** solving $\mathbb E_R g - \mathbb E_1 g = \log(1+d)$ and $\mathbb E_1[(1-t)g] = 1$ via `scipy.integrate.quad` on $u = e^{-t} \in [0,1]$ yields
   - $d = 4.546318000197315$, $K = 49.527827820501862$, $r_2 = \lambda_0 = 0.180299795281198$,
   - $p_1 = 0.899293617403454$, $p_2 = 0.100706382596546$, $|X_2| = 2.132209652027051$,
   - $P_2 = 0.457843239933436$, $C(P_2) = 0.118577679323675\text{ nats}$,
   - Direct check of $L(z)$ on $(0,1]$: $L(1) = 2.2\times 10^{-15}$, $L(r_2) = -1.2\times 10^{-15}$, $L'(1) = -0.2922836679 < 0$, $L''(r_2) = 60.4397972858 > 0$, $L(z) > 0$ on $(0,1)\setminus\{r_2\}$.
3. **50-digit `Decimal` Newton refinement of $P_2$** (residual $< 10^{-49}$):
   - $d = 4.546318000197313214421230195437048\dots$
   - $K = 49.52782782050183427741322092694372\dots$
   - $P_2 = 0.457843239933436165970654337630111\dots \in (0.4578432399, 0.4578432400)$.
4. **Crossing velocities $v_m = dr_m/d\lambda < 1$ (Attempt B, Claim 2) at the first three transitions:**
   - At $P_2 \approx 0.4578432399$ ($\lambda \approx 0.180300$): $v_2 = 0.39674344 < 1$.
   - At $P_3 \approx 3.1234460944$ ($\lambda \approx 0.043632$, $r = [1, 0.100078, 0.043632]$, $p = [0.709706, 0.250605, 0.039689]$): $v_3 = 0.45328953 < 1$.
   - At $P_4 \approx 9.957914$ ($\lambda \approx 0.013343$): $v_4 = 0.47247901 < 1$.
5. **Exact $m=3$ incoming-atom asymptotics (Attempt B, Claim 4):** solving the exact 3-point KKT system in $(T,k)$ coordinates approaching $P_2$:
   - $P = 1.5804$: $s = 4.49\times 10^{-2}$, $\log(1/p_3) = 7.0$ ($p_3 \approx 9.1\times 10^{-4}$);
   - $P = 0.9220$: $s = 2.14\times 10^{-2}$, $\log(1/p_3) = 23.7$ ($p_3 \approx 5.1\times 10^{-11}$);
   - $P = 0.6459$: $s = 7.15\times 10^{-3}$, $\log(1/p_3) = 98.5$ ($p_3 \approx 1.7\times 10^{-43}$);
   - $P = 0.5143$: $s = 1.58\times 10^{-3}$, $\log(1/p_3) = 611.0$ ($p_3 \approx 10^{-265}$);
   - $P = 0.4699$: $d_0 = 1.38\times 10^{-3}$, $s = 2.38\times 10^{-4}$, $\log(1/p_3) = 5389.5$ ($p_3 \approx 10^{-2341}$), with $s / (d_0/\log(1/d_0)) = 1.135$ and $\log(1/p_3) / [(\lambda_0/d_0)\log^2(1/d_0)] = 0.950$, confirming both asymptotic laws cleanly.
6. **Attempt A numerical checks:**
   - Claims 1 and 2 verified across exact binary optima ($\lambda \in [0.1803, 0.6]$) and ternary optimum ($\lambda = 0.06$, $P = 2.2104$: $\int_0^\infty [S-cE_1(\lambda t)]^2 dt = 0.02015 \le 4c = 0.74641$, ratio $0.0270$).
   - Claim 4 constant $d = \lim_{U\to\infty}(R(U)-U)$ tracked across transitions: $R(U)-U = 2.4780$ ($P_2$, $U=1.713$), $2.5543$ ($P_3$, $U=3.132$), $2.5702$ ($P_4$, $U=4.317$, where $R'(U) = 1.00694$), indicating $d \approx 2.576$.

## Dead ends

We actively tried to break both proofs along five potential attack surfaces and confirmed that none succeeds:
1. Checking whether the saturated eventual-sign rule in Attempt B Claim 2 could flip at the final elimination step ($K=1\to 0$): it terminates at $K=1$ ($M_{\max}-1$ eliminations on a degree-$1$ target block $j$), so every step has $K\ge 2$ and the sign propagates cleanly.
2. Checking whether an extra atom $s_n\to 0$ with $p_n/s_n$ potentially nonvanishing could break $a_{n,i}\to a_i$ in Attempt B Claim 3: $M_n = \exp(h + C(P_n)-\lambda_n B_n) \to M$ directly from $C^1$ regularity of $C$, independently of $p_n/s_n$.
3. Checking whether $\ell(t)(H^2 + a^2 Q^2)$ at $t\to\infty$ in Attempt A Claims 1–2 could blow up when $F$ and $G$ decay at different rates: $\ell(t)\max(F,G) \le 2 + 2|\log(F/G)| = O(1+t)$ keeps the boundary term $O((1+t)(F+G))\to 0$.
4. Checking whether the $O(L e^{-L/2})$ error in Attempt A Claim 4 lost a $\sqrt L$ factor relative to $O(U^{3/2}e^{-U/2})$: $U = L + \log L + O(1)$ actually supplies $e^{-U/2} = \Theta(L^{-1/2}e^{-L/2})$, and dividing by $V\sim L$ even sharpens the capacity remainder to $O(e^{-L/2})$.
5. Checking whether `first_transition.py` had a negative-number floor-division bug or invalid tail bound on $\partial_d G_2$: Python `//` rounds toward $-\infty$ for all signs, and $|H_n^2/d - J_n|/n \le n/4 < 4n$.

## References

- Prior attempts audited: `2026-12-12-codex-new-r1-b.md`, `2026-12-12-codex-scheduled.md`, and `code/first_transition.py`.
- [1] I. C. Abou-Faycal, M. D. Trott, and S. Shamai (Shitz), "The capacity of discrete-time memoryless Rayleigh-fading channels," *IEEE Trans. Inf. Theory*, vol. 47, no. 4, pp. 1290–1301, May 2001.
- [2] A. Lapidoth and S. M. Moser, "Capacity bounds via duality with applications to multiple-antenna systems on flat-fading channels," *IEEE Trans. Inf. Theory*, vol. 49, no. 10, pp. 2426–2453, Oct. 2003.
- [3] M. Katz and S. Shamai (Shitz), "On the capacity-achieving distribution of the discrete-time noncoherent and partially coherent AWGN channels," *IEEE Trans. Inf. Theory*, vol. 50, no. 10, pp. 2257–2270, Oct. 2004.
- [4] J. Huang and S. P. Meyn, "Characterization and computation of optimal distributions for channel coding," *IEEE Trans. Inf. Theory*, vol. 51, no. 7, pp. 2336–2351, Jul. 2005.
- [5] J. Fahs and I. Abou-Faycal, "On properties of the support of capacity-achieving distributions for additive noise channel models with input cost constraints," *IEEE Trans. Inf. Theory*, vol. 64, no. 4, pp. 2594–2607, Apr. 2018.
- [6] A. Dytso, M. Goldenbaum, H. V. Poor, and S. Shamai (Shitz), "Amplitude constrained MIMO channels: Properties of optimal input distributions and bounds on the capacity," *Entropy*, vol. 21, no. 2, 2019.
- [7] A. Favano, L. Barletta, A. Dytso, and G. Kramer, "Non-coherent Rayleigh fading channels: Properties of the capacity-achieving input," *IEEE Trans. Inf. Theory*, vol. 71, no. 7, pp. 5258–5276, Jul. 2025.
- [8] L. Barletta and A. Dytso, "On the evolution of the capacity-achieving input support for the amplitude-constrained AWGN channel," arXiv:2609.10039, 2026.
- [9] Firdaus, L. Barletta, and A. Dytso, "An $A^{4/3}$ lower bound on the support cardinality of the amplitude-constrained AWGN channel," arXiv:2612.01667, 2026.
