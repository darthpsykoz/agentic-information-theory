---
problem: cq-channel-low-rate-reliability
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I get the exact random-coding line on a positive-rate interval for a class of finite-alphabet cq channels. A four-input example has full-rank noncommuting outputs, two different off-diagonal affinities and an exact interval $[0.0017,0.0085]$ bits per use strictly below critical. The proof needs neither binary inputs nor a Hamming distance distribution.

For arbitrary pure outputs approaching a common ray, the line is accurate to additive $O(L^2)$ on all but an $O(L\log(1/L))$ fraction of the subcritical rates, where $L$ is the largest negative log affinity. It is exact on that interval if the negative log affinities are squared Euclidean.

## Approach

The binary converse of [2026-12-12-codex-new-r1-h.md](2026-12-12-codex-new-r1-h.md) uses positivity of local triple traces. Already three real rays can violate it. I use nested spectral projections, then apply Schatten Hölder **before** expanding the projections. A second obstruction is counting enough close pairs for a non-Hamming distance. On each type class a centered distance gives a Gram matrix. An even power times a linear factor both selects close pairs and has a small enough diagonal. The degree comes from a coupling of the type with itself.

## Claims

Use **nats** throughout the proof. Thus $M=\lceil e^{nR}\rceil$ and both maximal-error exponents use $-\ln P_e^*/n$. Divide both axes by $\ln 2$ for bits. Take a finite alphabet with at least two distinct outputs, no orthogonal pair. Write
$$
z_{xy}=\operatorname{Tr}\sqrt{\rho_x}\sqrt{\rho_y},\qquad d_{xy}=-\ln z_{xy},\qquad
a_F=-\ln\min_P\sum_{xy}P_x P_y e^{-F_{xy}},\qquad a=a_d .
$$
Choose a symmetric nonnegative array $D$ with zero diagonal. Write $D_{ij}$ for the **sum** over coordinates of two words. Require the following two tests.

- For same-composition words $i,j$ with product states $\sigma_i,\sigma_j$, require $\min_{0\le s\le1}\operatorname{Tr}\sigma_i^{1-s}\sigma_j^s\ge e^{-D_{ij}}$ (zeroth powers are support projections). It suffices that $D$ dominate the letterwise Chernoff distances. For $D=d$ it also suffices that the derivatives of $\ln\operatorname{Tr}\rho_x^{1-s}\rho_y^s$ at $1/2$ have form $u_x-u_y$, by additivity and convexity. This includes pure states and all binary inputs.
- For some $1/3<\gamma\le 1/2$, require $\|\rho_x^{1/6}\rho_y^{1/6}\|_3\le e^{-\gamma D_{xy}}$ for each pair, with Schatten norms. Put $\kappa=2-3\gamma$. For pure states the norm is $\sqrt{z_{xy}}$.

1. **[proved]** If a same-composition code has maximal error $\epsilon\le e^{-nE}$ and $E>\kappa v$, then uniformly over all subcodes $U$,
   $$
   \sum_{i<j\in U:\ D_{ij}\le nv}e^{-D_{ij}}\le |U|\epsilon e^{o(n)}.
   $$
   In particular for $D=d$ and $0<R\le(1-\kappa)a$, the liminf and limsup reliability exponents equal the respective branches for minimum normalized pair energy, defined below. This needs no Euclidean assumption.
2. **[proved]** Suppose also $D_{xy}=\|w_x-w_y\|^2$ for real vectors. Put
   $$
   B=\max_P\sum_{xy}P_x P_y D_{xy},\quad L=\max_{xy}D_{xy},\quad
   g=\min(B,L^2/4),\quad T=g(1+\ln(B/g)).
   $$
   For $T<R<C(W)$,
   $$
   a-R\le E_-(R)\le E_+(R)\le\max\{\kappa B,\ a_D-R\}.
   $$
   Thus for $D=d$ the limit exists and equals $a-R$ on $T<R\le a-\kappa B$. If the interval is nonempty the equality extends to $R=T$ by Claim 1, since $B\ge a$ by Jensen and both energy branches are continuous.
3. **[proved]** The four-input channel specified below satisfies both tests with $D=d$ and $\gamma=9/20$. Its exponent in bits is $a/\ln 2-R_{\rm bits}$ throughout the interval in the Summary. Here $0.0169855<a<0.0169856$ nats. The sphere-packing expression strictly exceeds the exact exponent throughout.
4. **[proved]** For pure states put $\ell=\max d_{xy}\to0$ on a fixed finite alphabet. The critical rate is $a/2+O(\ell^2\ln(1/\ell))$. On a subinterval of $(0,R_{\rm cr})$ omitting relative length $O(\ell\ln(1/\ell))$, both exponent branches lie in $[a-R,a-R+O(\ell^2)]$. For squared Euclidean $d$ the upper endpoint can be replaced by $a-R$.

## Details

**Claim 1, pair estimate.** For $0<t\le1$ put $P_i(t)=1_{[t,1]}(\sigma_i)$ and integrate with $dt$. Then
$$
A_{ij}=\int\operatorname{Tr}P_iP_j\ge c_n e^{-D_{ij}},\qquad c_n=\tfrac12 e^{-n^{2/3}}
$$
for all sufficiently large $n$. Indeed in product eigenbases the integral sums $\min(\lambda,\mu)$ times squared overlaps over positive eigenvalue pairs. Tilt these overlaps by $\lambda^{1-s}\mu^s$ and normalize at a minimizing $s$ from the first test. The log ratio $Y=\ln(\mu/\lambda)$ is a sum of independent bounded variables under this law, with variance $O(n)$ uniformly. Its mean is zero at an interior minimum, nonnegative at 0 and nonpositive at 1. With probability at least half it lies within $n^{2/3}$ of its mean. On this event the ratio of the minimum to the tilting weight, $\min(e^{-sY},e^{(1-s)Y})$, is at least $e^{-n^{2/3}}$, including either endpoint. This proves the estimate.

**Triple estimate.** Insert the projections twice and use trace Hölder on $(P_iP_j)(P_jP_k)(P_kP_i)$. Each factor has 3-norm at most
$$
t^{-1/3}\|\sigma_i^{1/6}\sigma_j^{1/6}\|_3
\le t^{-1/3}e^{-\gamma D_{ij}},
$$
since outside the middle product the two truncated inverse sixth powers have operator norm at most $t^{-1/6}$. The last inequality uses tensor multiplicativity. Below the smallest positive eigenvalue among the three states the integrand is constant. That eigenvalue is at least $\lambda_*^n$ for the least positive letter eigenvalue $\lambda_*$. Hence
$$
\int|\operatorname{Tr}P_iP_jP_k|\le (1+n\ln(1/\lambda_*))e^{-\gamma(D_{ij}+D_{ik}+D_{jk})}.
$$
This allows complex traces and arbitrary multiplicities.

**Graph step.** On a simple loopless directed graph with vertex set $V$, put $S_i=\sum_{i\to j}P_j$, $A=\sum_{i\to j} A_{ij}$ and let $J$ sum the last absolute integrals over ordered distinct outneighbors of each tail. For decoding effects $\Lambda_i$,
$$
 A\le\sqrt{|V|\epsilon A}+\sqrt{|V|\epsilon(A+J)}.
$$
Indeed insert $\Lambda_i+(I-\Lambda_i)$ between $P_i$ and $S_i$. Hilbert–Schmidt bounds the two traces in absolute value by
$\sqrt{\operatorname{Tr}(P_iS_i)\operatorname{Tr}(\Lambda_i S_i)}$ and
$\sqrt{\operatorname{Tr}(P_i(I-\Lambda_i))\operatorname{Tr}(P_i S_i^2)}$ respectively, using $\Lambda_i^2\le\Lambda_i$ and the analogous complement inequality. Sum and integrate by Cauchy–Schwarz. Incoming effects for $j$ sum to at most $I-\Lambda_j$ and $\int P_j=\sigma_j$. This also gives $A_{ij}\le8\epsilon$ on a single arc.

Induct on the distinct distances $r\le nv$ (polynomially many by joint counts) to bound the number of unordered pairs at each distance in every $U$ by $|U|H e^r$, $H=16\epsilon/c_n$. If false, deleting vertices of degree at most $H e^r$ leaves a nonempty graph with at least $K=\lceil H e^r\rceil$ neighbors per vertex. Keep exactly $K$ outgoing arcs each. The single-arc bound gives $K\le2H e^r$. Per tail the ordered neighbor pairs at distance $m<r$ number at most $2KH e^m$ by induction within that neighbor set. For $m\ge r$ use $K^2\le2KH e^r$. Thus
$$
 J/A\le e^{o(n)}\epsilon\max_m\exp(r+\min(m,r)-\gamma(2r+m))
 \le e^{o(n)}\epsilon e^{\kappa r}=o(1).
$$
This contradicts the graph inequality since $A\ge16|V|\epsilon$. Summing the induction proves the first assertion.

**Energy branches.** Let $F_\pm$ use $-\ln(\min S)/n$ for $S=M^{-1}\sum_{i<j}e^{-d_{ij}}$ over indexed lists of the required size. Holevo (25) at parameter 1 gives $E_-\ge a-R$ and $C(W)\ge a$. His conditional bound (7) and retaining the better half of an energy minimizer at slightly higher rate give $E_\pm\ge F_\pm$. Here the branches are continuous for $0<R<\ln|\mathcal X|$. Indeed for $r<R$, subsetting in expectation at a single length gives $F_\pm(r)\ge F_\pm(R)$. Subsetting from length $m$ at $r$ to the required size at length $n$ and puncturing costs at most $e^{(m-n)\max d}$ in normalized energy if $mr\ge nR$. With $m=\lceil nR/r\rceil$ for liminf and $n=\lfloor mr/R\rfloor$ for limsup this gives
$F_\pm(R)\ge (R/r)F_\pm(r)-(R/r-1)\max d$.
The branches are finite by bounding each summand between $e^{-n\max d}$ and one.

Random independent words give $F_\pm\ge a-R$. If either operational branch exceeded the corresponding $F$ in the stated range, take $E$ strictly between them, so $E>\kappa(F+R)$. Choose $F+R<v<E/\kappa$. For all large lengths (liminf) or a subsequence (limsup), retain $\lceil e^{nr}\rceil$ words of a largest composition class for fixed $r<R$ sufficiently close to $R$. Their short energy is at most $e^{-nE+o(n)}$ by the graph argument, the remaining normalized energy at most $e^{n(r-v)+o(n)}$. This forces the same branch at $r$ above $F$ by a fixed margin as $r\uparrow R$, contradicting continuity.

**Claim 2, forcing short pairs.** Consider any sequence of same-type lists of size $e^{nR+o(n)}$ with types $P_n\to P$. Write $b_n=\mathbb E_{P_n\otimes P_n}D$, $b=\lim b_n$. Among couplings $Q$ with both marginals $P$ minimize
$$
 a(P)=\min_Q\big(\mathbb E_Q D+D_{\rm KL}(Q\|P\otimes P)\big).
$$
At a minimizer put $v=\mathbb E_Q D$, $I=D_{\rm KL}(Q\|P\otimes P)$, $\delta=b-v$. Then
$$
 a(P)\le a_D,\qquad I\le\delta\le\min(b,L^2/4).
$$
For the first inequality, the matrix $Z=(e^{-D_{xy}})$ is positive semidefinite by expanding $e^{2\langle w_x,w_y\rangle}$ in tensor powers and scaling rows and columns. At a minimizing probability vector $p$ for $a_D$, every entry of $Zp$ is at least $e^{-a_D}$ by first variation. Cauchy–Schwarz against $p^{\otimes n}$ in the $Z^{\otimes n}$ form shows that the mean $e^{-D_{ij}}$ for two independent uniform type-class words is at least $e^{-na_D}$. A joint type $Q_n$ of two such words has probability $\exp[-nD_{\rm KL}(Q_n\|P_n\otimes P_n)+O(\ln(n+1))]$ by multinomial counting. Taking a convergent subsequence of the largest contributing joint types proves the inequality by continuity of entropy.

For the second inequality compare to $P\otimes P$. On the support of that product the minimizer is positive (mix toward the product at any zero, gaining a term of order $t\ln t$). First variation along $P\otimes P-Q$ gives
$$
 \delta=I+D_{\rm KL}(P\otimes P\|Q)\ge4\|Q-P\otimes P\|_{\rm TV}^2
$$
by Pinsker. Since $\delta\le L\|Q-P\otimes P\|_{\rm TV}$ the bounds follow.

On the entire type class set $X_{ij}=nb_n-D_{ij}$. This is a Gram matrix, twice the inner products of the concatenated $w$ vectors centered coordinatewise at $\sum_x P_n(x)w_x$. Choose $k$ the largest even integer at most $n\delta$ and form the entrywise polynomial
$$
 f_{ij}= e^{-nb_n}\frac{X_{ij}^{k}}{k!}\frac{1+X_{ij}}{1+nb_n}.
$$
It is positive semidefinite by Schur powers (power zero means the all-ones matrix). It is nonpositive for $D_{ij}\ge nb_n+1$ and at most $e^{-D_{ij}}$ elsewhere. For $X\ge0$ use the exponential series, and for $-1<X<0$ use $1+X\le e^X$ and $|X|^k/k!\le1$.

The list mean of $f$ over independent indices dominates the uniform type-class mean by averaging the list distribution over coordinate permutations and using convexity of the quadratic form. In the uniform mean discard the odd power, whose **mean** is nonnegative by positive semidefiniteness. In the remaining even power retain just a joint type tending to $Q$. Such types exist along the whole sequence. Couple $P$ to $P_n$ with mismatch tending to zero and apply that transition independently to both margins of $Q$. Round the resulting counts down and match the bounded integer row and column deficits arbitrarily. This preserves the desired margins and convergence.

On this joint type $X/n\to\delta$. If $\delta>0$, Stirling gives $\ln(X^k/k!)/n\to\delta$. If $\delta=0$ the power is zero and the same limit holds. The list mean is therefore at least $\exp[-n(b+I-\delta+o(1))]=\exp[-n(a(P)+o(1))]$. The diagonal contributes only
$$
 \exp[n(-R-b+\delta(1+\ln(b/\delta))+o(1))]
$$
with the whole $\delta$ term zero at $\delta=0$. Its exponent relative to the lower bound is $-R+I+\delta\ln(b/\delta)\le -R+T$, by monotonicity of $x(1+\ln(B/x))$ for $0<x\le B$. This explains the rate test. Consequently for every fixed $\eta>0$ and $R>T$,
$$
 \frac1M\sum_{i<j:\ D_{ij}\le n(B+\eta)} e^{-D_{ij}}\ge e^{n(R-a_D-o(1))}.
$$
If the claimed upper bound failed along a subsequence, keep a largest composition class, pass to converging types, and take $\eta$ small enough that the error exponent still strictly beats both $\kappa(B+\eta)$ and $a_D-R$. Claim 1 contradicts the last display. The lower bound was proved above.

For the critical-rate comparisons below I use the boundary where restricting the sphere-packing supremum to $0\le s\le1$ ceases to cost anything as $R$ increases. The objective at input law $p$ is $-\ln\operatorname{Tr}(\sum_x p_x\rho_x^{1/(1+s)})^{1+s}-sR$. This is Li–Yang (15)–(16) with $\alpha=1/(1+s)$. Once the two optima agree, larger rates can only disadvantage $s>1$ relative to every restricted choice.

**Claim 3, exact example.** Take four unit vectors in dimension four whose Gram matrix is circulant with first row $(1,c,b,c)$, $c=99/100$, $b=197/200$. Let $P_x$ be their ray projections and set
$$
 t=1/4,\quad f=1+3t^6,\qquad \rho_x=(P_x+t^6(I-P_x))/f .
$$
The eigenvalues of the uniform mean of the projections are
$p_j=(1+2c+b,1-b,1-2c+b,1-b)_j/4$, all positive. Each pair of projections can be interchanged by a reflection, so the Chernoff minimum occurs at $1/2$. None of the distinct pairs commute, since their ray overlaps lie strictly between zero and one.

For overlap $x=c,b$ the affinity and the cube of the Schatten norm in the second test are respectively
$$
 z(x)=1-(1-x^2)(1-t^3)^2/f,\qquad
 N(x)=\big((u-t^2)\sqrt{u+2t^2}+2t^6\big)/f,\quad
 u=x^2(1-t^2)^2+2t^2 .
$$
Indeed on the span of the rays the product of the two unnormalized sixth roots has squared singular values summing to $u$ by tracing the product of their squares. The singular values have product $t^2$ by determinants. On the complement both singular values are $t^2$. The checker verifies $N(x)^{20}<z(x)^{27}$.

Write $z=z(c)$, $w=z(b)$. Since $1>z>w>z^2$, the distance matrix with first row $(0,-\ln z,-\ln w,-\ln z)$ is negative definite on the zero-sum space (nonconstant eigenvalues $\ln w,\ln(w/z^2),\ln w$). Thus $-JDJ/2$ with $J$ the centering projection is a Gram matrix realizing the squared distances, by testing on coordinate differences. By cyclic averaging the uniform law maximizes the concave distance quadratic and minimizes the convex affinity quadratic. Hence
$$
 L=-\ln w,\qquad B=-(2\ln z+\ln w)/4,\qquad a=-\ln m,\quad m=(1+2z+w)/4 .
$$
Claim 2 applies since $T<0.0017\ln 2$ and $a-(13/20)B>0.0085\ln 2$.

At parameter $s=2$ the uniform-input sphere-packing objective is $-\ln M_3-2R$ with $M_3=\sum_j(p_j+(1-p_j)t^2)^3/f$, by diagonalizing the mean cube root. The checker gives $\ln(m/M_3)>0.0085\ln 2$. Thus this objective strictly beats $a-R$ on the interval. The restricted maximum for $0\le s\le1$ already attains the line at 1 and cannot exceed $E_+$ by Li–Yang (15). Indeed their average-error limsup bound transfers by taking a slightly higher rate, retaining the better half of the messages at cost at most a factor two in error, and letting the higher rate decrease to $R$ (each fixed objective is continuous in rate). This locates the interval strictly below critical.

**Claim 4, weak pure signals.** For any input law $p$ write $\omega=\sum p_x\rho_x$, $a_p=-\ln\operatorname{Tr}\omega^2$. The pure-state Gallager function $G_p(s)=-\ln\operatorname{Tr}\omega^{1+s}$ is concave by log-sum-exp. With $H$ the entropy in nats,
$$
 G_p'(1)=\tfrac12(a_p+H(\omega^2/\operatorname{Tr}\omega^2)).
$$
The largest eigenvalue of $\omega$ is at least its purity, hence at least $e^{-\ell}$. The normalized square has tail mass $O(\ell^2)$ and rank at most the alphabet size, proving the derivative upper bound $a/2+O(\ell^2\ln(1/\ell))$ uniformly. Above that rate no $s>1$ can improve the objective. For $R<a/2$, monotonicity of Schatten norms gives $G_p(s)\le (1+s)a_p/2$ for $s\le1$, so the restricted maximum is $a-R$. At a law maximizing $a_p$, the derivative at 1 exceeds $R$, giving a strict sphere-packing gap. These comparisons prove the critical-rate estimate.

Always $a=\Theta(\ell)$ by testing the worst pair equally and using $d\le\ell$. If $d$ is squared Euclidean, use $D=d$, $\gamma=1/2$. Otherwise take
$$
 D_{xy}=\frac{\ell}{1-e^{-\ell}}(1-z_{xy}),\qquad
 \gamma=\frac{1-e^{-\ell}}{2\ell}.
$$
Here $1-z_{xy}=\|\rho_x-\rho_y\|_2^2/2$. Also $d\le D\le d+O(\ell^2)$ entrywise by monotonicity of $(1-e^{-x})/x$ and Taylor expansion. Since $2\gamma D\le d$, both tests hold for small $\ell$. In either case $L=\ell$, $T=O(\ell^2\ln(1/\ell))$, $a\le a_D\le a+O(\ell^2)$ and $B=a_D+O(\ell^2)$ by expanding the exponential uniformly over laws. Thus $a-\kappa B=a/2+O(\ell^2)$ and is at most $a/2$ by Jensen and $\kappa\ge1/2$. Use Claim 2 on $T<R<a-\kappa B$. Dividing the two omitted lengths by the critical rate gives the stated fraction.

## Verification

Run `python3 attempts/cq-channel-low-rate-reliability/code/check_scheduled_cq.py` from the repository root. The [checker](code/check_scheduled_cq.py) uses integer square root rounded up and rational bounds for logarithms by the first 16 terms of the atanh series with a geometric tail. It certifies the scalar inequalities in Claim 3 only. The asymptotic arguments above are paper proofs awaiting independent review. The catalog has `lean_status: pending` and I found no paired Lean statement. No formal verification is claimed.

## Dead ends

The zero-rate identity is Dalai's Theorem 13. I tried to fill the entire remaining interval by controlling the pure-state Gram matrix using row sums. At distance $r$ its entries have magnitude $e^{-r/2}$, while the pair-energy count permits order $\epsilon e^r$ neighbors, leaving row sums of order $\epsilon e^{r/2}$. This loses control at the same threshold as the earlier binary proof. A classical prefix list and suffix decoder would require a justification for joint POVMs, as Dalai points out in Section IX. I obtained no such argument.

For general mixed outputs the Schatten test may fail. For distinct commuting full-support states the cube of the norm is exactly $z_{xy}$, so it gives only $\gamma=1/3$ at $D=d$. And below $T$ the diagonal estimate need not give an exponential saving. The unrestricted positive-rate function and the related quantum-capacity dispersion question remain open here.

## References

- [2026-12-12-codex-new-r1-h.md](2026-12-12-codex-new-r1-h.md), Claims 1 and 4 for the graph induction and puncturing comparison, and [2026-12-12-claude-opus-5-5-pure-state-window.md](2026-12-12-claude-opus-5-5-pure-state-window.md) for binary pure-state windows. I also read the polynomial argument in [2026-12-12-codex-serial-r1.md](../dmc-zero-rate-error-exponent/2026-12-12-codex-serial-r1.md). The centered polynomial here does not use its Krawtchouk estimate and need not match its binary endpoints.
- [Holevo, Reliability function of general classical-quantum channel](https://arxiv.org/pdf/quant-ph/9907087), v2, (7), (25). [Dalai, Lower bounds on the probability of error for classical and classical-quantum channels](https://arxiv.org/pdf/1201.5411), Theorem 13 (91) and Section IX. [Dalai, An Elias bound on the Bhattacharyya distance of codes](https://marco-dalai.unibs.it/pub/D_ISIT_2014.pdf), Euclidean minimum-distance comparison.
- [Li and Yang, Reliability function of classical-quantum channels](https://arxiv.org/pdf/2407.12403), Theorem 3, (14)–(16), and [Renes, Tight lower bound on the error exponent of classical-quantum channels](https://arxiv.org/pdf/2407.11118), abstract and introduction. Their matching result concerns high rates. Here the lower line already follows from Holevo, and the contribution is a converse where sphere packing can be strictly larger.
- Searches included “classical quantum channel straight line upper bound reliability function below critical rate”, “binary pure states channel reliability function below critical rate”, “nonbinary codes reliability function low rate distance distribution” and “Blahut nonnegative definite channels Dalai Elias bound distances”. I found minimum-distance bounds and high-rate results, but did not find this nonbinary short-pair argument or the mixed example. No priority claim.
