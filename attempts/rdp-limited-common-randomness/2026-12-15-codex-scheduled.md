---
problem: rdp-limited-common-randomness
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

We characterize the quadratic Gaussian rate–distortion–perception region when the decoder has a finite rate of private randomness. The scalar result is explicit for every communication, common-randomness, and decoder-randomness rate, and the vector result is a finite-dimensional allocation formula. A finite decoder seed imposes a positive minimum squared Wasserstein cost and also changes the distortion above that minimum.

## Approach

The unrestricted-decoder calculations in the 2026-12-12 attempts couple the reconstruction to a Gaussian reference with the same law as the source. Keep this coupling, but project the reference onto two nested sets of information: first the message and common seed, then those variables together with the private decoder seed. Only the second projection can contain a contribution from decoder randomness. For achievability, two fixed Gaussian codebooks control the two projections. The decoder samples only a uniform index into the second book.

## Claims

Use rates in bits per source vector. Let $X^n$ consist of $n$ independent copies of a Gaussian vector with covariance eigenvalues $\lambda_i>0$, $i=1,\ldots,d$. Use mean distortion $D_n=n^{-1}\mathbb E\|X^n-Y^n\|^2$ and perception $P_n=n^{-1}W_2^2(P_{X^n},P_{Y^n})$, with Euclidean squared costs. Achievability uses $\limsup D_n\le D$ and $\limsup P_n\le P$. The rates $R,R_c,R_d$ are nonnegative and finite. The encoder may use unrestricted private randomness. The common seed $K$ and decoder seed $J$ are independent uniform variables on sets of sizes $\lfloor 2^{nR_c}\rfloor$ and $\lfloor 2^{nR_d}\rfloor$, independent of the source and encoder randomness. The message $M$ takes at most $\lfloor 2^{nR}\rfloor$ values and $Y^n$ is a deterministic function of $(M,K,J)$. Write $S=R+R_c$ and $x_+=\max(x,0)$.

1. **[proved]** For nonnegative allocations $r_i,s_i,t_i$ with $\sum_i r_i\le R$, $\sum_i s_i\le S$, $\sum_i t_i\le R_d$, put
   $$
   \begin{aligned}
   a_i&=\sqrt{\lambda_i(1-2^{-2r_i})},&
   b_i&=\sqrt{\lambda_i(1-2^{-2s_i})},&
   c_i&=\sqrt{\lambda_i(2^{-2s_i}-2^{-2(s_i+t_i)})},\\
   F&=\sum_i(\lambda_i-a_i^2),&
   E&=\sum_i\lambda_i 2^{-2(s_i+t_i)},&
   G&=\sum_i(\lambda_i+a_i^2-2a_i b_i).
   \end{aligned}
   $$
   The minimum achievable distortion is
   $$
   \min_{\substack{(r,s,t)\ {\rm as\ above}\\ E\le P}}
   \big\{F+[\sqrt{G-E}-\sqrt{P-E}]_+^2\big\}.
   \tag{1}
   $$
   Here $G-E=\sum_i[(b_i-a_i)^2+c_i^2]$. The empty minimum is $+\infty$. The feasibility floor is the classical Gaussian distortion-rate function at total rate $S+R_d$, namely $\min\{\sum_i\lambda_i 2^{-2u_i}: u_i\ge0,\ \sum_i u_i\le S+R_d\}$.
2. **[proved]** In one dimension, with variance $\sigma^2$, set
   $$
   F=\sigma^2 2^{-2R},\qquad E=\sigma^2 2^{-2(R+R_c+R_d)},\qquad
   G=\sigma^2\left(2-2^{-2R}-2\sqrt{(1-2^{-2R})(1-2^{-2(R+R_c)})}\right).
   $$
   The region is feasible exactly when $P\ge E$. For feasible $P$ the optimal distortion is $F+[\sqrt{G-E}-\sqrt{P-E}]_+^2$. It equals the classical $F$ exactly when $P\ge G$. If $E\le P<G$, every finite $R_d$ costs strictly more distortion than unrestricted decoder randomness at the same $R,R_c,P$.

## Details

### Claim 1, converse

Center and rotate the Gaussian source and reproduction by the same isometry, so the source has independent coordinates. A singular Gaussian can be treated by projecting away the constant coordinates, which reduces both costs, and reinserting the constants at the decoder. Use $X_i,Y_i,Z_i$ for the length-$n$ blocks in coordinate $i$, and let $X,Y,Z$ denote the full blocks. Attach $Z\sim P_X$ using a kernel from $Y$ from an optimal quadratic coupling, so $n^{-1}\mathbb E\|Z-Y\|^2=P_n$. An optimal coupling exists for finite second moments. Let $L=(M,K)$ and retain the actual joint law of $(X,L,J,Y)$. Then $\mathbb E[X_i\mid L,J]=\mathbb E[X_i\mid L]$ by independence of $J$.

Define the allocations
$$
r_i=\frac{I(X_i;L)}n,\qquad
s_i=\frac{I(Z_i;L\mid Z_{<i})}n,\qquad
t_i=\frac{I(Z_i;J\mid L,Z_{<i})}n.
$$
The coordinates of $X$ are independent, so $\sum_i nr_i\le I(X;L)\le H(M\mid K)\le nR$. The chain rule gives $\sum_i ns_i=I(Z;L)\le nS$ and $\sum_i nt_i=I(Z;J\mid L)\le nR_d$. Independence of the coordinates of $Z$ gives
$$I(Z_i;L)\le ns_i,\qquad I(Z_i;L,J)\le n(s_i+t_i).$$
For example, the second right-hand side is $I(Z_i;L,J,Z_{<i})$. Conditioning the allocation on $Z_{<i}$ preserves the separate $R_d$ budget.

For a block $W\sim\mathcal N(0,\lambda I_n)$ and a finite observation $A$, Gaussian maximum entropy gives
$$
\frac1n\mathbb E\|W-\mathbb E[W\mid A]\|^2\ge \lambda\, 2^{-2I(W;A)/n}.
\tag{2}
$$
Indeed each positive-probability conditional law has a density and finite second moment. Bound its entropy by that of an isotropic Gaussian of the same trace variance per component, then apply concavity of the logarithm and subtract from $h(W)$. All projections below use finite observations.

For any random block $Q$ abbreviate its normalized $L^2$ norm by $\|Q\|_n=(\mathbb E\|Q\|^2/n)^{1/2}$. Write
$$
Y_i^0=\mathbb E[Y_i\mid L],\quad Y_i^1=Y_i-Y_i^0,\qquad
Z_i^0=\mathbb E[Z_i\mid L],\quad
Z_i^1=\mathbb E[Z_i\mid L,J]-Z_i^0 .
$$
These are orthogonal decompositions within the corresponding spaces. Let $T\in\mathbb R^{2d}$ have first and second groups of entries $\|Y_i^0\|_n,\|Y_i^1\|_n$, and let $A'$ have the corresponding entries $\|Z_i^0\|_n,\|Z_i^1\|_n$. Set $C=(a,0)$ and $v=\sum_i\|Z_i-\mathbb E[Z_i\mid L,J]\|_n^2$.

The cross term between $X_i$ and $Y_i$ uses only $\mathbb E[X_i\mid L]$ and $Y_i^0$. By (2), $\|\mathbb E[X_i\mid L]\|_n\le a_i$. Cauchy–Schwarz in this cross term gives $D_n\ge F+\|T-C\|^2$. Since $Y$ is $(L,J)$-measurable, the last reference residual is orthogonal to $Y$ and to $\mathbb E[Z\mid L,J]$. Reverse triangle inequalities on the two projected terms give $P_n\ge v+\|A'-T\|^2$. Also $v\ge E$ and $\|Z_i^0\|_n\le b_i$ by (2). In particular,
$$
\|A'-C\|^2=\sum_i\big(\lambda_i+a_i^2-2a_i\|Z_i^0\|_n\big)-v\ \ge\ G-v .
$$
If $P_n<G$ then $G> P_n\ge v\ge E$. The triangle inequality gives
$$
\|T-C\|\ge \sqrt{G-v}-\sqrt{P_n-v}\ge \sqrt{G-E}-\sqrt{P_n-E}.
$$
The last inequality follows by writing the difference as $(G-P_n)/(\sqrt{G-v}+\sqrt{P_n-v})$. If $P_n\ge G$, the bound $\|T-C\|\ge0$ suffices. Thus the bound in (1) holds at each blocklength, with $P_n$ in place of $P$. For an achievable pair take a convergent subsequence of the allocations in the compact rate simplex and of the bounded perceptions $P_n$, and use continuity of the objective on $P_n\ge E$. Increasing the perception budget can only decrease the objective. The same compactness gives a minimum whenever the feasible set is nonempty.

Finally, $u=s+t$ ranges over the full nonnegative simplex $\sum_i u_i\le S+R_d$. If $S+R_d>0$, split any such $u$ in the proportions $S:R_d$, and if the total is zero use $u=0$. This proves the stated floor once achievability is established.

### Claim 1, achievability

Fix feasible allocations. Let $U,V$ be independent standard Gaussian $d$-vectors. With independent Gaussian residuals $\xi,\zeta$ of coordinate variances $\lambda_i-a_i^2$ and $\lambda_i 2^{-2(s_i+t_i)}$, respectively, form
$$
X_i=a_i U_i+\xi_i,\quad Z_i=b_i U_i+c_i V_i+\zeta_i,\quad
Y_i=((1-\theta)b_i+\theta a_i)U_i+(1-\theta)c_i V_i.
\tag{3}
$$
These are single-vector variables. In particular, $X$ and $Z$ both have the source law $\mu$. Set $\theta=\min(1,\sqrt{P-E}/\sqrt{G-E})$ for $G>E$, and $\theta=1$ when $G=E$. By independence and the variance identities,
$$
\mathbb E\|X-Y\|^2=F+(1-\theta)^2(G-E),\qquad
\mathbb E\|Z-Y\|^2=E+\theta^2(G-E)\le P .
\tag{4}
$$
The second cost comes from a joint law with $Z\sim\mu$.

First use allocations with strict sum inequalities for every positive budget and fix $\theta\in[0,1]$. The relevant Gaussian information quantities are
$$
I(U;X)=\sum_i r_i,\qquad I(U;Z)=\sum_i s_i,\qquad I(V;cV+\zeta)=\sum_i t_i ,
$$
where $cV$ denotes coordinatewise scaling. The Gaussian entropy identities hold because both residual variances are strictly positive at finite rates. Use two independent random books, with i.i.d. standard Gaussian words $U^n(m,k)$ and $V^n(j)$, respectively. In the ideal distribution $Q$ the indices $M,K,J$ are independent uniform, and the selected words are passed through (3) independently across time. In the operational distribution $\Pi$, $X^n$ is the true source, $K,J$ are the prescribed seeds, and the encoder samples $M$ from $Q_{M\mid X^n,K}$. The decoder evaluates the formula for $Y^n$ in (3) on the two selected words. The residual $\zeta^n$ used for $Z^n$ is only a variable in the transport proof.

For clarity, the soft-covering bound used here is as follows. For $N$ i.i.d. words from a memoryless input and product channel $W^n$ with output marginal $\nu^n$, the expected total variation between the uniform output mixture and $\nu^n$ is at most
$$
\Pr\{\imath(U^n;T^n)>n\alpha\}+\tfrac12\sqrt{2^{n\alpha}/N},
\tag{5}
$$
where $\imath=\log_2 (dW^n(\cdot\mid U^n)/d\nu^n)(T^n)$ has the joint input–output law. To see this, truncate each output likelihood ratio at $2^{n\alpha}$ by discarding its larger values. The expected integral of the discarded mixture is the displayed probability, which also equals the integral of the bias of the mean truncated mixture. The centered truncated mixture contributes at most $\sqrt{2^{n\alpha}/N}$ to expected $L^1$: bound its pointwise variance using $f^2\le 2^{n\alpha}f$ for the truncated ratio $f$ and $\mathbb E f\le1$, then integrate the standard deviation against $\nu^n$. Take half the sum of the three contributions. The information density is a sum of integrable Gaussian information densities in our applications. The law of large numbers makes (5) vanish for $I<\alpha<\lim n^{-1}\log_2 N$.

Apply (5) to $U\to X$ within each $k$ and average over $k$. This gives $\mathbb E_{\rm books}\mathrm{TV}(Q_{X^n,K},\mu^n P_K)\to0$. For the reference, in the ideal law the selected $U^n$ and $V^n$ are independent for any fixed books, since their indices are independent. Apply (5) to the private book for $V\to cV+\zeta$. Convolution with the ideal law of $bU^n$ contracts TV, so one can replace $(cV^n+\zeta^n)$ by an independent Gaussian with the target residual variance in each coordinate. Now apply (5) to the full first book for $U\to Z$ with that Gaussian residual. The triangle inequality gives $\mathbb E_{\rm books}\mathrm{TV}(Q_{Z^n},\mu^n)\to0$. These arguments use the respective book rates $R,S,R_d$. For a zero budget the corresponding channel is independent of its input (for $R=0$ all $a_i=0$, for $S=0$ all $b_i=0$, and for $R_d=0$ all $c_i=0$). Its covering error is then zero with a single word.

Here are details for unbounded costs. Before defining $Q$ and the actual encoder, replace any word of norm greater than $\sqrt{2dn}$ by zero. The two expected ideal TV errors still vanish because the probability of clipping either selected word, averaged over the books and indices, tends to zero. The unclipped ideal costs $n^{-1}\|X^n-Y^n\|^2$ and $n^{-1}\|Z^n-Y^n\|^2$, averaged over books and all randomness, have the law of averages of i.i.d. squared costs from (3). Their mean absolute deviations from (4) tend to zero. Clipping changes these two costs only on the event that a selected word is clipped, and both clipped and unclipped costs have bounded second moments averaged over books. This follows from the bounded normalized fourth moments of Gaussian words and residuals, and clipping only reduces word norms. Cauchy–Schwarz controls the expected absolute cost change. Conditional Jensen then shows that the ideal expected costs for a fixed book converge to (4) in mean absolute deviation over the books. Select fixed books for which the sum of the two TV errors and two ideal cost deviations tends to zero.

Under $\Pi$ the conditional kernel from $(X^n,K)$ to $(M,J,Y^n)$ is the same as under $Q$. Consequently the joint TV error is bounded by the chosen input TV error. The operational and ideal normalized distortion expectations differ by $o(1)$: maximally couple their $(X^n,Y^n)$ pairs and use Cauchy–Schwarz on the exceptional event. Under either law their normalized squared costs have bounded second moment uniformly in the chosen clipped books. This uses the Gaussian source under $\Pi$, Gaussian residuals under $Q$, and the uniform bound on the normalized energy of the decoder output.

For perception use the ideal coupling of $(Z^n,Y^n)$, and join it by the $W_2$ triangle inequality to the target law $\mu^n$ and the actual output $\Pi_{Y^n}$. Each of the two TV errors incurs an $o(1)$ normalized root transport cost. In fact for marginal laws of $A,B$ on blocks, a maximal coupling gives
$$
n^{-1}W_2^2(P_A,P_B)\le
2\big((\mathbb E\|A\|^4/n^2)^{1/2}+(\mathbb E\|B\|^4/n^2)^{1/2}\big)
\sqrt{\mathrm{TV}(P_A,P_B)} .
$$
Here $\mu^n$, $Q_{Z^n}$, $Q_{Y^n}$, and $\Pi_{Y^n}$ have uniformly bounded normalized fourth moments. Thus $\limsup P_n$ is at most the second cost of (4).

For a boundary allocation keep the original $\theta$ and multiply all allocations by $1-\varepsilon$, where $0<\varepsilon<1$. This supplies strictness at positive budgets and preserves zero budgets. The two limiting costs above converge to (4) as $\varepsilon\downarrow0$. A diagonal sequence (increasing the minimum blocklength for each successive $\varepsilon$) gives the claimed $\limsup$ bounds at the original fixed rates. This covers $P=E$ without requiring that the reduced allocations meet the exact boundary budget. The offline choice of deterministic books consumes no rate or operational randomness.

### Claim 2

In the scalar converse take the upper bounds $r=R,s=S,t=R_d$ directly. They give the requisite moment inequalities (2) because $I(X;L)\le nR$, $I(Z;L)\le nS$, and $I(Z;L,J)\le n(S+R_d)$ at blocklength $n$. The proof after (2) uses only these moment bounds, and so it applies to these saturated allocations even when the actual information is strictly smaller. Achievability uses the same allocations. Since $E\le G$, the formula gives $F$ exactly when $P\ge G$. If $E\le P<G$, rationalizing the two square-root differences shows that
$$
\frac{G-P}{\sqrt{G-E}+\sqrt{P-E}} >
\frac{G-P}{\sqrt G+\sqrt P}.
$$
The expression on the right gives the distortion penalty before squaring in the unrestricted Gaussian solution.

For $R_c=0$, $G=F$. For example, at variance one, $R=R_d=1$, $R_c=0$, $P=1/8$, the formula gives $1/2-\sqrt{3}/8$. A deterministic decoder is infeasible at this $P$. The unrestricted decoder gives $1/4+(1/2-\sqrt{1/8})^2$.

## Verification

The catalog entry has `lean_status: pending` and no frozen Lean statement. This attempt gives a mathematical proof of the Gaussian squared-Wasserstein target. The claims are pending independent review.

The algebra gives Qu et al.'s scalar formula when $R_d\to\infty$ at fixed $P>0$ and Wang et al.'s vector expression when the residual floor is removed. At $P=0$, finite total rate is infeasible, even with the allowed vanishing slack. At $R_d=0$, $c=0$ and the scalar formula gives Claim 3 of `2026-12-12-claude-opus-5-5-deterministic-decoder.md`, including its feasibility threshold. At $R=R_c=0$ the result is $\sigma^2+[\sqrt{\sigma^2-E}-\sqrt{P-E}]_+^2$ for $P\ge E$, with only the private book used. At all rates zero it gives distortion $\sigma^2$ for $P\ge\sigma^2$, attained by the constant reconstruction at the mean.


The following standard-library check evaluates (3)–(4) and the scalar example. It checks floating-point algebra for 3,000 allocations. The converse and asymptotic coding argument are analytical.

```python
import math
import random

rng = random.Random(1215)
for dimension in (1, 2, 5):
    for _ in range(1000):
        variances = [rng.uniform(0.1, 10) for _ in range(dimension)]
        r, s, t = [[rng.uniform(0, 4) for _ in variances] for _ in range(3)]
        a = [math.sqrt(v * (1 - 2**(-2*x))) for v, x in zip(variances, r)]
        b = [math.sqrt(v * (1 - 2**(-2*x))) for v, x in zip(variances, s)]
        c = [math.sqrt(v * (2**(-2*x) - 2**(-2*(x+y))))
             for v, x, y in zip(variances, s, t)]
        f = sum(v - x*x for v, x in zip(variances, a))
        e = sum(v * 2**(-2*(x+y)) for v, x, y in zip(variances, s, t))
        g = sum(v + x*x - 2*x*y for v, x, y in zip(variances, a, b))
        length = sum((x-y)**2 + z*z for x, y, z in zip(a, b, c))
        assert math.isclose(length, g-e, abs_tol=1e-12)
        p = e + rng.uniform(0, 2) * length
        theta = min(1, math.sqrt((p-e)/length)) if length else 1
        b_y = [(1-theta)*y + theta*x for x, y in zip(a, b)]
        c_y = [(1-theta)*z for z in c]
        d = sum(v + x*x + y*y - 2*w*x
                for v, x, y, w in zip(variances, b_y, c_y, a))
        cost = e + sum((x-y)**2 + (z-w)**2
                       for x, y, z, w in zip(b, b_y, c, c_y))
        assert cost <= p + 1e-11
        assert math.isclose(d, f + max(0, math.sqrt(length)-math.sqrt(p-e))**2,
                            abs_tol=1e-11)
assert math.isclose(0.25 + (math.sqrt(3/16)-0.25)**2, 0.5-math.sqrt(3)/8)
print("3,000 allocation checks and scalar example passed")
```

## Dead ends

Merging the private decoder seed into the common label and retaining only the information bound $R+R_c+R_d$ on the reference gives the feasibility floor. It loses a separate bound on $\|\mathbb E[Z_i\mid M,K]\|_n$, which is what controls the cross term with the source estimator. For vectors, subtracting the unconditional coordinate mutual informations $I(Z_i;L,J)-I(Z_i;L)$ need not give a sum bounded by $H(J)$. For example, take two independent fair bits $Z_1,Z_2$, $L=Z_1\oplus Z_2$ and $J=Z_1$. Each difference is one bit, while $H(J)=1$. The allocations conditioned on earlier reference coordinates avoid this problem.

This attempt does not settle other divergences, nonquadratic distortion, or general discrete sources with rate-limited decoder sampling.

## References

- Prior attempts read: `2026-12-12-codex-new-r1-a.md` (Gaussian allocation with unrestricted decoder randomness), `2026-12-12-claude-opus-5-5-deterministic-decoder.md` (zero decoder randomness and the intermediate-rate question), and `2026-12-12-gemini-b1.md` (unrestricted Gaussian result and clipping argument).
- X. Qu, J. Chen, L. Yu and X. Xu, “Rate-Distortion-Perception Theory for the Quadratic Wasserstein Space,” *IEEE Trans. Inf. Theory*, 71(11), 8247–8261, 2025. Read the [open author version, Secs. II-A and III, Theorems 1–3](https://arxiv.org/html/2504.17236v1). Its stochastic decoder has unrestricted private randomness.
- Y. Hamdi, A. B. Wagner and D. Gündüz, [“The Rate-Distortion-Perception Trade-off: The Role of Private Randomness,” Secs. III–IV](https://arxiv.org/html/2404.01111). Uses a finite uniform decoder seed in the fixed-length model, under total-variation realism. It treats the finite-rate private seed differently from the unrestricted case for continuous sources.
- W. Wang et al., [“Rate-Distortion-Perception Tradeoff for Vector Gaussian Sources with Limited Common Randomness,” Prop. 1 and Thm. 1](https://arxiv.org/html/2611.04693v1). Its allocation has no decoder seed rate budget.
- E. C. Song, P. Cuff and H. V. Poor, [“The Likelihood Encoder for Lossy Compression,” Sec. II](https://arxiv.org/abs/1408.4522), *IEEE Trans. Inf. Theory*, 62(4), 1836–1849, 2016.
- Search through 2026-12-15 combined “rate distortion perception,” “Gaussian,” and “Wasserstein” with “finite decoder randomness,” “private randomness rate,” and “random bits.” Also checked the recent Gaussian structured coding manuscripts by [Cai, Chen and Khisti](https://arxiv.org/html/2612.11482v1) and [Tian](https://arxiv.org/html/2612.11440v1), and the [Gaussian comparison in Zou, Hussein and Chen](https://arxiv.org/html/2612.16018v1). The structured schemes use continuous decoder noise. The finite-rate result here adds the feasibility floor and the matching distortion penalty with $R_d$ charged explicitly. No earlier formula under that constraint was located in the sources checked.
