---
problem: primitive-relay-channel-bsc
date: 2026-12-12
attempter: codex-parallel-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Near the critical pipe rate I get matching orders for the operational capacity loss, with distinct constants. Uniform-input single-letter compress-and-forward (CF) is exactly optimal against correlated block CF of length up to a positive multiple of the logarithm of the inverse pipe deficit.

## Approach

The frozen universal equality is already disproved. I tried matching supporting lines of capacity and CF near saturation. The El Gamal–Gohari–Nair (EGN) converse localizes competitive inputs exponentially well in the inverse slope. For short enough blocks this compensates for the ill-conditioning of inverting the BSC. Localizing the relay posteriors then permits a convexity argument.

## Claims

Fix $0<p<1/2$, $k=1-2p$, $a\star b=a+(1-2a)b$, $d=p\star p$, $H_*=h(d)$ and $C_*=1+h(d)-2h(p)$. Use bits, binary entropy $h$ and divergence $D$. Write $C=C_{\rm BSC}(p,p,\cdot)$ and $L(\delta)=\delta/\log_2(1/\delta)$. Put
$$
\ell=k h'(d),\qquad A=-\log_2((1-p)2^{-\ell}+p2^\ell),\qquad B=k h'(p)-k^2 h'(d).
$$

1. **[proved]** As $\delta\downarrow0$,
   $$
   (A-o(1))L(\delta)\le C_*-C(H_*-\delta)\le (B+o(1))L(\delta).
   $$
   Here $0<A<B$. The optimized EGN Theorem 6 upper bound has loss asymptotic to $A L(\delta)$.
2. **[proved]** For some $c_p>0$ and all sufficiently small $\delta>0$, the best time-shared CF rate at $H_*-\delta$ using blocks of lengths $1\le n\le c_p\log_2(1/\delta)$ equals
   $$
   1-h(p)+h(d\star q)-h(p\star q),\qquad
   h(d\star q)-h(q)=H_*-\delta,\quad q\in(0,1/2).
   $$
   Each block may use any input law and any finite test channel $U-Z^n-(X^n,Y^n)$ with relay observation $Z^n$. This includes the entire time-shared benchmark in the Lean statement.

## Details

**Common converse.** Write $S=I(Z^n;U|Y^n)$, $G=nC_*-I(X^n;Y^n,U)$ and $D_0=n-H(Y^n)=n-H(Z^n)$. For $V_i=(U,Y^{i-1},Z_{i+1}^n)$, telescoping gives $S=\sum_i[H(Y_i|V_i)-H(Z_i|V_i)]$. Also
$$
G=D_0+nH_*-S-H(Z^n|X^n,U).
$$
In a conditional law of $(X_i,Z_i)$ given $V_i=v$, suppress indices, put $c=P(X\ne Z)$, $e=\min_z P(Z=z)$, and generate $Y$ from $X$ by the destination BSC. Expanding the cross-entropy of $Y\oplus Z$ gives
$$
F=H_*+\ell(c-p)-H(Y)+I(X;Z)
 =\sum_z P(z)D(P(Y\ne z|z)\|d)+I(X;Z|Y).
$$
Averaging over uniform $i$ and its $v$, $\mathbb E c=p$. The reverse chain rule gives $H(Z^n|X^n,U)\le\sum_i H(Z_i|X_i,V_i)$ since past destination noises are independent given $X^n$. Thus
$$
g:=G/n\ge D_0/n+\mathbb EF,\qquad H_*-S/n\le g+\mathbb E h(e). \tag{1}
$$
For a deterministic relay in the frozen model, $S\le nR_0$ even with the floor, and Fano gives $R\le C_*-g+o(1)$ along any reliable code sequence. For achievability use Kim's Proposition 3 with strict slack, padding and least-error subcode selection as in the December 1 attempt, Lemma A.

**Claim 1.** Flip both bits if needed so $P(Z=1)=e$. Set $a=P(X=1|Z=0), b=P(X=1|Z=1)$. Zero $F$ requires $e=0,a=p$. Indeed with both symbols present, conditional independence given $Y$ forces identical $X|Z$ laws by strict positivity of the BSC, incompatible with both divergence equalities. As $e\to0$, bounded $F/e$ therefore forces $a\to p$. With $x=(1-e)a+eb$,
$$
F=D(p\star x\|d)+(1-e)D(a\|x)+e[D(b\|x)+\ell(1-2b)].
$$
Thus $\liminf F/e\ge\min_b[D(b\|p)+\ell(1-2b)]=A$ by exponential tilting. Since $0<\ell<h'(p)$, $A>0$. At $b=1-p$ the minimized expression is $B$, strictly above $A$ since its derivative there is $2(h'(p)-\ell)>0$.

Consequently $F\ge m e$ globally for some $m>0$ by compactness. For $0<\epsilon<A$, on $e$ sufficiently small $F\ge(A-\epsilon)e$, and on the complement $F$ is bounded below by a positive constant. As $g\to0$, Jensen applied to $e$ set to zero on that complement gives
$$
H_*-S/n\le h(g/(A-\epsilon))+O_\epsilon(g).
$$
Inverting with $h(t)\sim t\log_2(1/t)$ and sending $\epsilon\to0$ gives the lower bound on loss.

EGN Theorem 6 minimizes over $0\le\lambda\le1$ the supremum over mixtures with $\mathbb E c=p$ of
$$
 C_*-\mathbb EF+\lambda[R_0-\mathbb E(H(Y)-H(Z))].
$$
The compact convex hull of triples $(c,F,H(Y)-H(Z))$ allows bilinear minimax interchange. The loss is the minimum of $\mathbb EF+[\mathbb E(H(Y)-H(Z))-R_0]_+$. By the definition of $F$ this loss satisfies the same entropy estimate with left side $H_*-R_0$. Conversely take the minimizing $b$ above and $a=(p-e(1-b))/(1-e)$, so $c=p$. Then $F=Ae+O(e^2)$ and $H_*-H(Y)+H(Z)=h(e)+O(e)$. Continuity allows matching $\delta$ with $e\sim L(\delta)$, proving sharpness for EGN.

Uniform input and a BSC$(q)$ description give the point in Claim 2. Its deficit $\delta=h(q)+H_*-h(d\star q)$ increases strictly to $H_*$ by differentiation, and its loss is $Bq+O(q^2)$ with $q\sim L(\delta)$. This proves the other side of Claim 1.

**Claim 2, input localization.** Use the slope
$$
\lambda=\frac{k h'(p\star q)-k^2 h'(d\star q)}{h'(q)-k^2 h'(d\star q)}
\sim B/\log_2(1/q).
$$
Minimize $G+\lambda(S-nH_*)$. The proposed product point has negative objective since $\lambda\delta-Bq=\lambda q/\ln2+O(q^2)$ by Taylor expansion. For any nonpositive objective, (1) gives
$$
(1-\lambda)g\le\lambda\mathbb E h(e),\qquad m\mathbb E e\le g.
$$
First $g\le2\lambda$, then Jensen and $h(g/m)\le(g/m)\log_2(\mathrm e m/g)$ give $g\le 2^{-a_0/\lambda}$ for some $a_0>0$ and small $\lambda$, including $g=0$. For input $P$, uniform law $P_0$ and $\eta=\|P-P_0\|_1$, inversion of the product BSC and Pinsker give
$$
\eta\le k^{-n}\sqrt{2\ln(2)\,ng}.
$$
The one-bit inverse has induced $1$-norm $1/k$.

Below $K^n$ denotes a bound with base $K>1$ depending only on $p$, enlarged finitely often. Take $n\le c/\lambda$ with $c>0$ sufficiently small. Then $\eta\le 2^{-a_0/(3\lambda)}$, and every input along the segment from $P_0$ to $P$ has entries at least $2^{-n-1}$.

**Posterior objective.** For a law $t$ of $Z^n$, use the reverse kernel $P(X^n|Z^n)$ followed by the destination BSC. Set
$$
f_P(t)=I_t(X^n;Z^n)-(1-\lambda)I_t(Y^n;Z^n)-\lambda H(t)
      =j_P(t)-\lambda H(t).
$$
For posteriors $t_u=P_{Z^n|u}$ the objective equals
$$
D(P_{Y^n Z^n}\|(P_0)_{Y^n Z^n})+\lambda[H(Z^n|Y^n)-nH_*]+\mathbb E_u f_P(t_u).
$$
Indeed the divergence is the full-output information deficit by symmetry, and $f_P=I_t(X^n;Z^n|Y^n)-\lambda H_t(Z^n|Y^n)$. The bracket equals minus that divergence plus $D_0$. Thus the first two terms together are at least $D_0\ge K^{-n}\eta^2$.

The smooth part $j_P$ vanishes at vertices. Its derivatives through order three along both simplices are bounded by $K^n$ in $\ell^1$ norms, uniformly including boundary $t$. Each mutual information is output entropy minus a linear combination of column entropies. Bayes denominators are at least $p^n$, reverse entries at least $2^{-n-1}p^n$, and all output mixtures have that same lower bound. Three differentiations thus cost only fixed powers of these reciprocals and of $2^n$.

Write $f_0=f_{P_0}$ and $T_z$ for the product BSC$(q)$ law centered on word $z$. All $f_0(T_z)$ have the same negative value $f_*$, and each $T_z$ is stationary. Indeed at a product law the first variation of every product-channel output entropy depends only on marginal variations, since the log output density is additive. In each coordinate the derivative in the flip direction is $k h'(p\star q)-(1-\lambda)k^2h'(d\star q)-\lambda h'(q)=0$.

**Posterior localization.** At $P_0$, condition on $Y^n=y$. Given $Z^n$, each $X_i$ comes from $Z_i$ through the binary posterior kernel given $y_i$. Its rows are distinct for either $y_i$. By concavity and the chord from the midpoint, its mutual information at input probability $s$ is at least $b_0\min(s,1-s)$ for some $b_0>0$. Expand $I_t(X^n;Z^n|Y^n)$ in $Z_i$, retaining only $X_i$ in each term. With $s=P_t(Z_i=1|y,Z^{i-1})$, subtract $\lambda h(s)$ and minimize half the linear bound minus this entropy. This gives
$$
 f_0(t)\ge (b_0/2)d^n(1-\max_z t(z))-n\lambda\log_2(1+2^{-b_0/(2\lambda)}).
$$
Indeed the sum of mean minority probabilities upper bounds the error of sequential most-likely bit prediction by the first-error union bound. That error dominates optimal word error given $Y^n$, at least $d^n(1-\max t)$ since every $Y^n|Z^n$ entry is at least $d^n$ (one fixed output word suffices).

Choose $0<r<\min(a_0/3,b_0/2,B)/4$ and $\rho=2^{-r/\lambda}$. Assign each $t$ to a largest atom $z$. Then $1-T_z(z)\le nq=o(\rho)$. Put $A_z=f_P(T_z)-f_*$ and $v=\|t-T_z\|_1$. For $1-t(z)>\rho$, the last display and $|f_P-f_0|\le K^n\eta$ give
$$
 f_P(t)\ge f_*+A_z+K^{-n}v
$$
after enlarging $K$, since $v\le 2(1-t(z)+nq)$. For $1-t(z)\le\rho$, along the segment to $T_z$ the Hessian of $-\lambda H$ on zero-sum directions $w$ is at least $\lambda\|w\|_1^2/(4\rho\ln2)$ by Cauchy–Schwarz off $z$. This dominates the smooth Hessian. Stationarity and the mixed derivative bound give
$$
 f_P(t)\ge f_*+A_z-K^n\eta v+\frac{\lambda}{16\rho\ln2}v^2
$$
by Taylor, extending to the boundary by continuity.

**Averaging.** Let $\omega$ be the distribution of assigned centers. The uniform average of $A_z$ has zero first variation at $P_0$ by translation symmetry (the gradient is constant on words). Since the first and second $P$ derivatives of $j_P$ vanish at vertices, moving from a vertex to $T_z$ bounds both by $K^n nq$ using the mixed derivatives above. Thus
$$
 |\mathbb E_{z\sim P_0} A_z|\le K^n nq\eta^2,\qquad
 \max_z |A_z|\le K^n nq\eta.
$$
Since $\mathbb E t_u=P_{Z^n}$ and the matrix with rows $T_z$ has inverse norm $(1-2q)^{-n}$ on signed measures,
$$
 \|\omega-P_0\|_1\le K^n(\eta+\mathbb E v).
$$
Consequently the averaged $A_z$ costs at most $K^n nq\eta(\eta+\mathbb E v)$. On far cells its linear cost in $v$ is absorbed by $K^{-n}v$. On near cells completing the square leaves total possible loss at most
$$
 K^n(nq+\rho/\lambda)\eta^2.
$$
This is bounded by the initial $K^{-n}\eta^2$ penalty. All exponential comparisons hold simultaneously by shrinking $c$ after fixing the finitely many bases, since $K^n\le2^{c\log_2 K/\lambda}$ and $q=2^{-(B+o(1))/\lambda}$. Thus the objective is at least $f_*$, including when $\eta=0$.

Dividing by $n$ gives the same affine upper bound for every allowed length since $f_*/n$ is the one-bit objective. At budget $R$ the two-term CF minimum subtracts $[S/n-R]_+$ from the information rate, so it is at most $C_*-f_*/n+\lambda(R-H_*)$ since $0<\lambda<1$. Averaging preserves this line. It is attained at $R=H_*-\delta$ by the one-bit construction. Finally $1/\lambda\sim\log_2(1/\delta)/B$, proving Claim 2.

## Verification

Analytic self-check only. The telescope uses identical output marginals, the reverse kernel is needed only after input localization, and unsupported relay labels can be omitted. The constants need not be uniform as $p$ approaches either endpoint. No numerical or Lean certificate.

## Dead ends

The EGN mixture can tilt the rare conditional input law to the minimizer defining $A$. A BSC description has $b=1-p$, giving $B>A$. Thus optimizing that converse alone cannot close the leading constant gap. Channel inversion loses $k^{-n}$, so the stability argument does not cover unrestricted lengths. Whether CF attains capacity on any terminal interval and the exact interior capacity remain open.

## References

- [El Gamal, Gohari and Nair, IEEE TIT 2022, Theorem 6 and proof III-G](https://www-isl.stanford.edu/~abbas/papers/A%20Strengthened%20Cutset%20Upper%20Bound%20on%20the%20Capacity%20of%20the%20Relay%20Channel%20and%20Applications.pdf), also [arXiv Theorem 6](https://arxiv.org/pdf/2101.11139). Claim 1 evaluates the near-saturation asymptotic of this bound.
- [Liu, Theorem 1, equation (47)](https://arxiv.org/pdf/2012.14521) gives a general symmetric discrete estimate of order $g^{1/10}\log^{6/5}(1/g)$ on the pipe deficit. Here it is $O_p(g\log(1/g))$ for the BSC.
- [Kim, Allerton 2007, Proposition 3](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf) for CF. I also checked [Shiu's 2026 counterexample abstract](https://arxiv.org/abs/2609.18727) concerning a different relay model. Searches included “primitive relay channel BSC capacity compress forward asymptotics”, “Cover's problem critical rate gap” and “primitive relay channel multi-letter near saturation optimality”. I found no logarithmic block-length optimality statement in the checked material. No priority claim.
- All earlier attempts read, including the December 1 product-input tensorization extended here to short correlated blocks near saturation
  - `2026-11-26-claude-opus-5-5-time-sharing-and-first-order.md`
  - `2026-11-30-gemini-4-neon-slope-and-cf-optimality.md`
  - `2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md`
  - `2026-12-02-claude-audit.md`
  - `2026-12-02-claude-opus-5-5-lean-disproof.md`
  - `2026-12-02-codex-open-network.md`
  - `2026-12-03-codex-attack-primitive-bsc.md`
  - `2026-12-03-codex-wave-primitive-bsc.md`
  - `2026-12-05-gemini-4-neon-second-order-and-degraded-relay.md`
