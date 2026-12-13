---
problem: heegard-berger-non-degraded
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For the fair BSC/BEC example I obtain an exact family beyond both individual Wyner–Ziv bounds. At $(p,e,D_1,D_2)=(.11,.45,.05,.05)$ I narrow the operational window to $0.28304369<R\le R_{\rm HB}<0.28485463$ bits, and show exactly where the two-decoder minimax converse stops.

## Approach

I tried to turn the two decoder views of a block code into one common description. The cost of keeping both views is the obstacle. Instead I optimize the Unal–Wagner minimax converse, retaining the original observations for distortion and coupling the channels only for the rate calculation. This differs from letting one decoder reconstruct with both observations.

## Claims

1. **[proved]** For finite alphabets the two-decoder minimax converse reduces to a compact optimization over decoder strategies. For the fair binary Hamming problem with $0<2p<e<1$ it equals the four-scalar minimum below.
2. **[proved]** Write $h$ for binary entropy, $t\star x=t+(1-2t)x$, $a(x)=h(p\star x)-h(x)$, $b(x)=e[1-h(x)]$, $c(x)=e[h((p/e)\star x)-h(x)]$. If $0<q<p$, $a(q)\ge b(q)$ and $K(q)=a(q)+(p-q)a'(q)\le c(p)$, then
   $$R(q,eq)=R_{\rm HB}(q,eq)=a(q).$$
   When $K(q)>0$ and $a(q)>b(q)$ this beats both individual lower bounds strictly, including at $(p,e,q)=(.11,.45,.04)$ and in a neighborhood.
3. **[proved]** At the Summary benchmark the minimax lower bound lies in $(.28304369,.28304370)$ and $R_{\rm HB}$ in $(.28485462,.28485463)$. Both have exact tangent formulas below. The operational lower bound improves the roughly $.26532$ individual bound in the related Gray–Wyner attempts.

## Details

**1. Strategy reduction.** Let $Z=(Y_1,Y_2)$ with any coupling preserving the two source-channel marginals. Minimize over kernels from $X$ to $(A,B)$ independent of $Z$ given $X$, where $A,B$ are maps from the respective side alphabets to reproduction alphabets meeting the distortions. Take the maximum of
$$L_1=I(X;A,B\mid Z)+I(Z;A\mid Y_1)
=I(X;A\mid Y_1)+I(X;B\mid A,Z)$$
and $L_2$ with roles reversed, then maximize the minimum over couplings. This is the two-user form of Unal–Wagner [UW, Thm. 5]. Absorb their common variable into each auxiliary, then replace each by its decoding map. The first expression decreases weakly in both orders by data processing. This bounds the alphabet sizes by $|\hat{\mathcal X}_k|^{|\mathcal Y_k|}$. Both expressions are convex in the kernel for fixed coupling by convexity of mutual information in a channel. The feasible kernel set is independent of the coupling, so compactness and continuity give extrema for feasible targets.

Directly, $nR\ge I(X^n;M\mid Y_1^n)=I(Z^n;M\mid Y_1^n)+I(X^n;M\mid Z^n)$. By independence and conditional subadditivity these terms dominate the sums of $I(Z_i;M,Y_1^{-i}\mid Y_{1i})$ and $I(X_i;M,Z^{-i}\mid Z_i)$ respectively, with $-i$ deleting coordinate $i$. Take the two decoding maps induced by the message and each side word off $i$. Both are functions of $(M,Z^{-i})$. Uniform independent time selection gives the claimed bound in both orders (include time before data processing). Compactness at fixed coupling handles limsup distortions.

For the binary case put $z=p/e$. Couple so that on reveals $Y_1=X$ and on erasures $Y_1$ is BSC$(z)$. This maximizes both lower expressions pointwise in the kernel. Indeed any other joint observation can simulate this one. On erasures its error probabilities $t_0,t_1$ given the two inputs are at most $z$. Flip output $j$ with probability $z-t_j(1-2z)/(1-t_0-t_1)$, in $[0,z]$, giving both errors $z$. On reveals use $X$. In the second expression for $L_1$, the refinement equals $I(X;B\mid A)-I(Z;B\mid A)$, proving the direction, likewise for $L_2$.

The value of this converse is the minimum of
$$J+\max\{w(a-c)(q),(b-c)(m)\},\qquad
J=w c(r)+(1-w)c(t),\quad m=wr+(1-w)t,$$
over $0\le w\le1,\ 0\le r\le q\le p,\ 0\le t\le1/2$ with
$wq+(1-w)p\le D_1,\ em\le D_2$.

To see this, fold each posterior probability $s$ to $\min(s,1-s)$. For any $T-X-Z$ with folded posterior $Q_T$, the conditional informations $I(X;T\mid Y_1),I(X;T\mid Y_2),I(X;T\mid Z)$ are the expectations of $a,b,c$ at $Q_T$. All three and $a-c,b-c$ are convex decreasing (weakly) on $[0,1/2]$. Indeed the differences are constants minus $I_s(X;Z\mid Y_k)$ as functions of prior $s$, hence convex by conditional entropy concavity and symmetric. The corresponding argument uses $H_s(X\mid Y)$ for the three costs.

Split on $Q_A\le p$ (mass $w$, mean $q$) versus its complement. Let $r,t$ be the respective conditional means of $Q_{AB}$. Posterior refinement gives $r\le q$ and $m\le E Q_B$. Bayes errors give the constraints. Jensen on $c(Q_{AB}),(a-c)(Q_A),(b-c)(Q_B)$ gives the formula as a lower bound, dropping the nonnegative inactive contribution to $a-c$. Empty groups have arbitrary admissible parameters. Conversely choose an independent flag of probability $w$. When active generate a BSC$(r)$ bit $B$ and degrade it to a BSC$(q)$ bit for $A$ by flipping with probability $(q-r)/(1-2r)$. Otherwise generate a BSC$(t)$ bit $B$ and set $A$ to the instruction to use $Y_1$. Decoder 2 uses $B$ only on erasures. This realizes both displayed costs with distortions $wq+(1-w)p,em$.

**2. Supporting inequality.** Choose $0<x<p\le y<1/2$, $s=-a'(x)$, $u=-c'(y)$, so $s\ge u\ge0$. Add $(s-u)D_1+uD_2/e$ to the first lower expression. In the active group the resulting cost is at least
$$(a-c)(q)+c(r)+(s-u)q+ur\ge a(x)+sx.$$
Use tangents at $x$ for both convex functions. The remainder is $(c'(x)+u)(r-q)\ge0$. The inactive group costs at least $c(y)+uy+(s-u)p$ by tangency. Set $x=q$ of Claim 2 and $y=p$. The condition on $K$ makes the active intercept smaller or equal. Subtracting the penalties gives $a(q)$, achieved by a common BSC$(q)$ bit. For strictness, time-share a BSC$(v)$ bit at decoder 1 with using $Y_1$ alone. At distortion $q$ the cost $(p-q)a(v)/(p-v)$ has positive derivative at $v=q$ when $K(q)>0$, so slightly smaller $v$ helps. Decoder 2 alone needs at most $b(q)$. The example has strict margins checked below. It is non-degraded since simulating a BSC from the BEC requires error at least $e/2$ under a fair input, and a full-support BSC cannot yield a nontrivial error-free reveal.

**3. Benchmark.** Put $d=.05$. For $f=c$ (minimax) or $f=a$ (HB), set
$$w=(p-d)/(p-x),\quad y=(d/e-wx)/(1-w),\quad
s=-a'(x),\quad u=-f'(y).$$
Choose a root of $a(x)-s(p-x)=f(y)+u(y-p)$ in the respective bracket in Verification. This equates the two intercepts. The exact value in each case is
$$w a(x)+(1-w)f(y).$$
For $f=c$, part 2 gives the lower bound. The scalar construction with $q=r=x,t=y$ attains it since the reverse order costs less than $.271$.

For $f=a$, use a common flagged BSC of crossover $x$ or $y$ with weights $w,1-w$. Its BEC cost is below $.278$. To rule out private improvements, write $Q$ for the folded common posterior, $P,T$ for the folded posteriors after the respective private refinements. Both conditional means given the common variable are at most $Q$ by concavity of folding. Keeping the BSC term of the maximum and adding the same penalties as above bounds the penalized HB cost below by
$$E[F(P)+b(T)-b(Q)+uT],\qquad F(v)=a(v)+(s-u)\min(v,p).$$
Let $C=a(x)+sx$. Tangency at $x,y$ gives $F(v)+uv\ge C$ on both branches. Let $k$ satisfy $-b'(k)=u$. Here $y<k<1/2$ since $-b'(y)>u$.

* For $Q\le k$, conditional Jensen and monotonicity of $b(v)+uv$ up to $k$ give a contribution at least $C-uQ+uQ$.
* For $Q>k$, the tangent to $a(v)+(s-u)p$ at $Q$ minorizes all of $F$. On $v<p$ it lies below the tangent at $y$ (compare at $y$ and use ordered slopes), which is $C-uv$. Its slope is nonpositive, so the conditional contribution is at least
  $$a(Q)+(s-u)p+b(k)-b(Q)+uk.$$
  On $[y,1/2]$, $a-b$ is increasing since it is symmetric about $1/2$ and has nonpositive second derivative there. Indeed $a''(v)/b''(v)=p(1-p)/(e(p\star v)(1-(p\star v)))<1$ there. Thus replacing $Q$ by $k$ gives at least $C$.

Subtracting the penalties proves the HB formula.

## Verification

First attempt here. The problem is open with `lean_status: pending`. No frozen statement exists for this problem. I used the written expected-distortion definition. The related Gray–Wyner statement has additional links. No formal verification or independent review.

Here is the complete Python 3 check. Each log uses range reduction to $[1,2]$ and the odd series for $\ln$ with tail bounded by $2(1/3)^{51}/(51(1-1/9))<10^{-24}$. Thus each base-two log error is below $10^{-22}$ and each tested difference errs by less than $10^{-18}$ (linear combinations with absolute coefficient sum below $10^4$). Opposite endpoint signs give existence by continuity. Across either bracket $w,y$ increase, $s,u$ decrease. The rate checks extend from the endpoints with error below $10^{-9}$ by differentiation, since $|w'|<10$, $|y'|<10$ and the cost slopes at arguments in $[.023,.34]$ have magnitude below 10, giving rate derivatives below 100. The two slope comparisons for $f=a$ hold throughout by monotonicity of $y$, using the right endpoint for $e h'(y)$ and the left for $u$ (their variations are below $10^{-8}$ by differentiation). The check uses no optimizer.

```python
from fractions import Fraction as F
p,e,d=map(F,(".11",".45",".05"))
z=p/e
def L(x):
    assert F(1,100)<x<100
    k=0
    while x<1: x*=2; k-=1
    while x>=2: x/=2; k+=1
    def g(t):
        v=(t-1)/(t+1)
        return 2*sum(v**i/i for i in range(1,50,2))
    return k+g(x)/g(F(2))
h=lambda x:-x*L(x)-(1-x)*L(1-x)
l=lambda x:L((1-x)/x)
a=lambda x:h(p+(1-2*p)*x)-h(x)
b=lambda x:e*(1-h(x))
c=lambda x:e*(h(z+(1-2*z)*x)-h(x))
S=lambda x,t:l(x)-(1-2*t)*l(t+(1-2*t)*x)
q=F(".04")
assert a(q)-b(q)>F(".004")
assert F(".16")<a(q)-(p-q)*S(q,p)<c(p)-F(".005")
for f,t,m,start,rate in [(c,z,e,".023529975902",".283043697"),
                          (a,p,1,".026376893693",".284854624")]:
    for i in (0,1):
        x=F(start)+F(i,10**12)
        w=(p-d)/(p-x)
        y=(d/e-w*x)/(1-w)
        s,u=S(x,p),m*S(y,t)
        assert F(".30")<y<F(".33") and s>3 and F(".35")<u<F(".45")
        assert (2*i-1)*(a(x)-s*(p-x)-f(y)-u*(y-p))>F(1,10**13)
        assert abs(w*a(x)+(1-w)*f(y)-F(rate))<F(1,10**9)
        assert w*b(x)+(1-w)*b(y)<F(".278")
        assert b(d/e)-c(d/e)+w*c(x)+(1-w)*c(y)<F(".271")
        if f==a:
            v=p+(1-2*p)*y
            assert e*l(y)>u+F(".04") and e*v*(1-v)>p*(1-p)+F(".005")
```

## Dead ends

Replacing both decoder views by their pair as a common description charges $I(X;B\mid A,Y_1)$ in the first ordering instead of $I(X;B\mid A,Z)$. The difference $I(Z;B\mid A,Y_1)$ can be positive. Even optimizing the coupling and both orders leaves a certified gap here. The gap alone gives no operational separation. I have neither a code beating HB nor a matching operational converse in general or at the benchmark.

## References

- No earlier files under this problem. Related files under `attempts/gray-wyner-lossy/` are `2026-12-03-codex-attack-gray-wyner.md` (decoder maps for the inner bound), `2026-12-06-claude-opus-5-5-hb-benchmark-window.md` (enhancement), `2026-12-08-claude-opus-5-5-hb-dual-certificate.md` (posterior dual), and `2026-12-12-claude-opus-5-5-two-letter-test.md` (tensorization test). Their binary decoder numbering is reversed.
- [UW] S. Unal and A. B. Wagner, [LP Bounds for Rate-Distortion with Variable Side Information](https://arxiv.org/pdf/1612.03459), Theorems 5–6 and discussion following (26). Their stronger LP is distinct. See also [Vector Gaussian Rate-Distortion with Variable Side Information](https://arxiv.org/pdf/1612.03455), Theorem 1, proof and ensuing discrete cardinality discussion.
- R. Timo, T. Chan and A. Grant, [Rate Distortion with Side-Information at Many Decoders](https://arxiv.org/pdf/0901.1705), Example 2 for two-user HB. R. Timo, T. Oechtering and M. Wigger, [Source Coding Problems with Conditionally Less Noisy Side Information](https://arxiv.org/pdf/1212.2396), Theorem 6 and Remark 2 require a deterministic demand for that converse.
- I searched “Heegard-Berger” with “non-degraded”, “less noisy”, “BSC BEC Hamming”, “minimax discrete alphabet cardinality” and “2025 2026 converse”. X. Li and C. T. Li, [New Second-Order Achievability Bounds](https://arxiv.org/pdf/2510.20241), §VIII treats absent side information. I did not find these scalar evaluations in the sources checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
