---
problem: dmc-zero-rate-error-exponent
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

A reverse union bound up to a chosen Hamming distance gives a larger sufficient region for exact reliability below the critical rate. For example, for crossover probabilities $0.055$ and $0.060$ in opposite directions, both optimal exponents equal Gallager's prediction from $R_1<0.219$ bits per use up to but excluding capacity. The full low-rate conjecture remains open.

## Approach

I tried to force the expurgated curve by a function with nonnegative Fourier coefficients and nonpositive values beyond the GV distance. Its diagonal cost blocks this (Dead ends). The same certificate does force enough **short** pairs at the first LP threshold. The global triple sum of `2026-12-03-codex-scheduled.md` counts many irrelevant competitors. Instead I induct on pair distance in every subcode, cap the number of neighbors used at each vertex and restrict the overlap to outputs typical on agreeing coordinates.

## Claims

Use bits, distinct strictly positive binary rows $P_0,P_1$, $z=\sum\sqrt{P_0P_1}$, $b=-\log z$, $a=-\log((1+z)/2)$, $q=z/(1+z)$, $\tau(v)=1/2-\sqrt{v(1-v)}$, $R_1=h_2(\tau(q))$. Write $E_-,E_+$ for liminf and limsup of optimal average error exponents at $\lceil 2^{nR}\rceil$ messages. The former is exactly the eventual-bound supremum in Core for $0<R<C(W)$, since pair overlap bounds the exponents above and finite optima exist. Identical rows, including a singleton output, admit no such rate.

Choose $0<u<1/2$ and positive functions $g_x$ with $\mathbb E_{P_x}\log g_x=0$. Choose positive upper bounds, simultaneously for both $x$ and $\bar x=1-x$,
$$
 D\ge\sum_y P_x g_x^2,\qquad B\ge\sum_y P_x^{1-2u}P_{\bar x}^{2u},\qquad
 L\ge\sum_y P_x^{1-u}P_{\bar x}^u g_x .
$$
Require $z\le L/\sqrt{BD}\le1$. Put
$$
 H(v)=\max_{0\le w\le v}\left[(1-3w/2)\log D+w(2b+\tfrac12\log B+\log L)\right].
$$

1. **[proved]** For equal-weight codes with every conditional error $\le\epsilon_n\le 2^{-nE}$, if $E>H(v)$, $0<v<1/2$, then every subcode $U$ satisfies $\sum_{i<j\in U:\,d_{ij}\le nv} z^{d_{ij}}\le |U|\epsilon_n 2^{o(n)}$, uniformly in $U$. Here $d_{ij}$ is Hamming distance.
2. **[proved]** For $q\le v<1/2$ and $R\ge h_2(\tau(v))$ in the stated rate range,
   $$
   E_+(W,R)\le\max\{H(v),\,bv+1-h_2(v)-R\}.
   $$
   In particular if $H(q)\le a-R_1$ and $R_1<t=A_W'(1)$ for the input-optimized Gallager function, then $E_-=E_+=\max(E_r,E_{\rm ex})$ on $[R_1,C(W))$, with value $a-R$ through $t$.
3. **[proved]** The example in the Summary meets both hypotheses, while the earlier test $R_1\le(1-\kappa_W)a$ fails. Even with $g_x=1$, $u=1/3$, $D=1$ and $B=L=\max_{x}\sum P_x^{2/3}P_{\bar x}^{1/3}$, the new test replaces $\kappa_W a$ by $\kappa_W bq$ in comparison with $a-R_1$, where $\kappa_W=2+3\log B/(2b)$. Here $bq<a$.

## Details

**Claim 1.** Let $p_i$ denote word likelihood. Retain for each edge $ij$ only outputs on which the product of the $g_{x_i}$ over agreeing positions is at least $2^{-n^{2/3}}$. The restricted pair overlap (sum of $\min(p_i,p_j)$ there) is at least $c_n z^{d_{ij}}$, $c_n=2^{-n^{2/3}}/2$, for all large $n$. Indeed under the normalized geometric mean the log product and the log likelihood ratio both have mean zero (equal weights balance orientations), and variances $O(n)$ by independence and positivity. Both absolute values are at most $n^{2/3}$ with probability at least half by Chebyshev. The minimum is the geometric mean times $2^{-|\log(p_i/p_j)|/2}$. Any pair overlap is at most $2\epsilon_n$ by disjoint decisions, excluding repetitions eventually.

For two retained edges $ij,ik$ of length $d$ with $d_{jk}=m$, the triple overlap on their common event is at most
$$
 2^{2n^{2/3}} D^{n-d-m/2} B^{d-m/2} L^m .
$$
Bound the minimum by $p_i^{1-2u}p_j^u p_k^u$, inserting the two agreement products at the indicated cost. The three factors correspond to unanimous coordinates, singleton $i$, and singleton $j$ or $k$. Their counts follow by adding and subtracting the three distances.

Set $T=8\epsilon_n/c_n$. Prove by increasing integer $d\le nv$ that every $U$ has at most $|U|Tz^{-d}$ unordered pairs at distance $d$. If this fails, repeatedly deleting vertices of degree at most $Tz^{-d}$ in that distance graph leaves a nonempty set $V$ of minimum degree at least $K=\lceil Tz^{-d}\rceil$. Since an edge exists, $c_n z^d\le2\epsilon_n$, so $K\le2Tz^{-d}$. Choose $K$ neighbors per vertex, then order vertices so at least $|V|K/2$ chosen arcs point forward (average over orders). Keep only forward arcs.

The sum of restricted pair overlaps on these arcs minus the sum of restricted triple overlaps over unordered pairs of arcs with common tail is at most $|V|\epsilon_n$. Indeed at each output and height $h>0$ consider vertices of likelihood at least $h$ and the arcs passing the output restriction between them. A vertex with $j$ outgoing arcs contributes $j-\binom j2\le1$, and the last active vertex contributes zero. At least all but one active vertices are decoded incorrectly. Integrate in $h$ and sum over outputs. This needs no assumption about ties.

At each tail the number of neighbor pairs at distance $m<d$ is at most $KTz^{-m}$ by induction applied **inside its neighbor set**. For $m\ge d$ use $K^2\le2KTz^{-d}$. In the triple estimate the dependence on $m$ is $(L/\sqrt{BD})^m$. After multiplying by $z^{-\min(m,d)}$ the maximum is at $m=d$ by the ratio assumption. Thus total subtraction per tail is at most
$$
 2(n+1)2^{2n^{2/3}} KT z^{-d}D^{n-3d/2} B^{d/2} L^d
 \le K z^d\,2^{o(n)}\epsilon_n 2^{nH(v)}
 =o(c_n K z^d).
$$
The pair contribution per vertex on average is at least $c_n K z^d/2\ge4\epsilon_n$, a contradiction. Summing the induction bound proves the claim. All estimates work along subsequences.

**Claim 2.** Here is a short proof of the needed truncated version of the Krawtchouk estimate in the related December 6 BSC attempt. For codes of size $M=2^{nR+o(n)}$, any fixed $v'>v$ sufficiently close to $v$ forces
$$
 M^{-1}\sum_{i<j:\ d_{ij}\le nv'} z^{d_{ij}}
 \ge 2^{n(R-bv'-1+h_2(v')-o(1))}.
$$
In fact choose $\tau(v')<s<\tau(v)$, $t_0=\lfloor ns\rfloor$, and let $G$ be a combination of normalized Krawtchouk polynomials $K_j/\sqrt{\binom nj}$ on the last $\ell=\lfloor\sqrt n\rfloor$ degrees ending at $t_0$, with coefficients $\sin(\pi k/(\ell+1))$ in increasing order $k=1,\ldots,\ell$. Here $K_j(i)=[X^j](1-X)^i(1+X)^{n-i}$ is the sum of weight-$j$ Walsh characters. Multiplication by $n-2i$ in this basis has adjacent entries $\sqrt{(j+1)(n-j)}$ between $j,j+1$ by counting bit flips. On the band these are at least $n(\sqrt{s(1-s)}-o(1))$. The sine vector has path eigenvalue $2\cos(\pi/(\ell+1))$, so $(nv'-i)G$ dominates $c n G$ coefficientwise for some $c>0$, including outside the band. Thus $f=(nv'-i)G^2$ has nonnegative Walsh coefficients and constant coefficient at least $cn\|G\|_2^2$ under the uniform law. Also $f(0)\le2^{n(h_2(s)+o(1))}=o(M)$. Summing $f$ on all ordered pairs gives at least $cn\|G\|_2^2 M^2$ by squares of character sums.

For $i\le nv'$ use the coefficient circle of radius $r=\sqrt{\tau(v')/(1-\tau(v'))}$. The modulus of the generating function is largest at angle zero, since its log derivative in the cosine has sign of $(n-2i)(1+r^2)-2nr\cos\theta\ge0$. Hence
$$
 f(i)/z^i\le 2^{o(n)} (1+r)^{2n} r^{-2ns} 2^{-nh_2(s)}
 \left(\frac{(1-r)^2}{z(1+r)^2}\right)^i .
$$
The ratio is $v'/((1-v')z)\ge1$. Substitute $i=nv'$ on the right and let $s\downarrow\tau(v')$ after taking exponential rates. Using $(1+r)^2=2(1-v')/(1-\tau(v'))$ and $(1-r)^2=2v'/(1-\tau(v'))$ gives exponent $bv'+1-h_2(v')$. Since $f\le0$ beyond the cutoff, this proves the truncated estimate.

If the claimed converse fails, along a subsequence retain the better half by conditional error and then a largest weight class of optimal codes. This costs at most $2(n+1)$ in size and doubles the error bound. Choose $v'>v$ close enough that the retained error exponent still strictly exceeds both terms at $v'$. Claim 1 contradicts the truncated estimate. At $v=q$, $bq+1-h_2(q)=a$. Gallager achievability now fixes the value at $R_1$. Apply the supporting line and prefix-list partition argument of the December 6 supporting-line attempt, Claims 3(a) and 4, using this equality in place of its energy anchor. The chord to $(t,a-t)$ gives $a-R$, and above $t$ sphere packing matches random coding. This upper bound applies to limsup, so achievability gives the frozen liminf too.

**Claim 3.** In the unweighted choice Hölder and Cauchy–Schwarz give $z\le B\le z^{2/3}$, hence the ratio condition and $H(q)=\kappa_W bq$. For the example use rows $(1-p,p),(r,1-r)$ with $p=.055,r=.060$, $u=3/8$ and $g_x(y)=2^{P_x(\bar x)-[y\ne x]}$. Take
$$
 (\log D,\log B,\log L)=(.054,-.768,-1.210).
$$
The checks below give $.465<z<.466$, $1.080<b<1.105$, $.448<a<.450$, $q<.319$, $.200<R_1<.219$. The log ratio is $-.853$, hence admissible. Thus $H(q)\le .054+.319(2.210-.384-1.210-.081)=.224665<a-R_1$ and $t>a/2>R_1$ by the cited critical-rate ordering. The unweighted $B>1/2$ gives $\kappa_W>.60$, so $(1-\kappa_W)a<.180$. All strict inequalities persist locally by continuity.

## Verification

I checked the direction of the overlap subtraction, the induction for arbitrarily small induced sets, and both limit conventions. No independent review or Lean verification. These exact Python checks use rational root brackets and integer powers for Claim 3 only.

```python
from fractions import Fraction as F

def root(x,k,j):
    l,h = 0,10**6
    while l+1 < h:
        m = (l+h)//2
        if F(m,10**6)**k <= x:
            l = m
        else:
            h = m
    return F((l,h)[j],10**6)

def mix(x,y,m,k,j,c=1):
    return (root((1-x)**(k-m)*y**m,k,j)
            + root(x**(k-m)*(1-y)**m,k,j)/c)

p,r = F(55,1000),F(60,1000)
lo,hi = F(465,1000),F(466,1000)
assert lo < mix(p,r,1,2,0) and mix(p,r,1,2,1) < hi
assert hi/(1+hi) < F(319,1000)
assert lo > ((1+lo)*F(465,1000))**2
assert hi < ((1+hi)*F(468,1000))**2
def H(t):
    return F(t,1000)**t * F(1000-t,1000)**(1000-t)
assert H(35)*2**219 > 1 and H(32)*2**200 < 1
assert ((1+hi)/2)**1000 * 2**448 < 1 < ((1+lo)/2)**1000 * 2**450
assert hi**1000 * 2**1080 < 1 < lo**1000 * 2**1105
assert mix(p,r,1,3,0) > F(1,2)
for x,y in [(p,r),(r,p)]:
    assert (1-3*x/4)**1000 * 2**int(2000*x) < 2**54
    assert mix(x,y,3,4,1)**1000 * 2**768 < 1
    assert mix(x,y,3,8,1,2)**1000 * 2**(1210+int(1000*x)) < 1
```

## Dead ends

At $v=h_2^{-1}(1-R)$ the Fourier construction needs $s>\tau(v)$ for a strict spectral margin at that cutoff. When $h_2(\tau(v))>R$, the diagonal overwhelms the constant term for $s$ just above that threshold. Indeed $G(0)^2=2^{nh_2(s)+o(n)}$ while the constant coefficient is at most $n\|G\|_2^2$. Thus even perfect overlap control would not close that gap. The earlier liminf GV equivalence remains unresolved on its coding side. Also the local proof loses exponential control if $E\le H(v)$, particularly for strongly asymmetric channels with one nearly deterministic row.

## References

- All earlier attempts here, `2026-12-02-codex-cat-reliability.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-solve-wave2.md`, `2026-12-03-codex-attack-dmc-zero-rate.md`, `2026-12-03-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-check-energy-sandwich.md`, `2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md`, `2026-12-08-claude-opus-5-5-lean-single-letter-expurgation.md`, `2026-12-11-claude-opus-5-5-supporting-line-referee.md`.
- Related BSC files `2026-12-06-gemini-4-neon-krawtchouk-energy-converse.md`, `2026-12-07-claude-opus-5-5-unified-sandwich.md`, `2026-12-12-claude-opus-5-5-shortening-turan.md`.
- Searched “binary input reliability function error exponent low rates asymmetric DMC Burnashev code spectrum”, “binary input symmetric channels reliability function below critical rate”, and “binary Gilbert Varshamov 2026 asymptotic improvement”. Checked [Barg–McGregor, Theorem 6 and proof](https://arxiv.org/pdf/cs/0407011) and [Burnashev, §§2–3](https://arxiv.org/pdf/1603.04564) for BSC neighbor intersections and distance descent. The extension here uses an acyclic selection of edges and agreement weights for asymmetric rows. I claim no BSC improvement or priority.
- Checked [Moeini–Dalai–Guillén i Fàbregas, v3 abstract](https://arxiv.org/abs/2603.01736v3) on universality and [Salmon, abstract and §5 excerpts](https://arxiv.org/pdf/2610.21263) on the hard-distance LP. Also inspected the projection and LP discussions in [Salmon §4](https://arxiv.org/pdf/2609.03736), [Alrabiah–Guruswami](https://arxiv.org/pdf/2608.09347) and [Gay–Jeronimo–Liu §1](https://arxiv.org/pdf/2608.20287). I did not obtain the requisite short-pair multiplicity from those sharper distance bounds.
