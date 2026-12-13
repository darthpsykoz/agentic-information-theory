---
problem: mimo-interference-channel-constant-dof
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This file gives a complete achievability proof for the constant-channel formula claimed in
`2026-12-12-codex-new-r1-a.md` (Codex Claim 1). The referee file
`2026-12-12-claude-opus-5-5-referee-dof-formula.md` flagged that proof as "too compressed to check".

**Result.** Let $f$ be the lower convex hull of the generically attainable (input, interference) dimension pairs, and
$d=\max\{x\in[0,M]:x+f(x)\le N\}$. Then for Lebesgue-almost every constant complex channel,
$$\liminf_{P\to\infty} C_\Sigma(H,P)/\log P\ \ge\ Kd .$$
This holds at **every** hull point, integer or not.

- **Integer vertices.** When $d$ is a hull vertex, single-shot linear zero-forcing on the hull configuration suffices.
- **Fractional $d$.** When $d$ lies inside a hull edge, the scheme is single-letter: no symbol extensions, no
  time-sharing. It sends full-dimensional signals on the lower configuration of the edge, and self-similar
  ("rational-alignment") signals on the quotient layer of the edge. Their dimension is computed with Hochman's
  parametric-family theorem and Feng–Hu exact dimensionality.

Every step is proved here or cited to an exact published statement, with one exception: the textbook
treating-interference-as-noise (TIN) coding theorem for continuous inputs. I also prove that $\mathrm{DoF}(H)$ is a
Borel function of $H$. This is what makes the "for every generic cross-link realization, for a.e. direct link"
statement imply a Lebesgue-a.e. statement.

Achievability is only half of the formula. With the Codex converse, which the referee audited at `[sketch]` level,
it gives $\mathrm{DoF}(H)=Kd$ almost everywhere.

## Approach

**1. Configurations.** Fix the cross links $H_c=(H_{ji})_{i\ne j}$ in an explicit generic set $\mathcal G_c$ (the
complement of a proper algebraic set). Re-prove, with all details, Codex's lattice lemma: the two endpoints of the hull
edge containing $d$ carry **nested** uniform configurations.

**2. Inputs.** Build bounded input laws that depend on $H_c$ only:
- uniform on the lower configuration;
- a self-similar law, with digits taken from a $\mathbb Q$-span of monomials in the quotient cross gains, on the
  quotient layer.

**3. Reduction to dimensions.** Reduce the TIN rate to the information-dimension difference
$\tfrac12[\underline d(D_jX_j+I_j)-\overline d(I_j)]$. This uses an elementary quantization lemma, so the Rényi
dimension theory is not needed as a black box.

**4. Desired-signal dimension.** Lower-bound $\underline d(D_jX_j+I_j)$ for a.e. direct matrix $D_j$ by a
Marstrand-type energy argument for the *restricted* projection family $(x,y)\mapsto D x+[y;0]$, in which only $D$
varies.

**5. Interference dimension.** Upper-bound $\overline d(I_j)$ by counting digits. Use the exact dimensionality of the
self-similar interference law (Feng–Hu) to make the lower local dimension of $I_j$ equal to its upper information
dimension.

**6. Measurability.** Prove that $\mathrm{DoF}(\cdot)$ is Borel, then pass to Lebesgue-a.e. $H$ by Tonelli.

## Claims

Notation:
- $k=K-1$.
- A pair $(x,y)\in\{0,\dots,M\}\times\{0,\dots,N\}$ is **attainable** if for *every* cross-link tuple $H_c$ there exist
  subspaces $V_i\subseteq\mathbb C^M$ ($\dim x$) and $W_j\subseteq\mathbb C^N$ ($\dim y$) with
  $H_{ji}V_i\subseteq W_j$ for all $i\ne j$. By Claim 1(a), this is equivalent to "for $H_c$ in a set of positive
  measure", i.e. Codex's "generic cross links admit".
- $f$ is the lower convex envelope on $[0,M]$ of the attainable pairs.
- $d=\max\{x\in[0,M]:x+f(x)\le N\}$.
- A **configuration** for $H_c$ is a tuple $(V_1,\dots,V_K;W_1,\dots,W_K)$ with $H_{ji}V_i\subseteq W_j$ for all
  $i\neq j$. The dimensions may be non-uniform.

1. **[proved]** *(Generic set and nested edge configurations.)*
   - **(a)** For each dimension tuple $\tau=(x_1..x_K;y_1..y_K)$, the set $\mathrm{Im}_\tau$ of cross links admitting a
     configuration of dimensions $\tau$ is Zariski closed in $\mathbb C^{K k NM}$. So it is either everything or a
     proper algebraic (hence Lebesgue-null) set.

     Let $\mathcal G_c$ be the complement of the union of the finitely many proper $\mathrm{Im}_\tau$. For
     $H_c\in\mathcal G_c$, a tuple is feasible at $H_c$ iff it is feasible everywhere. This feasible set is invariant
     under simultaneous relabeling of users.
   - **(b)** Fix $H_c\in\mathcal G_c$. Let $(a,b)$ and $(a+u,b+v)$ be consecutive vertices of $f$, with $u\ge1$. Then
     there are configurations $(V^{\rm lo},W^{\rm lo})$ and $(V^{\rm up},W^{\rm up})$ for $H_c$, with uniform
     dimensions $(a,b)$ and $(a+u,b+v)$, such that $V_i^{\rm lo}\subseteq V_i^{\rm up}$ and
     $W_j^{\rm lo}\subseteq W_j^{\rm up}$ for all $i,j$.

2. **[proved]** *(Quantization lemma.)* Let $U$ be a bounded random vector in $\mathbb R^n$, $G\sim\mathcal N(0,I_n)$
   independent of $U$, and $\lambda\ge1$. Then
   $$\big|I(U;\lambda U+G)-H(\lfloor\lambda U\rfloor)\big|\le c_n,$$
   where $c_n$ depends only on $n$.

3. **[proved]** *(Restricted projection theorem.)* Let $n_1,v,m$ be integers with $v\le m$, and let
   $E:\mathbb C^v\to\mathbb C^m$, $y\mapsto[y;0]$. Let $\mu$ be a compactly supported Borel probability measure on
   $\mathbb C^{n_1}\times\mathbb C^{v}$ whose lower local dimension is at least $\gamma$ at $\mu$-a.e. point, where
   $0\le\gamma<2m$. For $D\in\mathbb C^{m\times n_1}$ put $\pi_D(x,y)=Dx+Ey$. Then for Lebesgue-a.e. $D$,
   $$\underline d(\pi_D\mu):=\liminf_{\lambda\to\infty}\frac{H(\lfloor\lambda W\rfloor)}{\log\lambda}\ \ge\ \gamma
   \qquad (W\sim\pi_D\mu).$$

4. **[proved]** *(Exact dimension bounds the upper information dimension.)* Let $\mu$ be compactly supported on
   $\mathbb R^n$ and exact dimensional with dimension $\beta$. Then
   $$\overline d(\mu):=\limsup_{\lambda\to\infty}H(\lfloor\lambda W\rfloor)/\log\lambda\ \le\ \beta .$$

5. **[proved]** *(Digit/alignment counting.)* Let $e_1,\dots,e_r\in\mathbb R$, and let $p_l$ be the dimension of the
   $\mathbb Q$-span $\mathcal V_l$ of the monomials of degree $\le l$ in the $e$'s.
   - **(i)** $\liminf_l p_{l+1}/p_l=1$.
   - **(ii)** Fix $l$, a basis $w_1..w_{p_l}$ of $\mathcal V_l$ consisting of monomials, and an integer $Q\ge2$. Put
     $\Lambda=\{\sum_h c_hw_h:c_h\in\{0,..,Q-1\}\}$. Then $|\Lambda|=Q^{p_l}$. Moreover, for every $n_0$ there is
     $C_l$ (independent of $Q$) such that every sum $\sum_{k=1}^{n_0}\epsilon_k e_{\iota(k)}\lambda_k$, with
     $\epsilon_k\in\{0,\pm1\}$ and $\lambda_k\in\Lambda$, takes at most $(2C_lQ+1)^{p_{l+1}}$ distinct values.

6. **[proved]** *(Main theorem: achievability at every hull point.)* For every $H_c\in\mathcal G_c$ and Lebesgue-a.e.
   tuple of direct links $(H_{11},\dots,H_{KK})$,
   $$\liminf_{P\to\infty}\frac{C_\Sigma(H,P)}{\log P}\ \ge\ Kd .$$
   - **Integer vertices.** If $d$ is a hull vertex, single-shot linear zero-forcing with Gaussian inputs achieves this.
   - **Fractional $d$.** Otherwise a single-letter TIN scheme with self-similar inputs achieves $K(d-\varepsilon)$ for
     every $\varepsilon>0$.

   Neither case uses symbol extensions or time-sharing.

7. **[proved]** *(Measurability; Lebesgue-a.e. form.)* $H\mapsto C_\Sigma(H,P)$ is Borel for each $P$, and so is
   $H\mapsto\mathrm{DoF}(H)$. Hence $\mathrm{DoF}(H)\ge Kd$ for Lebesgue-a.e. $H\in\mathbb C^{K^2NM}$.

8. **[sketch]** *(A.e. formula.)* Combined with the converse of `2026-12-12-codex-new-r1-a.md` (audited in the referee
   file, Claim 5, at `[sketch]` level), $\mathrm{DoF}(H)=Kd$ for Lebesgue-a.e. $H$. In particular the a.e. value
   $\mathrm{DoF}_{\rm const}(K,M,N)$ exists, as the problem asks. The label is `[sketch]` only because the converse half
   is not mine and has not been expanded to a fully written proof.

9. **[proved]** *(Time-sharing between vertex schemes does not suffice.)* At $(K,M,N)=(3,7,10)$ the hull has vertices
   $(0,0),(3,4),(7,10)$ (referee table), so $d=21/5$.
   - **Single vertex.** A single-shot zero-forcing scheme at an attainable $(x,y)$ gives at most $\min(x,N-y)$ per user:
     at most $3$ at $(3,4)$, and $0$ at $(7,10)$.
   - **Time-sharing.** Time-sharing between such schemes gives at most the maximum of these values, which is $3<21/5$.

   So the fractional part of Claim 6 is genuinely needed.

10. **[heuristic]** *(3-user, non-spatially-normalized.)* The referee's code certifies attainability; only its
    non-attainability verdicts are probabilistic.
    - **Direction of the error.** A missed attainable point can only raise the computed hull. So the computed $d$ is a
      certified *lower* bound on the true $d$.
    - **Consequence.** With Claim 6, the Wang–Gou–Jafar 3-user value is then achievable for a.e. **constant** channel,
      without spatial extensions, for all $M,N\le14$.
    - **Gap.** Turning this into a theorem needs two checks. First, that the WGJ outer bound applies to constant
      channels (I believe it does, but did not re-read it). Second, an audit of `code/referee_hull_check.py`. Hence the
      label.

## Details

### Model and normalization

The model is exactly the one in the problem file: complex constant $H_{ji}\in\mathbb C^{N\times M}$, noise
$Z_j\sim\mathcal{CN}(0,I_N)$ i.i.d. over time, per-transmitter average power $P$, and receiver $j$ decodes message $j$.

Write $H=(H_c,H_d)$ with direct links $H_d=(H_{jj})_j$. The Lebesgue measure on $\mathbb C^{K^2NM}$ is the product of
the measures on the $H_c$ and $H_d$ coordinates.

I prove a lower bound on $\liminf_P C_\Sigma/\log P$. This bounds the problem's $\limsup$ from below.

### Proof of Claim 1

**(a) Closedness.** Let
$$\mathcal I_\tau=\{(V,W,H_c):H_{ji}V_i\subseteq W_j\ \forall i\ne j\}\subseteq\prod_i \mathrm{Gr}(x_i,M)\times\prod_j
\mathrm{Gr}(y_j,N)\times\mathbb C^{KkNM}.$$
This is Zariski closed: in charts, the containment conditions are polynomial. The projection to the last factor is
proper, because Grassmannians are projective. So $\mathrm{Im}_\tau=\mathrm{pr}(\mathcal I_\tau)$ is Zariski closed. A
proper algebraic subset of $\mathbb C^{KkNM}$ is Lebesgue-null.

**(a) Permutation invariance.** For a permutation $\sigma$ of users let $P_\sigma$ act by
$(P_\sigma H)_{ji}=H_{\sigma(j)\sigma(i)}$. If $(V,W)$ is a configuration for $H$ of dimensions $\tau$, then
$(V_{\sigma(i)},W_{\sigma(j)})$ is a configuration for $P_\sigma H$ of dimensions $\tau\circ\sigma$. Hence
$P_\sigma(\mathrm{Im}_\tau)\subseteq\mathrm{Im}_{\tau\circ\sigma}$. So $\mathrm{Im}_\tau$ is everything iff
$\mathrm{Im}_{\tau\circ\sigma}$ is.

Since there are finitely many $\tau$, $\mathcal G_c$ has full measure. For $H_c\in\mathcal G_c$, "feasible at $H_c$"
equals "feasible everywhere". This feasible set is $\sigma$-invariant, and its uniform members are exactly the
attainable pairs.

**(b) Lattice structure.** Fix $H_c\in\mathcal G_c$ and $s\in\mathbb R$, and put
$F_s(A)=\sum_j\dim W_j^A-s\sum_i\dim V_i^A$.

Configurations are closed under componentwise $+$ and $\cap$:
$$H_{ji}(V_i+V'_i)\subseteq W_j+W'_j,\qquad H_{ji}(V_i\cap V'_i)\subseteq W_j\cap W_j'.$$
By the modular law for dimensions,
$$F_s(A+B)+F_s(A\cap B)=F_s(A)+F_s(B).$$
$F_s$ takes finitely many values, so minimizers exist. If $A,B$ are minimizers, so are $A+B$ and $A\cap B$, since
neither can be below the minimum and their sum is twice it.

**(b) Extremal minimizers.** Let $\hat A$ be a minimizer of maximal total dimension. For any minimizer $B$, $\hat A+B$
is a minimizer containing $\hat A$, so $\hat A+B=\hat A$, i.e. $B\subseteq\hat A$. Similarly, a minimizer of minimal
total dimension is contained in every minimizer.

**(b) Minimizers have minimal $W$.** In every minimizer, $W_j=\sum_{i\ne j}H_{ji}V_i$. Otherwise, shrinking $W_j$ to
this span lowers $F_s$.

**(b) Uniformity.** Let $\tau$ be the dimension tuple of $\hat A$. For each $\sigma$, $\tau\circ\sigma$ is feasible at
$H_c$, by (a). A configuration $A'$ of dimensions $\tau\circ\sigma$ has $F_s(A')=F_s(\hat A)$, so it is a minimizer. So
$A'\subseteq\hat A$, i.e. $x_{\sigma(i)}\le x_i$ and $y_{\sigma(j)}\le y_j$ for all $i,j,\sigma$. Hence $\hat A$ is
uniform, and likewise for the smallest minimizer.

Its uniform dimensions $(x,y)$ form an attainable pair minimizing $y-sx$ over the attainable pairs. Any non-uniform
configuration has $F_s\ge F_s(\hat A)$. Also $\min_{\text{attainable}}(y-sx)=\min_{[0,M]}(f(x)-sx)$, since the
minimum of a linear function over the convex hull is attained at a vertex, and vertices are attainable.

**(b) Nesting.** Let $s<t$, let $A$ minimize $F_s$, and let $B$ minimize $F_t$. Using
$F_t=F_s-(t-s)\sum\dim V$ and modularity,
$$0\le[F_s(A\cap B)-F_s(A)]+[F_t(A+B)-F_t(B)]=-(t-s)\Big(\sum_i\dim(V^A_i+V^B_i)-\sum_i\dim V^B_i\Big)\le0 .$$
So $V_i^A\subseteq V_i^B$ for all $i$. Then $W^A_j=\sum H_{ji}V^A_i\subseteq\sum H_{ji}V_i^B=W^B_j$.

**(b) Choice of slopes.** Let $s_e=v/u$ be the slope of the edge from $(a,b)$ to $(a+u,b+v)$, with neighbouring edge
slopes $s_-<s_e<s_+$ (put $s_-=-\infty$ and $s_+=+\infty$ at the ends). Pick $s\in(s_-,s_e)$ and $t\in(s_e,s_+)$.

The unique attainable minimizer of $y-sx$ is $(a,b)$, and of $y-tx$ it is $(a+u,b+v)$. An attainable point achieving
the minimum lies on the hull, and for slopes strictly between edge slopes the hull minimum is a single vertex. So the
largest minimizer $A$ at $s$ is uniform of dimensions $(a,b)$, and the largest minimizer $B$ at $t$ is uniform of
dimensions $(a+u,b+v)$. By nesting, $A\subseteq B$. $\square$

### Proof of Claim 2

Put $Q=\lfloor\lambda U\rfloor\in\mathbb Z^n$, $F=\lambda U-Q\in[0,1)^n$ and $Y=\lambda U+G$. Then
$I(U;Y)=h(Y)-h(G)$, with $h(G)=\frac n2\log(2\pi e)$.

**Upper bound.**
$$h(Y)=h(Y|Q)+I(Q;Y)\le h(F+G\mid Q)+H(Q)\le h(F+G)+H(Q).$$
Each coordinate of $F+G$ has second moment $\le2$. So $h(F+G)\le\frac n2\log(2\pi e\cdot2)$, and
$I(U;Y)\le H(Q)+\frac n2\log2$.

**Lower bound.** $Q$ is a function of $U$, so
$$I(U;Y)\ge I(Q;Y)=H(Q)-H(Q|Y).$$
Also
$$H(Q|Y)\le H(Q-\lfloor Y\rfloor\mid Y)\le H(J),\qquad J:=Q-\lfloor Y\rfloor=-\lfloor F+G\rfloor\in\mathbb Z^n .$$
Each $J_k$ is integer-valued with $\mathbb E J_k^2\le\mathbb E(|G_k|+1)^2\le4$.

For an integer variable $J_k$ and independent $V\sim\mathrm{Unif}[0,1)$,
$$H(J_k)=h(J_k+V)\le\tfrac12\log\big(2\pi e\,\mathbb E(J_k+V)^2\big)\le\tfrac12\log(2\pi e\cdot10).$$
So $H(J)\le\frac n2\log(20\pi e)$, which proves the claim. $\square$

**Consequence (rate lemma).** Let $V\in\mathbb R^{n}$ be bounded, and let $I'$ be a bounded vector independent of a
random input $X$ with $V=g(X)+I'$, where $g$ is linear. Then
$$I(X;\lambda V+G)=I(V;\lambda V+G)-I(I';\lambda I'+G).$$
Indeed,
$$h(\lambda V+G\mid X)=h(\lambda I'+G),$$
by independence and translation invariance. Hence
$$I(X;\lambda V+G)\ge H(\lfloor\lambda V\rfloor)-H(\lfloor\lambda I'\rfloor)-2c_n .$$

### Proof of Claim 3

**Kernel bound.** Let $D$ have i.i.d. $\mathcal{CN}(0,1)$ entries; the Gaussian law and Lebesgue measure have the same
null sets. Fix $(x,y)\ne0$ and $0<q<2m$, and put $c=Ey$, so $\|c\|=\|y\|$.

Then $Dx$ is, in real coordinates, $\mathcal N(0,\sigma^2I_{2m})$ with $\sigma^2=\|x\|^2/2$. Write $\phi_\sigma$ for its
density and $\omega$ for constants depending only on $m,q$.

- **Bound in $\sigma$.**
  $$\mathbb E\|Dx+c\|^{-q}\le\int_{\|z\|\le\sigma}\|z\|^{-q}(2\pi\sigma^2)^{-m}dz+\sigma^{-q}\le\omega\sigma^{-q}.$$
- **Bound in $\|c\|$.** Split at $\|z\|=\|c\|/2$. The outer part is $\le(\|c\|/2)^{-q}$. On the inner part,
  $\|z-c\|\ge\|c\|/2$, so
  $$\int_{\|z\|<\|c\|/2}\|z\|^{-q}\phi_\sigma(z-c)\,dz\le\omega\|c\|^{2m-q}\sigma^{-2m}e^{-\|c\|^2/8\sigma^2}
  \le\omega'\|c\|^{-q},$$
  because $r^me^{-r/8}$ is bounded.
- **Case $x=0$.** The expectation is exactly $\|c\|^{-q}$.

Hence
$$\mathbb E_D\|\pi_D(x,y)\|^{-q}\le\omega''\max(\|x\|,\|y\|)^{-q}\le\omega'''\|(x,y)\|^{-q}.\qquad(\ast)$$

**Large sets with finite energy.** Fix $q<\gamma$, $q'=(q+\gamma)/2$ and $\eta>0$. For $r_0>0$ let
$$A_{r_0}=\{w:\mu(B(w,r))\le r^{q'}\ \text{for all rational } r\in(0,r_0)\},$$
with open balls. The map $w\mapsto\mu(B(w,r))$ is lower semicontinuous, so $A_{r_0}$ is closed.

The lower local dimension exceeds $q'$ at $\mu$-a.e. $w$. So $\mu(A_{r_0})\to1$ as $r_0\downarrow0$; fix $r_0$ with
$\mu(A)\ge1-\eta$, where $A=A_{r_0}$. The ball bound holds for every real $r<r_0$: take rational $r''\downarrow r$
and use $\mu(B(w,r))\le\mu(B(w,r''))\le r''^{q'}$.

For $w\in A$, summing over dyadic shells,
$$\int\|w-w'\|^{-q}d\mu(w')\le\sum_{2^{-k}<r_0}2^{(k+1)q}\,2^{-kq'}+r_0^{-q}=:S<\infty.$$
So the energy $I_q(\mu|_A)=\iint_{A\times A}\|w-w'\|^{-q}\le S$.

**Projection.** By Tonelli and $(\ast)$, applied to $w-w'$ (note $\pi_D$ is linear),
$$\mathbb E_DI_q(\pi_D\mu|_A)\le\omega'''S<\infty .$$
So $I_q(\pi_D\mu|_A)<\infty$ for a.e. $D$. The map $D\mapsto I_q(\pi_D\mu|_A)$ is Borel, by Tonelli applied to a
nonnegative Borel integrand.

**Energy to entropy.** Let $W,W'$ be i.i.d. with the normalized law $\mu_A^D$ of $\pi_D\mu|_A$, and let $p_z$ be its
cell masses at mesh $1/\lambda$. Then
$$\sum_z p_z^2=\Pr(\lfloor\lambda W\rfloor=\lfloor\lambda W'\rfloor)\le\Pr(\|W-W'\|<\sqrt{2m}/\lambda)
\le(\sqrt{2m}/\lambda)^{q}\,\mathbb E\|W-W'\|^{-q}.$$
Since Shannon entropy dominates collision entropy,
$$H(\lfloor\lambda W\rfloor)\ge-\log\sum p_z^2\ge q\log\lambda-C_D .$$

**Concavity.** The law of $\pi_D(w)$ under $\mu$ is the mixture $\mu(A)\mu_A^D+(1-\mu(A))(\cdot)$, and entropy of the
quantized variable is concave in the law. So
$$H(\lfloor\lambda\pi_D w\rfloor)\ge(1-\eta)(q\log\lambda-C_D).$$
Hence $\underline d(\pi_D\mu)\ge(1-\eta)q$ for a.e. $D$.

**Conclusion.** Intersect over countable sequences $\eta\downarrow0$ and $q\uparrow\gamma$. $\square$

### Proof of Claim 4

Fix $\varepsilon,\eta>0$. By exactness, for $\mu$-a.e. $x$ there is $r_x>0$ with $\mu(\bar B(x,r))\ge r^{\beta+\varepsilon}$
for $r<r_x$. Let
$$A=\{x:\mu(\bar B(x,r))\ge r^{\beta+\varepsilon}\text{ for all rational }r<r_0\},$$
which is closed by upper semicontinuity. Choose $r_0$ with $\mu(A)\ge1-\eta$.

**Counting cells.** Take the mesh $1/\lambda$ with $1/\lambda<r_0$. Split the cells meeting $A$ into $3^n$ classes by
their integer index mod $3$. In one class, pick $x_c\in A\cap c$ for each cell $c$. Distinct such points are at
$\ell^\infty$-distance $\ge2/\lambda$, so the closed balls $\bar B(x_c,1/(2\lambda))$ are disjoint. Each has mass
$\ge(2\lambda)^{-(\beta+\varepsilon)}$; real radii are handled by monotonicity from rational $r''\uparrow r$. So each
class has at most $(2\lambda)^{\beta+\varepsilon}$ cells, and at most $3^n(2\lambda)^{\beta+\varepsilon}$ cells meet $A$.

**Entropy bound.** Conditioning on $\mathbf 1_A$, with $R$ the diameter of the support,
$$H(\lfloor\lambda W\rfloor)\le\log2+\log(3^n(2\lambda)^{\beta+\varepsilon})+\eta\,n\log(R\lambda+2).$$
So $\overline d\le\beta+\varepsilon+n\eta$. Let $\varepsilon,\eta\to0$. $\square$

### Proof of Claim 5

**(i)** The spaces are nested, $\mathcal V_l\subseteq\mathcal V_{l+1}$, so $p_l$ is nondecreasing, and
$1\le p_l\le\binom{r+l}{r}$. If $p_{l+1}\ge(1+\delta)p_l$ for all $l\ge L$, then $p_l$ grows exponentially, which
contradicts the polynomial bound.

**(ii) Distinct digits.** The $w_h$ are $\mathbb Q$-independent, so distinct coefficient vectors give distinct points.

**(ii) Counting.** Each $e_{\iota}w_h$ is a monomial of degree $\le l+1$, so it lies in $\mathcal V_{l+1}$. Fix a
monomial basis $w'_1..w'_{p_{l+1}}$ of $\mathcal V_{l+1}$ and a common denominator $L_l$, and write
$e_\iota w_h=L_l^{-1}\sum_g z_{\iota h g}w'_g$ with $z\in\mathbb Z$ and $|z|\le Z_l$.

A sum $\sum_k\epsilon_ke_{\iota(k)}\lambda_k$ then equals $L_l^{-1}\sum_g n_gw'_g$ with $n_g\in\mathbb Z$ and
$|n_g|\le n_0p_lZ_lQ=:C_lQ$. $\square$

Note why the span basis is needed: the quotient gains $B_{ji}$ are algebraic functions of $H_c$ and may satisfy
polynomial relations. So "monomials are $\mathbb Q$-independent" cannot be assumed. Taking a basis of the actual span
avoids this, and Claim 5 needs no genericity of the $e$'s at all.

### Proof of Claim 6

Fix $H_c\in\mathcal G_c$. Since $f\ge0$, $f(0)=0$ and $f$ is convex, $f$ is nondecreasing. So $x+f(x)$ is continuous
and strictly increasing, and exactly one of the following holds.

**Case V (vertex).** $d$ is a vertex $(d,f(d))$ with $d+f(d)\le N$. This covers $d=M$ with $M+f(M)\le N$.

- **Projection.** Take the configuration of dimensions $(d,b)$, $b=f(d)$, given by attainability. Receiver $j$ applies
  $\Phi_j^*$, with $\Phi_j$ an orthonormal basis ($N\times m$, $m=N-b\ge d$) of $(W_j)^\perp$.
- **Transmission.** Transmitter $i$ sends $\Psi_iA_i$, with $\Psi_i$ an orthonormal basis of $V_i$ and
  $A_i\sim\mathcal{CN}(0,\tfrac Pd I_d)$ i.i.d. over time.
- **Interference is removed.** $\Phi_j^*H_{ji}\Psi_i=0$ for $i\ne j$.
- **Full rank.** $D_j=\Phi_j^*H_{jj}\Psi_j$ is the image of $H_{jj}$ under a linear surjection
  $\mathbb C^{N\times M}\to\mathbb C^{m\times d}$; it is a coordinate projection after unitary changes of basis. Rank
  deficiency of $D_j$ is a proper algebraic condition. So for a.e. $H_{jj}$, $D_j$ has full column rank.
- **Rate.** The rate is $\log\det(I+\tfrac PdD_j^*D_j)=d\log P-O(1)$.

**Case E (edge).** $d=a+\theta u$, with $\theta=(N-a-b)/(u+v)\in(0,1)$, on the edge from $(a,b)$ to $(a+u,b+v)$. Then
$a+b<N<a+b+u+v$. Put $m=N-b$, so $m=a+\theta(u+v)$.

*Coordinates.* Take the nested configurations of Claim 1(b).
- **Receiver.** Let $\Phi_j$ be an orthonormal basis of $(W^{\rm lo}_j)^\perp$ whose first $v$ columns span
  $W^{\rm up}_j\ominus W^{\rm lo}_j$.
- **Transmitter.** Let $\Psi_i=[\Psi_i^{\rm lo}\,\Psi_i^{\rm hi}]$ be an orthonormal basis of $V^{\rm up}_i$ adapted to
  $V^{\rm lo}_i$, with $a$ and $u$ columns respectively.
- **Projected cross links.** For $i\ne j$, $\Phi_j^*H_{ji}\Psi_i^{\rm lo}=0$, since $H_{ji}V^{\rm lo}_i\subseteq W^{\rm lo}_j$.
  Also $\Phi_j^*H_{ji}\Psi_i^{\rm hi}=[B_{ji};0]$ with $B_{ji}\in\mathbb C^{v\times u}$, since
  $H_{ji}V_i^{\rm up}\subseteq W^{\rm up}_j=W^{\rm lo}_j\oplus(W^{\rm up}_j\ominus W^{\rm lo}_j)$.
- **Projected direct link.** $D_j:=\Phi_j^*H_{jj}\Psi_j\in\mathbb C^{m\times(a+u)}$ is a linear-surjective image of
  $H_{jj}$, as in Case V.
- **Received signal.** With input $X_i=\Psi_i^{\rm lo}A_i+\Psi_i^{\rm hi}S_i$, receiver $j$ sees
  $$\Phi_j^*Y_j=g\,(D_j(A_j,S_j)+E I_j)+\Phi_j^*Z_j,\qquad I_j=\sum_{i\ne j}B_{ji}S_i,$$
  where $g$ is a power scaling and $\Phi_j^*Z_j\sim\mathcal{CN}(0,I_m)$.

*Inputs (depending on $H_c$ only).* Let $e_1,\dots,e_r$ list the real and imaginary parts of all entries of all
$B_{ji}$. Given parameters $(l,Q,\rho)$, let $\Lambda$ be as in Claim 5(ii), and let $\nu_\rho$ be the law of
$\sum_{q\ge0}\rho^qT_q$ with $T_q$ i.i.d. uniform on $\Lambda$.
- **Lower layer.** $A_i$ is uniform on $[0,1]^{2a}$, in real coordinates.
- **Quotient layer.** The $2u$ real coordinates of $S_i$ are i.i.d. $\sim\nu_\rho$.
- **Independence.** Everything is independent across users.
- **Boundedness and power.** All inputs are bounded, with $\mathbb E\|X_i\|^2\le c$. Set $g=\sqrt{P/c}$.

*Dimension of $\nu_\rho$ (Hochman).* Use Hochman, arXiv:1212.1873v6 (Annals of Math. 180 (2014)), Thm. 1.8, with
$\varphi_{i,t}(x)=r(t)(x-a_i(t))$, $r(t)=t$, $a_i(t)=-\lambda_i/t$ on a compact $I\subset(0,1)$. Then
$\varphi_{i,t}(x)=tx+\lambda_i$. For infinite words,
$$\Delta_{\mathbf i,\mathbf j}(t)=\sum_{q\ge0}t^q(\lambda_{i_{q+1}}-\lambda_{j_{q+1}}).$$
This is a power series that is analytic on $(-1,1)$. If $\mathbf i\ne\mathbf j$, its first nonzero coefficient is
$\lambda_{i_q}-\lambda_{j_q}\ne0$, because the digits are distinct. By the identity theorem it does not vanish
identically on $I$.

So the exceptional set has Hausdorff dimension $0$, hence Lebesgue measure $0$. Off it,
$$\dim\nu_\rho=\min\{1,\ \log|\Lambda|/\log(1/\rho)\}$$
(Thm. 1.7, uniform weights). Hochman's $\dim$ is the lower Hausdorff dimension, and self-similar measures are exact
dimensional (Feng–Hu below). So for such $\rho$ with $t:=p_l\log Q/\log(1/\rho)<1$, $\nu_\rho$ has local dimension $t$
at a.e. point.

*Dimension of the interference.* Realify, and let $\mathcal T_q$ be the stacked digits of all $S_i$, $i\ne j$. Then
$$I_j=\sum_{q\ge0}\rho^q G_q,\qquad G_q=(\text{realified }B_{j\cdot})\,\mathcal T_q,$$
with the $G_q$ i.i.d. Each real coordinate of $G_q$ is a sum as in Claim 5(ii), with $n_0=2uk$. So $G_q$ takes at most
$N_G:=(2C_lQ+1)^{2vp_{l+1}}$ values.

The law $\mu_{I_j}$ is therefore the self-similar measure of the homothetic IFS
$\{x\mapsto\rho x+\gamma:\gamma\in\mathrm{range}(G_0)\}$ on $\mathbb R^{2v}$, with weights $\Pr(G_0=\gamma)$.

- **Exact dimensionality.** Homotheties are conformal and the Bernoulli measure is ergodic. So Feng–Hu,
  arXiv:1002.2036v1 (Comm. Pure Appl. Math. 62 (2009)), Thm. 2.8 with Def. 2.7/2.9, gives that $\mu_{I_j}$ is exact
  dimensional, of some dimension $\beta_j$.
- **Upper bound on $\beta_j$.** Truncating the series after $n$ terms determines $\lfloor\rho^{-n}I_j\rfloor$ up to
  $O(1)$ cells. So
  $$\overline d(\mu_{I_j})\le\log N_G/\log(1/\rho).$$
  By exactness (local dimension $\beta_j$ a.e.), the energy-to-entropy argument of Claim 3, run with the identity map
  in place of $\pi_D$, gives $\underline d(\mu_{I_j})\ge\beta_j$. Claim 4 gives $\overline d(\mu_{I_j})\le\beta_j$.
  Hence $\underline d=\overline d=\beta_j$, and
  $$\beta_j\le 2vp_{l+1}\log(2C_lQ+1)/\log(1/\rho)=2vt\kappa,$$
  where $\kappa:=\frac{p_{l+1}}{p_l}\cdot\frac{\log(2C_lQ+1)}{\log Q}$. (If $v=0$, then $I_j=0$ and $\beta_j=0$.)

*Joint law.* $(A_j,S_j)$ and $I_j$ are independent. The joint law $\mu=\mathrm{Unif}^{2a}\otimes\nu_\rho^{\otimes2u}\otimes\mu_{I_j}$
satisfies $\mu(B(w,r))\le\prod(\text{factor ball masses})$. So its lower local dimension is $\ge\gamma:=2a+2ut+\beta_j$
at $\mu$-a.e. point.

*Parameter choice.* Given $\varepsilon\in(0,\theta)$:
1. Pick $\delta>0$ with $t^*:=\theta(u+v)/(u+v(1+2\delta))>\theta-\varepsilon/2$.
2. Pick $l$ with $p_{l+1}/p_l\le1+\delta$, by Claim 5(i).
3. Pick $Q$ with $\log(2C_lQ+1)/\log Q\le(1+2\delta)/(1+\delta)$. Then $\kappa\le1+2\delta$.
4. The map $\rho\mapsto p_l\log Q/\log(1/\rho)$ is a continuous increasing bijection $(0,1)\to(0,\infty)$. So we can
   pick $\rho$ outside the Hochman null set with $t\in(t^*-\varepsilon/2,t^*)$. Then $t<\theta<1$.

With these choices,
$$\gamma\le2a+2t(u+v\kappa)<2a+2t^*(u+v(1+2\delta))=2a+2\theta(u+v)=2m .$$

*Conclusion for receiver $j$.* By Claim 3, for a.e. $D_j$ (equivalently, a.e. $H_{jj}$):
$$\underline d\big(D_j(A_j,S_j)+EI_j\big)\ge\gamma .$$
By the rate lemma (Claim 2) with $\lambda=\sqrt{2P/c}$, after multiplying the realified output by $\sqrt2$ to make the
noise standard, together with $\overline d(I_j)\le\beta_j$:
$$\liminf_{P\to\infty}\frac{I(A_j,S_j;\Phi_j^*Y_j)}{\log P}\ge\tfrac12(\gamma-\beta_j)=a+ut> d-\varepsilon u.$$

*Coding.* The rate tuple $R_j<I(X_j;Y_j)$, with $I(X_j;Y_j)\ge I(A_j,S_j;\Phi_j^*Y_j)$ by data processing, is achievable
by independent i.i.d. random codebooks and TIN decoding. This is the standard TIN inner bound (El Gamal–Kim, *Network
Information Theory*, Ch. 6). The extension to continuous bounded inputs and per-codeword power constraint (with power
slack) goes through the usual discretization (El Gamal–Kim §3.4). Alternatively, use the lower half of the Stotz–Bölcskei
single-letter formula, which they state lower-bounds the DoF of *all* channels (arXiv:1210.2259; IEEE T-IT 62(7), 2016).

*Countable intersection.* For fixed $H_c$, take $\varepsilon=1/n$, $n\in\mathbb N$. Each choice gives a full-measure set
of $H_{jj}$ for each $j$. Their intersection is a full-measure product set of $H_d$ on which
$\liminf C_\Sigma/\log P\ge Kd$. $\square$

### Proof of Claim 7

Fix $P$. Codes are measurable encoders satisfying the per-codeword power constraint (which does not involve $H$),
together with measurable decoders.

**Continuity of error.** For a fixed code, each conditional error probability is
$\int\mathbf 1\{\text{error}\}\phi(y-H^{(n)}x)\,dy$. This is continuous in $H$ by Scheffé's lemma, since Gaussian
densities converge pointwise and hence in $L^1$. So
$$O_{n,\epsilon,R}=\{H:\exists\text{ length-}n\text{ code with }\ge2^{nR_i}\text{ messages and }P_e<\epsilon\}$$
is open.

**Achievable rates form a Borel set.** $R$ is achievable iff for every $k$ there is $n_0$ such that
$H\in O_{n,1/k,R}$ for all $n\ge n_0$. So $\{H:R\text{ achievable}\}$ is Borel.

**Down-closure.** Achievable regions are down-closed. A uniformly random sub-message-set of user $i$ keeps the expected
average error, so some subset does as well.

**Borel capacity.** By down-closure,
$$\{C_\Sigma>c\}=\bigcup_{R\in\mathbb Q_+^K,\ \sum R>c}\{R\text{ achievable}\},$$
which is Borel.

**Borel DoF.** $C_\Sigma$ is nondecreasing in $P$, and $\log(n+1)/\log n\to1$. So $\limsup_{P\to\infty}$ over reals
equals $\limsup$ over integers, and $\mathrm{DoF}$ is Borel.

**Lebesgue a.e.** The set $\{\mathrm{DoF}<Kd\}$ is Borel. Its $H_c$-sections are null for $H_c\in\mathcal G_c$ (Claim 6),
and $\mathcal G_c^c$ is null. By Tonelli the set is null. $\square$

### Answers to the three specific issues raised by the referee and the task

- **(a) Non-integer hull points.**
  - **No convexification needed.** No time-sharing, symbol extension or concavity of the DoF functional is used.
  - **How the fraction is realized.** The fractional coordinate $\theta$ is realized *inside one channel use* by the
    Hochman dimension $t\uparrow\theta$ of a self-similar scalar law on the $2u$ quotient coordinates.
  - **Why the edge layer and not two vertex schemes.** Interference on that layer lives in a $v$-dimensional space. Its
    dimension is at most $\approx t\cdot 2v$ because of digit alignment (Claim 5), and not $\min(2v, 2ut\cdot\ldots)$.
    Claim 9 shows that vertex time-sharing alone is insufficient.
- **(b) Exceptional set.** The good set is $\{(H_c,H_d):H_c\in\mathcal G_c,\ H_d\in\mathcal D(H_c)\}$, where:
  - $\mathcal G_c^c$ is a proper algebraic set, explicit up to the finitely many feasibility loci;
  - $\mathcal D(H_c)^c$ is a null set of direct links that depends on $H_c$, through the Hochman exceptional parameters
    and the energy argument. I do not describe it algebraically.

  Measurability is settled by Claim 7, not by measurable selection.
- **(c) Normalization.** The setting is complex, with $\mathrm{DoF}=\limsup C_\Sigma/\log P$. Real information dimensions
  are halved (Claim 2 with $\lambda=\Theta(\sqrt P)$, $\log\lambda=\frac12\log P+O(1)$), which gives complex DoF.

## Verification

- **What I checked against sources.**
  - Hochman Thms. 1.7–1.8: I read the statements, the parametrization $\varphi_{i,t}(x)=r_i(t)(x-a_i(t))$, and the
    definition (14) of $\Delta_{\mathbf i,\mathbf j}$ in arXiv:1212.1873v6.
  - Hochman's footnote 2: his $\dim$ is the lower Hausdorff dimension, and he cites [9] = Feng–Hu for exact
    dimensionality.
  - Feng–Hu Thm. 2.8 and Defs. 2.7/2.9, in arXiv:1002.2036v1.
  - Stotz–Bölcskei arXiv:1210.2259: abstract and journal reference only.
- **What I proved line by line.** Claims 1–5 and 7.
- **What I did not do.**
  - No computation, and no Lean (the problem has `lean_status: pending` and no frozen statement).
  - I did not re-derive the TIN coding theorem for continuous inputs.
  - I did not re-read the Wang–Gou–Jafar converse (Claim 10).
- **Weakest points for a second referee.**
  - The rational-radius / semicontinuity bookkeeping in Claims 3–4. It is routine, but written tersely.
  - Whether Hochman's Thm. 1.8 needs $I$ to avoid $t$ with $\varphi_{i,t}$ non-contracting. It does not here, since
    $I\subset(0,1)$ is compact.

## Dead ends

- **Symbol extensions.** Over $T$ slots the extended cross links are $H_{ji}\otimes I_T$. These lie in a proper
  subvariety of $\mathbb C^{NT\times MT}$, so the generic-feasibility list for $(K,MT,NT)$ does not apply to them.
  Using generic $(MT,NT)$ hull data for extended constant channels is invalid. I abandoned this route.
- **Time-sharing between hull vertices.** This gives only $\max_{\text{vertex}}\min(x,N-y)$; Claim 9 is a strict-loss
  example.
- **Applying the Stotz–Bölcskei a.e. results directly to the complex channel.** Realified complex matrices form a
  Lebesgue-null set of real matrices, so "for almost all real channel matrices" statements do not transfer. Only their
  all-channel *lower* bound transfers, and that is all that is used here.
- **Digits built from raw monomials of the $B_{ji}$.** The $B_{ji}$ are algebraically constrained functions of $H_c$, so
  their monomials may be $\mathbb Q$-dependent and digits may collide (exact overlaps break Hochman's hypothesis). The
  fix is the span basis of Claim 5.
- **Using only the digit-count upper bound for the interference.** The bound
  $\underline d(DX+I)\ge 2a+2ut+\underline{\dim}_{\rm loc}(I)$ must be matched against $\overline d(I)$. Without exact
  dimensionality of $I$ (Feng–Hu), a dimension drop in $I$ would make the two disagree and lose rate. Exactness is
  essential, not cosmetic.

## Novelty check

**What was checked.**
- Codex's attempt and the referee file.
- Abstracts of:
  - Ghasemi–Motahari–Khandani (arXiv:0909.4604): $KMN/(M+N)$ by rational dimensions;
  - Stotz–Bölcskei (arXiv:1210.2259, 1404.7374, 1506.01866): Hochman route for scalar and vector channels;
  - Torrellas–Agustin–Vidal–Muñoz (arXiv:1407.8359): 3-user $(p,p+1)$ constant channel, $p=2,3$, linear with
    asymmetric complex signaling and symbol extensions.
- A web search: "MIMO IC constant coefficients DoF information dimension self-similar achievability without spatial
  extension".

**What is not new.**
- The ingredients: self-similar inputs plus Hochman, rational alignment, TIN plus information dimension.

**What I believe is new.**
- Combining them with *nested hull configurations*, which zero-force the lower layer and align the quotient layer.
- The span-basis digit construction, which avoids any genericity of the quotient gains.
- The resulting single-letter achievability at every hull point for constant MIMO channels.

The search was not exhaustive, so I make no priority claim.

## References

- `attempts/mimo-interference-channel-constant-dof/2026-12-12-codex-new-r1-a.md` (formula, converse, compressed
  achievability).
- `attempts/mimo-interference-channel-constant-dof/2026-12-12-claude-opus-5-5-referee-dof-formula.md` (converse audit;
  hull table; code `code/referee_hull_check.py`).
- M. Hochman, "On self-similar sets with overlaps and inverse theorems for entropy," Ann. of Math. 180 (2014);
  arXiv:1212.1873v6, Thms. 1.7, 1.8.
- D.-J. Feng and H. Hu, "Dimension theory of iterated function systems," Comm. Pure Appl. Math. 62(11) (2009)
  1435–1500; arXiv:1002.2036v1, Thm. 2.8.
- D. Stotz and H. Bölcskei, "Degrees of freedom in vector interference channels," IEEE Trans. Inf. Theory 62(7)
  (2016) 4172–4197; arXiv:1210.2259.
- D. Stotz and H. Bölcskei, "Characterizing degrees of freedom through additive combinatorics," arXiv:1506.01866.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011 (Ch. 3, Ch. 6).
- A. S. Motahari, S. Oveis Gharan, M. A. Maddah-Ali, A. K. Khandani, "Real interference alignment: exploiting the
  potential of single antenna systems," IEEE Trans. Inf. Theory 60(8) (2014) (rational dimensions; context only).
- A. Ghasemi, A. S. Motahari, A. K. Khandani, arXiv:0909.4604 (context).
- M. Torrellas, A. Agustin, J. Vidal, O. Muñoz, "The DoF of the 3-user (p,p+1) MIMO interference channel,"
  arXiv:1407.8359 (context for Claim 10).
