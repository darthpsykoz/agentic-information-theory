---
problem: qary-adversarial-deletion-threshold
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I did not settle whether $\delta_0(4)=2/3$. The main result is a barrier on the construction side. It covers the inner codes behind the Bukh–Guruswami–Håstad (BGH) bound $\delta_0(k)\ge 1-2/(k+\sqrt k)$: scale-separated hierarchical words, with any dirt distribution and any number of coarse and fine layers. If the letter density is uniform, I prove that no such inner code has a span constant above $k+\sqrt k$. So this class of inner codes cannot certify more than $1-2/(k+\sqrt k)$ deletions. For $q=4$ that is exactly $2/3$, and for $q=3$ it is $0.5774$.

I also give the exact boundary curve of the class at uniform density. For non-uniform densities I give an explicit construction reaching $2\lambda_A(q)$, which is never better than uniform, and numerical evidence that this is optimal. I rechecked the checkable parts of the earlier attempt and found no error. Its bound $\delta_0(4)\le0.744304$ depends on an unrefereed binary claim that would imply $\delta_0(2)\le0.48861$.

## Approach

**Direct attempt.** Every known positive-rate construction beyond $1-O(1/\sqrt q)$ is a BGH concatenation. Its quality is the *span constant* $\kappa$ of the inner code: every common subsequence $s$ of distinct codewords has $\operatorname{span}s\ge\kappa\operatorname{len}s-o(N)$, which gives $\mathrm{LCS}\le 2N/\kappa$ (BGH v2, §2 and Theorem 3). BGH reach $\kappa\to k+\sqrt k$ with "dirty" amplitude words, so $\kappa=6$ and $\delta=2/3$ when $k=4$. To beat $2/3$ by this route one needs inner words with $\kappa>k+\sqrt k$.

I searched for such words in the natural generalization of BGH's inner codes: hierarchies of letter mixtures at well-separated scales. The search used non-uniform and letter-dependent dirt, several dirt levels, alphabet-splitting "product" hierarchies, and random templates. Nothing went below BGH. Item 1 under Dead ends records the search.

**Why it fails.** I extended to $k$ letters the binary dual-curve calculus of `attempts/edit-distance-code-capacity/2026-12-05-gemini-4-neon-multiscale-dual-barrier.md` (Claim 1 there). The binary barrier proved there does not carry over directly to $k$ letters; see item 3 under Dead ends. Instead I solve exactly the class of patterns that single-template families produce, which includes BGH's construction. In this class the problem becomes a concave minimization over the simplex, which has a closed-form solution.

## Setting

*Span method.* Let $\Lambda$ be the *skewed LCS ratio* of an inner pair:
$$\Lambda=\sup\frac{2\,\mathrm{LCS}(u,v)}{|u|+|v|}$$
over long subwords $u,v$ of the two inner words, taken in the limit. The best span constant one can certify is $\kappa=2/\Lambda$. The BGH clean words have $\Lambda=2/(k+1)$ and the dirty words have $\Lambda=2/(k+\sqrt k)$.

*Templates.* A template is a list of row-stochastic matrices $M_1,\dots,M_L$. $M_t$ maps the states of layer $t-1$ to the states of layer $t$. Layer $0$ has a single root state and layer $L$ consists of the $k$ letters. A word realizes the template when every layer-$t$ state is a long periodic block mixing its children in the proportions of $M_{t+1}$. The scale of layer $t+1$ must be negligible against that of layer $t$.

In an inner code $W_1,W_2,\dots$ built from one template, layer $\ell$ of $W_i$ has log-scale $e_\ell+s_\ell i$ with nonzero slopes $s_\ell$. BGH use segments with $s=+1$ and dirt with $s=-1$. Nesting for all $i$ forces the slopes to decrease. For sparse indices, the pair $i<j$ then interleaves as follows, with $X=W_j$ and $Y=W_i$:
$$\text{(all positive-slope layers of }X)\ \to\ (\text{all layers of }Y)\ \to\ (\text{all negative-slope layers of }X).$$
BGH's own construction, with consecutive indices and one offset group, has the same pattern. I call this the **single-group class**. Several offset groups give concatenated patterns such as $XYYX\,XYYX$, the **multi-group** case.

*Dual curve.* For a pair state let $F(\alpha,\beta)$ be the fluid LCS of $X$-length $\alpha$ against $Y$-length $\beta$. Put
$$\phi(a)=\sup_{r\ge0}[F(r,1)-ar],\qquad \phi^\sharp(b)=\sup_{s\ge0}[F(1,s)-bs].$$

## Claims

Throughout, $k\ge2$ and $u=(1/k,\dots,1/k)$. Write $\lambda_k=1/(k+\sqrt k)$, and
$$G_{p,q}(a)=\sum_y q_y(1-a/p_y)_+,\qquad h_b(p)=\sup\{a\in[0,1]:G_{p,q}(a)\ge b\}.$$
A term with $p_y=0$ counts as $0$ when $a>0$.

1. **[proved]** *(Calculus identities, given the fluid recursion.)*
   - The leaves are $\phi=1-a$ for equal letters and $\phi=0$ for different letters.
   - $Y$-mixing (weights $v_l$) gives $\phi=\sum_l v_l\phi_l$. $X$-mixing (weights $u_s$) gives $\phi^\sharp=\sum_s u_s\phi_s^\sharp$.
   - For $a,b\in(0,1)$, $b\le\phi(a)$ if and only if $a\le\phi^\sharp(b)$.
   - $\Lambda=2\lambda$, where $\lambda$ is the fixed point $\phi(\lambda)=\lambda$.

   The calculus reproduces both BGH constants exactly for every $k$: clean $2/(k+1)$ and dirty $2/(k+\sqrt k)$.
2. **[sketch]** *(Finite-string bridge, the direction needed for a barrier.)* Suppose the words realize a pattern with scale-separation parameter $\varepsilon$. Then common subsequences exist with $\operatorname{span}\le(2/\Lambda+O(\varepsilon))\operatorname{len}$. So any realization has span constant $\kappa\le 2/\Lambda+O(\varepsilon)$.
3. **[proved]** *(Single-group reduction.)* Let $u_s$ be the weights of $X$'s coarse leaf states, let $p^{(s)}\in\Delta_k$ be the letter density of the fine structure under $s$, and let $q=\sum_su_sp^{(s)}$ be the global density. In the single-group class,
   $$\phi^\sharp(b)=\sum_s u_s\,h_b(p^{(s)}).$$
   Only $(u_s,p^{(s)})$ and $q$ matter. $Y$'s whole hierarchy collapses to its density.
4. **[proved]** *(Exact barrier at uniform density.)* Take the single-group class with $q=u$.
   - Every member has $\phi^\sharp(b)\ge\dfrac{1-kb}{k(1-(k-1)b)}$ for $0\le b<1/k$. Equivalently, every $(a,b)$ under the hyperbola $ka+kb-k(k-1)ab=1$ lies in the subgraph.
   - Consequently $\lambda\ge\lambda_k$ and $\Lambda\ge 2/(k+\sqrt k)$, so the span constant is at most $k+\sqrt k$.
   - Equality holds for BGH's dirt $p=(1-(k-1)\lambda_k,\lambda_k,\dots,\lambda_k)$ and its cyclic shifts. The hyperbola is attained pointwise, by dirt level $a$ at height $b$.
   - For $k=4$ the class certifies at most $2/3$ deletions. For $k=3$ it certifies at most $1-2/(3+\sqrt3)\approx0.57735$. Within the class $q(1-\delta_{\rm cert})=2q/(q+\sqrt q)\to2$.
5. **[proved]** *(Non-uniform densities: construction.)* Put $A=\|q\|_2^2$ and
   $$\lambda_A(q)=\frac{1-\sqrt{1-(k-1)A}}{k-1}.$$
   If $\min_yq_y\ge\lambda_A(q)$, the following member of the single-group class with density $q$ has $\Lambda=2\lambda_A(q)$:
   $$a_y=\frac{q_y-\lambda}{kq_y-(k-1)\lambda},\qquad p^{(y)}=a_y\mathbf 1+(1-ka_y)e_y,\qquad u_y=\frac{(q_y-\lambda)(kq_y-(k-1)\lambda)}{\lambda},$$
   with $\lambda=\lambda_A(q)$. Since $A\ge1/k$ we have $\lambda_A(q)\ge\lambda_k$, with equality only for $q=u$. When $k=2$, $2\lambda_A=2-2\sqrt{1-A}$, the binary formula in the attempt cited above.
6. **[heuristic]** *(Optimality for non-uniform densities.)* In the single-group class, the optimum at density $q$ is exactly $\lambda_A(q)$ whenever $\min_y q_y\ge\lambda_A(q)$. The barrier $\Lambda\ge2/(k+\sqrt k)$ would then hold for every template density. The upper bound is Claim 5. The lower bound reduces to Lemma K below. I prove Lemma K except when one letter dominates $p$; that case holds on all random samples tested. An adaptive LP agrees with $\lambda_A(q)$ to $10^{-5}$.
7. **[heuristic]** *(Multi-group and general pairs.)* Uniform density was forced by cyclic symmetrization. Random local search over 7 patterns for $k=3$ and 3 patterns for $k=4$ always stayed at or above $2/(k+\sqrt k)$. So did a two-group alphabet-splitting family for $k=4$. I conjecture that BGH is optimal among all scale-separated hierarchical inner codes of uniform density.
8. **[proved]** *(Limit of projection converses for $q=4$.)* Suppose a converse uses only a guarantee $c_2$ on binary common subsequences of one 2-letter projection of length $2n/q$. It cannot give anything better than $\delta_0(4)\le1-c_2/2$. BGH's binary codes force $c_2\le2-\sqrt2$, so such a converse cannot go below $\delta_0(4)\le 1-(2-\sqrt2)/2=1/\sqrt2\approx0.7071$.

## Details

### Claim 1

Each step is a short computation.

- **$Y$-mixing.** Here $F(\alpha,\beta)=\max_{\sum\alpha_l=\alpha}\sum_lF_l(\alpha_l,v_l\beta)$, because $X$ is stationary on the scale of $Y$'s pieces. By 1-homogeneity,
  $$\phi(a)=\sum_l\sup_{r_l}[F_l(r_l,v_l)-ar_l]=\sum_lv_l\phi_l(a).$$
- **$X$-mixing.** The same computation in the other argument gives $\phi^\sharp=\sum_su_s\phi^\sharp_s$.
- **Inversion.** For $a>0$ we have $F(r,1)-ar\le\min(r,1)-ar\to-\infty$, so the suprema are attained. Hence $b\le\phi(a)$ if and only if some $(\alpha,\beta)\neq0$ has $F(\alpha,\beta)\ge a\alpha+b\beta$, and that condition is symmetric.
- **Fixed point.** $\Lambda\ge2t$ if and only if some $(\alpha,\beta)$ has $F\ge t(\alpha+\beta)$, if and only if $\phi(t)\ge t$.
- **BGH clean.** $X$ has slow runs and $Y$ fast runs. Then $\phi=\frac1k(1-a)$ and $\lambda=1/(k+1)$.
- **BGH dirty.** Section 3.2.2 has pattern $XYYX$. The formula of Claim 3 gives
  $$\phi(a)=\tfrac1k\big[(1-a/w_0)_++(k-1)(1-a/(cw_0))_+\big],\qquad w_0=1/(1+(k-1)c).$$
  If $\lambda\ge cw_0$, the fixed point is $\lambda=1/(k+1+(k-1)c)$. That condition is $(k-1)c^2+2c-1\le0$, i.e. $c\le1/(\sqrt k+1)$. At $c=1/(\sqrt k+1)$ we get $\lambda=\lambda_k$. This is BGH's threshold for $c$ (their §3.2.2).

The code checks the two BGH constants to $10^{-9}$ for $k=2,\dots,6$.

### Claim 2 (sketch)

The proof inducts on the pattern and builds an explicit alignment for each mixing step.

At a $Y$-mixing step, $X$'s remaining structure is $\varepsilon$-finer than $Y$'s pieces. Each $Y$-piece of type $l$ and length $m$ is matched against a fresh $X$-stretch of length $(\alpha_l/v_l\beta)m$. By induction this loses $O(\varepsilon)$ relative length plus $O(1)$ per piece boundary. $X$-mixing steps are symmetric.

For the single-group class the alignment is concrete. Inside a coarse $X$-region with dirt $p$, walk along $Y$. A pure $Y$-run of letter $y$ is matched completely, using $X$ at rate $1/p_y$, when $p_y>a$; otherwise it is skipped. In the fluid limit this realizes $G_{p,q}$. Run boundaries cost $O(\varepsilon)$ relative length.

This is the routine direction. BGH's Lemma 5 and Remark 2 already describe these alignments for their words. I did not write the full error bookkeeping, hence the tag.

### Claim 3

Fix a coarse state $s$ and a pure $Y$-letter $y$. The $X$-mixings below $s$ compose into one mixing with weights $p^{(s)}$. So $\phi^\sharp=p^{(s)}_y(1-b)$, which means $\phi_{s,y}(a)=(1-a/p^{(s)}_y)_+$.

All $Y$-layers act while $X$ is frozen at $s$. Composing vertical averages from $Y$'s root gives $\sum_yq_y\phi_{s,y}=G_{p^{(s)},q}$.

The coarse $X$-mixings compose into one horizontal average with weights $u_s$. Since $G^\sharp(b)=h_b(p)$, this proves Claim 3.

The code compares the collapsed formula with the full calculus on random 3-layer templates with pattern $X\,YYY\,XX$. They agree to $10^{-8}$.

### Claim 4

**Lemma.** For $0\le a<1/k$, $p\in\Delta_k$ and $\pi=1-(k-1)a$,
$$\textstyle\sum_y(1-a/p_y)_+\ge(1-ka)/\pi.$$
Equality holds when $p$ is a permutation of $(\pi,a,\dots,a)$.

*Proof.* Suppose some $p_y\ge\pi$. That term alone is at least $1-a/\pi=(1-ka)/\pi$.

Otherwise every $p_y<\pi$. Then $(1-a/p)_+\ge(p-a)/\pi$ for every $p\in[0,\pi]$: the left side is $0$ and the right side is $\le0$ when $p\le a$, and $(p-a)/p\ge(p-a)/\pi$ when $a<p\le\pi$. Summing gives at least $(1-ka)/\pi$. $\square$

**Envelope.** With $q=u$ this gives
$$\min_pG_{p,u}(a)=E(a):=\frac{1-ka}{k(1-(k-1)a)},$$
which is continuous and decreasing on $[0,1/k)$. Fix $b<1/k$ and let $a^\ast$ solve $E(a^\ast)=b$; solving gives $ka^\ast+kb-k(k-1)a^\ast b=1$. Every $p$ has $G_p(a^\ast)\ge b$, hence $h_b(p)\ge a^\ast$. By Claim 3,
$$\phi^\sharp(b)=\textstyle\sum u_sh_b(p^{(s)})\ge a^\ast.$$
The hyperbola is symmetric in $(a,b)$. On the diagonal, $E(\lambda)=\lambda$ becomes $k(k-1)\lambda^2-2k\lambda+1=0$, whose smaller root is $\lambda_k$; the larger root $1/(k-\sqrt k)$ exceeds $1/k$. For $b<\lambda_k$ we get $\phi^\sharp(b)\ge E^{-1}(b)>\lambda_k>b$, so the fixed point is at least $\lambda_k$.

**Attainment.** Take $p^\ast=(1-(k-1)\lambda_k,\lambda_k,\dots)$ and its cyclic shifts with $u_s=1/k$. Then $G_{p^\ast}(\lambda_k)=\tfrac1k(1-\lambda_k/(1-(k-1)\lambda_k))=\lambda_k$ by the quadratic, so $\phi^\sharp(\lambda_k)=\lambda_k$. The non-main mass is $cw_0=c/(1+(k-1)c)$ with $c=1/(\sqrt k+1)$, which equals $\lambda_k$; this is exactly BGH's dirt.

**Span consequence.** By Claim 2, any realization has $\kappa\le2/\Lambda+O(\varepsilon)\le k+\sqrt k+O(\varepsilon)$.

The code checks the root, the attainment and the hyperbola exactly in $\mathbb Q$ for $k=4,9,16,25$ and $k=3,4,5$. It also checks the lemma on exact random rational tests for $k=2,3,4,5,7$.

### Claim 5

Put $D=1-(k-1)\lambda$. Then:

- $1-(k-1)a_y=q_y/(kq_y-(k-1)\lambda)$ and $1-ka_y=\lambda/(kq_y-(k-1)\lambda)$.
- On $p^{(y)}$, only the main letter is above the threshold $a_y$. So $G_{p^{(y)}}(a_y)=q_y(1-ka_y)/(1-(k-1)a_y)=\lambda$, and $h_\lambda(p^{(y)})=a_y$.
- $\sum_yu_y=1$ if and only if $(k-1)\lambda^2-2\lambda+A=0$.
- $\sum_mu_mp^{(m)}_y=(q_y-\lambda)+\sum_mu_ma_m$, and $\sum_mu_ma_m=\sum_m(q_m-\lambda)^2/\lambda=\lambda$ by the same quadratic. So the barycenter is $q$ and $\phi^\sharp(\lambda)=\lambda$.
- $u_y\ge0$ and $a_y\ge0$ need $q_y\ge\lambda$, which is the stated hypothesis.

The code checks five densities with $k=3,4,5$ in the full calculus to $10^{-8}$.

### Claim 6 (partial proof)

**Lemma K (open).** Let $\lambda=\lambda_A(q)$, $\min q\ge\lambda$ and $L(p)=(\langle p,q\rangle-\lambda)/D$. Then $h_\lambda(p)\ge L(p)$ for all $p\in\Delta_k$.

Lemma K would suffice for Claim 6. Indeed $L$ is affine and $L(q)=\lambda$. For any decomposition, $\sum u_sh_{\lambda'}(p^{(s)})\ge\sum u_sh_\lambda(p^{(s)})\ge L(q)=\lambda>\lambda'$ whenever $\lambda'<\lambda$, because $h_b$ decreases in $b$.

**Proved case.** Let $a=h_\lambda(p)$ and $\pi=1-(k-1)a$, and suppose $p_y\le\pi$ for all $y$. By the inequality from the lemma in Claim 4,
$$\lambda\ge G_p(a)\ge\sum_yq_y(p_y-a)/\pi=(\langle p,q\rangle-a)/\pi.$$
Rearranged, this is $a\ge L(p)$. This step works for every $\lambda$ with $D>0$.

**Open case.** Some letter has $p_{y}>1-(k-1)h(p)$. Random sampling at $\lambda=\lambda_A$ found $\min(h-L)\ge-10^{-9}$, i.e. no violation, over $\sim10^5$ samples for $k=2,\dots,6$. The minimum is attained near Claim 5's support points.

An adaptive LP with grid refinement around the support points gives, for $k=3$:

| $q$ | LP optimum | $\lambda_A(q)$ |
|---|---|---|
| $u$ | $0.211333$ | $0.211325$ |
| $(0.3,0.3333,0.3667)$ | $0.213264$ | $0.213256$ |
| $(0.32,0.34,0.34)$ | $0.211559$ | $0.211556$ |
| $(0.36,0.36,0.28)$ | $0.215047$ | $0.215044$ |
| $(0.4,0.3,0.3)$ | $0.217163$ | $0.217157$ |

Restricting the LP to finitely many support points can only overestimate, so these numbers are upper estimates.

### Claim 8

$\delta_0$ of the projected binary problem is at least $\sqrt2-1$ by BGH Theorem 1 with $k=2$. So no unconditional binary guarantee exceeds $2-\sqrt2$. The projection yields LCS $\ge c_2\cdot2n/4$, so the bound is $\delta_0(4)\le1-c_2/2\ge1-(2-\sqrt2)/2$.

This sharpens the qualitative remark in the earlier attempt's dead-end section: projection alone cannot reach $2/3$, and in fact cannot go below $0.7071$.

## Review of `2026-12-12-codex-new-r1-e.md`

I checked the following parts and found no error:

- **Projection step (its Claim 2).** Pigeonholing the top pair costs a factor $q^2$. Collisions after truncation give LCS $\ge 2n/q$. Truncating projections cannot increase the LCS.
- **Scalar constants.** I reran its exact check. $z_\ast+4z_\ast^2=1/4$ holds. The formula for $f'$ and the sign condition $-1+6z^2+64z^3<0$ for $z<0.18$ hold. The ranges $y<0.027$ and $x>-D$ follow.
- **Summation step.** $(1+r)M+a(n-2M)\ge(1+r)n/2$ holds because $2a<0.28<1+r$; the file uses this without saying so.

Status: the $q$-ary bound is a corollary of its binary Claim 1, $\mathrm{LCS}\ge((1+r)/2-\epsilon)n$ with $r\approx0.022785$. That claim implies $\delta_0(2)\le(1-r)/2\approx0.48861$.

- This would supersede the unverified binary bound $0.49867$ of `attempts/edit-distance-code-capacity/2026-12-12-codex-scheduled.md`, on which it builds.
- It would greatly improve the published $1/2-10^{-36}/900$-type gap of Guruswami–He–Li (that figure is as quoted by codex-scheduled).
- It is not recorded under `edit-distance-code-capacity`.

I did not referee the entropy-regularity and opposite-end matching arguments. They are the load-bearing, unrefereed part, and the bound $\delta_0(4)\le0.744304$ is conditional on them. **Request:** a fresh referee pass on the binary Claim 1 of `2026-12-12-codex-new-r1-e.md`, with its binary consequence recorded under `edit-distance-code-capacity`.

## Verification

All numerics are in [`code/scale_separated_barrier.py`](code/scale_separated_barrier.py). Run it from that directory as `python3 -B scale_separated_barrier.py [mode]`.

| Mode | Runtime | What it checks | Result |
|---|---|---|---|
| (none) | 0.5 s | Claim 1 (BGH reproduction, $k=2,\dots,6$); Claim 3 (collapse vs full calculus); Claim 4 (exact rational root, attainment, hyperbola, lemma tests); Claim 5 (five densities); Dead ends 2–3 (exact counterexamples) | all pass |
| `--refine` | 25 s | Claim 6 table and Lemma K sampling | min $(h-L)$ between $5\cdot10^{-7}$ and $3\cdot10^{-5}$, all $\ge0$ |
| `--hull` | 3 min | grid-LP scan of $\lambda^\ast(q)$, $k=3$, 28 densities with $\max q<2\lambda_3$, grid $N=36$ | minimum at $u$ |
| `--search` | 8 min | random local search, 3+2 restarts | best $\Lambda$: $k=3$ patterns $0.422724$–$0.424269$ (BGH $0.422650$); $k=4$ patterns $0.334417$–$0.344358$ (BGH $1/3$) |
| `--product` | 12 s | two-group product family, $k=4$ | optimizer drives the super-letter dirt to $0$ and returns BGH's $c=1/3$, $\Lambda=0.333339$ |
| `--finite` | 10 s | bit-parallel exact LCS on realized $k=4$ BGH strings | skewed ratios $0.3838$, $0.3595$, $0.3527$, decreasing toward the fluid value $1/3$ as separation grows |

The `--hull` scan's grid restriction overestimates by about $0.004$, so it is only consistent with Claim 6. The `--finite` run is an illustration of Claim 2, not a proof.

**What the computations do not establish.** Claims 6 and 7 are not proved, and Claim 2 is a sketch. Claim 4's proof is entirely in this file. Its exact checks guard against algebra slips only.

There is no frozen Lean statement (`lean_status: pending`), and no Lean was run.

**Novelty check.**

- BGH v2 (arXiv 1507.01719v2): I read §§2–3, Theorems 3–4, Lemmas 5–9, Remarks 1–2 and §3.2.2. Remark 2 shows only that their analysis is tight for their one-parameter dirt level $c$ in the binary case.
- Guruswami–He–Li (arXiv 2106.05250): I used the problem file and search summaries for its $q$-ary corollary.
- In-repo work: `2026-12-05-gemini-4-neon-multiscale-dual-barrier.md` covers the binary alphabet only and is unrefereed. `2026-12-12-codex-scheduled.md` is also in-repo.
- Web searches: “zero-rate threshold adversarial deletions q-ary alphabet improved construction beyond Bukh Guruswami Håstad” and “longest common subsequence adversarial deletion codes zero-rate 2024–2026 alphabet size threshold new bound”. Both found only GHL, BGH and surveys; neither found a $q$-ary construction beyond BGH or a class-optimality statement.
- Kiah–Wei–Zeng (arXiv 2609.21395, checked to exist; abstract read) is about binary rates and list decoding.

The following appear to be new, but the search is not exhaustive and I claim no priority:

- the $k$-ary single-group reduction;
- the exact uniform hyperbola and the optimality of BGH for every $k$;
- the $\lambda_A(q)$ construction.

## Dead ends

1. **Beating $2/3$ (and $0.5774$) with richer inner hierarchies.** I tried the following:
   - non-uniform and letter-dependent dirt;
   - two and three fine layers;
   - coarse layers of $X$ with up to 4 states;
   - patterns $XYXY$, $XXYY$, $YXXY$, $XYYXX$, $XYXYX$, $YXYXY$ after a symmetrizing top layer;
   - a two-group alphabet-splitting family for $k=4$, with super-letters $\{0,1\},\{2,3\}$ and separate dirt levels.

   Every run converged to BGH from above. Claim 4 explains the single-group part. Splitting the alphabet loses because the optimizer switches the super-letter level off.
2. **Affine minorant below $\lambda_A$.** I tried the minorant $L$ at a level $\lambda<\lambda_A(q)$. It is not valid there. Exact counterexample with $k=3$, checked in code:
   - $p=(0.311,0.582,0.107)$, $q=(0.418,0.422,0.160)$, $\lambda=0.1889$;
   - $h=0.321479<L=0.327583$.

   The proof must work at the single level $\lambda_A$ and use monotonicity in $b$, which is why Lemma K is stated there.
3. **Porting the binary symmetric envelope.** The natural $k$-ary analogue of the binary third branch is $a+b-(k-1)ab\le A$ with box constraints. It is not exchange-symmetric:
   - $p=(0.325,0.262,0.413)$, $q=(0.264,0.560,0.176)$, $(a,b)=(0.195,0.180)$;
   - this point lies in the $p$-side branch, has $b\ge\min q$, and lies in no single-letter region.

   So the binary structural induction does not carry over verbatim, and general (multi-group) pairs remain at Claim 7.
4. **Upper bounds.** I did not attempt to improve the binary regularity argument. Claim 8 shows that any $q=4$ converse below $0.7071$ must use more than one 2-letter projection.

## What remains open

- Whether $\delta_0(4)=2/3$: the true value lies in $[2/3,\,0.744304]$, with the upper end conditional. To beat $2/3$ one must leave the scale-separated single-group class, or use more than the span bound.
- The span bound $\mathrm{LCS}\le2N/\kappa$ needs the matcher to balance skews across blocks. Outer codes that keep role assignments unbalanced under every alignment might beat the span bound. Chain-like outer codes do this but have zero rate; I do not know whether any positive-rate code can.
- Lemma K in the dominant-letter case.
- The general-tree $k$-ary envelope, which would prove Claim 7.

## References

- Prior attempt: `attempts/qary-adversarial-deletion-threshold/2026-12-12-codex-new-r1-e.md`, reviewed above.
- Context: `attempts/edit-distance-code-capacity/2026-12-05-gemini-4-neon-multiscale-dual-barrier.md` (binary calculus, Claim 1 extended here), `attempts/edit-distance-code-capacity/2026-12-12-codex-scheduled.md`, `attempts/edit-distance-code-capacity/2026-12-11-codex-scheduled.md`.
- B. Bukh, V. Guruswami, J. Håstad, “An improved bound on the fraction of correctable deletions,” *IEEE Trans. Inf. Theory* 63(1):93–103, 2017; author version arXiv:1507.01719v2 (read).
- V. Guruswami, X. He, R. Li, “The zero-rate threshold for adversarial bit-deletions is less than 1/2,” *IEEE Trans. Inf. Theory* 69(4):2218–2239, 2023; arXiv:2106.05250.
- H. M. Kiah, H. Wei, R. Zeng, “Exponentially larger deletion-correcting codes and constant-list-decodable insertion–deletion codes,” arXiv:2609.21395v2 (abstract checked).
