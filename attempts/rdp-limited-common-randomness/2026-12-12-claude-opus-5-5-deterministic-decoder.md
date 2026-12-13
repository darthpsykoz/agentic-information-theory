---
problem: rdp-limited-common-randomness
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The problem's scalar Gaussian target (squared error, normalized $W_2^2$, $R_c=0$) is already solved in the
published literature when the decoder may use private randomness. Yan, Wen and Liu (ICML 2022) solved it,
and Qu, Chen, Yu and Xu (arXiv:2504.17236) solved it for every $R_c$. The problem file is outdated on this
point. The problem also counts **deterministic codecs** as $R_c=0$, and earlier work does not cover that
reading. Here I treat the case where the decoder has no private randomness ($R_d=0$), for any $R_c$:

- For the Gaussian source, TV realism with $P<1$ and KL realism in either direction are impossible.
- For squared error and $W_2^2$, I give a closed form. It is feasible iff $P\ge\sigma^2 2^{-2(R+R_c)}$.
- For finite alphabets, I give single-letter formulas for TV and output-first KL realism.

For TV and output-first KL these extend to any decoder private-randomness rate $R_d$. TV at $R_d$ is the
linear interpolation between the near-perfect-realism region of Hamdi–Wagner–Gündüz and the classical
distortion-rate function. All converses are proved. Achievability is sketched by standard soft covering.

## Approach

The earlier attempt `2026-12-12-codex-new-r1-a.md` (abbreviated "codex" below) allows private coins
throughout. I re-derived its main single-letter tool, the "common converse tool" identity, and checked it.
I then asked what the identity gives when the output $Y^n$ is a **function** of $L=(M,K)$, or more generally
when $H(Y^n\mid L)\le nR_d$. A deterministic decoder forces $Y_T$ to be a function of the auxiliary
variable. In TV and KL this produces entropy thresholds. In $W_2$ it produces a feasibility floor
$P\ge D(R+R_c)$, because the output is discrete with at most $2^{n(R+R_c)}$ atoms.

Notation: logs base 2, $S=R+R_c$, $a(r)=1-2^{-2r}$, $D(r)=\sigma^22^{-2r}$, $t=\min(P,1)$. $A(R)$ is the
classical distortion-rate function $\min\{\mathbb E d(X,Y):I(X;Y)\le R\}$. $H^\times(q,p)=-\sum_y q(y)\log p(y)=H(q)+D(q\|p)$
is the cross-entropy. "Deterministic decoder" means $\hat X^n=g_n(M,K)$. The encoder may use private
randomness unless stated otherwise. Perception constraints: unnormalized block TV; $\frac1n D(\cdot\|\cdot)$;
$\frac1n W_2^2$ (Qu et al. Def. 1, eq. (13)). All carry the problem's $o(1)$ slack.

## Claims

0. **[proved] (by citation, primary source read)** With a stochastic decoder, the target
   $R^*(D,P)$ for $\mathcal N(0,\sigma^2)$, MSE, $\frac1nW_2^2$ and $R_c=0$ is known:
   $D^*(R,0,P)=D(R)+[(\sqrt{D(R)}-\sqrt P)_+]^2$. This is Yan–Wen–Liu (ICML 2022), Thm. 1, restated as
   Qu–Chen–Yu–Xu eq. (14). Qu et al. Thms. 1–3 give the single-letter answer for every $R_c$, for any
   square-integrable source, and for vector Gaussians. The problem file's sentence "Only inner and outer
   bounds are known there" is outdated. Qu et al. (Sec. V) leave other distortion and perception measures
   open.
1. **[proved]** *Gaussian (any non-atomic) source, deterministic decoder, any $R,R_c<\infty$, any $n$.*
   The output law $Q$ has at most $2^{n(R+R_c)}$ atoms, so $Q\perp p^n$. Hence
   $\mathrm{TV}(p^n,Q)=1$ and $D(Q\|p^n)=D(p^n\|Q)=\infty$. TV realism with $P<1$ is infeasible, and KL
   realism in either direction is infeasible for every finite $P$. With decoder private randomness, all
   of these are feasible (codex Claims 1–2, Qu et al.).
2. **[proved converse; sketch achievability]** *Finite alphabets, output-first normalized KL,
   deterministic decoder.*
   $$D^*_{\rm det}(R,R_c,P)=\min_{P_{Y|X}}\Big\{\mathbb E d(X,Y):\ I(X;Y)\le R,\ D(q\|p)\le P,\ H^\times(q,p)\le R+R_c+P\Big\},\qquad q=P_Y,$$
   which is $+\infty$ if the constraint set is empty. Equivalently, the constraint is
   $D(q\|p)+[H(q)-R-R_c]_+\le P$. This is codex Claim 2 with $U=Y$. Example: for a uniform binary
   source it is feasible iff $P\ge 1-R-R_c$, and then $D^*_{\rm det}=A(R)$.
3. **[proved converse; sketch achievability; fully proved at $R_c=0$]** *Scalar Gaussian, MSE,
   $\frac1nW_2^2$, deterministic decoder.* Write $b=2^{-2(R+R_c)}$.
   $$D^*_{\rm det}(R,R_c,P)=\begin{cases}\sigma^22^{-2R}+\Big[\sigma\sqrt{a(R+R_c)}-\sigma\sqrt{a(R)}-\sqrt{P-\sigma^2b}\Big]_+^2, & P\ge\sigma^2 b,\\ \text{infeasible}, & P<\sigma^2b.\end{cases}$$
   At $R_c=0$ this reads: feasible iff $P\ge D(R)$, and then $D^*_{\rm det}=D(R)$. That case is achieved by
   an optimal deterministic vector quantizer, so it holds even with a **deterministic encoder**. As
   $R_c\to\infty$ the formula tends to the unlimited-CR value $D(R)+[\sigma-\sqrt P-\sigma\sqrt{a(R)}]_+^2$.
   So with enough common randomness the decoder needs no private randomness.
4. **[proved]** *Comparison.* Whenever the bracket in Claim 3 is positive, it is at least the bracket
   $\sqrt G-\sqrt P$ of the private-randomness answer (Qu et al. Thm. 2, $G=\sigma^2(1+a(R)-2\sqrt{a(R)a(R+R_c)})$).
   So $D^*_{\rm det}\ge D^*$, as it must be. The gap is infinite for $P<\sigma^22^{-2(R+R_c)}$, and
   numerically it can be strictly positive but finite (table below).
5. **[proved for $R+R_c<H(p)$; sketch otherwise]** *Finite alphabets, block TV, deterministic decoder.*
   If $R+R_c<H(p)$ and $P<1$ the problem is infeasible. If $R+R_c>H(p)$:
   $$D^*_{\rm det}=(1-t)B_{\rm det}(R)+tA(R),\qquad B_{\rm det}(R)=\min\{\mathbb E_\pi d(X,Y):\pi\in\Pi(p,p),\ I_\pi(X;Y)\le R\}.$$
   Above the threshold, common randomness does not enter at all. It only decides feasibility.
6. **[proved]** *Finite alphabets, source-first normalized KL, deterministic decoder.* If
   $R+R_c<\log|\mathrm{supp}\,p|$ the problem is infeasible for every $P$. With private decoder
   randomness the answer is $A(R)$ for every $P\ge0$ (codex Claim 1).
7. **[proved converse; sketch achievability]** *Limited decoder randomness $R_d\in[0,\infty]$, finite
   alphabets.* Let $\mathcal B(R,R_c,R_d)$ be the Hamdi–Wagner–Gündüz near-perfect value: minimize
   $\mathbb E d$ subject to $X-V-Y$, $Y\sim p$, $I(X;V)\le R$, $I(Y;V)\le R+R_c$, $H(Y|V)\le R_d$.
   - **(a) Output-first KL.** Minimize $\mathbb E d$ subject to $X-V-Y$, $I(X;V)\le R$,
     $D(P_Y\|p)+[I(Y;V)-R-R_c]_+\le P$, and $H(Y|V)\le R_d$.
   - **(b) TV, for $R<H(p)$.** The answer is $(1-t)\mathcal B(R,R_c,R_d)+tA(R)$.

   Both reduce to codex Claims 1–2 at $R_d=\infty$, to HWG Thm. 6 at $P=0$, and to Claims 2 and 5 at
   $R_d=0$.
8. **[proved converse; sketch achievability]** *Finite alphabets, general transport cost $c$, normalized,
   deterministic decoder.* The answer is codex Claim 3's formula with the extra constraint $Y=\varphi(U)$,
   and $S=R+R_c$:
   $$\min\{\mathbb E d(X,Y):X,Z\sim p,\ X-U-(Z,Y),\ Y=\varphi(U),\ I(X;U)\le R,\ I(Z;U)\le R+R_c,\ \mathbb E c(Z,Y)\le P\}.$$
9. **[heuristic]** For continuous sources, encoder determinism costs nothing beyond decoder determinism.
   The encoder can extract almost-independent private bits from far-down digits of $X^n$. I have not
   proved this, and I do not claim it for finite alphabets. HWG prove encoder randomness is useless only
   for near-perfect realism and $R<H(X)$.

## Details

**Common identity (re-derived; it underlies codex Claims 1–3).** Let $L=(M,K)$, $T\sim\mathrm{Unif}[n]$
be independent, and let $V_t$ be any variables. Then:
- $E_L D(P_{Y^n|L}\|p^n)=I(Y^n;L)+D(Q\|p^n)$.
- Expanding $D(P_{Y^n|L}\|p^n)=\sum_t[-H(Y_t|L,Y^{t-1})+\mathbb E(-\log p(Y_t))]$ gives the following.
  With $V_t=(L,Y^{t-1})$,
  $$\sum_t\big[I(Y_t;V_t)+D(P_{Y_t}\|p)\big]=I(Y^n;L)+D(Q\|p^n),\qquad \sum_t H(Y_t|V_t)=H(Y^n|L).\tag{$*$}$$
- Dropping $Y^{t-1}$ turns $(*)$ into an inequality ($\le$). That is codex's version.
- With $U=(V_T,T)$, the compensation identity $\frac1n\sum_tD(P_{Y_t}\|p)=D(P_{Y_T}\|p)+I(Y_T;T)$ gives
  $n[I(Y_T;U)+D(P_{Y_T}\|p)]\le I(Y^n;L)+D(Q\|p^n)$.
- On the source side, since $Y^n\perp X^n\mid L$ and $X^n$ is i.i.d.,
  $\sum_tI(X_t;L,Y^{t-1})\le\sum_t I(X_t;L,Y^n|X^{t-1})=I(X^n;L)\le nR$.
- The chain $X_t-(L,Y^{t-1})-Y_t$ holds, because $X^n\perp Y^n\mid L$.

So $X_T-U-Y_T$, $I(X_T;U)\le R$ and $H(Y_T|U)=\frac1nH(Y^n|L)$.

**Claim 1.** $Y^n=g_n(M,K)$ takes at most $|\mathcal M||\mathcal K|$ values. The Gaussian law $p^n$ gives
every finite set measure $0$. So $Q$ and $p^n$ are mutually singular, which gives $\mathrm{TV}=1$ and both
KLs $=\infty$. This holds for every $n$, so no $o(1)$ slack helps. ∎

**Claim 2, converse.** The decoder is deterministic, so $H(Y^n|L)=0$ and $I(Y^n;L)=H(Y^n)\le n(R+R_c)$.
Apply $(*)$ with $U=(L,T)$. Then $Y_T$ is a function of $U$, and
$I(Y_T;U)+D(P_{Y_T}\|p)=H^\times(P_{Y_T},p)\le R+R_c+P+\epsilon_n$.
Superadditivity in this orientation, plus convexity, gives $D(P_{Y_T}\|p)\le\frac1nD(Q\|p^n)\le P+\epsilon_n$.
Replace $U$ by $Y_T$ itself: $I(X_T;Y_T)\le I(X_T;U)\le R$, and the output constraints depend only on
$P_{Y_T}$. Finally take $\epsilon_n\to0$:
- the constraint functions $I$, $D(\cdot\|p)$ (on the face $\mathrm{supp}\,q\subseteq\mathrm{supp}\,p$, which
  is forced) and $H^\times$ are continuous on a compact set;
- so limit points of near-feasible $P_{XY}$ are feasible. ∎

The two constraint forms agree. If $H(q)\le S$ the cross-entropy constraint is implied by $D\le P$.
Otherwise the two constraints together are equivalent to $D+(H-S)\le P$.

*Achievability (sketch).* This is codex's Claim 2 scheme with $U=Y$, so the decoder channel is the
identity.
- **Codebook.** Draw $2^{nS}$ words $y^n(m,k)$ i.i.d. $q^n$. Use a likelihood encoder within each seed
  ($R>I(X;Y)$), so the actual joint law is $o(1)$-close in TV to the ideal one.
- **Ideal output law.** The ideal output is $F$, uniform over the words. For a uniform mixture of point
  masses, Jensen over the other words gives
  $D(F\|q^n)\le\mathbb E\log\big(1+1/(2^{nS}q^n(Y^n))\big)$. Since $-\frac1n\log q^n(Y^n)\to H(q)$ with
  bounded increments, this is $n[H(q)-S]_++o(n)$.
- **Expected KL.** Averaged over books, $\mathbb E D(F\|p^n)=\mathbb ED(F\|q^n)+nD(q\|p)$.
- **Transfer to the actual output.** Normalized KL moves from $F$ to the actual output by $o(1)$:
  - both laws live on $(\mathrm{supp}\,q)^n$;
  - cross-entropy changes by at most $n\,\mathrm{TV}\max_{\mathrm{supp}\,q}\log(1/p)$;
  - entropy changes by at most $n\,\mathrm{TV}\log|\mathcal Y|+1$.
- **Choice of book.** By Markov's inequality, some book is simultaneously good. Strictness is removed by
  continuity.

All of this is standard, but it is not written out in full here.

**Claim 3, converse (direct $n$-letter proof, any $n$).** Let $(Z^n,Y^n)$ be an optimal $W_2$ coupling of
$p^n$ and $Q$, attached through a kernel from $Y^n$, so $X^n-L-Y^n-Z^n$. Let
$\tilde X=\mathbb E[X^n|L]$ and $\tilde Z=\mathbb E[Z^n|L]$. Set $nM=\mathbb E\|\tilde X\|^2$ and
$nV=\mathbb E\|Z^n-\tilde Z\|^2$.

1. *MMSE bounds.* From $I(X^n;L)\le nR$ and $I(Z^n;L)\le H(L)\le n(R+R_c)$, Gaussian maximum entropy
   gives $\mathbb E\|X^n-\tilde X\|^2=n(\sigma^2-M)\ge nD(R)$, so $M\le\sigma^2a(R)$, and
   $V\ge\sigma^2b$.
2. *Orthogonality.* $Y^n$ is $\sigma(L)$-measurable, so
   $\mathbb E\|X^n-Y^n\|^2=n(\sigma^2-M)+\mathbb E\|\tilde X-Y^n\|^2$ and
   $n(P+\epsilon)\ge\mathbb E\|Z^n-Y^n\|^2=nV+\mathbb E\|\tilde Z-Y^n\|^2$. In particular $V\le P+\epsilon$.
3. *Triangle inequality in $L^2$.* Using $\|\tilde X-\tilde Z\|\ge|\|\tilde X\|-\|\tilde Z\||$ and
   $\mathbb E\|\tilde Z\|^2=n(\sigma^2-V)$:
   $$\tfrac1n\mathbb E\|X^n-Y^n\|^2\ \ge\ L(M,V):=(\sigma^2-M)+\big[|\sqrt M-\sqrt{\sigma^2-V}|-\sqrt{P+\epsilon-V}\big]_+^2.$$
4. *Minimizing over the box* $M\in[0,\sigma^2a(R)]$, $V\in[\sigma^2b,P+\epsilon]$:
   - $L$ is nonincreasing in $M$. If $\sqrt M\le c:=\sqrt{\sigma^2-V}$ both terms decrease. Otherwise the
     $M$-derivative of $-M+(\sqrt M-c-e)^2$ with $e\ge0$ is $-(c+e)/\sqrt M\le0$. So take
     $M=\sigma^2a(R)$.
   - If $P+\epsilon\ge D(R)$, the choice $V=D(R)=\sigma^2-\sigma^2a(R)\ge\sigma^2b$ makes the bracket
     vanish, giving $L=D(R)$. The classical converse gives the same bound anyway.
   - Otherwise every feasible $V$ has $\sigma^2-V>\sigma^2a(R)$. Then
     $\frac{d}{dV}\big[\sqrt{\sigma^2-V}-\sqrt{P+\epsilon-V}\big]=\tfrac12\big[(P+\epsilon-V)^{-1/2}-(\sigma^2-V)^{-1/2}\big]>0$,
     so take $V=\sigma^2b$.
5. *Limit.* Let $\epsilon\to0$; the formula is continuous in $P$ on $P\ge\sigma^2 b$.

Feasibility requires $\sigma^2b\le V\le P+o(1)$. ∎

*Achievability (sketch).* Take $U\sim\mathcal N(0,1)$, $\tilde X=\sigma\sqrt{a(R)}\,U$ and
$\tilde Z=\sigma\sqrt{a(R+R_c)}\,U$. Set $X=\tilde X+N_1$ and $Z=\tilde Z+N_2$ with independent Gaussian
residuals. Choose $Y=\tilde Z+\theta(\tilde X-\tilde Z)$ with $\theta=\min\{1,\sqrt{(P-\sigma^2b)/G'}\}$, where
$G'=\sigma^2(\sqrt{a(R+R_c)}-\sqrt{a(R)})^2$. This $Y$ is a deterministic function of $U$, and it attains
$L(\sigma^2a(R),\sigma^2b)$. Coding uses:
- a codebook $U^n(m,k)$ of rate $R+R_c$;
- a likelihood encoder at rate $R>I(X;U)$;
- the deterministic decoder output $\varphi(U^n(M,K))$, applied letterwise;
- a *virtual* $Z^n\sim P^n_{Z|U}(\cdot|U^n(M,K))$. It is $o(1)$-close to $p^n$ by soft covering
  ($R+R_c>I(Z;U)$), and is corrected to exactly $p^n$ by a maximal coupling. This exhibits a transport plan
  of normalized cost $\approx\mathbb E(Z-Y)^2\le P$.

The only non-routine step is controlling the unbounded quadratic cost on the small-probability correction
event. Gaussian tails plus expurgation of codewords with $\|U^n\|^2>2n$ handle it. Qu et al.,
App. C, prove a $W_2$ soft-covering lemma of exactly this type. I have not written this out, hence
"sketch".

At $R_c=0$ the proof is complete without soft covering:
- **Converse.** $Q$ has at most $2^{nR}$ atoms, so $W_2^2(p^n,Q)\ge\min_{|C|\le2^{nR}}\mathbb E\min_{c\in C}\|X^n-c\|^2=nD^{(n)}(R)\ge nD(R)$.
  The same holds for the distortion.
- **Achievability.** An optimal deterministic $n$-dimensional quantizer has distortion and
  $\frac1nW_2^2$ both equal to $D^{(n)}(R)\to D(R)$.

**Claim 4.** Put $x=\sigma(\sqrt{a(R+R_c)}-\sqrt{a(R)})\ge0$ and $y=\sigma^2b\le P$. The private bracket
(Qu et al., eqs. (79)–(80) with $r=R$, $r'=R+R_c$) is $\sqrt{x^2+y}-\sqrt P$, because
$\sigma^2(1+a_R-2\sqrt{a_Ra_S})=x^2+\sigma^2(1-a_S)$. The deterministic bracket is $x-\sqrt{P-y}$.
Now $\sqrt{x^2+y}-x=y/(\sqrt{x^2+y}+x)$ and $\sqrt P-\sqrt{P-y}=y/(\sqrt P+\sqrt{P-y})$. If $x>\sqrt{P-y}$,
then $x^2+y>P$, so $\sqrt{x^2+y}+x>\sqrt P+\sqrt{P-y}$. That gives
$\sqrt{x^2+y}-\sqrt P\le x-\sqrt{P-y}$. ∎

The $R_c\to\infty$ limit uses $a(R+R_c)\to1$ and $b\to0$.

**Claim 5.** *Infeasibility.* $\mathrm{TV}(p^n,Q)\ge p^n((\mathrm{supp}\,Q)^c)\ge1-\max_{|S|\le2^{n(R+R_c)}}p^n(S)\to1$.
This is the strong converse of fixed-length lossless coding (a typical-set count) for $R+R_c<H(p)$. ∎

*Formula, converse.* Use codex's Claim 1 split: $E=\{Q>2^{\sqrt n}p^n\}$, $Q(E)\le P+o(1)$. Selection
by $Y^n$ preserves both $X^n-L-Y^n$ and $Y^n=g(L)$. On $E^c$, $(*)$ gives $Y_T=\varphi(U)$, $P_{Y_T}\to p$,
$I(X_T;U)\le R+o(1)$ and $H(P_{Y_T})\le R+R_c+o(1)$. Replacing $U$ by $Y_T$ and passing to a limit gives
conditional distortion $\ge B_{\rm det}(R)-o(1)$. On $E$ it is $\ge A(R)-o(1)$. Then minimize
$(1-b)B_{\rm det}+bA$ over $b\le t$. I re-checked each step of codex's split (domination bound
$\log(1/a)$, preservation of the Markov chain, compactness), but it is not independently written out here.
Hence "sketch".

*Formula, achievability.* Time-share, with a 1-bit branch flag sent by the encoder:
- with probability $t$, a classical code;
- with probability $1-t$, a codebook of $2^{n(R+R_c)}$ i.i.d. $p^n$ words, a likelihood encoder for
  $P_{X|Y}$ with $R>I_\pi$, and the identity decoder. Soft covering with $R+R_c>H(p)$ makes the output
  $o(1)$-close to $p^n$ in TV.

**Claim 6.** $D(p^n\|Q)<\infty$ forces $\mathrm{supp}\,Q\supseteq(\mathrm{supp}\,p)^n$, so
$2^{n(R+R_c)}\ge|\mathrm{supp}\,p|^n$. ∎

**Claim 7.** *Converse.* Use $(*)$ with $V_t=(L,Y^{t-1})$. Then $H(Y^n|L)\le\log|\mathcal W|=nR_d$, where
$W$ is the decoder's private seed; this holds also after conditioning on a branch, since it is a support
bound. The rest is as in Claims 2 and 5. $I(Y_T;U)$ now enters through $(*)$ in place of $H(Y_T)$.
Carathéodory bounds the auxiliary alphabet: preserve $P_X$, $P_Y$, $H(X|U)$, $H(Y|U)$ and $\mathbb Ed$.

*Achievability (sketch).* Take the private-randomness scheme of codex Claims 1–2 and replace the
decoder's channel $P^n_{Y|U}(\cdot|u^n)$ by a TV-approximation built from $n(H(Y|U)+\delta)$ uniform bits.
This is source resolvability for a typical $u^n$: the conditional law is a product of $\le|\mathcal U|$
types of letters with total entropy $\approx nH(Y|U)$. For (b), use time-sharing with HWG's scheme.
HWG Thm. 6 is stated for $R<H(X)$, so (b) inherits that restriction.

**Claim 8.** *Converse* as in codex Claim 3, with $Y_T=g_T(L)$ a function of $U=(L,T)$. The virtual
$Z^n$ hangs off $Y^n$, so $I(Z_T;U)\le\frac1nI(Z^n;L)\le R+R_c$. *Achievability* is codex's transport
scheme with decoder map $\varphi$ applied letterwise.

## Verification

- **Code.** `attempts/rdp-limited-common-randomness/code/deterministic_decoder_gaussian.py`, run with
  `python3`, takes about 2 s. Test grid: $\sigma^2=1$, $R\in\{0.1,0.25,0.5,1,1.5\}$,
  $R_c\in\{0,0.25,0.5,1,2\}$, $P\in\{0.02,0.05,0.1,0.3\}$ (33 feasible and 67 infeasible points).
  - The closed form of Claim 3 equals the brute-force minimum of $L(M,V)$ on a $1201\times1201$ grid
    (max difference $0$), and it agrees on which points are infeasible.
  - $D^*_{\rm det}\ge D^*$ (Qu et al. eq. (83) minimized on a grid) at every point.
  - At $R_c=40$ it equals the unlimited-CR value to 6 decimals.
- **Results at $P=0.1$, $\sigma^2=1$.** The deterministic decoder is infeasible at $(R,R_c)=(0.5,1)$,
  while the private answer is $0.5109$. At $(0.25,3)$: $D^*_{\rm det}=0.7311>D^*=0.7293>D(R)=0.7071$.

| $R$ | $R_c$ | $D^*_{\rm det}$ | $D^*$ (private) | $D(R)$ |
|---|---|---|---|---|
| 0.25 | 0 | inf | 0.9824 | 0.7071 |
| 0.25 | 3 | 0.7311 | 0.7293 | 0.7071 |
| 0.5 | 1 | inf | 0.5109 | 0.5000 |
| 1.0 | 0.5 | inf | 0.2519 | 0.2500 |
| 1.5 | 0.5 | 0.1250 | 0.1250 | 0.1250 |

- **Binary KL example.** `code/deterministic_decoder_binary_kl.py` evaluates Claim 2 for $p=\mathrm{Bern}(0.2)$ with Hamming
  distortion, brute force over $P_{Y|X}$ on an $801\times801$ grid. At $R=0.5$, $R_c=0$ it gives
  $D^*_{\rm det}=\infty$ at $P=0.01$, $0.0860$ at $P=0.05$, $0.0610$ at $P=0.1$, and $0.0357=A(R)$ at
  $P=0.3$. So the deterministic-decoder KL region is not degenerate for nonuniform sources.
- **Check of the earlier attempt.** I re-derived codex's common identity and its Claim 2 converse. I also
  re-checked Claim 1 (TV) step by step and its scalar inversion
  $z_D=(\sqrt P+\sqrt{2D-P})/2$, and found no error. Its scalar $R_c=0$ formula matches Qu et al. eq. (14).
- **Lean.** No Lean module was produced. The problem has no frozen statement (`lean_status: pending`).
  The results are asymptotic coding theorems over Gaussian or finite sources, and Core/Bridge has no
  Gaussian MMSE or soft-covering infrastructure. A future formal target is the finite comparison
  inequality of Claim 4, which is elementary real algebra.

## Dead ends

- **Transport with $0<R_d<\infty$.** The auxiliary $V_t=(L,Y^{t-1})$ is what makes $H(Y_T|U)\le R_d$
  single-letterize. But then the virtual reference gives only
  $\sum_tI(Z_t;L,Y^{t-1})\le I(Z^n;L,Y^n)=I(Z^n;Y^n)\le n(R+R_c+R_d)$, not $n(R+R_c)$. Dropping $Y^{t-1}$
  restores $R+R_c$ but loses the $R_d$ constraint, since subadditivity points the wrong way. I could not
  find an auxiliary that does both, so the $W_2$ region at intermediate $R_d$ remains open, even for
  Gaussians.
- **Fully deterministic finite-alphabet codecs.** Claims 2, 5 and 8 allow a stochastic encoder (the
  likelihood encoder). A balanced type-class matching (regular bipartite graphs, Hall's theorem) should
  derandomize the encoder. I only checked the degree counts ($2^{n(R-I)}$ codewords per source sequence,
  $2^{nH(X|Y)}$ source sequences per codeword, target load $2^{n(H(X)-R)}$), not concentration. Left as
  Claim 9's open direction.
- **Source-first KL above $\log|\mathrm{supp}\,p|$.** With a deterministic decoder, codex's trick of
  mixing in $p^n$ with weight $1/n$ cannot be done exactly. Covering every sequence costs rate
  $\log|\mathrm{supp}\,p|$, and making $Q\gtrsim p^n/n$ needs equiprobable groups. Not resolved.

## References

- Prior attempt: `attempts/rdp-limited-common-randomness/2026-12-12-codex-new-r1-a.md` (checked and
  extended; its private-randomness Claims 1–3 are the $R_d=\infty$ cases here).
- X. Qu, J. Chen, L. Yu, X. Xu, "Rate-distortion-perception theory for the quadratic Wasserstein space,"
  arXiv:2504.17236v1 (2025). I read v1 in full text: Def. 1, eqs. (13)–(14) and (25)–(29), Thms. 1–3,
  eqs. (79)–(83), and Sec. V. The decoder there is stochastic.
- Z. Yan, F. Wen, P. Liu, "Optimally controllable perceptual lossy compression," ICML 2022, Thm. 1 (cited via
  Qu et al. eq. (14); not re-read).
- Y. Hamdi, A. B. Wagner, D. Gündüz, "The rate-distortion-perception trade-off: The role of private
  randomness," arXiv:2404.01111v1 (ISIT 2024 submission). I read its Theorem 6 and its $R_d$ model via the
  HTML version: near-perfect realism only, $R<H(X)$.
- A. B. Wagner, "The rate-distortion-perception tradeoff: The role of common randomness,"
  arXiv:2202.04147v1. Def. 1 checked: the decoder is privately randomized.
- W. Wang, S. Shao, R. Li, J. Qian, J. Chen, B. Xia, arXiv:2611.04693 (2026): vector Gaussian, limited CR,
  $W_2$. Abstract only.
- P. A. Stavrou, G. Serra, M. Kountouris, survey arXiv:2607.17232 (2026), Sec. II-B. It mentions
  deterministic decoders only as motivation.
- **Novelty check.**
  - I read the sources above.
  - I searched the web for "rate-distortion-perception" together with "deterministic decoder", "private
    randomness" and "limited common randomness Wasserstein Gaussian imperfect realism", up to December
    2026.
  - None of them gives an imperfect-realism ($P>0$) result for a decoder without private randomness, or
    for limited $R_d$. Qu, Wagner and Wang use stochastic decoders. HWG treat only near-perfect realism.
  - The $R_c=0$ case of Claim 3 is a two-line consequence of the quantizer argument in Qu et al. Sec. II-A
    and may be folklore.
  - I make no priority claim.
