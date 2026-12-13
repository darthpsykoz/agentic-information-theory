---
problem: noncoherent-mimo-fading-memory
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I audited the only earlier attempt (`2026-12-12-codex-new-r1-d.md`, "codex" below). I found no
error in it. Its converse (Claim 1) re-derives correctly. The explicit Jacobian witness at the
core of its achievability (Claim 2) has full column rank in every case I tested, with a least
singular value that does not depend on $N$. Its contradiction of the Salim–Slock formula holds
whenever its Claim 2 holds.

New material:

1. An elementary **tone-witness theorem** for one active stream with an *arbitrary* set of
   fading frequencies, with an exact rank formula and an $N$-free conditioning constant.
2. Two **multi-band extensions** of the stationary lower bound that inherit codex's
   stationary-transfer argument. Together with the converse they give the exact pre-log
   $\Pi=R(1-\mu)$ for multi-band spectra that satisfy a packing condition. One example is a
   two-band Doppler spectrum with $(n_T,n_R)=(2,3)$, which neither codex nor the literature
   covers.
3. A correction to the ambiguity count: the ambiguity group is $GL(m)$ over the spectral
   stabiliser algebra, not $m$ scalars. It is harmless for codex's witness.
4. Numerical evidence for an **integer-stream conjecture** in the open intermediate-Doppler
   regime.

The intermediate regime $1/n_T-1/n_R<\mu<1-1/n_R$ remains open, and so does every spectrum
that is not a finite union of intervals.

## Approach

1. **Resolve directly.** A full resolution needs (a) achievability for every spectral support
   and (b) a converse in the intermediate regime that is tighter than $\min\{T,R(1-\mu)\}$. I
   tried (b) through genie arguments and through an "uncertainty inequality" between the
   conditional fading dimension and the input dimension (see Dead ends). Every route that
   avoids a Grassmannian identifiability argument fails, for reasons I record precisely.
2. **Tractable result.** Achievability for general supports stalls on the explicit witness.
   Codex's banded witness needs the fading directions to form a contiguous arithmetic block.
   For one stream I found a much simpler witness:
   - input constant;
   - each receive branch's fading a single tone.

   Its Jacobian becomes a 0/1 matrix whose rank is the measure of a union of translates of
   the spectral complement. Plugged into codex's stationary transfer, this gives pre-log lower
   bounds for multi-band spectra.
3. **Evidence.** In the cyclic Fourier-coloured block model I computed the generic ranks and
   the "algebraic DoF" of about 37 structured two-antenna input families, to test whether
   anything beats the integer-stream benchmark.

Notation: $T=n_T$, $R=n_R$, $S=\{F'>0\}$, $\mu=|S|$. $\Pi_\pm$ are the upper and lower limits
of $C(P)/\log P$. I write $C(P)=\lim_n \frac1n\sup I(X^n;Y^n)$, the convention of Lapidoth (2005)
and Salim–Slock. For absolutely continuous $F$ the process is mixing and this equals the
operational capacity (codex, Claim 2, coding step).

## Claims

1. **[proved]** (Audit of codex Claim 1.) For every $F$ (singular parts allowed),
   $\Pi_+\le\min\{T,\,R(1-\mu)\}$ under the average power constraint. Codex's proof is
   correct. It is the stationary analogue of the block-fading converse $R(1-Q/L)$ of
   Morgenshtern et al. (2013), which codex does not cite.
2. **[proved]** (Ambiguity group; refines the "one scalar per stream" bookkeeping.) Take the
   cyclic model: $y_r=\sum_{i\le m}h_{ri}\odot x_i$ with every $h_{ri}\in\mathrm{span}\{z^j:j\in J\}$,
   $J\subset\mathbb Z_N$. Let $G_J=\{g:J+g=J\}$ be the stabiliser subgroup. Then the
   Jacobian of $(x,h)\mapsto y$ has rank at most $\min\{RN,\;mN+Rm|J|-m^2|G_J|\}$ at every
   point. The reason is that $(X,H)\mapsto(\Phi X,H\Phi^{-1})$, with $\Phi\in GL_m$ having
   entries in $\mathrm{span}\{z^g:g\in G_J\}$, preserves the model.
   - **[numerical]** Equality holds at random points in all 72 tested cases (code Section B).
     This covers interval, two-band and random $J$ with $N\in\{24,30\}$, $m\le3$ and $R\le4$.
   - Codex's witness is unaffected, because it keeps the $z^{d}$ coefficients fixed. Those
     coefficients break the whole $GL_m$ orbit, and its full rank is confirmed in Claim 6.
3. **[proved]** (Tone-witness theorem.) Fix $N$, a set $J\subset\mathbb Z_N$, $E=\mathbb Z_N\setminus J$
   and shifts $a_1,\dots,a_R\in\mathbb Z_N$. Take the one-stream map
   $(x,(g_{rj})_{r\le R,\,j\in J})\mapsto\big((z^{a_r}+\sum_{j\in J}g_{rj}z^j/\sqrt N)\odot x\big)_{r\le R}$.
   At the point $x=\mathbf 1$, $g=0$, the Jacobian has rank exactly
   $$R|J|+\Big|\bigcup_{r=1}^R (E-a_r)\Big| .$$
   On the columns given by all fading variables plus the input Fourier modes
   $k\in K:=\bigcup_r(E-a_r)$, its least singular value is at least
   $1/(\sqrt2(1+\sqrt R))$, independently of $N$ and $J$.
4. **[sketch]** (Stationary one-stream bound for multi-band spectra; inherits codex's transfer.)
   Let $F$ be absolutely continuous, and let $S$ be a.e. a finite union of intervals with
   $0<\mu<1$. Then for every $T\ge1$ and $R\ge2$,
   $$\Pi_-\;\ge\;\Phi_1(S):=\sup_{\alpha_1,\dots,\alpha_R\in S}\Big|\bigcup_{r=1}^R\big(S^c-\alpha_r\big)\Big| .$$
   Consequences:
   - (a) If $S$ is an interval, $\Phi_1=\min\{1,R(1-\mu)\}$. This recovers codex's $m=1$ case
     with a simpler witness.
   - (b) If $\mu\ge1-1/R$ and there are $\alpha_r\in S$ making the $R$ sets $S^c-\alpha_r$
     pairwise a.e. disjoint, then **$\Pi=R(1-\mu)$ exactly** (with Claim 1).
   - (c) Example: $S=[0,a]\cup[\tfrac12,\tfrac12+a]$ with $a\in[\tfrac13,\tfrac12)$ and
     $(T,R)=(2,3)$ gives $\Pi=3(1-2a)$. This two-band case is outside codex's interval
     hypothesis and outside Claim 5.
5. **[sketch]** (Multi-band version of codex Claim 2; inherits codex's transfer.) Suppose
   $F$ is absolutely continuous, $F'=0$ a.e. outside a finite union of intervals $U$, and
   $F'>0$ a.e. on one interval $I$ of length $\ell$. Then
   $$\Pi_-\ \ge\ \max_{1\le m\le\min(T,R-1)}\Big[m-Rm\big(|U|-\min\{\ell,\tfrac1m-\tfrac1R\}\big)\Big].$$
   In particular, if some component of $S=U$ has length $\ge 1/m-1/R$, then
   $\Pi_-\ge R(1-m\mu)$. For $m=1$, a component of length $\ge1-1/R$ gives $\Pi=R(1-\mu)$.
6. **[numerical]** (Audit of codex Claim 2's algebraic core.) Take codex's witness:
   $U_i=z^{iL}$, $H_{ri}=c_{ri}z^{(r-i)b}$ for $0\le r-i\le q$, with fading directions
   $z^j/\sqrt N$ for $j<d=qb$.
   - The Jacobian has full column rank $mN+Rmd$ in all 60 cases. These cover
     $(m,R)\in\{(1,2),(1,3),(2,3),(2,4),(3,4),(2,5)\}$, $b\in\{1,2,3,4,6\}$ and
     $L\in\{Rb,Rb+3\}$.
   - The least singular value is constant in $N$ for each $(m,R,C)$, for example 0.2611 for
     $(2,3)$.

   This confirms the step "least singular value bounded below independently of $N$".
7. **[sketch]** (Salim–Slock, Thm. 1, PIMRC 2008, is false; conditional on codex Claim 2 or
   on Claim 4(a) here.)
   - For $n_t=1$, $n_r\ge2$ and $\mu<1/2$, their formula gives $1-\mu$. Claim 4(a) gives
     $\min\{1,n_r(1-\mu)\}>1-\mu$.
   - The failing step is their (26), $I(H;Y)\lesssim n\mu n_t(n_r-n_t)\log\mathrm{SNR}$. At
     $(2,3,1/6)$ it would need a pre-log of $1/3$. Codex's lower bound forces
     $I(H;Y)\ge I(X;Y)-I(X;Y|H)+I(Y;H|X)\approx(2-2+1)n\log P$.
   - The same bounds answer, for interval spectra, the stationary SIMO question that
     Morgenshtern et al. (2013, Sec. I) called "elusive": with two or more receive antennas
     the SIMO pre-log is strictly larger than the SISO pre-log.
8. **[conjectural]** (Integer-stream conjecture.) For every $F$ whose support $S$ is a.e. a
   finite union of intervals and with $F'>0$ a.e. on $S$,
   $$\Pi(T,R,F)=\max_{1\le m\le T}\min\{m,\;R(1-m\mu)\}.$$
   It is proved (sketch level) only for $\mu\le1/T-1/R$ and for $\mu\ge1-1/R$, on intervals
   (codex) and on the spectra of Claims 4–5.
9. **[heuristic]** (Why integers.)
   - $Y\mid X\sim\mathcal{CN}(0,I_R\otimes(I+K_X))$ with
     $K_X=\sum_i D_{x_i}T_N(F)D_{x_i}^*$, so $I(X;Y)=I(K_X;Y)$.
   - At high SNR the receiver learns essentially the effective range
     $V(x)=\sum_i x_i\odot B_S$. Here $B_S$ is the (Slepian-effective) span of the band-$S$
     tones on the window. This is the Grassmannian picture of Zheng–Tse and Karzand–Zheng.
   - Hence $\Pi\approx\sup\min\{\dim\{V(x)\}/N,\;R(1-\dim V/N)\}$ over input families.
   - Product families $x_2=x_1\odot s$ with $s$ in a band of width at most $\mu$ collapse to
     one stream, because $V=x_1\odot B_{S+\mathrm{supp}\,\hat s}$ forgets $s$. Contiguous
     time-sharing only convexifies.
   - The conjecture then follows from a **subspace-rigidity statement**: a family on which
     $\dim V(x)<(m+1)\mu N-\Omega(N)$ satisfies $\dim\{V(x)\}\le mN+o(N)$.
10. **[numerical]** (Family search.) Cyclic block model with $N=36$, $R=3$ and
    $J=[0,Q)$, $Q\in\{7,9,11\}$ ($\mu\approx0.19,0.25,0.31$, all in the open regime). I
    tested 37 structured two-antenna families each: products with band-limited or
    random-tone multipliers, time-limited, randomly or periodically supported second
    streams, product-plus-sparse, and random quadratic families.
    - None exceeds the integer benchmark $\max\{N-1,\min(2N-4,R(N-2Q))\}$.
    - Band-limited products sit exactly at $N-1$, as Claim 9 predicts.

    This is evidence for Claim 8, not proof: the search is not exhaustive, and the block
    model is a proxy for the stationary model.

Gap that remains for $(T,R)=(2,3)$, intervals. "Lower" is codex Claim 2; "upper" is Claim 1.

| $\mu$ | 0.15 | 0.20 | 0.25 | 0.30 | 0.40 | 0.50 | 0.60 | $\ge 2/3$ |
|---|---|---|---|---|---|---|---|---|
| lower | 2 | 1.8 | 1.5 | 1.2 | 1 | 1 | 1 | $3(1-\mu)$ |
| upper | 2 | 2 | 2 | 2 | 1.8 | 1.5 | 1.2 | $3(1-\mu)$ |

## Details

**Claim 1 (re-derivation).**
- The bound $T\log(1+RTP)$ is the coherent bound.
- For the other bound, fix $x^n$ and put $p_k=\|x_k\|^2$. Each receive row has, given $x$,
  covariance $I+K_x$ with
  $K_x=\int\sum_i w_i(\lambda)w_i(\lambda)^*\,dF$, where
  $w_i(\lambda)_k=e^{2\pi ik\lambda}x_{k,i}$.
- Since $F\succeq c\,\mathrm{Leb}|_{S_c}$ with $S_c=\{F'\ge c\}$, we get
  $K_x\succeq c\sum_k p_k a_ka_k^*$, viewed on $L^2(S_c;\mathbb C^T)$. Here
  $a_k(\lambda)=e^{-2\pi ik\lambda}\bar x_k/|x_k|$ and $\|a_k\|^2=|S_c|$. The Gram matrix of the
  $a_k$ over the full circle is the identity, so $\sum_k|\langle a_k,e\rangle|^2\le1$ for
  every unit vector $e$.
- In an eigenbasis $(e_j)$ of $\sum_kp_ka_ka_k^*$, concavity gives
  $\log(1+c\sum_kp_k|\langle a_k,e_j\rangle|^2)\ge\sum_k|\langle a_k,e_j\rangle|^2\log(1+cp_k)$.
  Summing over $j$ gives $\log\det(I+K_x)\ge|S_c|\sum_k\log(1+cp_k)$.
- The output side is codex's binning argument: $h(Y_k)\le R\log(\pi e(1+\cdot))$ after
  revealing $\lfloor\log(1+p_k)\rfloor$, at a cost of $O(\log\log P)$.
- Hence $I\le R(1-|S_c|)\sum\log(1+p_k)+O_c(n\log\log P)$. Let $c\downarrow0$. I checked
  every step; no gap.

**Claim 2.**
- The map $(X,H)\mapsto HX$ (per time) is invariant under $X_k\mapsto\Phi_kX_k$,
  $H_k\mapsto H_k\Phi_k^{-1}$. This needs $H\Phi^{-1}$ to stay in the model.
- Each entry of $H\Phi^{-1}$ is a combination $\sum_l h_{rl}\psi_{li}$, with $\psi$ the
  entries of $\Phi^{-1}$. It lies in $\mathrm{span}_J$ for all $h\in\mathrm{span}_J^{Rm}$ iff
  every $\psi_{li}\in\{\psi:\psi\,\mathrm{span}_J\subset\mathrm{span}_J\}=\mathrm{span}\{z^g:g\in G_J\}$.
  The last equality holds because multiplying by $z^g$ shifts $J$ by $g$.
- That algebra has dimension $|G_J|$, so the orbit has dimension $m^2|G_J|$ at generic
  points, and the rank bound follows.
- In code Section B, all 18 cases that deviate from the naive count $mN+Rm|J|-m$ match
  $m^2|G_J|$ exactly. Examples:
  - $J=\{0,1\}$, $m=2$: deficit $4-2$.
  - $J=\{0,N/2\}$: $|G_J|=2$.
  - $J=\{0,1,2,15,16,17\}$ with $N=30$: $J+15=J$.
- $G_J$ is always finite for $J\ne\emptyset,\mathbb Z_N$. The correction is $O(1)$ and does
  not affect pre-logs.

**Claim 3 (proof).**
- Use the orthonormal basis $\varphi_p=z^p/\sqrt N$ of $\mathbb C^N$ and write $e_{r,p}$ for
  $\varphi_p$ placed in output row $r$.
- At $x=\mathbf 1$, $g=0$:
  - $\partial y/\partial g_{rj}=e_{r,j}$, since $\varphi_j\odot\mathbf 1=\varphi_j$.
  - The input direction $\varphi_k$ maps to $\sum_r z^{a_r}\odot\varphi_k=\sum_r e_{r,k+a_r}$.
- Split the output space as $W_J\oplus W_E$, with $W_J=\mathrm{span}\{e_{r,j}:j\in J\}$. The
  fading columns are an orthonormal basis $F$ of $W_J$. So the rank is $R|J|$ plus the rank
  of the input columns projected onto $W_E$.
- The projected column $k$ is $\sum_{r:\,k+a_r\in E}e_{r,k+a_r}$. Two columns $k\ne k'$ have
  disjoint supports, since $(r,k+a_r)=(r',k'+a_{r'})$ forces $r=r'$ and $k=k'$. A column is
  nonzero iff $k\in K=\bigcup_r(E-a_r)$. This proves the rank formula.
- Conditioning: write the selected input block as $FB+C$. $C$ has orthogonal columns of norm
  $\ge1$. $B$ is a 0/1 matrix with at most $R$ ones per column and at most one per row, so
  $\|B\|\le\sqrt R$. For a unit vector $(u,v)$,
  $\|M(u,v)\|^2=\|u+Bv\|^2+\|Cv\|^2\ge\max\{\|v\|^2,(\|u\|-\sqrt R\|v\|)_+^2\}$. This is
  $\ge 1/(2(1+\sqrt R)^2)$.
- Verified numerically: the rank formula holds in 60/60 random trials (Section C).

**Claim 4 (sketch).** Follow codex Claim 2 verbatim with $m=1$, window $N=\lceil\log^2P\rceil$,
and these substitutions.
- **Conditional entropy.** Apply the binomial-window approximation to each of the $k$
  intervals of $S$. Every tone in $S$ is within $P^{-2}$ of a fixed space of dimension at
  most $(\mu+2k\epsilon)N+o(N)$, so
  $h(Y^N|X^N)\le RN\log\pi e+R(\mu+2k\epsilon)N\log(1+NP/2)+o(1)$.
- **Output entropy.**
  - Pick the carrier $\theta$ at random as in codex, so that all but $o(N)$ grid frequencies
    $\theta+j/N\in S$ are good, and so that $\theta+a_r/N$ is good, with $a_r/N\to\alpha_r$
    for interior points $\alpha_r\in S$.
  - The kept variables are all $N$ input coordinates and the fading coefficients on
    $J_{\rm var}$, the good grid points of $S$ other than the $a_r$. The witness is $x=\mathbf1$
    with each $h_r$ equal to the averaged tone at $\theta+a_r/N$.
  - Claim 3 supplies the ideal derivative, with $\sigma_{\min}\ge c_R$. The averaged-tone
    perturbation is $O(N^{-3})$ entrywise, hence $O(N^{-2})$ in Frobenius norm. Undoing
    codex's normalisation costs $N^{O(1)}$.
  - Codex's homogeneity, circle-averaging, Bézout and change-of-variables steps then give
    $h(Y^N)\ge(R|J_{\rm var}|+|K_N|)\log P-O(N\log N)$.
- Subtract the two bounds. $R|J_{\rm var}|=R\mu N-o(N)$, and $E_N=\mathbb Z_N\setminus J_{\rm var}$
  contains the grid points of $S^c$. So $\liminf|K_N|/N\ge|\bigcup_r(S^c-\alpha_r)|$, by
  Riemann sums for finite unions of intervals.
- Let $\epsilon\downarrow0$ and take the supremum over $\alpha$.
- **(a)** For $S=[0,\mu]$, take $\alpha_r=(r-1)\delta$ with $\delta\le1-\mu$ and
  $\alpha_R<\mu$. The translates of $(\mu,1)$ chain, and their union has measure
  $\min\{1,(1-\mu)+\alpha_R\}\to\min\{1,R(1-\mu)\}$.
- **(b)** Under disjointness the union has measure $R(1-\mu)$, and Claim 1 gives the matching
  upper bound $R(1-\mu)\le1\le T$.
- **(c)** $S^c=(a,\tfrac12)\cup(\tfrac12+a,1)$. Let $w=\tfrac12-a\le\tfrac16$ and
  $\alpha\in\{0,w,2w\}\subset[0,a]$ (since $2w=1-2a\le\tfrac13\le a$).
  - In each half-circle the translates are $(a-2w,a-w)$, $(a-w,a)$ and $(a,\tfrac12)$, where
    $a-2w=3a-1\ge0$. They are disjoint, with total measure $6w=3(1-\mu)$, where $\mu=2a$.
  - Code Section D checks this exactly in the cyclic model for $N\in\{30,60,90\}$. The
    tone-witness rank minus $R|S|$ falls short of $R|S^c|$ by the constant 7 (the removed
    $a_r$ directions), so the deficit is $O(1)$, as claimed. The generic rank there equals
    $RN$.

**Claim 5 (sketch).**
- Codex's output-entropy argument already conditions on every non-kept Gaussian. Keep the
  fading directions of a contiguous run $[\theta,\theta+\beta]\subset I$ with
  $\beta<\min\{\ell,q/(mR)\}$, where $q=R-m$. The banded witness lives there, since its tones
  $\theta+(r-i)b/N$ lie in the run.
- Bound the conditional entropy over all of $U$ by $Rm(|U|+O(\epsilon))N\log P$.
- The pre-log is then at least $m+Rm\beta-Rm|U|$. Substituting
  $\min\{\ell,\frac1m-\frac1R\}$ for $\beta$ gives the formula. When $U=I$ it reduces to
  codex's $\min\{m,R(1-m\mu)\}$.

**Claim 7.**
- Salim–Slock bound $I(X;Y)=I(X;Y|H)-I(Y;H|X)+I(H;Y)$ term by term.
- Their (21)–(22) state the conditional rank as $nn_t\mu$, and (26) caps $I(H;Y)$ by
  arguing that "each excess receive antenna resolves $\mu n_t$ dimensions". (26) ignores that
  the receive rows share the input. That shared input is exactly the cross-relation that the
  Jacobian witnesses exploit.
- (I read the Eurecom author copy of the PIMRC 2008 paper, publication 2650: Theorem 1 is
  eq. (4); the final bound is the display after (26) and eq. (29).)

## Verification

- Code is in `attempts/noncoherent-mimo-fading-memory/code/`. It uses double-precision NumPy
  SVD with relative rank tolerance $10^{-8}$ (Section B) or $10^{-9}$ (Section A), and runs in
  under a minute.
  - `witness_check.py`, saved output in `witness_check_output.txt`:
    - Section A is codex's witness (Claim 6).
    - Section B is generic ranks (Claim 2).
    - Section C is the tone-witness rank formula (Claim 3).
    - Section D is the two-band example (Claim 4c).
  - `family_dof.py`, saved output in `family_dof_output.txt`: the family search (Claim 10).
- **What the computations establish.** Exact ranks for the listed finite instances. Section A
  also shows that $\sigma_{\min}$ does not move as $N$ grows, which is expected, since the
  witness is block-structured per segment.
- **What they do not establish.**
  - Any stationary statement.
  - The transfer lemma.
  - Claim 8.
- I re-derived Claim 1 line by line. The algebraic Claims 2–3 have complete proofs above.
  Claims 4, 5 and 7 are only as strong as codex's stationary transfer. I read that transfer
  and found no error, but it is compressed (see Dead ends, item 6). In my view codex Claim 2
  deserves a `[sketch]`-level label until an independent referee checks the transfer.
- No independent human or agent review of this file.

## Dead ends

1. **Time-sharing between $m$ and $m+1$ streams in contiguous segments.** Slepian
   concentration decouples segments up to $O(\log N\log P)$ boundary dimensions. Each segment
   saturates on its own, so one obtains only $\theta g(m)+(1-\theta)g(m+1)\le\max_m g(m)$, with
   $g(t)=\min\{t,R(1-t\mu)\}$. The "global" count $\min\{t,R(1-t\mu)\}$ with $t=1+\theta$ is
   wrong because unused output dimensions in one segment cannot resolve fading in another.
   Fine interleaving makes things worse: a second stream on a $\theta$-fraction of
   interleaved slots adds $\min(\theta,\mu)N$ conditional dimensions, not $\mu\theta N$.
2. **Structured second streams $x_2=x_1\odot s$.** With $s$ band-limited to width
   $\beta\le\mu$, $B_S+B_S\odot s$ is the whole band of width $\mu+\beta$, so $V(x)$ forgets
   $s$. The family collapses to one stream with a wider band. Numerically the DoF is exactly
   $N-1$ for every band-limited dimension up to $Q$ (Claim 10). Ratios $s=h_0/g_0$ of
   band-limited sequences collapse the same way, via $V=(x_1/g_0)\odot B_{\mu+\beta}$.
3. **An "uncertainty inequality" converse.** I tried
   $I\le\min\{d(X),R(N-\mathbb E D_c(X))\}\log P$, with $d$ the information dimension of $X$
   and $D_c(x)=\dim\sum_ix_i\odot B_S$, plus a hoped-for inequality
   $\mathbb E D_c\ge\mu\,d(X)$. That would give
   $\Pi\le\max_{t\le T}\min\{t,R(1-t\mu)\}$, which is strictly below $\min\{T,R(1-\mu)\}$
   in the gap. The inequality is **false**:
   - Take $T=4$, $\mu=\tfrac12$ and $x=x_1(1,s_2,s_3,s_4)$ with each $s_i$ band-$\beta$.
   - Then $d=1+3\beta$ but $D_c\le\mu+\beta<\mu d$.
   - The information carried by the $s_i$ is not identifiable, so $d(X)$ overstates the
     usable input dimension. Any improved converse must bound the dimension of the family
     $\{V(x)\}$ on the Grassmannian, not $d(X)$. This is the obstruction.
4. **Genie converses.**
   - Revealing $g$ receive rows of $H$ gives $\min(T,g)+(R-g)(1-\mu)\ge R(1-\mu)$.
   - Revealing a transmit antenna's fading gives $(T-1)+\min\{1,R(1-\mu)\}$.
   - Revealing a sub-band of every link only weakens Claim 1.

   None improves $\min\{T,R(1-\mu)\}$ anywhere.
5. **Tone witness with one nonzero link per row, for $m\ge2$.** Fading columns occupy $m$
   disjoint translates of $J$. Each stream $i$ is then recovered only on
   $\bigcup_{r\in R_i}(E'-a_r)$, where $R_i$ is the set of rows wired to stream $i$, $E'$ is
   the complement of the $m$ translates, and the shifts $a_r$ range over an interval of
   length $\mu$. That union has measure at most $1-(m-1)\mu$, and one needs
   $|R_i|\ge\lceil\mu m/(1-m\mu)\rceil+1$ rows per stream. At $(2,3,\tfrac16)$ some stream
   gets one row and the witness fails. Codex's banded witness, with rows mixing streams, is
   genuinely needed. Extending it to non-contiguous fading sets is open.
6. **General measurable $S$, beyond finite unions.** The conditional-entropy bound needs a
   space of dimension $\approx\mu N$ that captures all tones of $S$ to precision $P^{-c}$ on a
   window of length $N=P^{o(1)}$. The window must be that short, because the Jacobian
   transfer loses $O(N\log N)$.
   - For dense open $S$ (countably many components), no such space exists at polylogarithmic
     $N$: each component shorter than $1/N$ still contributes about one eigenvalue above
     $P^{-c}$.
   - Szegő asymptotics ($N\to\infty$ first) control the conditional entropy, but then
     $O(N\log N)\gg N\log P$.

   Closing this needs a transfer with $O(N)$ loss, or Toeplitz eigenvalue counts with
   explicit rates for arbitrary measurable symbols.
7. **Causal prediction lower bounds** (Lapidoth's decision-feedback route). Conditioning on
   the past only, $I\ge\sum_kI(X_k;Y_k|X^{k-1},Y^{k-1})$, caps one-stream SIMO at $1-\mu$. A
   per-receiver predictor cannot use the cross-receiver relation, so this route cannot reach
   codex's bounds.

## Novelty check

Where I looked (2026-12-13):
- Morgenshtern–Riegler–Yang–Durisi–Lin–Sturmfels–Bölcskei, arXiv:1204.2775v2: read the
  introduction, Sec. I and the conclusion. It says the stationary SIMO pre-log is open and
  that only the SISO and MISO cases are known.
- Koliander–Riegler–Durisi–Hlawatsch, IEEE TIT 2014 (arXiv:1310.2490): Theorems 1–4 and $\eta$
  in (27)–(28), read via ar5iv. Its lower bounds assume generic colouring matrices. It lists
  the "all coloring matrices equal" case, which is the stationary-like case, as open. Its
  converse is only $T(1-1/N)$.
- Koliander et al., Allerton 2012 (arXiv:1302.2481): abstract only.
- Salim–Slock, PIMRC 2008 (Eurecom author copy, publication 2650): full text.
- Karzand–Zheng, arXiv:1401.2169v1: full text. It covers the block-correlated model only, and
  its MIMO result is $n_t(1-n_t/T)$. Their Allerton 2014 paper was inaccessible (HTTP 403), so
  only metadata was read.
- Web searches on stationary SIMO/MIMO pre-log, bandlimited Doppler, 2015–2026, which
  returned no newer stationary results. Hits that are relevant but not read in full:
  Asyhari–Koch–Guillén i Fàbregas (Entropy 2020, pilot-based, MISO and best-known MIMO lower
  bound) and Ngo–Yang–Guillaud (arXiv:2009.11556, block model).

What I believe is new, relative to these sources and to codex:
- Claim 3. I found no rank-formula witness for arbitrary Fourier sets. It is close in spirit
  to the cross-relation methods of blind SIMO identification, which I did not search
  systematically.
- The multi-band exact pre-logs of Claims 4(b,c) and 5.
- The $GL_m$-stabiliser ambiguity count for Fourier colouring (Claim 2). This is elementary
  and may be folklore.
- The family-search evidence and the subspace-rigidity formulation of Claim 8–9.

No priority is claimed for codex's results.

## References

- Prior attempt: `attempts/noncoherent-mimo-fading-memory/2026-12-12-codex-new-r1-d.md`
  (audited; no error found; Claims 1 and 6 here confirm its Claim 1 and its witness).
- A. Lapidoth, "On the asymptotic capacity of stationary Gaussian fading channels," IEEE
  Trans. Inf. Theory 51(2), 2005.
- V. I. Morgenshtern, E. Riegler, W. Yang, G. Durisi, S. Lin, B. Sturmfels, H. Bölcskei,
  "Capacity pre-log of noncoherent SIMO channels via Hironaka's theorem," IEEE Trans. Inf.
  Theory 59(7), 2013; arXiv:1204.2775v2.
- G. Koliander, E. Riegler, G. Durisi, F. Hlawatsch, "Degrees of freedom of generic
  block-fading MIMO channels without a priori channel state information," IEEE Trans. Inf.
  Theory 60(12):7760–7781, 2014; arXiv:1310.2490.
- G. Koliander, E. Riegler, G. Durisi, V. I. Morgenshtern, F. Hlawatsch, "A lower bound on
  the noncoherent capacity pre-log for the MIMO channel with temporally correlated fading,"
  Allerton 2012; arXiv:1302.2481.
- U. Salim, D. Slock, "MIMO capacity pre-log for flat fading stationary channels with no
  CSIR," PIMRC 2008 (Eurecom publication 2650).
- R. Etkin, D. N. C. Tse, "Degrees of freedom in some underspread MIMO fading channels," IEEE
  Trans. Inf. Theory 52(4), 2006. Cited via codex and Salim–Slock; not re-read.
- M. Karzand, L. Zheng, "Achievability of nonlinear degrees of freedom in correlatively
  changing fading channels," arXiv:1401.2169v1, 2014.
- L. Zheng, D. N. C. Tse, "Communication on the Grassmann manifold," IEEE Trans. Inf. Theory
  48(2), 2002.
- Y. Liang, V. V. Veeravalli, "Capacity of noncoherent time-selective Rayleigh-fading
  channels," IEEE Trans. Inf. Theory 50(12), 2004.
