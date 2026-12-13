---
problem: noncoherent-mimo-fading-memory
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on `2026-12-12-codex-new-r1-d.md` ("codex"). I
checked its Claim 1 (converse), Claim 2 (achievability, including the stationary transfer) and
Claim 3 (exact pre-log at the two ends) line by line. I found **no mathematical gap**.

| codex claim | verdict |
|---|---|
| 1 | CONFIRMED |
| 2 | CONFIRMED-WITH-REPAIRS |
| 3 | CONFIRMED |

- **Claim 1.** The bound $R(1-\mu)$ was already known under a *peak*-power constraint (Koch–Lapidoth,
  ISIT 2005, Cor. 12; Koch, PhD thesis 2009, Cor. 4.14). Codex cites the ISIT paper. Its
  average-power proof is correct.
- **Claim 2.** The repairs are expository only. Codex compresses the transfer into one paragraph,
  so below I state it as a self-contained quantitative lemma with explicit constants (Lemma T) and
  prove it in full.

Consequences:

- **Stationary SIMO.** For an absolutely continuous spectrum supported on one interval, the
  stationary SIMO pre-log is $\min\{1,R(1-\mu)\}$ for *every* $\mu\in(0,1)$. This answers, for band
  spectra, the question Morgenshtern et al. (2013) called "elusive".
- **Salim–Slock is false.** Their Theorem 1 (PIMRC 2008) fails, and I give a quantitative violation
  of their step (26).
- **Average power, one receive antenna.** Codex's Claim 1 at $R=1$ gives the average-power SISO and
  MISO pre-log converse. Asyhari–Koch–Guillén i Fàbregas (2020) describe that converse only as
  "believed".

## Approach

1. I read `AGENTS.md`, the problem file, both earlier attempts and the code. I formed my own view
   before reading the follow-up attempt's audit.
2. I fetched the primary sources and recorded which version of each I read (see References).
3. I re-derived every step of codex Claims 1–2:
   - the converse and its binning;
   - the coding theorem;
   - the conditional-entropy bound (binomial-window Slepian space);
   - the ideal witness and its uniform conditioning;
   - the transfer: spectral-average representation, choice of carrier, perturbation, homogeneity and
     circle averaging, Bézout, branch entropy;
   - the order of limits.
4. I wrote independent numerical checks (`code/referee_transfer_checks.py`). They test the key
   inequality of Claim 1, the tone-approximation step, the transfer of the witness to the *actual*
   stationary representation, and the homogeneity bound on $\mathbb E\log|J|$ by Monte Carlo.

Notation follows codex: $T=n_T$, $R=n_R$, $S=\{F'>0\}$, $\mu=|S|$, and $q=R-m$.

## Claims

1. **[proved]** (Audit of codex Claim 1: CONFIRMED.) For every spectral distribution $F$ and under
   the average-power constraint, $\Pi_+\le\min\{T,R(1-\mu)\}$.
   - The key inequality is $\log\det(I+c\sum_iD_{x_i}T_n(\mathbf 1_{S})D_{x_i}^*)\ge|S|\sum_k\log(1+c\|x_k\|^2)$,
     and it holds for every input sequence (proof re-derived below).
   - Peak-power predecessor: Koch–Lapidoth ISIT 2005, Cor. 12, eq. (31), $\Pi_{PP}\le n_R\,\mu(\{F'=0\})$;
     also Koch 2009, Cor. 4.14.
   - Codex's new step is the average-power extension, via binning of $\log(1+\|x_k\|^2)$. It is correct.

2. **[proved]** (Corollary of 1, $R=1$; not stated by codex.) For SISO Gaussian fading, and for
   spatially i.i.d. MISO Gaussian fading, $\Pi_{\rm Avg}\le\mu(\{F'=0\})$.
   - The peak-power lower bound (Lapidoth 2005 for SISO; Koch 2009, Cor. 4.15 for MISO) carries over
     to average power, because a peak-power input also meets the average-power constraint.
   - Hence $\Pi_{\rm Avg}=\Pi_{PP}=\mu(\{F'=0\})$ under the hypotheses of those results.
   - Asyhari–Koch–Guillén i Fàbregas (Entropy 2020, Sec. 3, discussion after (24)) state the
     average-power and peak-power pre-logs only as "believed" identical, citing Lapidoth 2005.
   - The novelty status is "not found", not "new". I could not read Lapidoth (2005) in full; see the
     Novelty check.

3. **[proved]** (Lemma T, the quantitative Jacobian transfer; this closes the "sketch-level"
   concern.) Let $\Gamma\in\mathbb C^M$ be a standard proper complex Gaussian vector. Let
   $S:\mathbb C^M\to\mathbb C^n$ be a map whose coordinates are homogeneous quadratic forms in
   $\Gamma$. Let $Y=\sqrt\rho\,S(\Gamma)+Z$ with $Z\sim\mathcal{CN}(0,I_n)$ independent of $\Gamma$.
   Fix a set $\mathcal V$ of $D\le n$ coordinates of $\Gamma$, and let
   $J_{\mathcal V}(\gamma)=\partial S/\partial\Gamma_{\mathcal V}\in\mathbb C^{n\times D}$. Suppose
   that at some $\gamma_0\ne0$ the least singular value of $J_{\mathcal V}(\gamma_0)$ is at least
   $s>0$. Then
   $$h(Y)\ \ge\ n\log(\pi e)+D\log\rho+2D\log s-2D\log\|\gamma_0\|-D(\gamma_{\rm E}+\log2).$$
   Here $\gamma_{\rm E}$ is Euler's constant. The bound holds for every $\rho>0$, with no asymptotics.

4. **[proved]** (Audit of the ideal witness in codex Claim 2.) Take $U_i=z^{iL}$,
   $H_{ri}=c_{ri}z^{(r-i)b}$ for $0\le r-i\le q$, and fading directions $z^j/\sqrt N$ for $j<d=qb$,
   with $L\ge Rb$ and $C$ generic banded.
   - The Jacobian has least singular value at least a constant $\sigma_0(C,m,R)>0$ that does not
     depend on $N$, $b$ or $L$.
   - Codex's segment/group decomposition and its matching
     $i\mapsto i+\min(q,\max(0,A_0+q))$ are correct in both cases ($A_0\ge0$ and $A_0<0$). I
     re-derived both.

5. **[proved]** (Audit of codex Claim 2: CONFIRMED-WITH-REPAIRS.) Suppose $F$ is absolutely
   continuous with $F'>0$ a.e. on one interval of length $\mu\in(0,1)$ and $F'=0$ a.e. elsewhere.
   Then $\Pi_-\ge\max_{1\le m\le T}\min\{m,R(1-m\mu)\}$.
   - The chain is: coding theorem, then Lemma C (conditional entropy), then Lemma T applied to
     codex's spectral-average witness, then the limits.
   - Every link is complete in the Details below.
   - The repairs (R1–R6) are presentation only. None changes a statement or a constant that matters.

6. **[proved]** (Audit of codex Claim 3: CONFIRMED.) In the interval case:
   - $\Pi=T$ for $\mu\le1/T-1/R$;
   - $\Pi=R(1-\mu)$ for $\mu\ge1-1/R$.

   For $T=1$ the two regimes cover $(0,1)$, so the **stationary SIMO pre-log for interval spectra
   is $\min\{1,R(1-\mu)\}$ for every $\mu$**. This is the exact stationary analogue of the
   correlated-block result $\min\{1-1/L,R(1-Q/L)\}$ of Morgenshtern et al. (2013).

   The MIMO threshold $\mu\le1/T-1/R$ is the $Q/N\to\mu$, $N\to\infty$ limit of the condition
   $R\ge T(N-1)/(N-TQ)$ in Koliander et al. (2014, eq. (5)). The stationary model has *identical*
   spectra on all links. That is the stationary counterpart of the equal-colouring case, which
   Koliander et al. list as open in the block model (their Sec. I-B and Sec. VII).

7. **[proved]** (Salim–Slock, PIMRC 2008, Theorem 1 / eq. (29), is false; their step (26) fails
   quantitatively.)
   - Their Theorem 1 gives $1-\mu$ for $n_t=1$, and $4/3$ at $(n_t,n_r,\mu)=(2,3,1/6)$. Claim 6
     gives $\min\{1,R(1-\mu)\}>1-\mu$ for SIMO with $R\ge2$, and $2$ at $(2,3,1/6)$.
   - Their (26), $I(H^n;Y^n)\lesssim n\mu n_t(n_r-n_t)\log{\rm SNR}$, is violated by codex's
     Gaussian input. Using only the Claim 1 inequality and Claim 5,
     $I(H;Y)\ge[\Pi_{\rm codex}-T+R\mu]\,n\log P-o(n\log P)$.
     - SIMO with $\mu\le1-1/R$: this is $R\mu>(R-1)\mu$.
     - At $(2,3,1/6)$: it is $\ge\tfrac12>\tfrac13$.

8. **[numerical]** (Independent checks, `code/referee_transfer_checks.py`, output in
   `code/referee_transfer_checks_output.txt`.) Finite instances only:
   - (A) The Claim 1 inequality holds in 300 random trials. These use bursty powers over 12
     decades, $T\le3$, and interval or two-band $S$. The minimum relative slack is $+1.9\cdot10^{-9}$
     (near-equality at extreme powers, never negative).
   - (B) The binomial-window space has dimension below $(\mu+2\epsilon)M+2$, and captures all
     in-band tones to $\le3\cdot10^{-13}$.
   - (C) In the **actual stationary representation**, the witness Jacobian is close to the ideal one.
     - The density is non-flat, the intervals have width $N^{-4}$, and $a_j$ are true spectral
       averages.
     - After normalisation its distance from the ideal is $10^{-3}$ to $10^{-7}$ in Frobenius
       norm, decreasing in $N$.
     - The normalised $\sigma_{\min}$ equals the ideal $\sigma_0$ to 4 digits.
     - The unnormalised $\sigma_{\min}$ exceeds $\sqrt{N\min_jw_j}\,\sigma_{\rm norm}$.
     - The remainder covariance $T_N-\sum_jw_ja_ja_j^*$ is PSD.
   - (D) The Monte Carlo $\mathbb E\log|J|$ (4000 samples) lies above the Lemma T
     homogeneity/circle-averaging bound in all 4 cases tested. Example: $-19.39$ vs. $-104.16$ for
     $(m,R)=(2,3)$, $N=6$, $D=18$.

9. **(Correction to `2026-12-13-claude-opus-5-5-tone-witness-multiband.md`, Claim 1.)**
   - That file says codex does not cite Morgenshtern et al. (2013). Codex does cite it, in its
     References, for the stationary-versus-block discussion.
   - The closest prior result to codex Claim 1 is Koch–Lapidoth's peak-power bound, which codex also
     cites. Morgenshtern's $R(1-Q/L)$ block converse is only the block analogue.
   - That file's audit verdicts stand. Its Claims 4–5 inherit the transfer. Lemma T applies to them
     verbatim, provided the witness hypotheses (polynomial norm, $\sigma_{\min}\ge N^{-O(1)}$, kept
     tones good) are checked. I did not re-audit those witnesses.

## Details

### Claim 1 (re-derivation)

Fix $x^n$ and put $p_k=\|x_k\|^2$ and $S_c=\{F'\ge c\}$, $0<c<1$.

**The key inequality.**
- Each receive row is, given $x$, $\mathcal{CN}(0,I+K_x)$ with $K_x=\sum_iD_{x_i}T_n(F)D_{x_i}^*$.
- Since $T_n(F)\succeq cT_n(\mathbf 1_{S_c})$ (singular parts only add PSD terms),
  $K_x\succeq c\,\Phi\Phi^*$. Here $\Phi:L^2(S_c;\mathbb C^T)\to\mathbb C^n$,
  $(\Phi f)_k=\sum_ix_{k,i}\int_{S_c}e^{2\pi ik\lambda}f_i(\lambda)\,d\lambda$.
- The nonzero spectrum of $\Phi\Phi^*$ equals that of $\Phi^*\Phi=\sum_kp_ka_ka_k^*$, with
  $a_k(\lambda)=e^{-2\pi ik\lambda}\bar x_k/|x_k|$ restricted to $S_c$.
- Over the full circle the $a_k$ are orthonormal. So for every unit $e$ supported in $S_c$,
  $\sum_k|\langle a_k,e\rangle|^2\le1$ (Bessel).
- Take an eigenbasis $(e_j)$ of the finite-rank operator $\sum_kp_ka_ka_k^*$ on its range,
  $\mathrm{span}\{a_k:p_k>0\}$. Concavity of $t\mapsto\log(1+ct)$, with weights
  $|\langle a_k,e_j\rangle|^2$ and the leftover weight placed at $0$, gives
  $\log(1+c\lambda_j)\ge\sum_k|\langle a_k,e_j\rangle|^2\log(1+cp_k)$.
- Summing over $j$ and using $\sum_j|\langle a_k,e_j\rangle|^2=\|a_k\|^2=|S_c|$ (for $p_k>0$) gives
  $\log\det(I+K_x)\ge|S_c|\sum_k\log(1+cp_k)$.

**Output side.**
- Put $B_k=\lfloor\log(1+p_k)\rfloor$. Then
  $h(Y_k)\le H(B_k)+R\log(\pi e)+R\,\mathbb E[B_k+1]$, because
  $\mathbb E[|Y_{k,r}|^2\mid B_k]=1+\mathbb E[p_k\mid B_k]<e^{B_k+1}$.
- A geometric maximum-entropy bound and Jensen give
  $\sum_kH(B_k)\le n[1+\log(1+\log(1+P))]$.

**Combining.**
- Use $\log(1+cp)\ge\log(1+p)+\log c$ and $\frac1n\sum_k\mathbb E\log(1+p_k)\le\log(1+P)$.
- This gives $I(X^n;Y^n)\le nR(1-|S_c|)\log(1+P)+n\,O(\log\log P)+nR\log(1/c)$, uniformly in $n$.
- Fano bounds the operational capacity by $\limsup_n\frac1n\sup I$. Let $c\downarrow0$.
- The coherent bound $T\log(1+RTP)$ is standard. No gap.

Claim 2 is Claim 1 with $R=1$; the MISO case is $R=1$ and any $T$.

### Lemma T (proof)

Let $J_0=J_{\mathcal V}(\gamma_0)$. Let $Q\in\mathbb C^{n\times D}$ be an orthonormal basis of its
column space, $\Pi=QQ^*$, and $f=Q^*S$.

1. **Splitting off the complement.** $h(Y)\ge h(Y\mid\Gamma_{\mathcal V^c})$. Then
   $$h(Y\mid\Gamma_{\mathcal V^c})=h(Q^*Y\mid\Gamma_{\mathcal V^c})+h(\Pi^\perp Y\mid Q^*Y,\Gamma_{\mathcal V^c})\ge h(Q^*Y\mid\Gamma_{\mathcal V^c})+(n-D)\log(\pi e).$$
   The second term is bounded below by revealing $S$: what remains is $\Pi^\perp Z$, which is
   independent of $Q^*Z$.
2. **Dropping the noise.** Since $Q^*Z$ is independent of $\Gamma$,
   $$h(Q^*Y\mid\Gamma_{\mathcal V^c})\ge h(\sqrt\rho f(\Gamma)\mid\Gamma_{\mathcal V^c})=D\log\rho+h(f(\Gamma_{\mathcal V},c)\mid\Gamma_{\mathcal V^c}=c),$$
   averaged over $c$. This uses complex dimension $D$.
3. **Branch entropy.** Fix $c$ and let $g=f(\cdot,c):\mathbb C^D\to\mathbb C^D$. It is polynomial of
   degree $\le2$ with holomorphic Jacobian determinant $J(\cdot,c)=\det(Q^*J_{\mathcal V}(\cdot,c))$.
   Suppose $J(\cdot,c)\not\equiv0$.
   - By Sard, critical values are null.
   - For a regular value $y$, every preimage is isolated, so $\#g^{-1}(y)\le2^D$ by Bézout's bound
     on isolated solutions of $D$ equations of degree $\le2$.
   - The area formula gives the density $p_{g(V)}(y)=\sum_{v\in g^{-1}(y)}p_V(v)/|J(v)|^2$; the real
     Jacobian is $|J|^2$.
   - Hence $h(g(V))=h(V)+\mathbb E\log|J(V)|^2-H(V\mid g(V))$, and $H(V\mid g(V))\le D\log2$.
   - With $h(V)=D\log(\pi e)$ this gives
     $h(f\mid\Gamma_{\mathcal V^c})\ge D\log(\pi e)+2\,\mathbb E\log|J(\Gamma)|-D\log2$.
4. **Homogeneity and circle averaging.** Each entry of $J_{\mathcal V}(\Gamma)$ is a linear form in
   $\Gamma$, because $S$ is a homogeneous quadratic. So $J(\Gamma)$ is a homogeneous polynomial of
   degree $D$ in $\Gamma$.
   - Rotate unitarily so that $e_1=\gamma_0/\|\gamma_0\|$, and write $\Gamma=te_1+\Gamma'$.
   - Then $J(te_1+\Gamma')=J(e_1)\prod_{l=1}^D(t-\rho_l(\Gamma'))$, with
     $J(e_1)=J(\gamma_0)/\|\gamma_0\|^D$.
   - For $t\sim\mathcal{CN}(0,1)$ the circle mean gives $\mathbb E_t\log|t-\rho|\ge\mathbb E\log|t|=-\gamma_{\rm E}/2$.
   - So $\mathbb E\log|J|\ge\log|J(\gamma_0)|-D\log\|\gamma_0\|-D\gamma_{\rm E}/2>-\infty$. In
     particular $J(\cdot,c)\not\equiv0$ for a.e. $c$, which justifies step 3.
   - Finally $|J(\gamma_0)|=\prod_i\sigma_i(J_0)\ge s^D$.

Collecting the steps gives the stated bound. Every step is exact or a standard inequality, with no
$N$-dependent hidden constants.

### Claim 4 (ideal witness)

**Columns of the ideal Jacobian.**
- Fading columns of link $(r,i)$ are the Fourier coordinates $iL+[0,d)$ of row $r$, since
  $z^{iL}\odot z^j/\sqrt N=\varphi_{iL+j}$. They form a coordinate isometry $E_O$.
- The input map is $A_{\rm in}$, with $\|A_{\rm in}\|\le B:=\max_i\sum_r|c_{ri}|$.
- For unit $(u,g)$:
  $\|A_{\rm in}u+E_Og\|^2=\|P_OA_{\rm in}u+g\|^2+\|P_{O^c}A_{\rm in}u\|^2\ge\max\{s_1^2\|u\|^2,(\|g\|-B\|u\|)_+^2\}$,
  with $s_1=\sigma_{\min}(P_{O^c}A_{\rm in})$.

**The unoccupied block.**
- On the unoccupied coordinates $k\in[d,L)$ of each segment, $P_{O^c}A_{\rm in}$ is block diagonal
  over groups $s=k-rb$.
- Each group's matrix is a submatrix of $C$:
  - columns $[0,m-1]\cap[A_0,B_0]$;
  - rows $[0,R-1]\cap[A_0+q,B_0]$;
  - $B_0-A_0+1\ge\lfloor L/b\rfloor\ge R$.
- Codex's shift $t=\min(q,\max(0,A_0+q))$ maps the columns injectively into the rows with
  $0\le t\le q$.
  - If $A_0\ge0$: $i+q\le R-1\le B_0$.
  - If $A_0<0$: $i+t\le m-1+t\le B_0$, using $B_0\ge A_0+R-1$.
- So the group matrix contains a square submatrix with a perfect matching on the band.
- For generic $C$ every such minor is nonzero: distinct matchings give distinct monomials.
- There are finitely many group patterns, so $s_1\ge\min_{\rm patterns}\sigma_{\min}>0$,
  independent of $N$.

**Constant.** Choosing $\|u\|\gtrless\tau:=1/(2(B+1))$ gives
$\sigma_0\ge\min\{s_1\tau,\ \sqrt{1-\tau^2}-B\tau\}>0$.

### Claim 5 (codex Claim 2, the full chain)

**(a) Coding.**
- The input is i.i.d. $\mathcal{CN}(0,\frac P{2m})$ on $m$ antennas, and the decoder statistic is
  the sum of window information densities.
- The $N$-block process $(X_w,Y_w)_w$ is stationary and mixing: $F$ is absolutely continuous, so
  the covariances vanish by Riemann–Lebesgue, and a Gaussian process with vanishing covariances is
  mixing. So the normalised statistic converges to $I(X^N;Y^N)$ by the ergodic theorem.
  Integrability holds because $p(y\mid x)$ is Gaussian with covariance $\succeq I$, and Jensen
  bounds $\log p(y)$ below.
- For an independent wrong codeword, $\mathbb E[e^{\sum_wi_w}\mid Y]=1$, so a union bound with
  threshold $W(I_N-\delta)$ works.
- Expurgating over-power codewords keeps the average-power constraint (the power used is $P/2$).
- Hence $C(P)\ge I(X^N;Y^N)/N$ for every $N$, in particular $N=mL$ with $L=\lceil\log^2P\rceil$.

**(b) Lemma C (conditional entropy).**
- Window: indicator of $[0,N+a)$ convolved with the Binomial$(a,\frac12)$ pmf; its DTFT modulus is
  $\le(N+a)|\cos\pi\nu|^a$.
- With $a=\lceil C_\epsilon\log P\rceil$, every in-band tone lies within
  $(N+a)\cos(\pi\epsilon)^a\le P^{-2}$ of a fixed space of dimension $K\le(\mu+2\epsilon)(N+2a)+2$.
- Given $x$, split each receive row into $W(x)=\sum_ix_i\odot V$ (dimension $\le mK$) and its
  complement.
  - The complement carries expected signal energy $\le\sum_i\frac P{2m}P^{-4}=P^{-3}/2$. Codex's
    "$PP^{-4}/2$" is the same quantity.
  - $d\mapsto d\log(1+A/d)$ is increasing, so we may take $\dim W=mK$.
- Jensen over $x$ then gives
  $h(Y^N\mid X^N)\le RN\log(\pi e)+RmK\log(1+NP/2)+RP^{-3}/2$.

**(c) Witness in the stationary law.**
- Intervals $I_j$ of width $N^{-4}$ are centred at $\theta+j/N$, $0\le j\le d$.
- $w_j=F(I_j)$, and $a_j=w_j^{-1}\int_{I_j}e(\lambda)\,dF$.
- By Cauchy–Schwarz, $T_N(F)\succeq\sum_jw_ja_ja_j^*$. So $H_{ri}=\sum_j\sqrt{w_j}a_jG_{ri,j}+W_{ri}$
  with all Gaussians independent, and $W_{ri}=B\xi_{ri}$.
- Each entry of $a_j$ is within $\pi N^{-3}$ of the corresponding entry of $e(\theta+j/N)$.
- **Choice of $\theta$.** Lebesgue differentiation and $F'>0$ a.e. on the band make the set of
  centres with average density $<1/N$ have measure $o(1)$. For a uniform $\theta$ in a fixed
  sub-range, the expected number of bad $j\le d$ is then $o(N)$, and $\Pr\{$some witness tone
  $j\in\{0,b,\dots,qb\}$ is bad$\}=o(1)$. So some $\theta$ makes all witness tones good and only
  $o(N)$ tones bad.
- **The witness point.**
  - Kept variables: all $mN$ inputs and $G_{ri,j}$ for good $j<d$. So $D=mN+Rm(d-o(N))$.
  - Witness: $U_i=z^{iL}$, $G_{ri,(r-i)b}=c_{ri}/\sqrt{w_{(r-i)b}}$, and all other Gaussians $0$.
  - Then $\|\gamma_0\|^2\le mN+Rm\|C\|_F^2N^5$.
- **Perturbation.**
  - Normalise the fading columns by $1/\sqrt{Nw_j}$. The Jacobian then differs from the ideal one
    (with bad columns deleted, and the carrier a common unitary) by $O(N^{-5/2})$ in Frobenius norm.
  - So $\sigma_{\min}\ge\sigma_0-o(1)$.
  - Undoing the normalisation costs the factor $\min_j\sqrt{Nw_j}\ge N^{-2}$.
- **Applying Lemma T** with $\rho=P/(2m)$ and $s=N^{-2}(\sigma_0-o(1))$:
  $h(Y^N)\ge RN\log(\pi e)+D\log P-O(N\log N)$.

**(d) Limits.**
- $I(X^N;Y^N)\ge[mN+Rm(d-o(N))-RmK]\log P-O(N\log N)$.
- Divide by $N\log P$. Since $N=\Theta(\log^2P)$, $N\log N=o(N\log P)$ and $a=o(N)$.
- $d/N=q\lfloor\beta N/q\rfloor/N\to\beta$.
- Let $P\to\infty$, then $\epsilon\downarrow0$, then $\beta\uparrow\min\{\mu,q/(mR)\}$. The constraint
  $\beta<q/(mR)$ guarantees $L\ge Rb$, and $\beta<\mu$ keeps the grid in the band.
- This gives $\min\{m,R(1-m\mu)\}$.

**Repairs (presentation only; none affects validity).**
- R1. State the representation with the $j=d$ interval included. Say explicitly that the projection
  onto the witness column space is fixed (it does not depend on $\Gamma$).
- R2. State the area-formula/branch-entropy lemma (step 3 of Lemma T) and the Bézout bound for
  *isolated* solutions, with references. Koliander et al. (2014) use the same ingredients for fixed
  $N$ (their Lemma 9 is the subharmonic step).
- R3. Spell out that conditioning is on the *original* non-kept Gaussians, while the rotation is only
  a device for bounding $\mathbb E\log|J|$. Codex says this, tersely.
- R4. Give the explicit constant $\sigma_0$ (Claim 4 above) instead of "bounded left inverse".
- R5. State the coding lemma separately, with the mixing argument.
- R6. Cite Koch–Lapidoth for the peak-power version of Claim 1 in the claim statement itself, not
  only in the References.

### Claim 7 (Salim–Slock)

- Salim–Slock decompose $I(X;Y)=I(X;Y\mid H)-I(Y;H\mid X)+I(H;Y)$ (their (9)).
- For codex's $m$-stream input:
  - $I(X;Y\mid H)\le Tn\log P+O(n)$;
  - $I(Y;H\mid X)\ge R\mu n\log P-o(n\log P)$, by the Claim 1 inequality with $c\downarrow0$;
  - $I(X;Y)\ge\Pi_{\rm codex}\,n\log P-o(n\log P)$.
- Hence $I(H;Y)\ge(\Pi_{\rm codex}-T+R\mu)n\log P-o(n\log P)$, which contradicts (26).
- Their (21)–(22) also fail as finite-$n$ rank statements. $T_n(F)$ has full rank whenever
  $|S|>0$, as codex notes, and the rank is not "$nn_t\mu$". This is harmless as an asymptotic
  heuristic, but (26) is false.

## Verification

- I re-derived all of codex Claims 1–3 by hand (above). I wrote the numerical checks independently.
  Run `python3 code/referee_transfer_checks.py` (under 5 s).
- **What the checks establish.**
  - The Claim 1 inequality on random finite instances.
  - The tone-approximation residuals for three $(N,a,\epsilon,\mu)$.
  - That the transfer of the witness to genuine spectral averages behaves as claimed for
    $N\le20$: perturbation size, $\sigma_{\min}$ preserved, remainder PSD.
  - That the Lemma T lower bound on $\mathbb E\log|J|$ holds in 4 Monte Carlo cases.
- **What they do not establish.** Any asymptotic statement. They are consistency checks of the
  proof's finite ingredients.
- The earlier code (`witness_check.py`, Section A) already confirms the ideal witness's
  $N$-independent $\sigma_{\min}$. I did not rerun it.
- No Lean formalisation (out of scope for this referee pass). No human review.

**Paper-worthiness (IEEE T-IT bar), assuming a second referee agrees.**

| axis | score | note |
|---|---|---|
| Correctness | 5/5 | after a full write-up |
| Novelty | 4 | first stationary SIMO/MIMO pre-log values beyond SISO/MISO; quantitative (growing-$N$) Jacobian method |
| Significance | 4 | answers an open question stated in a T-IT paper; refutes a published conference theorem; exact MIMO pre-log at small Doppler |
| Exposition | 2 | as an attempt file; must be rewritten |

- **Verdict:** Full Paper candidate once written out, ideally with the multi-band extensions and an
  honest statement that the intermediate regime is open.
- **Strongest case for rejection:**
  - Only interval (or finite-union) spectra are covered, and the general-$F$ question posed is not
    answered.
  - The intermediate regime $1/T-1/R<\mu<1-1/R$ is open for $T\ge2$.
  - The proof combines known tools: the Koliander/Morgenshtern Jacobian and subharmonic method,
    Slepian-type concentration, and the Koch–Lapidoth converse. The new ingredient (quantitative
    $\mathbb E\log|J|\ge-O(N\log N)$ with $N=\Theta(\log^2P)$) might be judged routine.
- Under this repository's Lean gate, a manuscript is blocked until the statements are formalised.
  The analytic ingredients (differential entropy of pushforwards, area formula, Bézout) are far
  outside the present lemma base, which is a practical obstacle.

## Dead ends

- **Hunting for a flaw in the transfer.** I tested four failure modes; none occurs.
  - (i) Bad tones among the witness frequencies. Excluded with probability $1-o(1)$ by the random
    carrier.
  - (ii) Non-homogeneity of $J$. This does not arise: there is no line-of-sight term, so the signal
    is bilinear.
  - (iii) Non-isolated fibres. Excluded at regular values; critical values are null.
  - (iv) A hidden $N$-dependence in $\sigma_0$. Excluded: there are finitely many group patterns.
- **First numerical attempt.** It used a band of width $0.4$ with $d/N=1/2$, which pushed witness
  tones outside the band ($w_j=0$). That was my setup error, not a flaw in codex, and I corrected it
  by widening the band. Rows of Section C with "all j good = False" have some $w_j<N^{-5}$. There
  the $N^{-2}$ factor does not apply, but the exact factor $\sqrt{N\min w_j}$ still bounds
  $\sigma_{\min}$.

## Novelty check

**Sources read, with versions.**
- Salim–Slock, PIMRC 2008: Eurecom author copy (publication 2650), full text. Theorem 1 is (4); the
  final bound is (27)–(29).
- Morgenshtern et al.: arXiv:1204.2775v2 (introduction, Sec. I, conclusion). I did not open the
  IEEE T-IT 59(7) 2013 published version.
- Koliander–Riegler–Durisi–Hlawatsch: arXiv:1310.2490v2 (5 Nov 2014; journal version T-IT 60(12),
  2014). Read: abstract, Sec. I-B, Lemma 9, Sec. VII.
- Etkin–Tse, IEEE T-IT 52(4) 2006: published version (author mirror), Secs. VI–VII. Only a lower
  bound is given for nonregular fading. They state that the upper bound of Koch's MISO paper (their
  ref. [23]) may be loose.
- Koch–Lapidoth, ISIT 2005, "Peace pipe" (ETH archive copy): Sec. IV, Cors. 11–13.
- Koch, PhD thesis, ETH 2009 (author-page PDF): Sec. 4.6, Thm. 4.13 and Cors. 4.14–4.15, all under
  *peak* power.
- Asyhari–Koch–Guillén i Fàbregas, Entropy 22(9):971, 2020: Sec. 3. It says the "capacity pre-log of
  MIMO fading channels is unknown", gives Etkin–Tse as the best lower bound, and calls the
  peak = average equality "believed".
- Koliander, PhD thesis, TU Wien 2015: Ch. 1 and the Part I conclusion. It names stationary models
  as future work.
- Dörpinghaus et al.: arXiv:1405.0370v2, introduction (block model).
- Koch–Lapidoth, "Gaussian fading is the worst fading": arXiv:0902.3372, partial.

**Not accessed.**
- Lapidoth 2005 (IEEE T-IT 51(2)): no legitimate full-text route found; known only through the
  secondary statements above.
- Riegler et al. (ISIT 2011) and Koliander et al. (Allerton 2012): abstracts only.

**Searches (2026-12-13).** Stationary SIMO/MIMO pre-log with bandlimited Doppler, 2014–2026; the
Koliander, Riegler and Durisi stationary-fading follow-ups. I found no result giving a stationary
SIMO pre-log larger than SISO, or any exact stationary MIMO pre-log beyond MISO.

**Assessment.**
- Codex Claims 2–3 (and their SIMO corollary) appear new.
- Claim 1 is new only in its average-power form. It could exist unnoticed in Lapidoth (2005) or
  later work.
- No priority is claimed for this file. The results are codex's; this file contributes the
  verification, Lemma T as a self-contained statement, and the corollaries in Claims 2 and 7.

## References

**Prior attempts.**
- `attempts/noncoherent-mimo-fading-memory/2026-12-12-codex-new-r1-d.md` (audited).
- `attempts/noncoherent-mimo-fading-memory/2026-12-13-claude-opus-5-5-tone-witness-multiband.md`
  (audit cross-checked; correction in Claim 9).

**Papers.**
- A. Lapidoth, "On the asymptotic capacity of stationary Gaussian fading channels," IEEE Trans.
  Inf. Theory 51(2):437–446, 2005.
- T. Koch, A. Lapidoth, "The fading number and degrees of freedom in non-coherent MIMO fading
  channels: a peace pipe," Proc. IEEE ISIT 2005.
- T. Koch, *On Heating Up and Fading in Communication Channels*, PhD thesis, ETH Zurich, 2009.
- R. Etkin, D. N. C. Tse, "Degrees of freedom in some underspread MIMO fading channels," IEEE Trans.
  Inf. Theory 52(4):1576–1608, 2006.
- U. Salim, D. Slock, "MIMO capacity pre-log for flat fading stationary channels with no CSIR,"
  Proc. IEEE PIMRC 2008.
- V. I. Morgenshtern, E. Riegler, W. Yang, G. Durisi, S. Lin, B. Sturmfels, H. Bölcskei, "Capacity
  pre-log of noncoherent SIMO channels via Hironaka's theorem," IEEE Trans. Inf. Theory
  59(7):4213–4229, 2013; arXiv:1204.2775v2.
- G. Koliander, E. Riegler, G. Durisi, F. Hlawatsch, "Degrees of freedom of generic block-fading
  MIMO channels without a priori channel state information," IEEE Trans. Inf. Theory
  60(12):7760–7781, 2014; arXiv:1310.2490v2.
- G. Koliander, *Information-Theoretic Analysis of Noncoherent ...*, PhD thesis, TU Wien, 2015.
- M. Dörpinghaus, G. Koliander, G. Durisi, E. Riegler, H. Meyr, "Oversampling increases the pre-log
  of noncoherent Rayleigh fading channels," arXiv:1405.0370v2, 2014.
- A. T. Asyhari, T. Koch, A. Guillén i Fàbregas, "Nearest neighbor decoding and pilot-aided channel
  estimation for fading channels," Entropy 22(9):971, 2020.
- T. Koch, A. Lapidoth, "Gaussian fading is the worst fading," arXiv:0902.3372.
