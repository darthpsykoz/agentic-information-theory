---
problem: sum-difference-entropy-ratio
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

The set analogue of this problem is now settled in both directions. Lin–Li (2026) and Bloom's
generalisation show that both exponents in $\sigma^{1/2}\le\delta\le\sigma^2$ are sharp. I tried
to transfer their construction $A=(G\times\{0\})\cup(B\times S)$ to entropy, and it fails for a
structural reason. I prove an exact mixture identity (Claim 2). For the natural entropic version of
the construction, it shows that the ratio $\Delta_+/\Delta_-$ is a mediant of $1$, $\rho(V)$ and
$\rho(T)$, the ratios of the building blocks, up to an error of $O(h(\lambda))$. So the construction
never beats its base block. Taking $\rho(T)\to1$, this gives about $1.045$ for Lin–Li's block and
$0.869$ for Bloom's block. Both are on finite groups and both are weaker than the integer witnesses
already in the attempt log.

Two further points:
- I record a missed primary source, Makkuva–Wu, *Proposition 1*. It already proves that the discrete
  and continuous sharp constants coincide and do not depend on dimension, and it states the problem as
  open.
- I record two numerical dead ends.

The constants $c_{\max}$ and $c_{\min}$ remain open.

## Approach

1. Literature check of the stated target. Has the entropic question been settled since the problem file was written? What does the new sharpness result for sets say?
2. Transfer the Lin–Li / Bloom set construction to random variables and compute the increments exactly.
3. Numerical probes:
   - local refinement of the best integer witness;
   - a lifting from cyclic groups $\mathbb Z_m$ to $\mathbb Z$, which is how the Lin–Li building blocks live, on $\mathbb Z_{12}$ and $\mathbb F_7$;
   - small-support searches.

## Claims

1. **[proved]** *(Literature status, by citation.)*
   - (a) The entropic constants are open as of the latest sources I could find. Makkuva and Wu (arXiv:1601.07498v2, §2) write: "It is unclear if the constants 1/2 and 2 are the best possible."
   - (b) Makkuva–Wu, Proposition 1, proves that $c_{\min}$ and $c_{\max}$ are the same for $\mathbb Z^n$-valued and $\mathbb R^n$-valued i.i.d. pairs, and that they do not depend on $n$. So the "continuous related question" in the problem file is the same problem, not a separate one.
   - (c) For sets, both exponents are sharp:
     - $\delta\le\sigma^2$: Hennecart–Robert–Yudin's simplex, and Bloom's $B=\{0,1,3\}\subset\mathbb F_7$ variant, which drops the $\sqrt{\log}$ loss.
     - $\sigma\le\delta^2$: Lin–Li 2026.
2. **[proved]** *(Mixture identity.)* Setting:
   - $G,H$ are discrete abelian groups, and $G$ is finite with $L=\log|G|$;
   - $U$ is uniform on $G$, $V$ is any law on $G$, and $T$ is any finite-entropy law on $H$;
   - $I\sim\mathrm{Bern}(\lambda)$ is independent of everything else;
   - $X=(U,0)$ if $I=0$ and $X=(V,T)$ if $I=1$, with $Y$ an i.i.d. copy of $X$.

   Then for both signs,
   $$\Delta_\pm(X)=\lambda(1-\lambda)\,C+\lambda^2\big(\Delta_\pm(V)+\Delta_\pm(T)\big)+e_\pm,\qquad C=L-H(V)+H(T)\ge0,$$
   with $-h(\lambda)\le e_\pm\le 2h(\lambda)$, where $h$ is binary entropy in nats.
3. **[proved]** *(Consequence: the entropic Lin–Li/Bloom construction is inert.)* Write $\rho(Z)=\Delta_+(Z)/\Delta_-(Z)$. Up to the additive errors $e_\pm$, the ratio $\rho(X)$ lies between $\min(1,\rho(V),\rho(T))$ and $\max(1,\rho(V),\rho(T))$. Take $T$ uniform on a Sidon set of size $k$. Then
   $$\Delta_+(T)=\log k-(1-1/k)\log2,\qquad \Delta_-(T)=(1-1/k)\log k,$$
   so $\rho(T)\to1$. With $V$ uniform on a tensor power $B'^{\,d}$, the ratio $\rho(V)=\rho(\mathrm{Unif}(B'))$ does not depend on $d$:
   - Lin–Li's $B'=\{0,1,2,4,5,9\}\subset\mathbb Z_{12}$: $\rho=1.045144\ldots$ (float computation).
   - Bloom's $B'=\{0,1,3\}\subset\mathbb F_7$: $\rho=0.869070\ldots$ (float computation).

   So in every parameter regime ($\lambda$, $d$, $k$) the entropic version stays within about $[0.869,1.046]$, up to the $O(h(\lambda))$ terms. The set version reaches exponents $2$ and $1/2$.
4. **[sketch]** *(Cyclic lifting.)* For any law $r$ on $\mathbb Z_m$,
   $$c_{\max}\ \ge\ \frac{\Delta_+(r)+\tfrac12\ln2}{\Delta_-(r)+\tfrac12\ln2}\ \ge\ c_{\min},$$
   with increments in nats computed in $\mathbb Z_m$.
5. **[heuristic]** *(Numerical dead ends.)*
   - Optimising the right side of Claim 4 (sum-dominant direction) over $m\le16$ gives at most $1.01423$, weaker than the recorded witness $1.05357$.
   - L-BFGS started from the 572-point witness of `2026-12-12-codex-scheduled.md` finds no ascent direction.
   - Small-support searches (support $\le 25$) for $c_{\min}$ return the same truncated-geometric optimum, about $0.71166$.

## Details

**1.** I read the following:
- Makkuva–Wu arXiv:1601.07498v2 (9 Sep 2016), §2 and Proposition 1, extracted from the arXiv PDF. Proposition 1 is stated as
  $\tfrac12\le\inf_{U\in\mathbb Z^n}\frac{H(U-U')-H(U)}{H(U+U')-H(U)}=\inf_{X\in\mathbb R^n}\frac{h(X-X')-h(X)}{h(X+X')-h(X)}\le\sup_{\mathbb R^n}=\sup_{\mathbb Z^n}\le2$, and is proved in their Appendix A.
- Madiman–Kontoyiannis arXiv:1508.04089 (submitted version), Corollary 3 / (9). It states the bounds with no sharpness discussion.
- Lin–Li arXiv:2607.27199 (abstract).
- Bloom's note on sums and differences, which digests and generalises Lin–Li.

None of these, nor the two prior attempts, claims a value for $c_{\max}$ or $c_{\min}$. The problem file's statement that constructions stay strictly inside $[1/2,2]$ is still correct. Its "skewed continuous densities" remark is now superseded by the integer witnesses $1.0535686$ and $0.7116521$ certified in `2026-12-12-codex-scheduled.md`.

**2.** We condition on the labels $(I,I')$ and compute each case.
- $(0,0)$: $U\pm U'$ is uniform on $G$, so the conditional entropy is $L$.
- $(0,1)$ and $(1,0)$: for each fixed $(v,t)$, $U\pm v$ is uniform, so $(U\pm V',\pm T')\sim\mathrm{Unif}(G)\otimes\mathrm{law}(\pm T')$, with entropy $L+H(T)$.
- $(1,1)$: $(V\pm V',T\pm T')$ has independent coordinates, with entropy $H(V\pm V')+H(T\pm T')$.

Hence
$$H(X\pm Y\mid I,I')=(1-\lambda)^2L+2\lambda(1-\lambda)(L+H(T))+\lambda^2\big(H(V\pm V')+H(T\pm T')\big).$$
Also $H(X\mid I)=(1-\lambda)L+\lambda(H(V)+H(T))$.

Substitute $H(V\pm V')=H(V)+\Delta_\pm(V)$ and likewise for $T$, then collect terms:
- coefficient of $L$: $(1-\lambda)^2+2\lambda(1-\lambda)-(1-\lambda)=\lambda(1-\lambda)$;
- coefficient of $H(T)$: $2\lambda(1-\lambda)+\lambda^2-\lambda=\lambda(1-\lambda)$;
- coefficient of $H(V)$: $\lambda^2-\lambda=-\lambda(1-\lambda)$.

This gives the main term. For the error, use two bounds:
- $0\le H(X\pm Y)-H(X\pm Y\mid I,I')\le H(I,I')=2h(\lambda)$;
- $0\le H(X)-H(X\mid I)=I(X;I)\le h(\lambda)$.

Together they give $-h(\lambda)\le e_\pm\le2h(\lambda)$. Finally $C\ge0$ because $H(V)\le\log|G|$. ∎

**3.** First the mediant. If $A\ge0$ and $w_\pm>0$, then $(A+w_+)/(A+w_-)$ lies between $1$ and $w_+/w_-$. Here $A=\lambda(1-\lambda)C$ and $w_\pm=\lambda^2(\Delta_\pm(V)+\Delta_\pm(T))$. Also $w_+/w_-$ is a mediant of $\rho(V)$ and $\rho(T)$.

Next the Sidon computation. Let $T$ be uniform on a Sidon set of size $k$.
- $T+T'$ has $k$ atoms of mass $1/k^2$ and $\binom k2$ atoms of mass $2/k^2$. So $H(T+T')=2\log k-(1-1/k)\log2$.
- $T-T'$ has one atom of mass $1/k$ and $k(k-1)$ atoms of mass $1/k^2$. So $H(T-T')=(2-1/k)\log k$.

The increments for $B'^{\,d}$ are $d$ times those of $B'$, so the ratio does not depend on $d$. The numbers come from `code/opus_linli_mixture.py`, which also checks the identity and the error window on $G=\mathbb Z_{12}$, $H=\mathbb Z_{101}$, with $S=\{1,2,4,8,13,21,31,45\}$ (Sidon mod 101) and $\lambda\in\{0.3,0.6,0.9,0.99\}$. All bounds hold. For example, $\lambda=0.99$ gives $\rho(X)=0.86666$ against a block ratio of $0.86488$.

Why the set mechanism has no entropic analogue:
- For sets, $|A-A|$ is dominated by the cross term $G\times(\pm S)$, of size $LK^{1/2}$, while $|A+A|$ is dominated by $(B+B)\times(S+S)$, of size $LK$. A cardinality of a union behaves like a maximum.
- Entropy of a mixture is a probability-weighted *average*, and the cross terms enter $\Delta_+$ and $\Delta_-$ identically (the constant $C$). The only asymmetric contribution is $\lambda^2\Delta_\pm(V\otimes T)$. That contribution is itself bounded by the base ratios, which obey the same factor-2 law.

This strengthens the dead end in `2026-12-12-codex-scheduled.md`, which treated only the uniform measure on the lifted Lin–Li set (ratio $\to1$). Here every mixing weight $\lambda$, every $V$ and every $T$ are covered.

**4.** Let $X=R+mQ$, where $R\sim r$ is lifted to $\{0,\dots,m-1\}$ and $Q$ is an independent discrete Gaussian with $P(Q=z)\propto e^{-z^2/2v}$. Then:
- $X\pm Y$ determines the residue $(R\pm R')\bmod m$.
- Given the residue, $X\pm Y$ is in bijection with $Q\pm Q'+\kappa$. Here $\kappa\in\{-1,0,1\}$ is a carry, a function of $(R,R')$, and so independent of $(Q,Q')$.

Write $Z=Q\pm Q'$. For the cross-entropy bound, compare against the exact discrete-Gaussian law of $Q$ (variance $v$). This gives $H(Q+\kappa)\le H(Q)+\mathbb E\kappa^2/2v$. The same argument for $Z$ (a Gaussian-like law of variance $2v$) gives $H(Z)\le H(Z+\kappa\mid\text{residue})\le H(Z)+o(1)$.

The step I did not write out is that $H(Q\pm Q')-H(Q)\to\tfrac12\ln2$ as $v\to\infty$. It follows from a standard local limit or Riemann-sum argument. Hence $\Delta_\pm(X)\to\Delta_\pm^{\mathbb Z_m}(r)+\tfrac12\ln2$.

The $+\tfrac12\ln 2$ is unavoidable here. Up to $o(1)$, the Gaussian minimises the continuous increment $h(Q+Q')-h(Q)$, by the entropy power inequality. That offset dilutes every cyclic ratio towards $1$.

**5.** Code: `code/opus_search_cyclic.py` and `code/opus_search_integer.py`. Both use L-BFGS on $p=\mathrm{softmax}(\theta)$ with analytic gradients; the gradient check gives error $2\times10^{-7}$ at $N=20$. Random restarts use seeds $0..9$, or $0..7$ for the integer runs, with $\theta\sim N(0,\text{scale}^2)$ and scale 3 for cyclic, 2 for integer.

Best values found:

| Search | Best ratio |
|---|---|
| Cyclic, Claim 4 objective, sum-dominant ($m=3,\dots,13,16$) | $1.01423$ ($m=16$); $1.01414$ ($m=12$) |
| Cyclic, pure group ratio, offset $c=0$ | $1.04780$ ($m=12,24$); $0.71194$ ($m=8$) |
| Integer, sum-dominant (support $N=8,16,40$) | $1.0096$, $1.0119$, $1.0147$ |
| Integer, difference-dominant (support $N=6$) | $0.711658$ |

Notes on the table:
- The pure group ratios ($c=0$) are finite-group ratios only. They are not integer witnesses.
- The $N=6$ difference-dominant optimum has weights $\approx(881.8,101.5,14.8,1.8,0.2)/1000$, the same geometric-like shape as the recorded $0.7116521$ witness.
- At $N=12$ and $N=25$ the searches return dilated or two-scale variants of it, which are worse ($0.7147$, $0.7126$).

`code/opus_refine_witness.py` starts L-BFGS at the certified 572-point witness. The run stops with a line-search failure, and the final law has ratio $1.0535672<1.0535686$ (the $10^{-9}$ smoothing slightly perturbs the start). I read this as "no ascent direction found", not as a proof of local optimality.

## Verification

Commands, run from `attempts/sum-difference-entropy-ratio/code/`:
- `python3 -B opus_linli_mixture.py` checks Claim 2's identity and error window on concrete instances and prints the base ratios of Claim 3.
- `python3 -B opus_search_cyclic.py 1 0.34657359 10 4,12,16` reproduces the Claim 4 numbers.
- `python3 -B opus_refine_witness.py` runs the refinement.
- `python3 -B scheduled_ratios.py` re-runs the earlier integer certificates. They pass.

Scope of what was checked:
- All floating-point outputs are double-precision and are not certified. None of the numbers is used as a bound on $c_{\max}$ or $c_{\min}$. The best rigorous bounds remain $c_{\max}>1.05356863$ and $c_{\min}<0.71165212$ (`2026-12-12-codex-scheduled.md`).
- The problem has `lean_status: pending` and no frozen Lean statement, so no formal verification was attempted. Claim 2 is an elementary chain-rule identity and could be formalised later in `PaperProofs/`, but I did not do it.
- No independent review.

## Dead ends

- **Entropic Lin–Li / Bloom.** See Claims 2–3. The obstruction is precise:
  - the cross-component terms are sign-symmetric;
  - the only asymmetric part is a $\lambda^2$-weighted increment of the building block, which already obeys the factor-2 law and here has ratio $\approx1.045$ or $0.869$.

  Any successful entropic construction must make the *typical* pair asymmetric, not just the extreme ones. This matches the multiplicity conditions in the reductions of `2026-12-12-codex-new-r1-e.md`, Claim 1, and `2026-12-12-codex-scheduled.md`, Claim 2.
- **Tensor powers and digit embeddings.** These leave the ratio unchanged, since increments add. Without a cyclic structure they cannot import finite-group ratios such as $1.0478$ on $\mathbb Z_{12}$: $\mathbb Z_{12}^d$ is not a quotient of $\mathbb Z$. Using coprime moduli via CRT would need laws with the same ratio on infinitely many pairwise-coprime $\mathbb Z_{m_i}$, and I have none.
- **Cyclic lifting (Claim 4).** The Gaussian offset $\tfrac12\ln2$ dominates small-$m$ increments, which are $\le0.67$ nats in the optima found. The result is $\le1.0142$.
- **Continuous simplex / exponential.** Uniform on the simplex in $\mathbb R^n$ behaves like i.i.d. exponentials at large $n$ (heuristic, equivalence of ensembles), giving $\gamma/\ln2\approx0.8327$. That is far from $1/2$, even though the set version, via Rogers–Shephard, gives exactly $1/2$ in the limit. Same average-versus-maximum obstruction.

## References

- Prior attempts: `2026-12-12-codex-new-r1-e.md` (reductions, finite checks), `2026-12-12-codex-scheduled.md` (best certified witnesses, slice identities, Lin–Li uniform-measure dead end). Related: `attempts/k-user-gaussian-interference-channel/2026-12-12-claude-opus-5-5-rational-dof-sumset.md` concerns the ratio $H(U+V)/H(U-V)$ of entropies, not of increments, so its witness does not transfer.
- A. V. Makkuva and Y. Wu, "Equivalence of additive-combinatorial linear inequalities for Shannon entropy and differential entropy," arXiv:1601.07498v2 (2016), §2 and Prop. 1 (I read arXiv v2; I did not consult a journal version).
- M. Madiman and I. Kontoyiannis, "Entropy bounds on abelian groups and the Ruzsa divergence," arXiv:1508.04089 (IEEE Trans. Inf. Theory 64(1), 2018), Corollary 3.
- H. Lin and S. Li, "Settling the optimal exponent relating sumsets and difference sets," arXiv:2607.27199 (2026), abstract.
- T. Bloom, note "Sums and differences," thomasbloom.org/notes/sumdifferences.html (construction $A=(G\times\{0\})\cup(B\times S)$, generalisation via $l_iB-k_iB$, citing Kravitz 2026 for the characterisation).
- F. Hennecart, G. Robert, A. Yudin, "On the number of sums and differences," 1999 (simplex construction, cited via Makkuva–Wu).
- **Novelty check.** I searched for "doubling-difference inequality entropy sharp constant i.i.d.", which is how I found Makkuva–Wu, and read the sources above. I found no prior entropic analysis of the Lin–Li construction; the Lin–Li abstract does not mention entropy. Claim 2 is an elementary computation and I make no priority claim for it. Claim 4 is folklore-level.
