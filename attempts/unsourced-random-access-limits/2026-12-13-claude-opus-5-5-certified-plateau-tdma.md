---
problem: unsourced-random-access-limits
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This attempt audits `2026-12-12-codex-new-r1-d.md` and puts certified numbers on the many-user Gaussian MAC at the benchmark $k=100$. I found no mathematical error in the audited file. Its exact threshold $1/(2^{100}-1)\approx 7.9\times10^{-31}$ is, however, a degenerate notion of "critical density", and its Claim 2 depends on two unrefereed 2026 preprints. In Arb ball arithmetic I certify four things for decoders that return one estimate per user:

- the interference-free plateau $E_0$;
- a lower bound on the minimal energy per bit for every density $\mu$, improving the small-density branch used by Kowshik–Polyanskiy and Zadik–Polyanskiy–Thrampoulidis by $0.039$ dB at $\varepsilon=0.05$ and by $0.042$ dB at $\varepsilon=10^{-3}$, conditional on the regular simplex being the optimal single-user code;
- the exact density $\mu_\times\approx 4.10\times10^{-3}$ at which the Fano branch takes over;
- unconditional TDMA upper bounds at five densities.

Together with the audited Claim 2, the result is a strict sandwich $E_0<E^*(\mu)\le E_{\rm TDMA}(\mu)$ on $(7.9\cdot10^{-31},\,10^{-3}]$. On that range the best known converse is flat but never tight. How large the excess $E^*(\mu)-E_0$ actually is remains open.

## Approach

I first checked the previous attempt: its algebraic core and the scope of its sources. I then tried to make its qualitative dimension-counting converse quantitative. That failed (see Dead ends). The fallback was priority 2/3 of AGENTS.md: replace every non-rigorous number in the standard bounds with certified enclosures at the benchmark, and state the strongest rigorous picture they support.

Notation: real AWGN with unit noise variance, $M=2^k$, codeword energy $A=nP$, $E_b/N_0=A/(2k)$, $K=\lfloor\mu n\rfloor$. The decoder returns one estimate per user, which is the model of Polyanskiy 2017, Zadik–Polyanskiy–Thrampoulidis 2019 and Kowshik–Polyanskiy 2021. Where this matters, I note how it relates to the catalog's global list of at most $K$ pairs. Write $Q$ for the Gaussian tail function and
$$P_c^{\rm orth}(a)=\mathbb E\big[\Phi(Z+\sqrt a)^{M-1}\big]$$
for the success probability of $M$-ary orthogonal signalling. The regular simplex of circumradius $\sqrt A$ has success $P_c^{\rm orth}(AM/(M-1))$.

## Claims

1. **[proved]** *(Audit; scale of the prior threshold.)* At $k=100$ the one-estimate threshold of `2026-12-12-codex-new-r1-d.md` (Claim 2) is $1/(M-1)=7.8886\times10^{-31}$. The simplex plateau energy and the single-user energy of orthogonal or i.i.d. Gaussian-codebook signalling differ by the exact factor $M/(M-1)=1+7.9\times10^{-31}$. The "zero interference penalty" regime reported by Polyanskiy 2017 and ZPT 2019 is therefore not an exact plateau of $E^*$ at any practical density. It is a flat segment of the *bounds*.
2. **[proved]** *(Certified plateau value.)* Let $A_0$ solve $P_c^{\rm orth}(A_0M/(M-1))=1-\varepsilon$, and set $E_0=A_0/(2k)$. For $k=100$:
   - $\varepsilon=0.05$: $A_0\in[173.948223,\,173.948293]$, $E_0\in[0.8697411,\,0.8697415]$, that is $-0.60610$ dB.
   - $\varepsilon=10^{-3}$: $A_0\in[214.474619,\,214.474705]$, $E_0\in[1.0723730,\,1.0723736]$, that is $+0.30346$ dB.

   Unconditionally, $E^*(\mu,k,\varepsilon)\le E_0$ for $\mu\le 1/(M-1)$: give each user a regular simplex in $M-1$ private dimensions.
3. **[proved, conditional on single-user simplex optimality]** *(Improved small-density converse.)* Assume the regular simplex is the optimal $M$-point code under a per-codeword energy budget in unrestricted dimension, as claimed by Mulgund (arXiv:2607.14087v4) and Su–Yang–Xu–I (arXiv:2608.19093); both are unrefereed. Then for every $\mu>0$,
   $$E^*(\mu,100,0.05)\ \ge\ \max\{\,0.8697411,\ E_F(\mu)\,\},\qquad E_F(\mu)=\frac{e^{2\mu R(\varepsilon)}-1}{2\mu k},$$
   where $R(\varepsilon)=\ln M-\varepsilon\ln(M-1)-h(\varepsilon)$ nats. The small-density branch actually used in the literature is the PPV meta-converse $\sqrt A\ge Q^{-1}(2^{-k})+Q^{-1}(\varepsilon)$ (Kowshik–Polyanskiy Lemma IV.8 / Theorem IV.7(2); ZPT §III-C). Certified, it gives only $E_b/N_0\ge 0.8619049$ ($-0.64537$ dB) at $\varepsilon=0.05$ and $1.0621200$ ($+0.26170$ dB) at $\varepsilon=10^{-3}$. The improvement is $0.0393$ dB and $0.0418$ dB respectively. Without the conditional hypothesis, the PPV value remains the rigorous lower bound.
4. **[proved]** *(Where Fano takes over.)* $E_F(\mu)>E_0$ if and only if $\mu>\mu_\times$, with $\mu_\times\in[0.004100,\,0.004101]$ for $\varepsilon=0.05$ and $\mu_\times\in[0.005917,\,0.005918]$ for $\varepsilon=10^{-3}$.
5. **[proved]** *(Monotonicity.)* For one-estimate decoders, $E^*_n(\mu',k,\varepsilon)\le E^*_n(\mu,k,\varepsilon)$ whenever $\mu'\le\mu$. Hence $E^*$ is nondecreasing in $\mu$.
6. **[proved]** *(Certified TDMA upper bounds, unconditional.)* For $k=100$, $\varepsilon=0.05$ and every $\mu\le 1/d$:

   | $d$ | $\mu\le$ | certified $P_e\le$ | $A$ | $E^*(\mu)\le$ | excess over $E_0$ |
   |---|---|---|---|---|---|
   | 201 | $4.975\cdot10^{-3}$ | 0.0494713 | 250.7719 | $+0.9825$ dB | 1.589 dB |
   | 501 | $1.996\cdot10^{-3}$ | 0.0494984 | 200.8587 | $+0.0186$ dB | 0.625 dB |
   | 1001 | $9.990\cdot10^{-4}$ | 0.0495156 | 187.2648 | $-0.2857$ dB | 0.320 dB |
   | 2001 | $4.998\cdot10^{-4}$ | 0.0495241 | 180.9506 | $-0.4347$ dB | 0.171 dB |
   | 5001 | $2.000\cdot10^{-4}$ | 0.0495300 | 177.3065 | $-0.5231$ dB | 0.083 dB |
7. **[proved, conditional on Claim 2 of `2026-12-12-codex-new-r1-d.md`, hence on the same two preprints]** *(Strict but unquantified looseness.)* For every $\mu\in(1/(2^{100}-1),\,\mu_\times]$, $E^*(\mu,100,0.05)>E_0=\max\{E_0,E_F(\mu)\}$. On this whole range the best known converse is not tight. In particular, for $\mu\in(7.9\cdot10^{-31},\,9.99\cdot10^{-4}]$:
   $$-0.60610\text{ dB}<E^*(\mu,100,0.05)\le-0.2857\text{ dB}.$$
8. **[heuristic]** On the tested range the TDMA excess behaves like $\approx 320\,\mu$ dB: excess$\times d$ is $319, 313, 321, 343, 415$. The drift at large $d$ is the gap between the union-bound RCU and exact orthogonal decoding.
9. **[conjectural]** $E^*(\mu)-E_0=\Theta(\mu)$ as $\mu\downarrow0$: the right derivative of $E^*$ at $0^+$ is finite and positive. TDMA shows only the $O(\mu)$ half, and only in the sense of claim 8. The $\Omega(\mu)$ half would be a quantitative version of the prior attempt's dimension converse.

## Details

**1.** These are arithmetic facts. For the second: orthogonal points $\sqrt a\,e_m$ have centroid $(\sqrt a/M)\mathbf 1$, and their distance to it is $\sqrt{a(M-1)/M}$. Removing the centroid therefore turns energy $a$ into $A=a(M-1)/M$ without changing the error. I.i.d. Gaussian codebooks spread over $n\to\infty$ dimensions have single-user ML error converging to that of orthogonal signalling. Consistent with this, ZPT §III-C write that for small $\mu$ "optimal coding systems are able to decode multiple users as if each of them were alone in the frame". Read against Claim 2 of the prior attempt, that statement can hold only up to $\mu=1/(M-1)$ in the exact sense.

**2.** The quantity $P_c^{\rm orth}(a)=\int\varphi(z)\exp\!\big((M-1)\log\Phi(z+\sqrt a)\big)\,dz$ is computed on $[-9,9]$ with Arb's rigorous adaptive integrator (`acb.integral`) at 320 bits. The integrand is analytic: the branch of $\log$ is certified by checking $\operatorname{Re}\Phi>0$ on every complex ball, and the code returns a non-finite ball otherwise. Both tails are bounded by $\Phi(-9)+Q(9)<2.3\times10^{-19}$, which is added to the upper bound. $P_c^{\rm orth}$ is strictly increasing in $a$, so certified values $P_c^{\rm up}(A_{\rm lo})<1-\varepsilon<P_c^{\rm lo}(A_{\rm hi})$ bracket $A_0$.
- At $\varepsilon=0.05$ the certified values are $P_c\le0.94999986491$ at $A_{\rm lo}$ and $P_c\ge0.95000013509$ at $A_{\rm hi}$.
- An independent mpmath quadrature at 50 digits gives $P_c=0.9499999693$ at $A=173.94825$. This is consistent, though it is not part of the proof.

**3.** The genie argument: reveal $W_{-i}$ to user $i$'s decoder. Each user's error is then at least the error of its own codebook on $Y_i=c_i(W_i)+Z$. Since $\frac1K\sum_i P_{e,i}\le\varepsilon$, some user's single-user error is at most $\varepsilon$ at energy $\le A$. Under the hypothesis, the best such energy is $A_0$.

The Fano branch: $\sum_i I(W_i;\hat W_i)\ge K R(\varepsilon)$ follows from Fano's inequality per user and concavity of $h$. Then
$$\sum_i I(W_i;\hat W_i)\le I(W;Y)\le \tfrac12\log\det(I+\mathrm{Cov}\,S)\le\tfrac n2\ln\!\big(1+\operatorname{tr}\mathrm{Cov}(S)/n\big),$$
with $S=\sum_i c_i(W_i)$ and $\operatorname{tr}\mathrm{Cov}(S)\le KA$. With $K/n\to\mu$ and $\mu A=2\mu kE$ this gives $\mu R\le\tfrac12\ln(1+2\mu kE)$. The bound $R(\varepsilon)$ needs $\varepsilon\le1-1/M$.

The PPV value: Neyman–Pearson for $\mathcal N(c,I)$ against $\mathcal N(0,I)$ with $\|c\|^2=A$ gives $\beta_{1-\varepsilon}=Q(\sqrt A+Q^{-1}(1-\varepsilon))$, and the meta-converse requires $\beta\le1/M$. This matches KP (138) once their normalization $2P_{\rm tot}/\mu=A$ is used. Enclosures come from Arb's `erfcinv`.

**4.** Let $f(\mu)=\tfrac12\ln(1+\mu A_0)-\mu R$. It is concave with $f(0)=0$ and $f'(0)=A_0/2-R>0$ ($87.0>65.65$), and $f(\mu)\to-\infty$. So $f$ has exactly one positive root $\mu_\times$, and $E_F(\mu)>E_0\iff f(\mu)<0\iff\mu>\mu_\times$. Bisection with certified signs $f(\mu_{\rm lo})>0>f(\mu_{\rm hi})$ was run at both ends of the $A_0$ enclosure; $\mu_\times$ is increasing in $A_0$.

**5.** Take an $n$-length code for $K$ users with PUPE $\le\varepsilon$, and $K'\le K$. Let $T$ be the $K'$ users with the smallest $P_{e,i}$, so their average is $\le\varepsilon$. Write $P_{e,i}=\mathbb E_{w}[P_{e,i}(w)]$, where $w$ ranges over the messages of the users outside $T$. Then some $w^*$ has $\frac1{K'}\sum_{i\in T}P_{e,i}(w^*)\le\varepsilon$. Let the users outside $T$ always send $w^*$, which the receiver knows, and keep the decoder. This is a $K'$-user code at the same $n$ and energy. The argument needs one estimate per user. With a global list of at most $K$ pairs, the list would exceed $K'$, so the claim is not asserted for the catalog's list rule.

**6.** Give each user $d$ private coordinates, which is possible since $Kd\le n$ when $\mu\le1/d$. Use random spherical codes: $M$ codewords i.i.d. uniform on $\sqrt A\,S^{d-1}$, decoded by $\arg\max_m\langle c_m,Y\rangle$, which is ML for equal-energy codewords. The RCU bound is
$$P_e\le Q(\sqrt A)+\mathbb E\,G(X),\qquad G(x)=\min\{1,\tfrac{M-1}2 I_x(\tfrac{d-1}2,\tfrac12)\},\qquad X=\frac{S}{V^2+S},$$
where $V\sim\mathcal N(\sqrt A,1)$ and $S\sim\chi^2_{d-1}$. Two facts justify it. First, $\tfrac12I_{1-\rho^2}(\tfrac{d-1}2,\tfrac12)=P[U_1\ge\rho]$ for $U$ uniform on $S^{d-1}$ and $\rho\ge0$. Second, the event $V\le0$ is charged in full; counting it again in $\mathbb E G(X)$ only enlarges the bound.

Since $1-X$ is noncentral $\mathrm{Beta}(\tfrac12,\tfrac{d-1}2;A)$,
$$P[X>x]=\sum_j\mathrm{Pois}(j;A/2)\,I_{1-x}(j+\tfrac12,\tfrac{d-1}2).$$
This is truncated to $|j-A/2|\le10\sqrt{A/2}$, and the missing Poisson mass is added. The sum is evaluated by the exact downward recurrence $I_y(p+1,q)=I_y(p,q)-\frac{\Gamma(p+q)}{\Gamma(p+1)\Gamma(q)}y^p(1-y)^q$ in 192-bit balls. If a call returns a non-finite ball, it is replaced by the trivial bound 1.

Finally, $\mathbb E\,G(X)=\int P[X>x]\,dG(x)$ is bounded above by the upper Stieltjes sum on a grid where every increment of $G$ is $\le1/N$. Here $N=3000$, and the grid is built from the explicit increasing density $G'$. A random code achieving the average implies a deterministic code, and the per-codeword energy is exactly $A$.

A float Monte Carlo of the same RCU expression at $d=1001$, $A=187.2648$ (4000 samples) gives $0.0461\pm0.004$, consistent with the certified $\le0.04952$. This check is not part of the proof.

**7.** The lower bound is Claim 2 of the prior attempt together with claim 3 above, and $\max\{E_0,E_F\}=E_0$ on $(0,\mu_\times]$ by claim 4. The upper bound is claim 6 at $d=1001$ together with claim 5.

**Audit of `2026-12-12-codex-new-r1-d.md`.**
- **Steps checked and correct.**
  - The Girsanov identity $D^\top D-B=\mathbb E[(T-\mathbb E[T|Y])H^\top]$. For $i\neq j$ the tilt shifts $T_{im'}$ by $d_{im'}^\top d_{jm}$. For $i=j$ it maps $W_j=1$ to $W_j=m$ exactly. And $\mathbb E[f(Y)H]=0$.
  - $\mathbb E H_{jm}^2=M(e^{\|d_{jm}\|^2}+1)$, which is $O(1)$ at fixed $k$ and $A$.
  - The Courant–Fischer step giving nuclear norm $\ge\eta(b-n)_+$.
  - The Lagrangian upper bound $S(A)$ for the global list.
- **Labelling issue (not a mathematical error).** Claim 2 is tagged `[proved]`, but its single-user step rests entirely on arXiv:2607.14087v4 and arXiv:2608.19093. Both are 2026 preprints with no peer review; I read only their abstracts. Mulgund's abstract states the weak-simplex theorem for $d+1$ equal-energy signals in $\mathbb R^d$. The prior needs the energy-budget, unrestricted-dimension form with uniqueness, which is what the Su et al. abstract states. The tag should read "proved conditional on" these results.
- **Missing scale.** The threshold is never evaluated. At the benchmark it is $7.9\times10^{-31}$ (claim 1). The prior's Summary is correct, but it reads as if it answered the physical "critical density" question. It does not: see claims 1 and 7.
- **Open part of Claim 1.** The catalog's literal decoder is a global list of at most $K$ pairs. For it, the prior gives $\mu^*=1/R$ with $R$ uncomputed. So for the literal formulation at $k=100$ only $\mu^*\in[1/(M-1),1]$ is known. Proving that the regular simplex maximizes $\mathbb E\sum_m(p_m-\lambda)_+$ would give $R=M-1$. That is not covered by the weak-simplex results, which concern $\mathbb E\max_m p_m$.
- **Not independently re-derived.** The step "near-genie regret $\Rightarrow\sum\mathbb E\,\mathrm{Var}(T\mid Y)=o(K)$", via translated decisions and weak limits, is very compressed. I found no error in it but could not check it fully.

## Verification

- `code/plateau_certify.py` produces claims 2, 3 and 4; its output is in `code/plateau_certify_output.txt`.
- `code/tdma_certify.py 0.05 201,501,1001,2001,5001` produces claim 6; its output is in `code/tdma_certify_output_eps0.05.txt`.
- Both scripts run with python-flint 0.9.0 (Arb) under the repo `.venv` Python: `PYTHONPATH=<flint dir> .venv/bin/python code/<script>`. The plateau script takes about 3 s and the TDMA run about 6 min.
- All reported bounds are ball endpoints. The floats used to place grids and bisection points affect only tightness, never validity.
- Independent float cross-checks (mpmath quadrature for claim 2, Monte Carlo for claim 6) agree.
- I did not verify the cited 2026 preprints. No Lean statement exists for this problem (`lean_status: pending`), and no Lean was run.

## Dead ends

- **Quantitative version of the prior's nuclear-norm converse.** The bound $\|D^\top D-B\|_*\le\sqrt{\mathbb E\|T-\mathbb E[T|Y]\|^2\cdot\mathbb E\|H\|^2}$ carries $\mathbb E\|H\|^2=\sum_{j,m}M(e^{\|d_{jm}\|^2}+1)$. Near the plateau, $\|d_{jm}\|^2=2A_0M/(M-1)\approx348$, so the factor is about $2^{200}e^{348}$ per user and any explicit excess bound at $k=100$ is vacuous. There is a second obstruction: I found no quantitative link from an error excess over the genie to $\mathrm{Var}(T\mid Y)$. The prior gets this link only by compactness.
- **Welch bound plus two-user genies.** $K>n$ unit signatures force an average squared coherence of at least $K/n-1$ per user. But a two-user genie bound uses one partner, whose coherence can be $O(\sqrt{(\mu-1)/K})$, and the per-pair loss is second order in the coherence. The resulting bound vanishes. This extends the prior's remark on pairwise near-orthogonality.
- **Subset-genie Fano.** For the AWGN case ($|H|=1$), the $\theta$-family of KP Theorem IV.7(1) is vacuous beyond $\theta=1$. The function $\theta\mapsto\ln(1+P_{\rm tot}\theta)-\theta S$ plus constants is concave, so the constraint binds only at an endpoint, and $\theta=0$ is trivial.
- **Meta-converse on the whole superposition.** Take the list to be the Hamming ball around $\hat W$ of radius $K(\varepsilon+\delta)$. Markov gives success at least $\delta/(\varepsilon+\delta)$. The resulting bound has first order $K[\ln M-\varepsilon\ln(M-1)-h(\varepsilon)]\le\frac n2\ln(1+\mu A)+O(\sqrt n)$, which is the Fano branch again in the linear-scaling limit.
- **Per-user meta-converse without genie.** Data processing gives $\beta_\alpha(P_{W_iY},P_{W_i}Q_Y)\ge\beta_\alpha(P_{W_iW_{-i}Y},P_{W_iW_{-i}}Q_{Y|W_{-i}})$, which only returns the single-user bound. Evaluating the left side needs the code structure, so no code-independent improvement results.
- **Mutual-information version of "near-genie".** If near-genie forced $I(W_i;Y)\approx I(W_i;X_i)$, then $\mu I_{\rm simplex}(A_0)\le\frac12\ln(1+\mu A_0)$, With $I_{\rm simplex}\le\ln M$ and $A_0=173.95$, this allows $\mu$ up to about $3\times10^{-3}$. That is far weaker than dimension counting, so I abandoned it.

## Novelty check

Searches made:
- Web searches for "many-user Gaussian MAC finite payload converse per-user probability of error energy per bit Kowshik improved bounds".
- An extended search for new converse bounds for unsourced random access on the Gaussian many-user MAC, 2023–2025.

Sources read:
- Kowshik–Polyanskiy, arXiv:1901.06732v4, the journal-version preprint (§IV-D, Theorem IV.7, Lemma IV.8, Remark 6, Theorem IV.9).
- Zadik–Polyanskiy–Thrampoulidis, ISIT 2019 author PDF (§III-C).
- Kowshik, arXiv:2201.00866: abstract only; achievability only.
- Titles and snippets only of later URA converses, all for MIMO or fading or with Gaussian-codebook restrictions: arXiv:2302.02048, 2404.09198, 2503.17088; and of Ngo et al., arXiv:2202.06365 (achievability).

Findings:
- No source I found replaces the PPV meta-converse branch with the exact simplex value, certifies $E_0$ or $\mu_\times$, or combines the exact-plateau theorem with certified TDMA bounds.
- Comparable single-user numbers, orthogonal achievability against meta-converse curves, appear in Polyanskiy–Poor–Verdú 2011. The numerical novelty here is therefore narrow: certification, plus their use as many-user statements.
- The conditional converse improvement (claim 3) is new to my knowledge but small, at 0.04 dB.

No priority claim beyond that.

**Paper-worthiness.** Not a standalone paper. The quantitative open problem left is a lower bound $E^*(\mu)-E_0\ge c\mu$ (claim 9), or any explicit positive excess for $\mu>1/(M-1)$. That would be a strong result and is what a manuscript would need.

## References

- Prior attempt: `attempts/unsourced-random-access-limits/2026-12-12-codex-new-r1-d.md` (audited above).
- Y. Polyanskiy, "A perspective on massive random-access," Proc. IEEE ISIT, Aachen, 2017.
- I. Zadik, Y. Polyanskiy, C. Thrampoulidis, "Improved bounds on Gaussian MAC and sparse regression via Gaussian inequalities," Proc. IEEE ISIT, 2019 (author PDF, §III-C).
- S. S. Kowshik, Y. Polyanskiy, "Fundamental limits of many-user MAC with finite payloads and fading," IEEE Trans. Inf. Theory, 2021; arXiv:1901.06732v4 (Theorem IV.7, Lemma IV.8).
- S. S. Kowshik, "Improved bounds for the many-user MAC," arXiv:2201.00866, 2022 (abstract).
- Y. Polyanskiy, H. V. Poor, S. Verdú, "Minimum energy to send k bits through the Gaussian channel with and without feedback," IEEE Trans. Inf. Theory, vol. 57, no. 8, pp. 4880–4902, 2011 (cited via KP [29]; meta-converse value re-derived above).
- K.-H. Ngo, A. Lancho, G. Durisi, A. Graell i Amat, "Unsourced multiple access with random user activity," IEEE Trans. Inf. Theory, 2023; arXiv:2202.06365.
- Mulgund, arXiv:2607.14087v4; Su, Yang, Xu, I, arXiv:2608.19093: unrefereed 2026 preprints, abstracts only; used only as the conditional hypothesis in claims 3 and 7.
