---
problem: cq-channel-low-rate-reliability
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The zero-rate question in the problem statement is already answered "yes" in the published literature (Dalai 2013, Theorem 13). I checked that the theorem is in the journal version. I then refereed the binary-input converse of [2026-12-12-codex-new-r1-h.md](2026-12-12-codex-new-r1-h.md) (its Claim 1). I found no error. Its triple-weight parameter cannot be improved by reweighting (Dead ends).

The new result is a one-parameter family. Take any pure-state binary cq channel with overlap $c\in[0.4699,\,0.999]$. Assume that attempt's Claim 2. Then the reliability function equals $\log\frac{2}{1+c^2}-R$ on an explicit interval of rates strictly below the critical rate. The proof is rigorous interval arithmetic. In the very-noisy limit $z=c^2=1-\delta\to1$, the part of $(0,R_{\rm cr})$ where $E$ stays unknown is $\approx(\delta/4)(3\ln(4/\delta)+\tfrac12)\to0$.

## Approach

1. The problem's "first target" is the mixed-state zero-rate identity. Earlier, the codex attempt stated that Dalai's Theorem 13 proves it. I wanted to confirm this against the published version.
2. Claim 1 of the codex attempt is a quantum analog of the Barg–McGregor converse. It uses equal-eigenvalue spectral projections and a Hilbert–Schmidt graph inequality. I checked each step and ran a randomized numerical test.
3. That attempt gave one qutrit example of an exact sub-critical interval. For pure states the triple-overlap exponent is the smallest possible, $\kappa=1/2$, and every relevant quantity has a closed form in $c$. So the existence of an exact window, and where it sits relative to $R_{\rm cr}$, can be certified for a whole family, including the asymptotics.

## Claims

Notation (bits unless said otherwise): binary cq channel $x\mapsto\rho_x$, $z=\operatorname{Tr}\sqrt{\rho_0}\sqrt{\rho_1}$, $b=-\log z$, $a=-\log\frac{1+z}{2}$, $q=\frac{z}{1+z}$, $\tau(v)=\frac12-\sqrt{v(1-v)}$, $R_1=h(\tau(q))$. For $u\in(0,\frac12]$ put $f_x(s)=\operatorname{Tr}\rho_x^{1-s}\rho_{\bar x}^{s}$, $B_u=\max_x f_x(2u)$, $L_u=\max_x f_x(u)$, and
$$\kappa_u=\max\Big\{1+\tfrac{\log B_u}{b},\;2+\tfrac{\tfrac12\log B_u+\log L_u}{b}\Big\}.$$
At $u=1/3$ this reduces to the codex $\kappa=2+\frac{3\log B}{2b}$. $E_\pm$ are the liminf/limsup maximal-error exponents, as in the problem.

1. **[proved]** *(cited reference; scope check)* For every cq channel with no two orthogonal states, $\lim_{R\to0^+}E(R)=\max_P-\sum_{x,x'}P(x)P(x')\log\operatorname{Tr}\sqrt{\rho_x}\sqrt{\rho_{x'}}$. This is Dalai, IEEE T-IT 59(12), 2013, Theorem 13, eq. (91). The question "Decide whether …" in the problem statement is therefore settled affirmatively and is not open.
2. **[proved]** *(referee check)* Claim 1 of `2026-12-12-codex-new-r1-h.md` is correct as stated. Every step checks, including these: positivity of the three-projection traces (from the binary pigeonhole), the bound $A_{ij}\ge c\,z^{d_{ij}}$ (which needs equal weights), the graph inequality $A\le\sqrt{|V|\epsilon A}+\sqrt{|V|\epsilon(A+T)}$, the inequality $K\le 2Dz^{-d}$, and the location of the maximum at $m=d$. It extends verbatim to weights $(\lambda^{1-2u}\mu^u\nu^u)$, giving $T_{ijk}\le B_u^{d-m/2}L_u^{m}$ and the exponent $\kappa_u$ above. One always has $\kappa_u\ge\frac12$, with equality for pure states.
3. **[proved]** *(conditional on Claim 2 of `2026-12-12-codex-new-r1-h.md`)* Let $\rho_x=|\psi_x\rangle\langle\psi_x|$ with $c=|\langle\psi_0|\psi_1\rangle|\in[0.4699,\,0.999]$, so $z=c^2$. Put $R_{\rm right}=a-\frac{bq}{2}$, $p=\frac{1+c}{2}$ and
   $$R_{\rm cr}=E_0'(1)=-\frac{p^2\ln p+(1-p)^2\ln(1-p)}{(p^2+(1-p)^2)\ln2}.$$
   Then $R_1<R_{\rm right}<R_{\rm cr}$, and
   $$E_-(R)=E_+(R)=\log\frac{2}{1+c^2}-R\qquad\text{for all }R\in[R_1,R_{\rm right}].$$
   Together with Renes / Li–Yang above $R_{\rm cr}$, $E$ is known on $[R_1,R_{\rm right}]\cup[R_{\rm cr},C)$. Below $c_0\approx0.469852$ the window is empty ($R_1>R_{\rm right}$).
4. **[sketch]** *(very-noisy pure-state limit; same condition as Claim 3)* Let $\delta=1-c^2\to0$. Then $R_{\rm cr}=\frac{\delta}{4\ln2}(1+O(\delta\log\frac1\delta))$ and
   $$\frac{R_1}{R_{\rm cr}}\approx\frac\delta4\Big(2\ln\frac4\delta+1\Big),\qquad \frac{R_{\rm cr}-R_{\rm right}}{R_{\rm cr}}\approx\frac\delta4\Big(\ln\frac4\delta-\frac12\Big).$$
   So the reliability function of these channels is determined on all of $(0,C)$ except a set of relative measure $O(\delta)$, and it equals the random-coding line $a-R$ on all but an $O(\delta\log\frac1\delta)$ fraction of $(0,R_{\rm cr})$.
5. **[heuristic]** *(floating-point numerics, not certified; reproduces and slightly enlarges the codex example)* For the qutrit example of the codex Claim 3 ($z=4/5$, $\kappa=1/2$), the exact window is $[R_1,R_{\rm right}]\approx[0.0303,\,0.0805]$, with $R_{\rm cr}\approx0.0977$. The codex attempt proved only $[1/25,7/90]$, and its hand bounds check out. Windows also exist for full-rank depolarized pure qubits, e.g. $c=0.8$, $\eta=0.1$: $[0.0312,0.0589]$ with $R_{\rm cr}\approx0.084$. The rigorous statement for the qutrit example is still the codex interval $[1/25,7/90]$.
6. **[heuristic]** In the remaining gap $(R_{\rm right},R_{\rm cr})$ the best available upper bound is the sphere-packing bound, not the energy bound (which is flat at $\kappa bq$ there). The gap between $E_{\rm sp}$ and $a-R$ is small: at most $\approx0.008$ for $c=0.8$ and $0.002$ for $c=0.9$. A quantum straight-line bound would close it completely, giving $E=a-R$ on $[R_1,R_{\rm cr}]$. No such bound exists in the cq literature (see Dead ends).

## Details

**Claim 1.** I read arXiv:1201.5411 v4 (25 Sep 2013; the arXiv comment on v5 says "Updated to published version + bug fixed in Figure 3"). Theorem 13 (eq. (91)) appears in v3, v4 and v5. The upper bound comes from Theorem 12, a two-codeword quantum Chernoff bound with the second-derivative term controlled through the Nussbaum–Szkoła distributions and $\log\lambda_{\min}^{-1}$. That theorem is combined with the combinatorial proof of Shannon–Gallager–Berlekamp II, Thm 4. That proof uses only additivity of $\mu(s)=\sum P_{m,m'}(x,x')\mu_{x,x'}(s)$, convexity, and $\mu'_{x,x'}(1/2)=-\mu'_{x',x}(1/2)$. The last identity holds for $\mu_{x,x'}(s)=\log\operatorname{Tr}\rho_x^{1-s}\rho_{x'}^{s}$ because $\mu_{x,x'}(s)=\mu_{x',x}(1-s)$. The lower bound is Holevo's expurgated bound (quant-ph/9907087). The maximal-error and liminf/limsup conventions match: the converse holds for limsup and expurgation for liminf. I found no published correction of Theorem 13.

**Claim 2.** These are the points I checked, following the codex text.
- *(a)* For a fixed rank-one product triple, each coordinate holds three letters from $\{0,1\}$. Two letters coincide, so the two vectors from the same eigenbasis must be equal, and the local factor is a squared modulus. Hence every rank-one term of $\operatorname{Tr}P_{i\lambda}P_{j\mu}P_{k\nu}$ is $\ge0$. Relaxing $\lambda=\mu=\nu$ with weights $\lambda^{1-2u}\mu^u\nu^u$ therefore gives $T_{ijk}\le\operatorname{Tr}\rho_i^{1-2u}\rho_j^u\rho_k^u=\prod(\text{local})$. The local factors are $1$ on unanimous coordinates, $f_{x_i}(2u)$ on the $d-\frac m2$ coordinates where $i$ is the singleton, and $f_{x_i}(u)$ on the $\frac m2+\frac m2$ coordinates where $j$ or $k$ is the singleton. Asymmetric weights $\beta\ne\gamma$ are never better, by log-convexity of $f$.
- *(b)* In the induction $T/A\le\frac{32(n+1)\epsilon}{c^2}z^{-d}\max_{1\le m\le2d}z^{-\min(m,d)}B_u^{d-m/2}L_u^m$. For $m\ge d$ the log-slope is $\log L_u-\frac12\log B_u\le0$, since $L_u^2\le f(0)f(2u)\le B_u$. So the maximum sits at $m=d$ or at $m\to0$, which gives the two branches of $\kappa_u$.
- *(c)* $\kappa_u\ge\frac12$: log-convexity gives $L_u\ge\sqrt{f_0(u)f_0(1-u)}\ge z$ and likewise $B_u\ge z$. For pure states $f_x\equiv z$ on $(0,1)$, so $\kappa_u=\frac12$ for all $u$.
- *(d)* The Hilbert–Schmidt steps, $\sum_{i\to j}\Lambda_i\le I-\Lambda_j$ (loopless, simple), and the pair lower bound $A_{ij}\ge c z^{d_{ij}}$ are all correct. The last one matches types of the $(0,1)$ and $(1,0)$ coordinate groups, which have equal size for equal-weight words.
- *(e)* The randomized test `code/sanity_graph_inequality.py` (log in `code/sanity_graph_inequality.log`) found no violation. It covers 30 random full-rank qubit channels, $n\le4$, $M\le7$, the pretty-good measurement, and 20 random digraphs each. It tests $0\le A_{ij}\le z^{d_{ij}}$, realness and the bound $0\le T_{ijk}\le B^{(d_{ij}+d_{ik}+d_{jk})/2}$, and the graph inequality in its sharper pre-relaxation form $A\le\sqrt{AX}+\sqrt{Y(A+T)}$. The largest ratio of left side to right side was $0.65$.

I did not independently re-derive the classical truncated-Krawtchouk lemma that Claim 2 of the codex attempt imports from `../dmc-zero-rate-error-exponent/2026-12-12-codex-serial-r1.md`. I did check its positivity mechanism. The relevant step requires $(nv'-i)G$ to have nonnegative Krawtchouk coefficients. This holds iff $\sqrt{s(1-s)}>\frac12-v'$, i.e. iff $s>\tau(v')$, which is the stated band condition. The diagonal is negligible when $h(s)<R$. I did not check the generating-function maximisation. The conclusion has the same form as the Ashikhmin–Barg–Litsyn distance-distribution estimates used by Barg–McGregor.

**Claim 3.** Lower bound: for binary inputs $\max_P E_0(1,P)=-\log\min_P(P_0^2+P_1^2+2P_0P_1z)=a$, attained at the uniform input. Holevo's expurgated bound at $s=1$ (or random coding at $s=1$) gives $E_-(R)\ge a-R$ for every $R<C$.

Upper bound: codex Claim 2 with $v=q$ gives $E_+(R)\le\max\{\kappa bq,\;bq+1-h(q)-R\}$ for $R\ge h(\tau(q))$. Here $bq+1-h(q)=a$. With $\kappa=\frac12$ the maximum is $a-R$ iff $R\le a-\frac{bq}{2}=R_{\rm right}$.

Critical rate: for pure states $\frac12(\rho_0+\rho_1)$ has eigenvalues $p,1-p$, and uniform input is optimal for every $s$. The reason is that $P\mapsto\operatorname{Tr}(\sum_xP_x\rho_x^{1/(1+s)})^{1+s}$ is convex, and the reflection swapping $\psi_0,\psi_1$ is a symmetry. So $E_0(s)=-\log(p^{1+s}+(1-p)^{1+s})$, which is concave since it is minus a log-sum-exp. The line of slope $-1$ through $(R,a-R)$ therefore supports $E_{\rm sp}$ exactly at $R_{\rm cr}=E_0'(1)$, and $E_{\rm sp}(R)>a-R$ for $R<R_{\rm cr}$. Thus the window lies in the region where neither sphere packing nor any published cq bound gave the value.

Certificate: `code/certify_pure_window.py` uses mpmath interval arithmetic at 30 digits with outward rounding. It covers $c\in[0.4699,0.999]$ with 4000 pieces, refined adaptively to 4793 leaves, and certifies
$\inf R_{\rm right}-\sup R_1\ge4.8\times10^{-7}$ and $\inf R_{\rm cr}-\sup R_{\rm right}\ge1.3\times10^{-9}$ on every piece.
$R_1$ is enclosed using its monotonicity in $c$: $q\uparrow$ in $c$, $\tau\downarrow$ on $q<\frac12$, and $h\uparrow$ on $[0,\frac12]$. So $\sup R_1$ on a piece is $R_1$ at the left endpoint. The output is in `code/certify_pure_window.log`. Sample values (bits):

| $c$ | $R_1$ | $R_{\rm right}$ | $R_{\rm cr}$ | $C$ | $E$ on window |
|---|---|---|---|---|---|
| 0.5 | 0.46900 | 0.47807 | 0.57353 | 0.81128 | $0.67807-R$ |
| 0.7 | 0.19540 | 0.25547 | 0.31004 | 0.60984 | $0.42469-R$ |
| 0.8 | 0.09502 | 0.16067 | 0.19066 | 0.46900 | $0.28630-R$ |
| 0.9 | 0.02746 | 0.07599 | 0.08574 | 0.28640 | $0.14401-R$ |
| 0.99 | 0.00042 | 0.00725 | 0.00742 | 0.04541 | $0.01443-R$ |

The threshold $c_0=0.4698522359$ ($z_0=0.22076$) solves $R_1=R_{\rm right}$. I located it with floating-point bisection; it is informative only.

On the window, the previous upper bounds were all strictly larger than $a-R$ (`code/gap_bounds_pure.log`). For $c=0.8$ at $R=0.128$: sphere packing gives $E_{\rm sp}=+\infty$, because $R<R_\infty=-\log p=0.152$. The value $4.98$ in the log is an artifact of truncating the grid at $s\le200$. The pair (JPL/first-LP-distance) bound $b\,\tau(h^{-1}(R))$ gives $0.237$. The exact value is $0.158$.

**Claim 4.** In nats, with $\epsilon'=1-p=\frac\delta4+\frac{\delta^2}{16}+O(\delta^3)$, the expansions are:
- $a=\frac\delta2+\frac{\delta^2}8+\dots$
- $bq=\frac\delta2+O(\delta^3)$, so $R_{\rm right}=\frac\delta4+\frac{\delta^2}8+O(\delta^3)$
- $R_{\rm cr}=\epsilon'+\epsilon'^2(\frac12+\ln\frac1{\epsilon'})+\dots$
- $\tau(q)=\frac{\delta^2}{16}(1+O(\delta))$, so $R_1=\frac{\delta^2}{16}(\ln\frac{16}{\delta^2}+1)(1+o(1))$
- $C=h(p)=\frac\delta4(\ln\frac4\delta+1)(1+o(1))$

These give the displayed ratios. `certify_pure_window.py` (function `small_delta`) prints both ratios at 30 digits for $\delta=10^{-2},\dots,10^{-8}$. At $\delta=10^{-4}$ it gives $R_1/R_{\rm cr}=5.547\times10^{-4}$ (predicted $5.55\times10^{-4}$) and $(R_{\rm cr}-R_{\rm right})/R_{\rm cr}=2.5236\times10^{-4}$ (predicted $2.5242\times10^{-4}$). The label is [sketch] because I did not bound the Taylor remainders, and the interval certificate stops at $c=0.999$.

**Claim 5.** See `code/explore_binary_cq.py` and its log. These are double-precision eigen-decompositions, and $R_{\rm cr}$ comes from a central difference ($h=10^{-4}$) with a concavity check of $E_0$ on a grid.

## Verification

- Claim 1: checked against the arXiv v3/v4/v5 PDFs (v4 is the published version) of Dalai's paper, §IX, Theorems 12–13.
- Claim 2: line-by-line reading plus the randomized test above. This is not an independent proof of the imported Krawtchouk lemma.
- Claim 3: rigorous interval arithmetic (mpmath `iv`, outward rounding), conditional on codex Claim 2. To rerun: `python3 -m venv --system-site-packages v && v/bin/pip install mpmath && v/bin/python code/certify_pure_window.py` (under 2 s).
- No Lean formalization. The problem has `lean_status: pending` and no frozen statement. The results involve matrix powers and asymptotic exponents that the current Core/Bridge library does not cover, so I made no `PaperProofs` module.

## Dead ends

- **Optimizing the triple weight $u$.** The family $\kappa_u$ is a strict generalization of the codex $\kappa=\kappa_{1/3}$. On every channel tested (swap-symmetric qutrit and qubit families, and asymmetric pure-vs-depolarized qubit pairs with $c\in\{0.7,0.8,0.9\}$, $w\in\{0.05,0.2,0.5\}$) the minimizer was $u=1/3$ to grid accuracy (step $1.2\times10^{-3}$). The endpoint $u=\frac12$ gives the clean formula $\kappa_{1/2}=1+\frac{\log\max_x\operatorname{Tr}\Pi_x\rho_{\bar x}}{2b}$, where $\Pi_x$ is the support projection. This is $=1$ for full-rank channels, so it is worse there. No gain was found.
- **Beating $\kappa=1/2$ for pure states.** For pure states the pretty-good measurement gives $P_e^{\rm PGM}=\frac1M\|{\rm offdiag}\sqrt G\|_F^2$ for the Gram matrix $G_{ij}=c^{d_{ij}}$. Barnum–Knill then gives $P_e^{\rm opt}\ge\frac12P_e^{\rm PGM}$. Turning this into "error $\gtrsim$ energy" requires $\|G-I\|_{\rm op}<1$ on the subcode. Bounding that by row sums $\sum_jz^{d_{ij}/2}$ fails at exactly the same scale $z^{d}\approx\epsilon^2$ as the triple-overlap argument. So it reproduces $\kappa=\frac12$ and does not improve it.
- **Closing $(R_{\rm right},R_{\rm cr})$.** Classically, the analogous gap is filled by the Shannon–Gallager–Berlekamp straight-line bound, as used in the DMC attempts. For cq channels no straight-line bound is known. Dalai (§IX, last paragraph) notes that the classical proof splits the decoder into list decoding on a prefix followed by pairwise decoding on a suffix, and that this fails for entangled measurements. My searches ("straight line bound classical-quantum", 2013–2026) found none. The codex energy bound $U(R)=\min_v\max\{\kappa bv,bv+1-h(v)-R\}$ is flat at $\kappa bq$ beyond $R_{\rm right}$, and $E_{\rm sp}$ is already smaller there (`gap_bounds_pure.log`). The precise missing ingredient is a cq version of $P_e(n_1+n_2,M)\gtrsim P_{e,\rm list}(n_1,M,L)\,P_e(n_2,L+1)$ for product-state codes.

## References

- Prior attempt: [2026-12-12-codex-new-r1-h.md](2026-12-12-codex-new-r1-h.md), Claims 1–4 (refereed here; Claim 3 is extended to a family). Classical ingredients from `../dmc-zero-rate-error-exponent/2026-12-12-codex-serial-r1.md` (Claim 2 lemma).
- M. Dalai, "Lower bounds on the probability of error for classical and classical-quantum channels," *IEEE Trans. Inf. Theory* 59(12):8027–8056, 2013; arXiv:1201.5411 v3/v4/v5, Theorems 12–13, eqs. (79)–(91), §IX.
- A. S. Holevo, "Reliability function of general classical-quantum channel," *IEEE Trans. Inf. Theory* 46(6), 2000; arXiv:quant-ph/9907087 (expurgated bound, zero-rate lower bound).
- J. M. Renes, arXiv:2407.11118, and K. Li and D. Yang, "Reliability function of classical-quantum channels," arXiv:2407.12403 (v4, Feb 2025). These are two independent proofs that $E=E_{\rm sp}$ for $R\ge R_{\rm cr}$; the problem file cites only Renes.
- A. Barg and A. McGregor, "Distance distribution of binary codes and the error probability of decoding," *IEEE Trans. Inf. Theory* 51(12), 2005; arXiv:cs/0407011. This is the classical BSC result that random coding is tight on an interval just below $R_{\rm cr}$; the codex cq Claim 1 is its quantum analog.
- H. Barnum and E. Knill, "Reversing quantum dynamics with near-optimal quantum and classical fidelity," *J. Math. Phys.* 43, 2002 (PGM success at least the square of the optimal success; used only in Dead ends).
- **Novelty check.** Searches: "classical-quantum channel reliability function below critical rate random coding exponent tight interval", "pure-state classical-quantum channel error exponent low rate upper bound distance distribution Gram matrix", "straight line bound classical-quantum channels", "Dalai zero-rate reliability classical-quantum mixed states". I found no prior exact sub-critical value for any cq channel, no cq version of Barg–McGregor, and no cq straight-line bound. The mechanism is due to the codex attempt. The pure-state family, its certified range, the threshold $c_0$ and the very-noisy asymptotics are, to my knowledge, new here.
