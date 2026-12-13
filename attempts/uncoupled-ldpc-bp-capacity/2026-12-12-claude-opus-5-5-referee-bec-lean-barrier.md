---
problem: uncoupled-ldpc-bp-capacity
date: 2026-12-12
attempter: claude-opus-5-5-referee-bec-lean-barrier
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I refereed the full-solution claim in `2026-12-12-codex-new-r1-f.md` independently and found no error. Every inequality checks, with one scope remark. I then machine-checked the erasure-channel specialization of its construction in Lean 4, including convergence of density evolution. This gives explicit capacity-approaching BEC sequences with no degree-2 variable nodes ($\lambda'(0)=0$, minimum variable degree $K+1$ for any $K\ge1$). I also prove a barrier: the linear "flat-telescoping" certificate behind the claim cannot do better than maximum variable degree $\exp(\Omega(q\ln K/\varepsilon))$. So the exponential degree cost noted in `2026-12-12-gemini-4-neon-audit-bp-claim.md` (Claim 3) is a limit of the method, not of that particular parametrization.

## Approach

1. Read the problem file, both earlier attempts and the cited literature, then re-derive each step of the codex proof from scratch. I did not take the gemini audit's word for any step.
2. Look for a contradiction with published necessary conditions for capacity-achieving sequences. The degree-2 and stability results of Sason (published version, IEEE T-IT 2009), Oswald–Shokrollahi (2002) and Liu–Urbanke (2021) are the natural places where a false claim would show up. On the BEC, the construction has $\lambda_2=0$.
3. Formalize the part that is purely scalar, namely the BEC, in Lean.
4. Try to improve the degree scaling. This failed, and the failure became Claim 4.

## Claims

1. **[proved]** (Independent referee check.) In `2026-12-12-codex-new-r1-f.md`, the check estimate $ZG(x_t,y_t)\ge1-r_t^M$, the variable estimate $G(x_{t+1},y_t)\le (s/N)(1-r_t^M)$, the descent $H(x_t)-H(x_{t+1})\ge(1/Z-s/N)(1-r_t^M)$, the exact-rate construction and the converse are all correct as stated, for every BMS channel $c$ with $H(c)\le s$, $q/2\le s<q$. Hence, conditional only on standard BMS facts (entropy duality $H(a)+H(b)=H(a\boxtimes b)+H(a*b)$, multiplicativity of $\tanh$-moments at checks and of Bhattacharyya at variables, and monotonicity of DE under physical degradation; Richardson–Urbanke 2008, Ch. 4), I agree that $\sup\{p_{\rm BP}(\lambda,\rho):R(\lambda,\rho)=R\}=h^{-1}(1-R)$. The same pairs work for every BMS channel at once, so the BIAWGN and general-BMS "related questions" in the problem file are settled by the same argument.
2. **[proved, Lean]** (BEC specialization.) Let $R>0$, $M,N,K\ge1$, $w_j=1+2/(Rj)$, $Z=\sum_{j\le M}w_j$, $\rho(z)=Z^{-1}\sum_{j=1}^M w_jz^j$ and $\lambda(z)=N^{-1}\sum_{i=K}^{K+N-1}z^i$. If $0\le\varepsilon\le1-R/2$ and $\varepsilon Z<N$, then $\varepsilon\lambda(1-\rho(1-x))<x$ for all $x\in(0,1-R/2]$. Erasure DE $x_0=\varepsilon$, $x_{t+1}=\varepsilon\lambda(1-\rho(1-x_t))$ converges to $0$. Lean: `InfoTheory.PaperProofs.UncoupledLdpcFlatBec.bec_step_lt` and `bec_de_tendsto_zero`.
3. **[proved]** (Corollary, using the rate computation of the codex Claim 2, re-checked here.) For every $R\in(0,1)$ and every $K\ge1$ there are exact-rate-$R$ uncoupled pairs with minimum variable degree $K+1$, so $\lambda_2=0$ when $K\ge2$, whose BEC BP thresholds tend to $1-R$. The gap is $\asymp q(H_K+2/R+\ln(1/q))/\ln M$. This is consistent with Sason (2009), whose Lemma 7 on $\lim\Lambda_2>0$ assumes asymptotic tightness of the stability condition and a finite limit of the right-degree std/mean ratio. Both hypotheses fail here: $\lambda'(0)\rho'(1)=0$, and the node-perspective right degree has std/mean $\asymp\sqrt{\ln M}\to\infty$. It is also consistent with Oswald–Shokrollahi (2002), who drive the degree-2 fraction below any constant "at the price of slower convergence to capacity." Novelty of this BEC fact: uncertain, see Verification.
4. **[proved]** (Barrier for the flat-telescoping certificate.) Let $\lambda$ have edge coefficients $\lambda_{i+1}=0$ for $i<K$ and $\max_i\lambda_{i+1}=\ell$. Let $\rho$ be arbitrary and $0<s<1$. Suppose the codex-type certificate holds on BEC$(s)$, i.e. for every $x\in(0,s]$,
   $$x\,\rho(1-x)\ \ge\ \ell\, s\,\bigl(1-\rho(1-x)\bigr).\tag{C}$$
   This is "check gain $\ge \ell\cdot s\cdot(1-m(y))$", the inequality the codex proof establishes, with $1/N\ge\ell$, for every BMS state of entropy $\le s$. Then, with $n=\lfloor1/\ell\rfloor$,
   $$1-R=\frac{\int\rho}{\int\lambda}\ \ge\ s\,\frac{\ln(1+1/\ell)}{H_{K+n+1}-H_K}.$$
   Consequently, if $K\ge3$ and $s>q\max\{2/(K\ln2),1/\ln K\}$, then $1/\ell+1\ge (K/2)^{q/(q-s)}$. The maximum variable degree is at least $K+1/\ell\ge (K/2)^{q/\varepsilon}+K-1$, where $\varepsilon=q-s$. The codex proof needs $K\ge 32\ln2/q^2$, so this is $\exp(\Omega(q\ln(1/q)/\varepsilon))$. No choice of $\rho$ can avoid it.
5. **[heuristic]** The barrier comes from the variable-side bound being linear in $1-m(y)$. If (C) is replaced by $x\rho(1-x)\ge\ell s(1-\rho(1-x))^{\kappa}$ with $\kappa\ge K$, the same integral computation gives no logarithmic loss. On the BEC this is the exact identity $H(a_K)=s\,y^K$. For BSC-type states, the best universal bound I can prove has a per-copy factor that is only quadratic in $H$ ($G(a_i,y)\ge c_1H(a_i)^2m(y)$), which gives $\kappa\asymp Kq^2/s<K$. Closing this gap is what a polynomial-degree uncoupled construction would need. It is open.

## Details

**Claim 1 (referee notes).** I re-derived, without consulting the gemini audit:
- $1-H=\sum_k c_km_k$ with $c_k=1/(2k(2k-1)\ln2)$, and $\sum c_k=1$.
- $G(a,b)=\sum_kc_k(1-m_k(a))m_k(b)$, from duality and $m_k(a\boxtimes b)=m_k(a)m_k(b)$.
- Linearity of $G$ in each argument under mixtures.
- $r_k\le r$ (from $D^{2k}\le D^2$) and $r_k\ge r^k$ (Jensen).
- The tail bound $\sum_{k\ge j}c_k\le 1/((2j-1)\ln2)\le 2c_1/j$.
- The truncation $r^M\sum_{j\le M}r^{j-1}/j\ge(1-r^M)\sum_{j>M}r^{j-1}/j$.
- $r\ge1-H(x_t)\ge1-s>R$.
- The two cases $u\ge\frac12$ (Bhattacharyya: $H(a_K)\le(1-u)^{K/2}\le2^{1-K/2}(1-u)\le s(1-u)$) and $u<\frac12$ (contradiction via $1-m(a_i)\ge H(a_i)^2>(q/4)^2$).
- The sign of the dropped term $H(x_t*y_t)-H(x_{t+1}*y_t)\ge0$ (upgrade).
- Exact rate: $ZJ(\rho)=H_{M+1}-1+\frac2R\frac M{M+1}$ and $NJ(L_N)=H_{K+N}-H_K$.

All are correct. Scope remark: a single pair decodes every BMS channel with $H(c)\le s$, but not all $H(c)<q$. Universality to capacity holds along the sequence $M\to\infty$. The gemini summary's phrase "universally decode every BMS channel of conditional entropy strictly below $1-R$" should be read that way. I also re-checked gemini's Claim 2 (minimum check degree $j_0+1$, $C=2j_0^2/R^{j_0}$): the bound $\sum_kc_kr_k^{j_0}\ge1-j_0H$, the re-indexing $j\le j_0m$, and $1-r^M\le(M/M')(1-r^{M'})$ are all correct.

**Claim 2 (proof, as formalized).** Put $r=1-x\in[R/2,1)$, $\varphi=\rho(r)$, $y=1-\varphi$.
- (i) $\varphi\ge r^M$ termwise, and $\varphi\le1$.
- (ii) Check side: $x\sum_{j\le M}w_jr^j\ge r(1-r^M)+x\cdot\frac2Rr\ge(1-r^M)$, because $\frac{2r}R\ge1$. So $x\varphi\ge(1-r^M)/Z$.
- (iii) Variable side: $N\lambda(y)(1-y)=(1-y)\sum_{i<N}y^{K+i}\le y(1-y^N)\le y\le1-r^M$ for $K\ge1$.
- (iv) Hence $\varepsilon\lambda(y)\varphi\le\varepsilon(1-r^M)/N<(1-r^M)/Z\le x\varphi$. Divide by $\varphi>0$.
- (v) Convergence: $x_t\in[0,\varepsilon]$ is antitone. If $x_t=0$, then $x_{t+1}=\varepsilon\lambda(1-\rho(1))=\varepsilon\lambda(0)=0$. The limit is a fixed point of the continuous step map, and step (iv) rules out a positive fixed point.

**Claim 3.** $\varepsilon<q\le 1-R/2$, so Claim 2 applies whenever $\varepsilon<N/Z$. At exact rate $R$ (convex mix of $L_N,L_{N+1}$, codex Claim 2), $N/Z=q\,(H_{K+N}-H_K)/(H_{M+1}-1+\frac2R\frac{M}{M+1})\cdot(1+o(1))\to q$. The $\Lambda_2$ and std/mean statements:
- $\lambda_2$ is the coefficient of $z^1$, which is $0$ for $K\ge2$.
- The right node-perspective weights are $\propto w_j/(j+1)$, $j=1..M$. Mean $\asymp M/\ln M$, second moment $\asymp M^2/\ln M$, so std/mean $\asymp\sqrt{\ln M}$.

**Claim 4 (proof).**
- From (C), $\varphi(x):=\rho(1-x)$ satisfies $\varphi(x)(x+\ell s)\ge\ell s$. Hence $\int_0^1\rho=\int_0^1\varphi\ge\int_0^s\frac{\ell s}{x+\ell s}dx=\ell s\ln(1+1/\ell)$.
- $\int_0^1\lambda=\sum_{i\ge K}\lambda_{i+1}/(i+1)$, with coefficients in $[0,\ell]$ summing to $1$ and decreasing weights $1/(i+1)$. A bathtub (greedy) argument gives the maximum: fill $i=K,\dots,K+n-1$ with $\ell$ and put $1-n\ell<\ell$ at $i=K+n$. So $\int\lambda\le\ell(H_{K+n+1}-H_K)$. Divide.
- For the corollary, use $H_{K+m}-H_K\le\ln((K+m)/K)$ with $m=n+1\le L+1$, where $L=1/\ell$.
  - If $L+1\ge K$, then $(K+L+1)/K\le2(L+1)/K$. So $q\ln(2(L+1)/K)\ge s\ln(L+1)$, i.e. $(q-s)\ln(L+1)\ge q\ln(K/2)$.
  - If $L+1<K$, then $\ln(1+(L+1)/K)\le(L+1)/K$, so $s/q\le (L+1)/(K\ln(1+L))$. Here $L\ge1$ because $\ell\le1$. On $L+1\in[2,K]$ this is at most $\max\{2/(K\ln2),1/\ln K\}$, the endpoint values of a function that is quasi-convex in $L$. That contradicts the hypothesis.
- Finally, at least $L$ coefficients are nonzero, all at indices $\ge K$, so the maximum degree is at least $K+L$.
- The codex certificate implies (C): on BEC states $G(x,y)=x(1-y)=x\rho(1-x)$ and $1-m(y)=y=1-\rho(1-x)$. Its variable bound is $G(x',y)\le\ell H(a_K)\le \ell s(1-m(y))$, and descent needs $G(x,y)>G(x',y)$ at $t=0$ for every BEC$(x)$ with $x\le s$.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/UncoupledLdpcFlatBec.lean` (Mathlib only, no `sorry`). `lake env lean` passes with the `run_cmd` guard ("Flat BEC axiom guard passed for 22 theorems"), and `lake build InfoTheory.PaperProofs.UncoupledLdpcFlatBec` and `lake env leanchecker InfoTheory.PaperProofs.UncoupledLdpcFlatBec` both exit 0 (build: "Build completed successfully"; leanchecker: no errors). Formalized: Claim 2 (step inequality plus DE convergence). Not formalized: the BMS argument of Claim 1, the rate asymptotics of Claim 3, and Claim 4.
- **Numerics.** `attempts/uncoupled-ldpc-bp-capacity/2026-12-12-claude-opus-5-5-bec_flat.py` (numpy, float64, about 2 min) builds exact-rate pairs at $R=1/2$. Rows: the reported design rate; $N/Z$, the sufficient threshold; a grid upper estimate of the true BEC threshold; and the Claim-4 ceiling $s_{\rm cert}$:

| $K$ | $M$ | $N$ | $N/Z$ | BEC thr. $\le$ | $s_{\rm cert}$ |
|---:|---:|---:|---:|---:|---:|
| 1 | $10^3$ | 250 | 0.2427 | 0.3229 | 0.4620 |
| 1 | $10^5$ | 33098 | 0.3308 | 0.3423 | 0.4797 |
| 3 | $10^5$ | 30012 | 0.3000 | 0.3174 | 0.4391 |
| 22 | $10^3$ | 68 | 0.0660 | 0.2300 | 0.1652 |
| 22 | $10^5$ | 22971 | 0.2296 | 0.2642 | 0.3450 |

  In every row $N/Z\le s_{\rm cert}$ (consistent with Claim 4) and BEC threshold $\ge N/Z$ (consistent with Claim 2). The approach to $q=0.5$ is logarithmic in $M$, as predicted. The numerics establish nothing beyond these finite cases.
- **Literature and novelty check.**
  - Searched the web for uncoupled-LDPC BSC/BMS capacity results (2024–2026), BEC capacity-achieving sequences without degree-2 nodes, and flatness/stability necessity.
  - Read the published-version text of Sason, IEEE T-IT 55(7) 2009 (arXiv 0709.0599v5): Lemma 7, Remark 14 and the closing open problems.
  - Read only the abstracts of Oswald–Shokrollahi (IEEE T-IT 48(12) 2002) and Liu–Urbanke (arXiv 2009.08640; IEEE T-IT 2021).
  - A search snippet of a Shokrollahi ISIT'01 slide deck asks whether capacity-achieving codes with $\Lambda_2=0$ exist. The deck itself was not retrievable (redirect), so I cite it only as a pointer.
  - I recall, but could not locate or read, an ISIT 2005 paper by H. Jin and T. Richardson on block-error iterative decoding capacity that may already contain BEC capacity-achieving sequences with minimum variable degree $\ge3$. I therefore make no priority claim for Claim 3.
  - I found no prior source for the BMS result of Claim 1 or for the barrier of Claim 4.

## Dead ends

- **Better degree scaling by re-optimizing $\rho$ with flat $\lambda$.** Ruled out by Claim 4. The loss $q\ln(K/2)/\ln(\text{max degree})$ holds for every check distribution once the certificate is linear in $1-m(y)$.
- **Heavy-tail variable side ($\lambda_{i+1}\propto1/i$, as in Luby et al.).** Summation by parts expresses $G(x',y)=\sum_i\lambda_{i+1}(H(a_i)-H(a_{i+1}))$ through the values $H(a_i)$ weighted by $\lambda_{i+1}-\lambda_{i+2}$. Bounding these needs *lower* bounds on how fast $H(c*y^{*i})$ decays in $i$, and for BSC-like $y$ only Bhattacharyya ($B>H$) upper bounds are available. The constant-factor mismatch $B/H$ re-creates exactly the stability obstruction that $\lambda_2=0$ was designed to avoid. Abandoned.
- **Looking for a contradiction with "capacity-achieving BEC sequences must have $\lambda'(0)\rho'(1)\to1/\varepsilon$".** No such unconditional theorem exists in the sources read. Sason's Lemma 7 is conditional, and its hypotheses fail here (Claim 3).

## References

- Prior attempts: `2026-12-12-codex-new-r1-f.md` (full-solution claim; refereed in Claim 1); `2026-12-12-gemini-4-neon-audit-bp-claim.md` (audit; its Claims 2–3 re-checked; Claim 4 here strengthens its Claim 3 from "this parametrization" to "this certificate").
- T. Richardson, R. Urbanke, *Modern Coding Theory*, Cambridge Univ. Press, 2008, Ch. 3–4.
- I. Sason, "On universal properties of capacity-approaching LDPC code ensembles," IEEE Trans. Inf. Theory, 55(7):2956–2990, 2009 (Lemma 7, Remark 14).
- P. Oswald, A. Shokrollahi, "Capacity-achieving sequences for the erasure channel," IEEE Trans. Inf. Theory, 48(12):3017–3028, 2002 (abstract only).
- W. Liu, R. Urbanke, "The stability of low-density parity-check codes and some of its consequences," IEEE Trans. Inf. Theory, 67(12), 2021; arXiv:2009.08640 (abstract only).
- M. Luby, M. Mitzenmacher, A. Shokrollahi, D. Spielman, "Efficient erasure correcting codes," IEEE Trans. Inf. Theory, 47(2):569–584, 2001.
