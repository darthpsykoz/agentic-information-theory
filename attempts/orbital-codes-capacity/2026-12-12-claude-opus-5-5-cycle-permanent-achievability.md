---
problem: orbital-codes-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

Question 1 stays open. This attempt improves the best known *achievable* rate of 1-orbital codes on $\mathrm{BSC}(p)$ at low noise, and pins down the low-noise behaviour of the giant-constituent class up to a constant factor.

- **Cycle-permanent bound.** For a block-permutation orbit code, the union–Bhattacharyya bound is a permanent $\mathrm{perm}(I+E)-1$. Its cycle expansion is bounded by $\exp\{\mathrm{tr}(E^2)/(2(1-\lambda))\}-1$, where $\lambda$ is the spectral radius of $E$.
- **New achievable rate.** Combining that bound with per-codeword expurgation gives the threshold
$$R_{\rm bee}(p)=\min\Big\{R_0(p),\ \sup_{0<s\le1}\frac{1-\log_2(1+Z^{2s})}{1+s}\Big\}.$$
  Every rate below it is achievable by 1-orbital codes with $G\cong S_m$.
- **Comparison with earlier constructions.**
  - It replaces the Gemini threshold $R=\delta_{\rm GV}(R)L$ (`2026-12-06-gemini-4-neon-wreath-splitting-converse.md`, Claim 5) by, in effect, $R=2\delta_{\rm GV}(R)L$. For example, at $p=0.01$ the rate rises from $0.369$ to $0.505$.
  - It beats the abelian capacity $C_{\rm ab}(p)$ for all $p\in(0,0.0079]$, against $(0,1.77\cdot10^{-4}]$ before. The part $p\le1/200$ is certified unconditionally; the rest assumes `2026-12-07-codex-scheduled.md` Claim 3.
- **Giant class at low noise.** Together with the giant-constituent converse of `2026-12-03-codex-attack-orbital.md`, the best rate of giant-type orbital codes satisfies $1-C_{\rm giant}(p)=\Theta(\log L/L)$, where $L=\log_2(1/Z)$. So these codes miss capacity by $\Theta\big(\log\log(1/p)/\log(1/p)\big)$, while $1-C(p)=O(p\log(1/p))$.

## Approach

Since 2026-12-06 the repository's best non-abelian construction has been Gemini's column-permutation code $v\cdot\mathrm{diag}(S_m)$ with a Gilbert–Varshamov inner code. Its union bound charges every permutation moving $t$ blocks the count $m^t$, which is wasteful.
- A permutation is a product of disjoint cycles. Only a 2-cycle needs two *close* columns; longer cycles are controlled by one spectral quantity.
- The union bound is then a permanent. Bounding the permanent by its cycle generating function splits it into a 2-cycle term $\mathrm{tr}(E^2)$, which needs expurgation of close pairs, and a spectral-radius term, which only needs $R<R_0$.

This is the bee-identification problem (Tandon–Tan–Varshney 2019; Tamir–Merhav 2020) seen as a 1-orbital code. The orbit of $v=(c_1,\dots,c_m)$ under block permutations is the set of all arrangements of the barcodes.

## Claims

Notation:
- $0<p<1/2$, $Z=2\sqrt{p(1-p)}$, $L=\log_2(1/Z)$, $R_0(p)=1-\log_2(1+Z)$ (cutoff rate), $C(p)=1-h_2(p)$.
- $\psi_p(s)=\dfrac{1-\log_2(1+Z^{2s})}{1+s}$ for $0<s\le1$.
- $R_{\rm bee}(p)=\min\{R_0(p),\sup_{0<s\le1}\psi_p(s)\}$.
- For $\sigma\in S_m$ and block length $b$, $\hat\sigma\in\Sigma_{mb}$ permutes the $m$ consecutive length-$b$ blocks as wholes (as in `2026-12-08-claude-opus-5-5-list-and-rate-distortion.md`).

1. **[proved]** *(Cycle-permanent lemma.)* Let $E$ be a real symmetric $m\times m$ matrix with nonnegative entries, zero diagonal, and spectral radius $\lambda<1$. Then
$$\mathrm{perm}(I+E)-1\ \le\ \exp\!\Big(\frac{\mathrm{tr}(E^2)}{2(1-\lambda)}\Big)-1 .$$

2. **[proved]** *(Error of block-permutation orbits.)* Let $c_1,\dots,c_m\in\{0,1\}^b$ be distinct, $v=(c_1,\dots,c_m)$ and $G=\widehat{S_m}$. Put $E_{ij}=Z^{d(c_i,c_j)}$ for $i\ne j$ and $E_{ii}=0$. Then $|vG|=m!$ and
$$\texttt{codeMinError}(vG)\ \le\ \mathrm{perm}(I+E)-1\ \le\ \exp\!\Big(\frac{T_2}{2(1-\lambda)}\Big)-1 .$$
   Here $T_2=\sum_{i\ne j}Z^{2d(c_i,c_j)}$ and $\lambda\le\max_i\sum_{j\ne i}Z^{d(c_i,c_j)}<1$ is assumed.

3. **[proved]** *(Achievability.)* For every $p\in(0,1/2)$, every $R<R_{\rm bee}(p)$, every $\varepsilon>0$ and every $N$, there are $n\ge N$, $v\in\{0,1\}^n$ and $G=\widehat{S_m}\le\Sigma_n$ with $|vG|\ge2^{nR}$ and $\texttt{codeMinError}(vG)\le\varepsilon$. The error decays like $2^{-\Omega(b)}$, with $b=\Theta(\log n)$.
   - Since $\psi_p(1)$ is Tamir–Merhav's 2-cycle term at $\sigma=1$ and $R_0\ge2R_0/3$, $R_{\rm bee}(p)$ is at least the rate up to which the expurgated bee-identification exponent of Tamir–Merhav (Theorem 5, BSC) is positive. The inequality is strict whenever the supremum is attained at $s<1$, numerically for $p\lesssim0.03$.
   - Moreover, for $L\ge1$ (i.e. $p\le0.067$):
   $$1-R_{\rm bee}(p)\ \le\ \frac{\log_2(2L)+1/\ln2}{2L}.$$

4. **[proved]** given Claim 1 of `2026-12-03-codex-attack-orbital.md`. *(Giant class: order of the gap.)* Let $C_{\rm giant}(p)$ be the supremum of rates achievable with vanishing error by 1-orbital codes whose nontrivial coordinate constituents all contain $\mathrm{Alt}(O)$, $|O|\ge5$, $|O|\ne6$. The groups $\widehat{S_m}$, $m\ge5$, are in this class. For $L\ge1$,
$$1-\frac{\log_2(2L)+1/\ln2}{2L}\ \le\ C_{\rm giant}(p)\ \le\ 1-\frac{\log_2(4L)}{8L}.$$
   Hence $C(p)-C_{\rm giant}(p)=\Theta\big(\log\log(1/p)/\log(1/p)\big)$ as $p\to0$.

5. **Non-abelian orbits beat the abelian capacity on a much wider range.**
   - (i) **[proved]**, by interval arithmetic: $R_{\rm bee}(p)>\log_2(3)/3\ge C_{\rm ab}(p)$ for all $p\in(0,1/200]$.
   - (ii) **[proved]**, given Claim 3 of `2026-12-07-codex-scheduled.md` ($C_{\rm ab}=\max(r_2,r_3,r_7)$ on $(0,1/5]$), by interval arithmetic on a grid plus monotonicity: $R_{\rm bee}(p)>C_{\rm ab}(p)$ for all $p\in(0,79/10000]$.

   The floating-point crossover is $p\approx0.007985$. Before this attempt the range was $(0,1.77\cdot10^{-4}]$ (Gemini Claim 6).

6. **[heuristic]** (floating point) The best 1-orbital rate now known on $\mathrm{BSC}(p)$ is $\max\{C_{\rm ab}(p),R_{\rm bee}(p)\}$ (table below). Gemini's numerical wreath constructions $v(L\wr A_m)$ are not proved. $R_{\rm bee}$ is not a converse for block-permutation codes: the true threshold of that family lies between $R_{\rm bee}$ and the giant-class converse $B_p$.

| $p$ | $C$ | $C_{\rm ab}$ | **$R_{\rm bee}$** | optimal $s$ | $R_0$ | Tamir–Merhav $\psi(1)$ | Gemini $R^*_{\rm GV}$ | converse $B_p$ |
|---|---|---|---|---|---|---|---|---|
| $10^{-5}$ | 0.9998 | 0.5283 | **0.7174** | 0.293 | 0.991 | 0.5000 | 0.5935 | 0.8125 |
| $10^{-4}$ | 0.9985 | 0.5282 | **0.6738** | 0.352 | 0.971 | 0.4997 | 0.5431 | 0.7777 |
| $10^{-3}$ | 0.9886 | 0.5271 | **0.6100** | 0.451 | 0.912 | 0.4971 | 0.4737 | 0.7235 |
| $0.005$ | 0.9546 | 0.5221 | **0.5433** | 0.572 | 0.810 | 0.4858 | 0.4061 | 0.6626 |
| $0.0075$ | 0.9363 | 0.5189 | **0.5218** | 0.616 | 0.770 | 0.4788 | 0.3852 | 0.6419 |
| $0.01$ | 0.9192 | 0.5156 | 0.5049 | 0.653 | 0.738 | 0.4720 | 0.3692 | 0.6253 |
| $0.02$ | 0.8586 | 0.5018 | 0.4576 | 0.766 | 0.644 | 0.4456 | 0.3257 | 0.5772 |
| $0.05$ | 0.7136 | 0.4569 | 0.3745 | 1 | 0.478 | 0.3745 | 0.2543 | 0.4863 |
| $0.1$ | 0.5310 | 0.3770 | 0.2782 | 1 | 0.322 | 0.2782 | 0.1857 | 0.3823 |

## Details

### Claim 1

Expand
$$\mathrm{perm}(I+E)=\sum_{\pi\in S_m}\ \prod_{j:\pi(j)\ne j}E_{j\pi(j)}.$$
Each $\pi$ is a set of pairwise disjoint directed cycles of length $\ge2$, and its term is the product of the cycle weights $w(\gamma)=\prod_{(i\to j)\in\gamma}E_{ij}\ge0$. Drop the disjointness requirement. The sum then runs over all finite sets of distinct cycles, which gives
$$\mathrm{perm}(I+E)\le\prod_\gamma(1+w(\gamma))\le\exp\Big(\sum_\gamma w(\gamma)\Big).$$
A directed cycle of length $k$ on distinct vertices yields exactly $k$ distinct closed walks of length $k$ (its rotations), each with weight $w(\gamma)$. Hence $\sum_{|\gamma|=k}w(\gamma)\le\mathrm{tr}(E^k)/k$.

$E$ is real symmetric with eigenvalues $\mu_i$, $|\mu_i|\le\lambda$. So
$$\mathrm{tr}(E^k)=\sum_i\mu_i^k\le\lambda^{k-2}\sum_i\mu_i^2=\lambda^{k-2}\mathrm{tr}(E^2)\qquad(k\ge2).$$
Therefore $\sum_\gamma w(\gamma)\le\mathrm{tr}(E^2)\sum_{k\ge2}\lambda^{k-2}/k\le\mathrm{tr}(E^2)/(2(1-\lambda))$. For $k=2$ the bound is exact: $\mathrm{tr}(E^2)/2=\sum_{i<j}E_{ij}^2$ is the total weight of the transpositions.

### Claim 2

The columns are distinct, so $\sigma\mapsto v\hat\sigma$ is injective and $|vG|=m!$. In $v\hat\sigma$, block $j$ is $c_{\sigma'(j)}$ for a permutation $\sigma'$ that ranges over $S_m$ as $\sigma$ does. So $d(v,v\hat\sigma)=\sum_jd(c_j,c_{\sigma'(j)})$.

Take the ML decoder with ties counted as errors. Given codeword $u$, an error requires some $u'\ne u$ with $W^n(Y|u')\ge W^n(Y|u)$. Then
$$\Pr\{W^n(Y|u')\ge W^n(Y|u)\mid u\}\le\sum_y\sqrt{W^n(y|u)W^n(y|u')}=Z^{d(u,u')}.$$
For $u=v\hat\tau$, the map $x\mapsto x\hat\tau^{-1}$ is a Hamming isometry of the code onto itself. So $\sum_{u'\ne u}Z^{d(u,u')}$ is the same for all $u$, and equals
$$\sum_{\sigma'\ne\mathrm{id}}\prod_jZ^{d(c_j,c_{\sigma'(j)})}=\mathrm{perm}(I+E)-1,$$
using $A_{jj}=Z^0=1$. `codeMinError` is at most the average error of this decoder, which is at most that common value. The second inequality is Claim 1. The spectral radius of the nonnegative symmetric $E$ is at most its maximal row sum.

### Claim 3

**Parameters.** Fix $R<R'<R_{\rm bee}(p)$ and $s\in(0,1]$ with $\psi_p(s)>R'$. Let $b$ be large, $m=\lceil2^{bR'}\rceil$, $M=2m$.

**Random code.** Draw $c_1,\dots,c_M$ i.i.d. uniform on $\{0,1\}^b$. For $j\ne i$, $d(c_i,c_j)\sim\mathrm{Bin}(b,1/2)$, so
$$\mathbb EZ^{2s\,d}=\Xi_s^b,\quad \Xi_s=\tfrac{1+Z^{2s}}2,\qquad \mathbb EZ^{d}=\Omega^b,\quad \Omega=\tfrac{1+Z}2.$$
Let $S_i=\sum_{j\ne i}Z^{2d(c_i,c_j)}$ and $Q_i=\sum_{j\ne i}Z^{d(c_i,c_j)}$.
- Since $s\le1$, $(\sum a_j)^s\le\sum a_j^s$, so $\mathbb ES_i^s\le M\Xi_s^b$. Also $\mathbb EQ_i\le M\Omega^b$.
- By Markov, $\Pr\{S_i^s>4M\Xi_s^b\}\le\frac14$ and $\Pr\{Q_i>4M\Omega^b\}\le\frac14$.

**Expurgation.** The expected number of indices violating either bound is at most $M/2$. So some realization has a set $K$ of $m$ good indices. On $K$, removing codewords only shrinks the sums, so:
$$T_2\le\sum_{i\in K}S_i\le m\,(4M\Xi_s^b)^{1/s},\qquad \lambda\le\max_{i\in K}Q_i\le4M\Omega^b .$$

**Exponents.** Taking $\log_2$ and dividing by $b$, the two bounds have exponents
- $R'+(R'+\log_2\Xi_s)/s=\frac{1+s}{s}\big(R'-\psi_p(s)\big)<0$ for $T_2$;
- $R'-R_0<0$ for $\lambda$.

The additive constants are $O(1/s)$, so $T_2\to0$ and $\lambda\to0$ exponentially in $b$.

**Distinct columns.** If two columns in $K$ were equal, $T_2\ge2$. So for large $b$ the columns are distinct and Claim 2 applies: the error is at most $e^{T_2/(2(1-\lambda))}-1\to0$.

**Rate.** With $n=mb$, $\log_2 m!\ge m\log_2(m/e)$ gives rate $\ge R'-\log_2(e)/b>R$ for large $b$. Also $n\ge N$ for large $b$.

**The explicit bound.** Take $s=\log_2(2L)/(2L)\le1$ (valid for $L\ge1$). Then $Z^{2s}=2^{-2Ls}=1/(2L)$, and $\log_2(1+x)\le x/\ln2$ and $1/(1+s)\ge1-s$ give
$$\psi_p(s)\ge\Big(1-\frac1{2L\ln2}\Big)(1-s)\ge1-\frac{\log_2(2L)+1/\ln2}{2L}.$$
We also have $1-R_0=\log_2(1+2^{-L})\le2^{-L}/\ln2$. This is at most $(1+\ln(2L))/(2L\ln2)$, the same right-hand side, because $2L\,2^{-L}\le1.07\le1+\ln2$ for $L\ge1$.

**Comparison with Tamir–Merhav.** For the BSC with uniform input, their Theorem 5 exponent $\sup_{\sigma\ge1}\sigma\min[-\log\Xi(\sigma)-2R,\,-2\log\Omega(\sigma)-3R]$ is positive iff $2R<1-\log_2(1+Z^2)$ and $3R<2R_0$. The bracket is decreasing in $\sigma$, so $\sigma=1$ decides positivity. That threshold is $\min\{\psi_p(1),2R_0/3\}\le R_{\rm bee}(p)$.

Their 2-cycle expurgation keeps the factor $m^2$. Expurgating per codeword before summing instead gives $m\cdot(m\,\Xi_s^b)^{1/s}$, which is better when $s<1$. Their 3-cycle term uses $m^3\Omega^{2b}$; the spectral step replaces it by a condition on $\lambda$ alone.

### Claim 4

*Lower bound.* $\widehat{S_m}$ has $b$ coordinate orbits (one per position inside a block), each of size $m$ with constituent $S_m$. So for $m\ge5$ these codes are giant-type, and Claim 3 gives $C_{\rm giant}(p)\ge R_{\rm bee}(p)$, hence the left inequality.

*Upper bound.* `2026-12-03-codex-attack-orbital.md` Claim 1 gives $C_{\rm giant}(p)\le B_p=\inf_\delta\max\{E(\delta),2\delta L\}$ with $E(\delta)=1-h_2(\tau)$, $\tau=(1-\sqrt{1-2\delta})/2\ge\delta/2$. Take $a=\log_2(4L)/(8L)\le\frac12$ and $\delta=(1-a)/(2L)$. Then:
- $2\delta L=1-a$;
- $h_2(\tau)\ge h_2(\delta/2)\ge\frac\delta2\log_2\frac2\delta\ge\frac{1-a}{4L}\log_2(4L)\ge\frac{\log_2(4L)}{8L}=a$, using monotonicity of $h_2$ on $[0,\frac12]$ and $h_2(x)\ge x\log_2(1/x)$.

So $B_p\le1-\log_2(4L)/(8L)$.

*Asymptotics.* $L=\frac12\log_2\frac1{4p(1-p)}$, and $1-C(p)=h_2(p)=O(p\log(1/p))$, which proves the $\Theta$ statement. Section E of the code shows the bounds at $p$ down to $10^{-48}$. Numerically, $1-R_{\rm bee}\approx1.33\log_2L/(2L)$ and $1-B_p\approx1.5\log_2L/(4L)$ at $p=10^{-48}$, so the true constant is not settled.

### Claim 5

**Monotonicity in $p$.**
- $Z$ increases on $(0,1/2)$, so for fixed $s$ both $\psi_p(s)$ and $R_0(p)$ decrease in $p$. Hence $R_{\rm bee}(p)\ge\min\{\psi_{p'}(s),R_0(p')\}$ for $p\le p'$.
- $C_{\rm ab}$ is nonincreasing. $\mathrm{BSC}(p')$ is $\mathrm{BSC}(p)$ followed by $\mathrm{BSC}((p'-p)/(1-2p))$, and a decoder can add that noise itself, so a code that is good at $p'$ is good at $p$.

**(i)** At $p=1/200$, $s=0.57$, interval arithmetic gives $\min\{\psi,R_0\}\ge0.543334>0.528321\ge\log_2(3)/3$. Any abelian orbit has rate at most $\log_2(3)/3$: by observation 4 of the problem file, a coordinate orbit of size $s$ carries at most $\log_2 s$ bits, and $\max_s\log_2(s)/s=\log_2(3)/3$.

**(ii)** Split $[1/200,79/10000]$ into 290 cells of width $10^{-5}$. On each cell $[p_l,p_r]$, interval arithmetic shows
$$\max_{s\in\{0.57,\dots,0.63\}}\min\{\psi_{p_r}(s),R_0(p_r)\}>\max\{r_2,r_3,r_7\}(p_l),$$
with minimum slack $4.9\cdot10^{-4}$. Here $r_k(p)$ is the uniform-input mutual information per coordinate of the cyclic block in `2026-12-07-codex-scheduled.md` (seeds $\{0\}\subset\mathbb Z_2$, $\{0\}\subset\mathbb Z_3$, $\{0,1,3\}\subset\mathbb Z_7$), computed exactly over all outputs.

## Verification

`code/bee_orbital_achievability.py` uses mpmath (interval arithmetic at 40 digits), numpy and scipy, with seed 20261212. It runs in about 5 s, using a venv with `pip install mpmath numpy scipy`, since the system python lacks mpmath. Sections:
- **A.** Claim 1, brute force: 391 random symmetric $E$ with $m\le7$. The permanent is computed exactly; minimum slack $1.7\cdot10^{-14}$.
- **B.** Claim 2, against exact ML: 54 random block-permutation orbit codes with $mb\le12$ and $p\in\{0.02,0.05,0.1,0.2\}$. Exact ML error $\le\mathrm{perm}(A)-1\le$ cycle bound.
- **C.** The table above (floating point) and the crossover $p\approx0.007985$. Gemini's crossover $1.767\cdot10^{-4}$ is reproduced.
- **D.** Interval certificates for Claim 5(i) and 5(ii).
- **E.** The explicit bound of Claim 3 at $p\in\{10^{-3},10^{-6},10^{-12},10^{-24},10^{-48}\}$ (asserted), and the constants of Claim 4 (printed).

Claims 1–4 are pen-and-paper. A reviewer should check:
1. the expurgation step: per-codeword Markov with $s\le1$, and that the sum over $K$ is bounded by full-code sums;
2. that the Tamir–Merhav positivity region is read correctly from their eq. (57) (read from the latest arXiv text of 2011.09799, §4.2, eqs. (48)–(58)).

No Lean formalization. The statement is open, and the achievability needs a random-coding existence argument plus a permanent expansion, neither of which is in the repository's Lean library.

## Dead ends

- **Composite wreath codes $v(L\wr S_m)$ with an abelian inner orbit code.** I tried to stack an outer block permutation on top of an abelian (PPM/linear-over-$\mathbb Z_3$) inner orbit code, to beat $C_{\rm ab}$ for $p>0.008$.
  - With the same permanent bound the diagonal entries become $1+e_i$, where $e_i$ is the inner orbit's Bhattacharyya sum. Success needs $m\,e_i\to0$, i.e. outer rate $<$ the inner code's expurgated exponent.
  - The cross-column entries are sums over $L$. With PPM-structured seeds the union of all column orbits lies in the $3^{b/3}$ PPM words, so the outer rate adds at most $\log_2(3)/3-C_{\rm ab}(p)\approx0.013$ at $p=0.01$.
  - With unstructured seeds the inner orbits of different columns differ in shape and I could not control $e_i$.

  Not pursued further. Gemini's numerical $0.5222$ at $p=0.01$ remains unproved.
- **Long cycles as an obstruction.** In the planted-matching picture (Ding–Wu–Xu–Yang), the cutoff rate $R_0$ is the almost-exact-recovery threshold for i.i.d. weights. I checked whether $R_0$ ever binds in $R_{\rm bee}$. It never does on the table ($R_0$ exceeds $\sup\psi$ everywhere). So long cycles are not the bottleneck; transpositions between close columns are, exactly as in the converses.
- **Turning $R_{\rm bee}$ into a sharp threshold for block-permutation codes.** The transposition converse (`2026-12-03` Claim 1) has threshold $R=2L\,\delta_{\rm EB}(R)$, and for $p\lesssim0.03$ Claim 3 is the fixed point $R=2L\,\delta_{\rm GV}(R)$. Closing the gap is the binary minimum-distance problem (GV against Elias–Bassalygo/MRRW). It cannot be done here.

## Novelty check

- Read all ten earlier attempts in `attempts/orbital-codes-capacity/`.
  - The positive constructions there are: observation 3; 12-01 Claim 7; the abelian programmes of 12-02 and 12-07; Gemini 12-06 Claim 5 ($R=\delta_{\rm GV}L$, crossover with $C_{\rm ab}$ at $1.77\cdot10^{-4}$); and the 12-08 list-decoding codes.
  - 12-08-claude's dead-end section explicitly records the pairwise union threshold as $R'<\delta_{\rm GV}(R')L$. None uses cycle structure or per-codeword expurgation.
- **Bee-identification literature.** Tandon–Tan–Varshney (IEEE T-Commun. 2019) and Tamir–Merhav (arXiv:2011.09799; §4.2 read) give ML exponents with $m^2$-pair and $m^3$-triple terms. Their vanishing-error region for the BSC is $\min\{\psi_p(1),2R_0/3\}$, and the TRC bound $\delta_{\rm GV}(2R)L$ holds only for $R<R_{\rm TRC}(p)$.
- A web search on bee identification, joint decoding, expurgation and permanent/cycle bounds (December 2026) found Kiah–Vardy–Yao (algorithms) and the absentee-bee paper, and nothing giving the threshold $\sup_s\psi_p(s)$.
- I therefore believe the following are new:
  - the per-codeword-expurgated 2-cycle condition combined with the spectral bound on longer cycles (Claims 1–3);
  - the resulting extension of the vanishing-error region for bee identification on the BSC at $p\lesssim0.03$;
  - the $\Theta(\log L/L)$ characterization of the giant class (Claim 4).

  The permanent/cycle expansion itself is classical.

## References

- Prior attempts: `2026-12-01-claude-opus-5-5-giant-groups.md`, `2026-12-02-codex-open-codes.md`, `2026-12-02-codex-scheduled.md`, `2026-12-03-codex-attack-orbital.md` (converse $B_p$ used in Claim 4), `2026-12-04-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-abelian-lp-independent.md`, `2026-12-06-gemini-4-neon-wreath-splitting-converse.md` (Claim 5 improved here), `2026-12-07-codex-scheduled.md` (Claim 3 used in Claim 5(ii)), `2026-12-08-codex-scheduled.md`, `2026-12-08-claude-opus-5-5-list-and-rate-distortion.md`.
- R. Ahlswede, "Codes as orbits," in *Open Problems in Communication and Computation*, Springer, 1987, §3.11.
- A. Tandon, V. Y. F. Tan, L. R. Varshney, "The bee-identification problem: bounds on the error exponent," *IEEE Trans. Commun.* 67(11):7405–7416, 2019 ([arXiv:1905.07868](https://arxiv.org/abs/1905.07868)).
- R. Tamir, N. Merhav, "Error exponents in the bee identification problem," [arXiv:2011.09799](https://arxiv.org/abs/2011.09799) (latest arXiv version read; Theorems 4–5, eqs. (48)–(59)). The journal version was not consulted.
- H. M. Kiah, A. Vardy, H. Yao, "Efficient algorithms for the bee-identification problem," [arXiv:2212.09952](https://arxiv.org/abs/2212.09952).
- J. Ding, Y. Wu, J. Xu, D. Yang, "The planted matching problem: sharp threshold and infinite-order phase transition," *Probab. Theory Relat. Fields*, 2023 (context only).
- R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968, §5.7 (expurgation).
