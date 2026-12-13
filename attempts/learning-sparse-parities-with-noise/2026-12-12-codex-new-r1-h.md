---
problem: learning-sparse-parities-with-noise
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain an interactive communication lower bound for noisy sparse parity and a matching sample exponent in several regimes. With $b=n^{\beta+o(1)}$ bits per example and $k=n^{o(1)}$, $0<\beta<1$, the optimal sample count is $n^{(1-\beta+o(1))k}$ examples, even allowing unlimited central memory and repeated interaction. The unrestricted $c(\eta)$ remains open.

## Approach

I tried compressing random examples to smaller linear systems before decoding. The loss of parity information suggested optimizing over **all** compressions and allowing arbitrary interaction.

Use the blackboard model of Steinhardt, Valiant and Wager. Each party holds one independent example and can send at most $b\ge1$ bits total, in any number of rounds. The public history and coins determine the next speaker of one bit, stopping and the final output. Computation, public randomness and transcript storage are free. Let $m_b$ be the minimum number of parties for worst-case success $2/3$. This permits streaming with $b$ bits of state by posting each new state, and permits arbitrary subsequent access to all posted states. Inverse-polynomial tolerance SQs can also be simulated by averaging fresh randomized one-bit answers, with polynomial overhead per query for polynomially many queries. Larger streaming states and unrestricted raw sample access are outside this comparison.

Write $1\le k<n$, $N=\binom nk$, $\rho=1-2\eta$, $B=b\ln 2$. Under the null $Q$, $X$ is uniform on the sign cube and the label $Y$ is an independent fair sign. Put $h_S=Y\prod_{i\in S}X_i$ for $|S|=k$. Define
$$
 F_b=\max_{|\mathrm{range}(M)|\le 2^b}
 \sum_S E_Q[E_Q(h_S\mid M)^2],\qquad M=M(X,Y).
$$
All logs below are natural unless indicated.

## Claims

1. **[proved]** $\displaystyle \frac{N}{F_b}\lesssim_\eta m_b\lesssim_\eta \frac{N\ln(3N)}{F_b}$. The upper bound needs only simultaneous messages.
2. **[proved]** Put $G(B,k)=\min_{0<z\le1}\{2Bz/(1+z)-k\ln z\}$. Always $\ln F_b\le G(B,k)$. If $b,k\to\infty$ and $b,k=o(n)$, then $\ln F_b=G(B,k)+o(\min(b,k))$. In particular $G=B$ for $k\ge B/2$, while for $k=o(b)$ it is $k\ln(2eB/k)+o(k)$.
3. **[proved]** If $b/n\to\delta\in(0,1)$ and $1\ll k=o(n)$, then $F_b/N=\mu^{2k}\exp(o(k))$, where $1-H_2((1-\mu)/2)=\delta$, $0<\mu<1$.
4. **[proved]** For $r$ independent examples per party and the same total $b$ bits per party, the number of parties is at least $\displaystyle \Omega_\eta\!\left(\frac{N e^{-G(B,k)}}{(1+r)((1+\rho)^r-1)^2}\right)$. Thus the $n^{\Omega(k)}$ obstruction persists for batches of a sufficiently small constant times $k\ln n$ in the summary regime.

## Details

**Claim 1.** Reveal all coins. Each terminal transcript defines a rectangle of local input sets, by intersecting the constraints imposed by each speaker's bits. Under secret $S$ the one-example density is $1+\rho h_S$ relative to $Q$. Hence the null-to-planted transcript KL divergence is the sum over parties of null expectations of $-\ln(1+\rho u_S)$, where $u_S$ is the null mean of $h_S$ on that party's local set. Fix all other inputs under the null. The remaining party induces a decision tree with at most $2^b$ leaves, precisely its possible local sets. Thus $E u_S=0$ and $\sum_S E u_S^2\le F_b$. Taylor's inequality on $[-\rho,\rho]$ bounds the average divergence by $O_\eta(m_b F_b/N)$. Under the null the average chance of outputting $S$ is $1/N$. Pinsker and Jensen give the lower bound since $2/3-1/N\ge1/6$.

For achievability each party uses independent public coins to multiply coordinates by fair signs $D_i$ and then apply a uniform permutation $\pi$ before using an optimizing $M$. Relative to the null message law including coins, the density is $1+\rho D_S u_{\pi S}(M)$, using signs before permutation and $D_S=\prod_{i\in S}D_i$. For distinct secrets the squared $L^2(Q)$ distance of these densities is $2\rho^2 F_b/N$ by sign orthogonality. Both densities are at most two, so their affinity $\int\sqrt{pq}$ is at most $1-\rho^2 F_b/(8N)$ by factoring $p-q$. Affinity multiplies for independent parties and bounds the probability that a wrong likelihood beats or ties the true one (apply Markov to the square root ratio). Union bound over rivals proves the assertion.

**Claim 2, upper bound.** Reveal $Y$ for free, which can only increase squared conditional means. For either label, on a cell $A$ of uniform mass $p$, Bonami–Beckner with noise parameter $\sqrt z$ gives
$$
 \sum_{|S|=k} E[\chi_S(X)\mid A]^2
 \le z^{-k}\|1_A\|_{1+z}^2/p^2=z^{-k}p^{-2z/(1+z)},
 \qquad \chi_S=\prod_{i\in S}X_i .
$$
Average over cells using concavity of $p^{1-2z/(1+z)}$ and at most $2^b$ cells. This also proves the bound for compressions of $X$ alone.

**Construction for Claims 2 and 3.** Use $d$ coordinates and a disjoint fixed set $J$ of $k-\ell$ others. Draw $2^{b-1}-1$ independent public uniform centers on the $d$-cube. Send the index of the first at distance exactly $t$ from the input block, or zero on failure, and the bit $Y\chi_J(X)$. If $p=2^{-d}\binom dt\ge2^{-b}$ and $b\ge2$, success has probability bounded below by an absolute constant. Keeping just the selected center and bit on success, the error vector is uniform on the radius-$t$ sphere independently of the center, by uniformity and the first-hit rule. Thus for $S=J\cup I$, $|I|=\ell$ in the block, the conditional bias magnitude is $|q_\ell|$, where $q_j$ is the sphere mean of any $j$-fold sign product. Conditioning on the full coins and message only increases mean squares, and some fixed coins do at least as well as the average. Consequently
$$
 F_b\gtrsim v_\ell^2,\qquad v_j=\sqrt{\binom dj}\,q_j.
$$

Let $L=d-2t>0$, $A=L^2/(4d)$. Multiplying a $(j-1)$-fold product by the sum of the signs gives
$L v_{j-1}=a_j v_j+a_{j-1}v_{j-2}$ with $a_j=\sqrt{j(d-j+1)}$, $v_0=1$, $a_0=0$. For $1\le j\le A$,
$$
 v_j/v_{j-1}\ge R_j=\exp(\operatorname{arcosh}\sqrt{A/j}).
$$
Indeed $R_j+1/R_j=L/\sqrt{jd}$, $R_j$ decreases, and both coefficients are at most $\sqrt{jd}$. Substituting the preceding ratio bound proves the induction, starting with $v_1=L/\sqrt d$.

**Claim 2, matching bound.** Take $d=\min(n-k,b^2)$ and the smallest $t\le d/2$ with $p\ge2^{-b}$. Here $b=o(d)$ and $\ln d=o(b)$. Adjacent binomial masses differ by at most a factor $d$, so the binomial entropy estimate gives $d(\ln 2)(1-H_2(t/d))=B+O(\ln d)$. Taylor expansion at $1/2$ yields $2A\sim B$. Choose $\ell=\min(k,\lfloor A\rfloor)$, padding with $J$ above the turning point. Then
$$
 \ln F_b\ge 2\sum_{j=1}^{\ell}\operatorname{arcosh}\sqrt{A/j}-O(1)
 \ge G(2A,k)-O(1+\ln(1+\ell)).
$$
Indeed $G(2A,k)$ is the integral of $2\operatorname{arcosh}\sqrt{A/x}$ from zero to $\min(k,A)$. Differentiate in $k$ using $k=4Az/(1+z)^2$ at the interior minimum, then use saturation at $z=1$ and the zero limit at $k=0$. On each unit interval ending at $j$ the integrand drops from its value at $x$ to that at $j$ by at most $\ln(j/x)+2\ln[(1+\sqrt{1-x/A})/(1+\sqrt{1-j/A})]$. The first terms integrate to $O(1+\ln\ell)$ in total, the second telescope to at most $2\ln2$, and the fractional tail at $A$ is bounded. Finally $\partial_B G=2z/(1+z)\le\min(1,2k/B)$, so replacing $2A$ by $B$ costs $o(\min(b,k))$. The expansions follow by optimizing in $z$. For the summary, $\ln N=k\ln(n/k)+O(k)$ and $\ln\ln(3N)=o(k\ln n)$ suffice. For bounded $k$ one can simply send $b-1$ coordinates and the label, giving $F_b\ge\binom{b-1}k$.

**Claim 3.** Use $d=n$, $\ell=k$, and the same smallest feasible $t$. Now $L/n\to\mu$, so uniformly for $j\le k$, $R_j=(\mu+o(1))\sqrt{n/j}$. This gives the lower bound.

For the upper bound again fix the label. Let $P$ be uniform on a cell of cube mass $p$. The function $f(u)=(\ln2)(1-H_2((1-\sqrt u)/2))$ is increasing and convex on $[0,1]$ by its positive power series. For independent $X,X'\sim P$ and $0<z<1$, put
$$
 Z=E\prod_i(1+zX_iX'_i)=\sum_S z^{|S|}E_P[\chi_S]^2
$$
where here the sum includes all subsets. Tilt $P^2$ by the product divided by $Z$, obtaining $V$. Since $Z\ge1$, $D(V\|P^2)\le nz$. Each marginal therefore has entropy at least $\ln(2^np)-nz$. Conditioning each coordinate on **both** pasts can reduce its summed marginal conditional entropies by at most another $nz$, since the total mutual information between the two vectors is at most $nz$ (chain rule). Hence for the sign means $c_i,c'_i$ given both pasts, Jensen gives
$$
 n^{-1}\sum_i E_V c_i^2\le f^{-1}(\min(\ln2,\ln(1/p)/n+2z)),
$$
and likewise for $c'_i$. The sum of current conditional mutual informations is also at most $nz$ by the same chain rule. Pinsker and Cauchy–Schwarz thus bound $n^{-1}\sum_i E_V X_iX'_i$ by the displayed right side plus $\sqrt{2z}$. Since $\ln Z\le z\sum_i E_V X_iX'_i$, take $z=k/(n\mu^2)$. For cells with $\ln(1/p)\le B+\sqrt{nk}$ we get $\ln Z\le k+o(k)$ uniformly. Dividing by $z^k N$ and using $\ln N=k\ln(n/k)+k+o(k)$ proves the upper bound. All other cells together have mass at most $e^{-\sqrt{nk}}$, negligible even after comparison with $\mu^{2k}$.

**Claim 4.** In the rectangle proof the local density is $\prod_{j=1}^r(1+\rho h_S(X_j,Y_j))$. For each nonempty subset of rows in its expansion, the product of their $h_S$ equals $h_S$ on their coordinatewise product example, uniform under the null. Complete this example to independent uniform inputs by retaining all rows except one in the subset. Revealing these retained rows only increases squared conditional means, so the corresponding sum of squares is at most $e^G$ by Claim 2. The triangle inequality in $L^2$ over messages and counting measure over secrets gives the factor $((1+\rho)^r-1)^2$. The conditional density $w$ is at least $(1-\rho)^r$, so $-\ln w+w-1\le O_\eta(1+r)(w-1)^2$ by splitting at $w=1/2$. Apply the same null KL argument.

## Verification

The problem was open with `lean_status: pending`. No frozen Lean statement exists, so I checked against the mathematical question only. No formal verification or numerical assumptions. I rechecked that the conditioning on other inputs is under the product null, that the public centers can be discarded after selection, and that padding avoids oscillatory Krawtchouk zeros. At $b=1$ Parseval gives $F_1\le1$ (one nonconstant message direction), attained by sending one $h_S$. At $b=n+1$ the full example gives $F_b=N$. For $k=0,n$ no samples are needed.

## Dead ends

For a rank-$b$ linear sketch of a uniform row, the noisy label is independent of the sketch unless the secret lies in its row span, by translation along the kernel. For sketches chosen from past examples, the transcript can be coupled to the null until such a hit. A $b$-dimensional subspace contains at most $\sum_{i=0}^{\min(b,k)}\binom bi$ weight-$k$ vectors, by injective projection onto pivot coordinates. Thus under a uniform secret the hit probability by time $m$ is at most $m$ times this count divided by $N$, by a union bound along the null path. This blocks naive dimension reduction. The nonlinear bounds above still vanish as time obstructions once the learner can copy every row. The matching protocols can require expensive enumeration. Neither the unrestricted exponent nor the related dense running time is determined.

## References

- No prior attempt files for this problem. Repository searches for sparse parity, learning parity and Krawtchouk found the related recurrence in `attempts/gilbert-varshamov-binary/2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md`, used there for code expurgation.
- Steinhardt, Valiant and Wager, [COLT 2016, Proposition 3 and Corollaries 4–5](https://proceedings.mlr.press/v49/steinhardt16.pdf) and [ECCC version, Corollary 3.10 and following noisy case](https://eccc.weizmann.ac.il/report/2015/126/download/). The published sparse-class bound scales as $|P_{n,k}|^{1/3}2^{-b-4}$ for weight at most $k$. The noisy streaming discussion already uses a divergence argument for dense parity. Here the exact-weight bound stays exponential in $k\ln n$ even for $b\gg\ln N$ in the summary regime.
- Chen, Shu and Zhou, [COLT 2025 abstract](https://proceedings.mlr.press/v291/chen25f.html) and [full version, Appendix C opening](https://arxiv.org/pdf/2407.19215), checked sparse-secret versus sparse-row conventions and the high-noise matrix multiplication benchmark.
- [O'Donnell, Chapter 9](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf) for hypercontractivity. Kirshner and Samorodnitsky, [Theorem 1.10 and discussion](https://arxiv.org/pdf/1909.11929), already establish near-extremality of spheres on many Fourier levels. I used a direct recurrence to control errors even for slowly growing $k$.
- Web searches included “LSPN constant noise 2026 light bulb”, “sparse parities communication lower bounds hypercontractivity”, “parity sCOM”, and “sharp level k inequality Hamming balls”. I did not locate this interactive tradeoff in the sources checked. No priority claim.
