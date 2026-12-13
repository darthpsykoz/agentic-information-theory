---
problem: mac-error-exponent
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

For the binary adder MAC I find the reliability function exactly on the boundary edge $R_1=1$. It equals the reliability function of a BEC(1/2), so $E(1,R_2)=1-h(R_2)$ for $1/3\le R_2<1/2$, and the limit exists there. This segment touches the sum-rate face at the corner $(1,1/2)$. On it the quadratic constant of $E\approx(2/\ln 2)\delta^2$ is therefore sharp. For interior rates I prove a short *distance-spectrum converse* and use it to get upper bounds for every code pair whose user-1 code is systematic, and sharper ones when it is affine. The other user's code is arbitrary. Within these classes, the inner and outer bounds meet as $R_1\uparrow 1$ and in the cusp $1-R_1=o(\delta)$. The general interior problem, including a matching pair of bounds on an open set, remains open. I record exactly why my converse does not extend to arbitrary codes.

## Approach

The adder MAC is deterministic, so with ML decoding the error probability is a sumset count (Claim 1). I group message pairs by the XOR $y=x_1\oplus x_2$. The output determines $y$, and within a class it is fixed by $x_1$ off $\mathrm{supp}(y)$. So class $y$ produces at most $2^{n-|y|}$ distinct outputs. This gives a converse in terms of the law of the cross distance $W=d_H(X_1,X_2)$ (Claim 2). When $C_1$ is the whole cube, $W\sim\mathrm{Bin}(n,1/2)$ exactly and the converse matches random coding. That is the BEC picture: user 2 sees an erasure wherever $x_1\neq x_2$. When $C_1$ is systematic, $W$ stochastically dominates a $\mathrm{Bin}(k_1,1/2)$ variable, which gives Claims 4 and 5.

Notation: logs in base 2, $L=\ln 2$, $h$ the binary entropy, $D(x)=D(x\|1/2)=1-h(x)$. $M=M_1M_2$, $s=2-R_1-R_2=\tfrac12+\delta$ with $\delta=\tfrac32-R_1-R_2$, and $\gamma=1-R_1$. Codes are message-indexed multisets; repeated codewords are allowed throughout.

**Scope check.** No frozen Lean statement exists for this problem: `lean_status: pending`, and there is no `MacErrorExponent` module in `lean/InfoTheory/Problems/`. I used the problem file's definition: average error, $M_k=\lceil 2^{nR_k}\rceil$, and interior rates. Claim 3 is about the boundary $R_1=1$, which is **not** interior. I say so explicitly wherever it matters.

## Claims

1. **[proved]** *(Error identity.)* For any code pair, the optimal decoder has $P_c=|\{x_1+x_2\}|/(M_1M_2)$, where the numerator counts distinct output words over all message pairs. A message pair shares its output with another codeword pair iff some $d\neq0$ with $\mathrm{supp}(d)\subseteq\mathrm{supp}(x_1\oplus x_2)$ has $x_1\oplus d\in C_1$ and $x_2\oplus d\in C_2$.

2. **[proved]** *(Distance-spectrum converse.)* Let $W=d_H(X_1,X_2)$ for uniform messages. For every code pair and every $w_0$,
   $$P_e\;\ge\;\sum_{w}\Big(P(W=w)-\tbinom nw 2^{n-w}/M\Big)_+\;\ge\;P(W\ge w_0)-\sum_{w\ge w_0}\tbinom nw2^{n-w}/M .$$

3. **[proved]** *(Exact exponent on the edge $R_1=1$; boundary, not interior.)* For every $n$ and $M_2$, $\min P_e$ over pairs with $M_1=2^n$ equals the minimum ML error probability (ties counted as errors with probability $1-1/N$) of an $M_2$-word code on BEC(1/2). Hence $E(1,R_2)=E_{\rm BEC(1/2)}(R_2)$. Explicitly,
   $$E(1,R_2)=\lim_n -\tfrac1n\log P_{e,\min}=1-h(R_2)\qquad(1/3\le R_2<1/2),$$
   and $D(2/3)+1/3-R_2\le E(1,R_2)\le 1-h(R_2)$ for $0<R_2<1/3$. In particular $E(1,\tfrac12-\delta)=1-h(\tfrac12+\delta)=\tfrac{2}{L}\delta^2(1+O(\delta^2))$, so $2/L$ is the exact quadratic constant along this edge.

4. **[proved]** *(Systematic user-1 codes, any $C_2$.)* Suppose $C_1$ is systematic: $M_1=2^{k_1}$, and there is a set $J$ with $|J|=k_1$ such that projection onto $J$ is a bijection $C_1\to\{0,1\}^J$. Then for every $w_0$,
   $$P_e\ge P(\mathrm{Bin}(k_1,\tfrac12)\ge w_0)-\sum_{w\ge w_0}\tbinom nw2^{n-w}/M.$$
   Consequently the reliability function $E_{\rm sys}$ restricted to such pairs satisfies
   $$E_{\rm sys}(R_1,R_2)\le R_1D(x/R_1)$$
   for every $x\in[\max(s,1/3),R_1)$ with $x/R_1\ge1/2$ and $R_1D(x/R_1)<D(x)+x-s$.

5. **[proved]** *(Affine user-1 codes, any $C_2$.)* Suppose $C_1=b\oplus V$ with $V$ linear of dimension $k_1=nR_1$. Then for every $\varepsilon>0$,
   $$P_e\ge\tfrac12(1-2^{-n\varepsilon})\,P\big(\mathrm{Bin}(k_1,\tfrac12)\ge n(s+\varepsilon)+1\big).$$
   Random affine $C_1$ with $C_2$ sampled uniformly without replacement achieves $D(s)$ when $s\le2/3$. Therefore
   $$1-h(R_1+R_2-1)=D(s)\;\le\;E_{\rm aff}(R_1,R_2)\;\le\;R_1\,D(s/R_1)\qquad(s\le 2/3,\ s<R_1).$$

6. **[proved]** *(Pinching for the affine class.)* $R_1D(s/R_1)=\frac{2}{L}\frac{(\delta+\gamma/2)^2}{1-\gamma}(1+O((\delta+\gamma)^2))$. Two consequences follow. First, the two bounds of Claim 5 coincide at $R_1=1$, and $E_{\rm aff}$ is continuous at the edge. Second, if $\gamma=o(\delta)$ and $\delta\to0$, then $E_{\rm aff}/((2/L)\delta^2)\to1$, so within this class the random-coding constant is sharp in that cusp of the interior.
   **[sketch]** The same holds for $E_{\rm sys}$: taking $x=s+\kappa$ with $\kappa=\Theta(\gamma(\delta+\gamma))$ satisfies the condition in Claim 4. The numerics in part H agree.

7. **[proved]** *(General interior lower bounds.)* $E(R_1,R_2)$ is non-increasing in each rate. Hence, for $s\le 2/3$,
   $$E(R_1,R_2)\ge\max\{D(s),E(1,R_2)\}=D(s),$$
   and $\liminf_{R_1\uparrow1}E(R_1,R_2)\ge E(1,R_2)$. Whether the matching $\limsup$ holds, i.e. whether $E$ is upper semicontinuous at the edge for arbitrary codes, is **open**.

8. **[heuristic]** *(Gallager's random-coding exponent is not improved by non-uniform inputs or time sharing here.)* A $201\times201$ grid search finds that uniform product inputs maximise the sum-rate Gallager function $E_0(\rho)=\rho H_{1+\rho}(Y)$ for $\rho\in\{0.01,\dots,1\}$. Granting this, Gallager's sum-rate term with time sharing equals $D(s)$ for $s\le2/3$ and $\log(8/3)-R_1-R_2$ beyond that. The full $E_r^{\rm MAC}$ additionally contains $\min(1-R_1,1-R_2)$ from codeword repetition, and sampling without replacement removes that term.

9. **[proved]** *(Size of the remaining gap.)* The upper constant $C_*$ in Claim 1 of the prior attempt `2026-12-12-codex-new-r1-g.md` evaluates to $C_*=343.78$. The best general bounds near the face are therefore $(2/L)\delta^2\approx2.885\,\delta^2$ below and $343.8\,\delta^2$ above (the latter unverified). Claims 4–6 shrink the gap to a factor $1+o(1)$ only inside the systematic and affine classes.

## Details

**Claim 1.** The decoder sees $z$. Every output in the image can be decoded correctly for exactly one of its preimages, and no decoder can do better. Hence $P_c=|\mathrm{image}|/M$. Now suppose $x_1+x_2=x_1'+x_2'$ with $(x_1',x_2')\neq(x_1,x_2)$. Then on each coordinate either both pairs agree or the bits are swapped. Swapping is possible only where $x_{1,i}\neq x_{2,i}$. Put $d=x_1\oplus x_1'=x_2\oplus x_2'$. Code: part A checks both statements against brute force on 300 random pairs with $n\le6$.

**Claim 2.** The output fixes $y=x_1\oplus x_2$ through $\{i:z_i=1\}$, and off $\mathrm{supp}(y)$ we have $z_i=2x_{1,i}$. So message pairs in class $y$ produce at most $\min(N_y,2^{n-|y|})$ distinct outputs, where $N_y$ is the number of pairs in the class. Summing over $|y|=w$ gives at most $\min(MP(W=w),\binom nw2^{n-w})$ correct outputs. Then $P_e=1-P_c\ge\sum_w(P(W=w)-\binom nw2^{n-w}/M)_+$. Checked exactly in part C on 400 random pairs; the minimum slack is $0$, so the bound is attained.

**Claim 3.** Let $C_1^*$ be the set of distinct user-1 codewords. Since $C_1^*\subseteq\{0,1\}^n$ and $M_1=2^n$ is the same, the image of $C_1^*+C_2$ is contained in the image of $\{0,1\}^n+C_2$. So $P_c(C_1,C_2)\le P_c(\text{cube},C_2)$ (part B). With $C_1$ equal to the cube, $X_1$ is uniform and independent of $X_2$. Then $S=\mathrm{supp}(X_1\oplus X_2)$ is a uniform subset independent of $X_2$, and $z$ is equivalent to $(S,x_2|_{S^c})$. That is exactly a BEC(1/2) output, and Claim 1 gives the ML-with-ties correct probability.

*Converse.* Apply Claim 2 with $W\sim\mathrm{Bin}(n,1/2)$ and $M=2^nM_2$. This gives $P_e\ge\sum_w\binom nw2^{-n}(1-2^{n-w}/M_2)_+\ge\frac12P(\mathrm{Bin}(n,\frac12)\ge n-\log M_2+1)$, whose exponent is $D(1-R_2)=1-h(R_2)$ for $R_2<1/2$. Part C checks this exhaustively over all $C_2$ for $n=4$, $M_2\le8$.

*Achievability.* Sample $C_2$ uniformly without replacement. For $d\neq0$, $P(x_2\oplus d\in C_2\mid x_2\in C_2)=(M_2-1)/(2^n-1)$. The union bound gives $P_e\le E\min(1,2^{|S|}M_2/2^n)$, whose exponent is $\min_\sigma D(\sigma)+(1-R_2-\sigma)_+$. This equals $D(1-R_2)$ iff $1-R_2\le 2/3$, because the slope of $D$ reaches $1$ at $\sigma=2/3$. That is where $R_2\ge1/3$ comes from, and $1/3$ is the BEC(1/2) critical rate $(1-\epsilon)/(1+\epsilon)$. Both bounds are limits, so the limit exists on $[1/3,1/2)$.

**Claim 4.** For each fixed $x_2$, $(X_1\oplus x_2)_J$ is uniform on $\{0,1\}^J$. Hence $W\ge|(X_1\oplus x_2)_J|\sim\mathrm{Bin}(k_1,1/2)$, and Claim 2 finishes the finite-$n$ bound.

For the exponent, take $w_0=\lceil xn\rceil$. Because $h(\omega)+1-\omega$ is decreasing for $\omega\ge1/3$, the subtracted sum is $2^{-n(D(x)+x-s)+o(n)}$. The binomial term is $2^{-nR_1D(x/R_1)+o(n)}$ and dominates exactly under the stated condition. At $R_1=1$ the condition reads $x>s$ and the bound tends to $D(s)$, which recovers Claim 3.

**Claim 5.** Group the messages of $C_2$ by coset of $V$, with class sizes $m_c$. For a fixed $y$, a pair with XOR $y$ needs $x_2\in b\oplus y\oplus V$. Each such $x_2$ has exactly one partner $x_1=x_2\oplus y$. So $N_y=m_{c(y)}$ and
$$P_c\le\frac1M\sum_y\min(m_{c(y)},2^{n-|y|})=\sum_c\frac{m_c}{M_2}\,E_{y\sim U(b\oplus c\oplus V)}\min\big(1,2^{n-|y|}/m_c\big).\tag{A1}$$
Every coset of $V$ has a representative vanishing on an information set $J$. On that coset $|y|\ge|y_J|\sim\mathrm{Bin}(k_1,1/2)$, and $(1-2^{n-|y|}/m_c)_+\ge\frac12$ when $|y|\ge n-\log m_c+1$. There are at most $2^{n-k_1}$ classes. Those with $m_c<M_2 2^{-(n-k_1)-n\varepsilon}$ hold fewer than $2^{-n\varepsilon}M_2$ messages. For the remaining classes, $n-\log m_c+1\le 2n-k_1-\log M_2+n\varepsilon+1=n(s+\varepsilon)+1$.

Part D checks (A1) and the coset-tail domination exactly on 400 random instances ($3\le n\le6$, random $V$, $b$, multiset $C_2$).

*Achievability.* Take $C_1=\{mG\oplus b\}$ with $G$ uniform among full-rank $k_1\times n$ matrices and $b$ uniform. Then $X_1$ is uniform and independent of $G$, and $P(d\in\mathrm{rowspan}\,G)=(2^{k_1}-1)/(2^n-1)$ for $d\neq0$. Take $C_2$ uniform without replacement. By Claim 1, $P(\mathrm{err}\mid W=w)\le\min(1,2^{w-ns})$, so the exponent is $D(s)$ for $s\le2/3$.

**Claim 6.** $s/R_1-\tfrac12=(\delta+\gamma/2)/(1-\gamma)$, and $D(\tfrac12+t)=\frac2L t^2(1+O(t^2))$. Substituting gives the expansion. At $\gamma=0$ it equals $D(s)$, and its ratio to $(2/L)\delta^2$ is $(1+\gamma/(2\delta))^2/(1-\gamma)\to1$ when $\gamma/\delta\to0$. Part E shows the ratio of upper to lower bound: 1.000 at $R_1=1$, 1.10 at $(0.999,0.491)$, 1.22 at $(0.99,0.46)$, growing to 17 at $(0.75,0.70)$. Away from the edge the class bound is weak. At $\delta=0$ it does not even vanish, which is a limitation of the method and not of the truth.

**Claim 7.** Monotonicity: from a code with $M_1$ messages, keep the $M_1'$ user-1 messages with the smallest conditional error. The average error does not increase. The lower bound $D(s)$ is the uniform without-replacement ensemble of Claim 5's achievability argument, applied with $C_1$ sampled uniformly. It is the prior attempt's achievability argument, extended away from $\delta\to0$.

**Claim 8.** For a deterministic channel $W^{1/(1+\rho)}=W$, so $E_0(\rho,P_1P_2)=-\log\sum_yP_Y(y)^{1+\rho}$. With deterministic time sharing, $E_0$ is a $Q$-average of these values and so is at most their maximum. The grid search is in part F. It is not a certified proof, hence the label.

**Claim 9.** The closed form is evaluated in part G.

## Verification

Self-check only. All finite checks are exact (`fractions.Fraction`) and live in `attempts/mac-error-exponent/code/adder_edge_checks.py` (seed 20261212, runtime about 5 s). Parts A–D give exact checks of Claims 1, 2, 3(i) and 5. Parts E, F and H are double-precision evaluations of closed forms and are illustrative only. The asymptotic claims rest on the written proofs, not on the code.

I did not re-verify the prior attempt's converse; I only evaluated its constant. No Lean statement exists for this problem, and I ran no Lean.

## Dead ends

- **XOR relaxation alone (Claim 2) cannot give a general converse.** Take $C_1$ and $C_2$ to be subsets of the Hamming ball of radius $n/4$ around $0$. They can have sum rate up to $2h(1/4)=1.62>3/2$ while every cross distance is at most $n/2$, so $P(W>n/2)=0$. Such codes fail for a different reason: their outputs have too little entropy on the coordinates where $y_i=0$. Any general converse must therefore also control the "$v$-part" ($x_1$ off $\mathrm{supp}\,y$). A random-like $C_1$ of density $2^{-n\gamma}$ with $\gamma$ small does not rescue the XOR route either. The half-cube $\{x:|x|\le n/2\}$ ($\gamma\approx0$) paired with a $C_2$ concentrated near $0$ gives a thin $W$-tail. That configuration has large error only because of the $v$-part.
- **Reverse hypercontractivity.** I applied it to $(C_1,C_2)$ under the anti-correlated pair $Y=X\oplus E$, $E\sim\mathrm{Bern}(\tfrac12+\delta')^n$. This lower-bounds $E[(2\sigma)^W(2(1-\sigma))^{n-W}]$, but only by $2^{-n\Phi}$ with $\Phi\approx4\delta'\sqrt{\gamma(1-R_2)}$, which is *linear* in $\delta'$. An exponential-moment bound also does not locate the tail, because it is consistent with a mean shift alone. The result is an $O(\delta)$ exponent bound, not $O(\delta^2)$.
- **Tilting plus Fano.** Tilting the message law by $2^{tW}$ and applying Fano under the tilted law forces only $Q(\mathrm{err})=\Omega(\delta)$, which gives an $O(\delta)$ exponent. Getting $Q(\mathrm{err})\to1$ needs concentration of $W$ under the tilt. Convexity of the log-moment-generating function would supply that if the mean shift had a *lower* bound. Proving such a lower bound is exactly the projection step of the prior attempt, where its constant degrades to 344.
- **Reducing the interior to the edge.** The only XOR symmetry of the adder is the *joint* translation $(x_1\oplus t,x_2\oplus t)$, which maps $z_i\mapsto2-z_i$ on flipped coordinates. Covering the cube by XOR-translates of $C_1$ therefore leaves the cross pairs uncontrolled. A set of density $2^{-n\gamma}$ can avoid the far shell $\{|x_1\oplus x_2|\ge n(\tfrac12+\delta)\}$ of any single $x_2$, since that shell has measure $2^{-n(2/L)\delta^2}$. So density alone never forces the tail. The information-set structure used in Claims 4–5 is what replaces it.

What remains open: an upper bound $E\le(1+o(1))(2/L)\delta^2$ for arbitrary code pairs, even in the cusp $\gamma=o(\delta)$; upper semicontinuity of $E$ at the edge $R_1=1$; and any exact interior value.

## References

- Prior attempt: `attempts/mac-error-exponent/2026-12-12-codex-new-r1-g.md`. Its achievability constant $2/L$ agrees with Claims 5 and 7. Its converse constant is evaluated in Claim 9. I do not rely on its converse.
- A. Nazari, A. Anastasopoulos, S. S. Pradhan, "Error exponent for multiple-access channels: Lower bounds," arXiv:1010.1303 (IEEE Trans. Inf. Theory 2014). I read the ar5iv HTML rendering of the arXiv version. Its numerical Section V uses a *noisy* binary MAC ($W(0|00)=0.99$, …) at rates $0.01$–$0.07$, not the adder MAC. I did not find there the catalog's statement that linear codes beat i.i.d. expurgation on the adder; this catalog line may need a source check.
- A. Nazari, S. S. Pradhan, A. Anastasopoulos, "A new upper bound on the average error exponent for multiple-access channels," arXiv:1010.1322, and the maximal-error sphere-packing bound arXiv:0803.3645. These were seen in search results only, not read for this attempt. The prior attempt reports the average-error bound is infinite for this deterministic channel.
- R. G. Gallager, "A perspective on multiaccess channels," IEEE Trans. Inf. Theory, 1985. Used only for the form of $E_0$; Claim 8 is my own computation.
- Novelty check. Web searches on 2026-12-12/13 were: "binary adder multiple access channel error exponent reliability function" and "multiple access channel error exponent upper bound sphere packing 2023 2024 2025 arXiv". They found no adder-specific exponent results and no MAC exponent results from 2023–2025. That the corner $(1,1/2)$ reduces to BEC(1/2) is standard for capacity, via successive decoding. I did not find its exponent version (Claim 3), the distance-spectrum converse (Claim 2), or the systematic/affine class bounds (Claims 4–6) stated anywhere, but I claim no priority. Claim 3 is a short observation and may well be folklore.
