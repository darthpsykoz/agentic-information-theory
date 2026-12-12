---
problem: nof-set-disjointness
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a linear lower bound for randomized three-player protocols whose transcript probabilities can be estimated cheaply from the two separate inputs visible to the output player. A short linear sketch shows why this extra hypothesis is substantial. The unrestricted randomized exponent remains open.

## Approach

Write the inputs as $x,y,z\in\{0,1\}^n$. The player seeing $x,y$ outputs the answer from these inputs, the public seed $r$ and the transcript $T$. An answer produced elsewhere can be broadcast for one bit. When $x\cap y=\{i\}$, the output predicts $1-z_i$. I tried to transfer pairs of strings $z,z'$ giving the same transcript from disjoint $x,y$ to pairs meeting at a coordinate where the strings differ. Yang and Zhang's deterministic argument needs just one such collision. With error, large transcript classes can dominate the collisions, so I weight by an estimate of the reciprocal class probability.

Let $\mu_0$ independently choose each pair of bits $00,10,01$ with probabilities $1/2,1/4,1/4$. Let $\mu_i$ overwrite coordinate $i$ by $11$ and $\nu=n^{-1}\sum_i\mu_i$. At fixed $x,y,r$ let $p_t=\Pr_Z[T(x,y,Z;r)=t]$ for uniform $Z$.

## Claims

1. **[proved]** Suppose a cost-$c$ protocol has worst-case error at most $1/3$, even just for $|x\cap y|=1$. Assume that for each public $r,t$, two parties holding $x$ and $y$ separately can check consistency of the output player's messages along $t$ and produce a number $q_t\ge0$ in $s$ bits, with $\sum_t q_t\le1$ pointwise. Both outputs must be functions of the auxiliary transcript and public data. Include any extra independent public coins in $r$. If $c+s=o(n)$, then
   \[
   \mathbb E_{\nu,r}\sum_t p_t^2/q_t \ \ge\ 1+1/9-o(1).
   \]
   Use $0/0=0$ and positive over zero as infinity. Thus any fixed gap below this threshold forces $c+s=\Omega(n)$.
2. **[proved]** In particular, allow the two players seeing $Z$ to interact arbitrarily while the output player stays silent. For a fixed leaf $t$, let $a_t(x),b_t(y)$ be the probabilities over uniform $Z$ of satisfying each speaker's own constraints along that path, respectively, suppressing $r$. If $\mathbb E_{\nu,r}\sum_t p_t^2/(a_tb_t)\le 1+1/9-\delta$ for fixed $\delta>0$, then $c=\Omega_\delta(n)$. This includes simultaneous messages independent under uniform $Z$ at each fixed $x,y,r$, with arbitrary marginal biases.
3. **[proved]** There are simultaneous linear sketches of cost $O(\sqrt n)$ for which even $\mathbb E_r\sum_t p_t^2/q_t\le 10/9$ on **every** singleton pair requires $s=\Omega(n)$. These sketches illustrate a barrier and do not compute disjointness.

## Details

**1 [proved].** First, for every rectangle $U=A\times B$ of $\mu_0$-mass $R>0$ and every $D\subseteq[n]$,
\[
\frac1n\sum_{i\in D}\mu_i(U)\ \ge\
R\left(\frac{|D|}n-15\sqrt{\frac{\ln(1/R)}n}\right).
\]
Here is a product-distribution proof of the corruption estimate. Choose a uniform subset $S$ of coordinates. Give $x$ independent fair bits on $S$ and zeros elsewhere, and $y$ independent fair bits on $S^c$ and zeros elsewhere. Write $a,b$ for the conditional probabilities of $A,B$, so $\mathbb E ab=R$. With $i$ removed from the allocation, write $a_j,b_j$ for the probabilities when the respective bit at $i$ is fixed to $j$. For $i\in S$,
$|a_1-a_0|=2a\,|2\Pr[x_i=1\mid A,S]-1|$ and $b_0=b$. The sum over $i\in S$ of the squared absolute biases is at most $2\ln(1/a)$ by entropy subadditivity applied to the uniform law conditioned on $A$ and the binary Pinsker inequality. Zero-mass terms contribute zero. Since membership of $i$ in $S$ is fair and independent of the other allocations,
\[
\frac1n\sum_i\mathbb E |a_1-a_0|b_0
\le 4\mathbb E ab\sqrt{2\ln(1/a)/n}
\le 6R\sqrt{\ln(1/R)/n}.
\]
The last step uses $\ln(1/a)\le\ln(1/(ab))$ and Jensen under weights $ab/R$. The symmetric bound holds for $a_0|b_1-b_0|$. Now $\mathbb E a_1b_1=\mu_i(U)$ and $R=\mathbb E[(2a_0b_0+a_1b_0+a_0b_1)/4]$. Lower bound $a_1b_1$ by $a_0b_0-|a_1-a_0|b_0-a_0|b_1-b_0|$ and sum to obtain the display.

Pad to $M=2^c$ transcript slots. Fix $\lambda>0$ and put $h_t=q_t+\lambda/M$. For independent uniform $Z,Z'$ weight a pair by $W=1/h_t$ if both transcripts equal $t$, and zero otherwise. Write $D=\{j:Z_j\ne Z'_j\}$. At fixed $r,Z,Z',t$, the event of this common leaf splits into at most $2^s$ rectangles of constant weight. Indeed the auxiliary transcript checks the $x,y$ player's constraints and fixes $q_t$, and each remaining speaker checks both strings locally.

Apply the display on each rectangle and average. Rectangles with $R<e^{-L}$ cost at most $M^2 2^s e^{-L}/\lambda=o(1)$ in discarded weighted mass for $L=\sqrt{n(c+s+1)}$. Also $|D|/n<1/2-(L/n)^{1/4}$ costs $o(1)$ by Hoeffding and $W\le M/\lambda$. Consequently, with all coins and strings averaged,
\[
\frac1n\sum_i\mathbb E_{\mu_i} W\,\mathbf1_{i\in D}
\ge (1/2-o(1))\mathbb E_{\mu_0} W-o(1)
\ge \frac{1/2-o(1)}{1+\lambda}-o(1),
\]
since $\sum p_t^2/h_t\ge1/(1+\lambda)$ by Cauchy–Schwarz.

On $\mu_i$ write $d_t=\mathbb E_Z[(-1)^{Z_i}\mathbf1_{T=t}]$. Twice the left side equals $\mathbb E_{\nu,r}\sum_t(p_t^2-d_t^2)/h_t$ by independence. Prediction with success at least $2/3$ implies $\mathbb E_{\nu,r}\sum_t|d_t|\ge1/3$ by correlating the predicted sign with the true sign. Hence $\mathbb E_{\nu,r}\sum_t d_t^2/h_t\ge1/[9(1+\lambda)]$. Combine, use $q_t\le h_t$, and let $\lambda$ decrease to zero after taking the lower limit. The linear conclusion follows by excluding any subsequence with $(c+s)/n\to0$.

**2 [proved].** Running the speakers with independent copies of $Z$ gives leaf law $a_tb_t$, even with interaction. Each party rounds its factor down to a power of $1+\epsilon$ (zero stays zero). Positive factors are at least $2^{-n}$, so exchanging the two exponents takes $O_\epsilon(\log(n+1))$ bits. The product gives a subprobability estimate increasing the displayed second moment by at most $(1+\epsilon)^2$. Take $\epsilon$ small compared to $\delta$ and apply Claim 1.

For simultaneous binary linear messages in $Z$ with row spaces $U_x,V_y$, the sum $\sum_t p_t^2/(a_tb_t)$ equals $2^{\dim(U_x\cap V_y)}$ since the joint and marginal laws are uniform on images of dimensions $\dim(U_x+V_y),\dim U_x,\dim V_y$. Thus the criterion allows occasional dependencies. Sending all of $Z$ from one speaker attains the linear order with independent messages.

**3 [proved].** Use $m=\lfloor\sqrt{(n-1)/8}\rfloor$ for large $n$. Encode $m\times m$ matrices $A,B$ over $\mathbb F_{16}$ on disjoint blocks of $x,y$ respectively, with one additional common 1 and all other bits zero. Read $2m$ field elements $u,v$ from $Z$ in a fixed binary basis. Send $Au+v$ and $Bu+v$. The joint output is uniform on $16^{m+\operatorname{rank}(A+B)}$ points by elimination in characteristic two.

Two parties can publicly sample $t$ using $8m$ bits and then evaluate $q_t$. Put $N=16^{2m}$. Declare full rank when $q_t\le4/N$. In full rank the error is at most $1/4$ by the subprobability condition. At rank $m-1$, $p_t=16/N$ on the support, so the error is at most $(10/9)/4$ by Markov applied to $p_t/q_t$ under the sampled law, including auxiliary coins. Sherstov and Storozhenko's Theorem 3.15 requires $\Omega(m^2)$ bits for this distinction, even quantumly. Thus $s=\Omega(n)$.

## Verification

First attempt. The directory was absent and the problem was open. The file has `lean_status: pending` and no paired frozen Lean statement was found. I checked the mathematical question only. I rechecked the two different sources of independence in the collision calculation, the zero-probability convention, the order of limits and the singleton encoding. No numerical evidence or formal verification is used.

## Dead ends

For unrestricted interaction the $x,y$ player can announce the singleton index in $O(\log n)$ bits on the test distribution. Checking that message with separated $x,y$ can be expensive. Even with that player silent, the raw collision calculation weights leaves by $p_t^2$ while correctness weights them by $p_t$. Claim 3 rules out a cheap uniform guarantee for the proposed correction based only on message length. It leaves open an average guarantee on $\nu$ or a different use of correctness. I obtained neither a stronger unrestricted exponent nor a polynomial saving in a protocol.

## References

- No prior attempt filenames. The related catalog proposal is `proposed-problems/open_problems_v1.md`, item 132. Repository searches for forehead communication and cylinder intersections found no related proof.
- I searched for 2026 NOF disjointness lower bounds, randomized one-way lifting, simultaneous linear sketches, rectangle corruption and finite-field rank. [Sherstov, Theorem 1.1 and Corollary 5.3](https://web.cs.ucla.edu/~sherstov/pdf/directional.pdf) confirm $\Omega(\sqrt n/(k2^k))$ even for unique intersection. [Rao and Yehudayoff, CCC 2015, Theorem 1.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol033-ccc2015/LIPIcs.CCC.2015.88/LIPIcs.CCC.2015.88.pdf) already give deterministic $\Omega(n/4^k)$.
- I checked [Yang and Zhang, revision 2, Theorem 1.4 and §4](https://eccc.weizmann.ac.il/report/2025/073/revision/2/download/) for the deterministic collision argument and [C. Wang, Theorem 1](https://arxiv.org/pdf/2609.32542) for randomized one-way lifting with a generalized inner product gadget. The restricted randomized result here uses the actual AND coordinates and permits interaction under the stated extra conditions. I found no matching criterion in these sources and make no priority claim.
- [Braun, Fiorini, Pokutta and Steurer, Lemma 4](https://arxiv.org/pdf/1204.0957) gives the fixed-size rectangle comparison that motivated the product version. [Sherstov and Storozhenko, arXiv v1, §3.5 and Theorem 3.15](https://arxiv.org/pdf/2410.20094v1) supplies the promised rank lower bound used above.
