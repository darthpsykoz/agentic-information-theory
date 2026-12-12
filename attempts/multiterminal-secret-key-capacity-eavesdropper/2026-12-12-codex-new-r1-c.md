---
problem: multiterminal-secret-key-capacity-eavesdropper
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For all terminals active, I obtain unrestricted capacity for the triangle PIN with arbitrary linear leakage and its analogue with $m$ independent blocks each missing at just one terminal. More generally I compute the capacity of affine public discussion on finite linear sources, allowing nonlinear key extraction. A ternary example separates this rate from unrestricted capacity, so this approach fails even before introducing helpers.

## Approach

I tried to attain the partition converse after separately degrading Eve for each partition. Even an exact answer for all sources with helpers would have to handle arbitrary two-party interaction by adjoining a constant helper. I focused on the obstruction to implementing a proposed residual uncertainty space by *local* messages. The linear calculation gives a finite optimization over subspaces, with partitions forming a distinguished subset.

## Claims

Take $A=[m]$, $U$ uniform on a finite-dimensional space $E$ over $\mathbb F_q$, $X_i=A_iU$, $Z=WU$, with linear maps and $\bigcap_i N_i=0$ for $N_i=\ker A_i$. Write $D=\ker W$, $d=\dim D$. Rates below are in $q$-ary symbols, so multiply by $\log_2 q$ for bits. Define
$$
B=\{(x_i-x_m)_{i<m}:x_i\in N_i,\ Wx_1=\cdots=Wx_m\}
\subseteq \mathbb F_q^{m-1}\otimes D,\qquad
b(T)=\dim[B\cap(T\otimes D)].
$$

1. **[proved]** Suppose the public history determines the next speaker or termination. For each fixed history the message must be affine in the sender's observation and its private vector of independent uniform field symbols. With arbitrary key decoders the capacity is
   $$
   C_{\rm aff}=d-\max_{0\ne T\le\mathbb F_q^{m-1}} b(T)/\dim T .
   $$
   Noninteractive linear discussion with exact omniscience and perfect secrecy attains every strictly smaller positive rate asymptotically.
2. **[proved]** Restricting the maximum to the spaces of block-constant vectors modulo constants for nontrivial partitions gives an upper bound on unrestricted capacity. If the $N_i$ form a direct sum inside $E$, the two bounds coincide and
   $$
   C_{\rm SK}=d-\max\left\{\max_i h_i,\ \frac{\sum_i h_i+s}{m-1}\right\},
   \qquad h_i=\dim(N_i\cap D),\quad s=\dim\bigcap_i WN_i .
   $$
   In coordinates adapted to $E=E_0\oplus\bigoplus_i N_i$, everyone sees the common block $E_0$ and terminal $i$ misses only block $N_i$. For $m=3$ the three partially observed blocks are precisely the three edges, of arbitrary dimensions.
3. **[proved]** For independent uniform trits $X,Y$, observations $X,Y,X+Y$ and Eve $X-Y$ over $\mathbb F_3$, $C_{\rm aff}=0$ but unrestricted capacity is at least $2/9$ **bits** per sample.

## Details

### 1. Local implementation and the affine converse

Use superscript $n$ for direct powers, identifying $B^n$ with tuples of $m-1$ vectors in $D^n$. Call a space $L\le D^n$ admissible if
$$
B^n\cap L^{m-1}=0. \tag{1}
$$
Equivalently, whenever $x_i\in N_i^n$ are congruent modulo $L$, all are zero. Indeed their differences automatically lie in Eve's kernel and the common kernel of the observations is zero. In particular $L\cap N_i^n=0$ and $\bigcap_i(N_i^n+L)=L$. Have each terminal broadcast a basis of the linear forms annihilating $N_i^n+L$, evaluated on $U^n$. These are local and the resulting fiber is a coset of $L$. Each terminal resolves it uniquely. Eve's observation is constant there, so any linear map restricting to an isomorphism from $L$ onto $\mathbb F_q^{\dim L}$ gives a perfect key.

For $r=\dim T>0$, (1) requires $nb(T)+r\dim L\le rnd$ by taking dimensions inside $T\otimes D^n$. Conversely choose a uniformly random linear map $D^n\to\mathbb F_q^a$ and take its kernel. For a nonzero tuple in $B^n$, write its vectors as rows in a basis of $D^n$. If its column space is $T$, its rows span dimension $r$, so the chance they are all killed is $q^{-ar}$. There are at most $q^{nb(T)}$ such tuples since each sample lies in $B\cap(T\otimes D)$. Taking $a=\lceil n\max_T b(T)/\dim T+\sqrt n\rceil$ makes the union bound over the fixed finite list of nonzero $T$ tend to zero. The kernel has dimension at least $nd-a$.

For necessity, fix a transcript of positive probability. Include the private coins in the input space, writing $P_i$ for the kernel of terminal $i$'s full view before discussion (observation and own coins). Conditional on this transcript the enlarged input is uniform on an affine space of direction $M$. The equations sent by $i$ have linear parts vanishing on both $P_i$ and $M$, since the history is fixed. Hence
$$
\bigcap_i(P_i+M)=M.
$$
Indeed any direction in the intersection satisfies every homogeneous transcript equation. Put $N=\sum_i(M\cap P_i)$, $D'=D^n\oplus\text{(coin space)}$, and let $L'$ complement $N\cap D'$ inside $M\cap D'$. Given Eve and the transcript, the coset $G$ of the input modulo $N$ has entropy $\dim L'$ by uniformity.

The projection $L$ of $L'$ onto the source is injective on $L'$ and satisfies (1). To see both facts, take $v_i\in L'$ with $v_m=0$ whose projections equal $x_i-x_m$ for $x_i\in N_i^n$. Lift $x_m$ to a vector $y$ by setting its coin block $i$ to minus the corresponding block of $v_i$. Then $y+v_i\in P_i$, so $y\in M$ by the intersection identity. Thus every $y+v_i\in N$, giving $v_i\in N\cap L'=0$. Taking all $x_i=0$ also rules out any nonzero pure coin vector in $L'$. Consequently $H(G\mid Z^n,F)\le nC_*$ where $C_*$ denotes the formula in Claim 1 and the coset is indexed within each transcript.

Finally $G,F$ predict terminal 1's output with vanishing error. Conditional on $F$, add independent uniform shifts in $M\cap P_i$ successively for all $i$. Each step preserves the uniform law and leaves output $i$ unchanged. Output 1 therefore changes with probability at most twice the conditional disagreement probability per step. The final input is an independent redraw given $G,F$ since the sum of the shifts is uniform on $N$. Averaging and using the best deterministic predictor gives error at most $2me$ for output 1, hence at most $(2m+1)e$ for the stipulated key, where $e$ is the original error. Fano and secrecy now give
$$
(1-(2m+1)e)\log_q|\mathcal K_n|\le nC_*+\log_q2+o(1).
$$
This argument needs no a priori rate bound.

### 2. Which subspaces have an entropy converse?

For a partition $\mathcal P$ into $p\ge2$ blocks let $T$ consist of $(t_i-t_m)_{i<m}$ for scalars constant on each block. Write $N_C=\bigcap_{i\in C}N_i$. In $B\cap(T\otimes D)$ the $x_i$ coincide within each block. They are uniquely determined by their differences. Counting the common image under $W$ and its fibers gives
$$
b(T)=\dim\bigcap_C WN_C+\sum_C\dim(N_C\cap D),\qquad \dim T=p-1.
$$
Put $S=\bigcap_C WN_C$ and give Eve only $J=WU\bmod S$. Then $H(U\mid J)=d+\dim S$. Given $X_C,J$ the remaining direction is $N_C\cap W^{-1}S$, of dimension $\dim(N_C\cap D)+\dim S$ because $S\subseteq WN_C$. Subtracting yields $H(X_C\mid J)=d-\dim(N_C\cap D)$. Thus
$$
\frac{\sum_C H(X_C\mid J)-H(U\mid J)}{p-1}=d-b(T)/(p-1).
$$
This bounds any protocol. For the block views including coins, conditional total correlation (sum of marginal entropies minus joint entropy) starts at $n$ times the numerator given $J^n$. Independent coins cancel. Conditioning also on each public message decreases it by the sum of the other blocks' conditional mutual informations with that message, since the sender block determines it given the past. At the end it is at least $(p-1)H(K\mid J^n,F)-\sum_C H(K\mid X_C^n,\text{coins}_C,F)$ by conditional subadditivity given the key. Fano and secrecy yield the bound after moving the error multiples of $\log_q|\mathcal K_n|$ to the left. Finite private strategy tables suffice for finite protocols, and almost surely terminating discrete discussions can be truncated with arbitrarily small error, retaining the original key and coarsening the transcript.

For direct-sum kernels put $u_i=e_i$ for $i<m$ and $u_m=-\mathbf1$. A tuple is $\sum_i u_i\otimes x_i$. Projection onto each separate $N_i$ shows $x_i\ne0$ requires $u_i\in T$. Any $m-1$ of the $u_i$ are independent. A proper $T$ therefore misses some $u_i$, forcing the common image to be zero, and $b(T)=\sum_{u_i\in T}h_i\le(\dim T)\max_i h_i$. Singleton cuts realize the $h_i$, and the full space gives the remaining term. This proves Claim 2.

### 3. Nonlinear separation

The three kernels are generated respectively by $(0,1),(1,0),(1,-1)$. Choose representatives $(0,-1),(1,0),(-1,1)$ with common Eve image $1$. Subtracting the third from the first two gives $(1,1),(-1,-1)$, so $T=\langle(1,-1)\rangle$ has $b(T)=1=d$. It is not a partition space.

Publicly announce the three membership flags for $X,Y\in\{0,1\}$ separately and $X+Y\in\{0,2\}$. All pass exactly on $(0,0),(1,1)$. Each terminal can identify the fair bit there and Eve sees zero. Take the first $\lfloor nR\rfloor$ successes for any $0<R<2/9$, using a fixed string on shortage. Given the flags and Eve, successful bits remain independent and fair. The conditional entropy deficit is bounded by $nR$ times the exponentially small binomial shortage probability, proving both strong requirements.

## Verification

First attempt. The directory was absent and the problem was open with `lean_status: pending`. There is no frozen statement to compare against. I used the written strong secrecy and uniformity conditions. No Lean verification or numerical inference.

I checked the direct-sum formula at $W=0$ (unit triangle gives $3/2$), injective $W$ (zero), and binary unit triangle with Eve seeing the sum of all edges ($d=2,h_i=0,s=1$, giving $3/2$). For the latter, direct conditioning on Eve gives the weaker singleton-partition upper bound $2$. The affine converse allows transcript-dependent coefficients and nonlinear outputs. Its uniform-coin hypothesis matters.

## Dead ends

The partition converse would suffice for all linear sources if some maximizing $T$ always came from a partition. In Claim 3 each cut has $b=0$ and the full space gives $b/\dim T=1/2$. The nonpartition line doubles this penalty but only constrains affine discussion. The example does not refute optimality of *nonlinear* secure omniscience, since failed samples can simply be revealed. Neither the unrestricted ternary rate nor the general source and helper problem is settled here.

## References

- No prior attempt for this problem. Related files checked include [2026-12-12-codex-parallel-r1-c.md](../secret-key-capacity-public-discussion/2026-12-12-codex-parallel-r1-c.md) on two-party positivity and [interactive-secrecy-compression-duality.md](../../hypotheses/interactive-secrecy-compression-duality.md) on two-party leakage. Neither supplies the subspace calculation.
- [Csiszár and Narayan, 2004](https://user.eng.umd.edu/~prakash/Csiszar%20%26%20Narayan-IT%202004.pdf), introduction, Definition 1 and (3)–(4). General joint linear leakage need not factor as in (4).
- [Vippathalla, Chan, Kashyap and Zhou, author version](https://arxiv.org/pdf/2112.00394), Sections IV and VII, Conjecture 1 and Theorems 2–3. They prove duality for perfect linear optimal schemes and solve two-user and tree cases. Claim 2 reaches a cycle and Claim 3 obstructs the linear optimality route. Their [ITW 2022 abstract](https://scholars.cityu.edu.hk/en/publications/positivity-of-secret-key-capacity-for-hypergraphical-sources-with/) reports hypergraphical positivity and capacity for minimally connected sources.
- Recent abstracts checked include [Ando et al., November 2026](https://arxiv.org/abs/2611.16776) on one-shot key relay against wiretap sets and [Pathegama and Bhattacharya, November 2026](https://arxiv.org/abs/2611.29616) on partitions without Eve side information. For the two-party obstruction I also checked [GGK, Theorem 4](https://arxiv.org/pdf/1709.05174) and [Pauwels, Gisin and Renner, v2, Appendix C](https://arxiv.org/html/2607.25838v2).
- Searches included “linear wiretapper PIN triangle cycles”, “wiretap secret key capacity FLS secure omniscience 2026”, and “linear discussion wiretapper nonlinear secret key capacity”. I did not locate the subspace formula or ternary separation in the material checked. Priority remains unverified.
