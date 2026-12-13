---
problem: quantum-entropy-cone-four-party
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Approaching either Linden–Winter ray forces the entire quantum information bottleneck curve of $AB$ in each direction to converge to a line of slope $1/3$ up to saturation. A separate test bounds how often local measurements can agree on a random label. When $C,D$ are independent and conditioning on either makes $A,B$ independent, the optimal agreement probability has order $N^{-1/3}$ if the agreed label must be uniform on $N$ possibilities. This holds even for quantum states. A classical construction attains this order.

The tests distinguish two obstacles to extending a three-party candidate. I give separable examples matching the rays on $ABC$ and passing the bottleneck test, for which agreement still rules out **every** fourth-party extension to the desired limit. The unrestricted closure question remains open.

## Approach

In bits, put
$$
a=S(A),\quad b=S(B),\quad m=I(A:B),\quad
\delta=I(A:B|C)+I(A:B|D)+I(C:D),\quad g=\delta-m.
$$
Thus $g$ is $\operatorname{Ing}(A,B;C,D)$. Both representatives in the problem have $(a,b,m,\delta)=(3,3,2,0)$. Their $ABC$ coordinates also give $I(B:C)=2$ and $I(B:C|A)=0$.

I tried recovering a second output from $A$ that would retain its correlations with $B$. Strong subadditivity (SSA) gives a converse for **every** such channel. To test its limitations I hid the relevant coordinates and basis in a random key. Measuring in a fixed basis sometimes guesses this key. Keeping only coincidences reveals a further obstruction invisible in the limiting bottleneck curve.

## Claims

1. **[proved]** Purify $ABCD$ by $E$, set $R=BCDE$, and let any channel on $A$ output $X$. Then
   $$
   I(X:B)-\tfrac13 I(X:R)\le \tfrac23 a+g. \tag{1}
   $$
   Any channel $A\to XY$ satisfies $I(X:B)+I(Y:B)\le 2(a+g)$. Also $E_{\rm sq}(B:CDE)\ge b-a-g$. At a limit $t$ times either ray, $t>0$, the optimal relevance at reference information budget $q$ converges uniformly to $\min(q/3,2t)$, the optimal two-output average converges to $t$, and this squashed entanglement converges to $2t$. This works in both orientations of $AB$ and with collective processing of any number of copies at per-copy budgets.

2. **[proved]** Take local measurements on $A,B$ with finite classical outcomes $U,V$ and no additional shared resource. For any designated set of labels let $F$ indicate that $U=V$ in this set, with $p=\Pr(F=1)>0$. Then
   $$
   p H(U|F=1)\le\delta+3h_2(p). \tag{2}
   $$
   If $\delta=0$, then $H(U|F=1)\le 3\log_2(1/p)$. In particular uniform successful labels give $p\le N^{-1/3}$.

3. **[proved]** For $N=k^3$, integer $k\ge2$, a classical law with $\delta=0$ achieves uniform successful labels and $p=1/(16k)+3/(16N)$. Thus the exponent in Claim 2 and the coefficient three of the binary entropy in (2) are optimal. The order holds for arbitrary $N$.

4. **[proved]** For each ray there are fully separable $ABC$ sequences with the required seven limiting entropies at $t=1$ and both limiting bottleneck curves of Claim 1. Yet every choice of extensions has $\liminf\delta\ge1/3$. In particular no argument using only those seven limiting entropies can force a channel recovering both $AB$ and $CB$ mutual informations to vanishing error.

## Details

### 1. Splitting one party

Dilate the channel to an isometry $A\to XY$ with the environment included in $Y$. Write $x=I(X:B)$, $y=I(Y:B)$ and $q_X=I(X:R)$, $q_Y=I(Y:R)$. For $Z=C,D$ the chain rule and endpoint data processing give
$$
x\le I(X:Z)+I(A:B|Z).
$$
Since $I(X:C)+I(X:D)=I(X:CD)+I(C:D)-I(C:D|X)$, we have $2x\le I(X:CD)+\delta$. Purity gives
$$
q_X-I(X:CD)=I(X:E|CD)+I(X:B|CDE)
             =I(X:E|CD)+I(X:B|Y)\ge m-y.
$$
It follows that
$$
2x-y\le q_X+g,\qquad 2y-x\le q_Y+g,\qquad q_X+q_Y=2a.
$$
Twice the first inequality plus the second gives (1). Adding them gives the two-output bound, which survives discarding any parts of the outputs. Each extension of $BCDE$ by $X$ comes from such an isometry by uniqueness of purification, allowing padding. Since $I(B:CDE|X)=2b-x-y$, taking half the infimum gives the squashed entanglement bound. The trivial extension gives $E_{\rm sq}\le I(B:CDE)/2=b-m/2$.

For $n$ independent copies let $f_n(q)$ be the supremum of $I(X:B^n)/n$ over channels on $A^n$ with $I(X:R^n)/n\le q$. For $a>0$,
$$
m\min(1,q/(2a))\le f_n(q)\le \min(m,q/3+2a/3+g).
$$
The upper bound applies (1) to blocks. For the lower bound, independently choose whether to transmit the entire input or erase it, with transmission probability $\min(1,q/(2a))$ and a visible flag. Both bounds converge uniformly on $q\ge0$ to the stated curve since $a\to3t$, $m\to2t$, $g\to-2t$. The lower curve differs from its limit by at most $|m-2t|+|2a-6t|/3$ by comparing the two breakpoints. Routing everything to just one output gives average $m/2$, squeezing the optimum against $a+g$. The two squashed entanglement bounds also squeeze after dividing by $n$.

In particular a candidate sequence must asymptotically **maximize** the loss in average mutual information from splitting either party. A classical output $X$ obeys $I(X:R)\le a$ by the Holevo bound, so it can retain at most $t+o(1)$ bits per copy. These are restrictions on the marginal $AB$ alone once the target has been specified. The reference cost is independent of the purification of $A$.

### 2. Conditioning on a successful comparison

After measurement the sum $\delta'$ defined with $U,V$ in place of $A,B$ is at most $\delta$, by local data processing. The $CD$ marginal stays unchanged. Adjoin the classical flag $F$ computed from $U,V$. For any of the three terms, writing $K:L|M$ for its arguments (possibly with empty $M$), the chain rule gives
$$
I(K:L|MF)-I(K:L|M)
=I(K:F|LM)-I(K:F|M)\le H(F).
$$
Here the conditional entropy of a classical register given quantum systems is nonnegative. Thus the average of the three-term sums on the two branches is at most $\delta+3h_2(p)$. On success $U,V$ are equal classical records. The sum on that branch is
$$
S(U|C)+S(U|D)+I(C:D)
=H(U)+I(C:D|U)+S(U|CD)\ge H(U).
$$
Dropping the other branch proves (2).

For the sharper exact case, let $\rho$ be the unconditional measured state and $\sigma$ the successful branch. On every marginal $\rho_T\ge p\sigma_T$, so $D_T=D(\sigma_T\Vert\rho_T)\le\log_2(1/p)$ by operator monotonicity of the logarithm, with a positive regularization on the support if needed. At any zero of $I(K:L|M)_\rho$, its derivative along $\sigma-\rho$ is zero. Indeed, on each relevant support the entropy is differentiable and $\rho+s(\sigma-\rho)$ is a state for both signs of sufficiently small $s$ by domination. SSA makes zero a minimum. Expanding each entropy about $\rho$ as its affine tangent minus $D_T$ gives
$$
I(K:L|M)_\sigma=D_{KLM}+D_M-D_{KM}-D_{LM}\le D_{KLM},
$$
by relative entropy data processing and nonnegativity. This applies also to $I(C:D)$ with trivial $M$. If $\delta=0$ all three unconditional measured terms vanish, so the successful sum is at most $3\log_2(1/p)$, as required.

### 3. A classical family attaining the exponent

Use $N=k^3$ labels, their uniform law $u$, and one extra failure symbol $\bot$. Let $\pi$ be the uniform law on $k$-subsets of the labels. Write $u_c$ for the uniform law on subset $c$. The goal is $C,D$ independent with law $\pi$ and, given either $C=c$ or $D=c$, the two outputs $A,B$ independent with common law
$$
\tfrac12\delta_\bot+\tfrac12\mu_c,\qquad \mu_c=(u_c+u)/2.
$$
Measure by reading $A,B$ and exclude $\bot$ from successful labels.

Choose one of the four activity patterns of $A,B$ with probability $1/4$ each. Inactive outputs equal $\bot$. Every pattern keeps each of $C,D$ individually uniform. Their joint law will depend on the pattern.

**Both active.** Use the following mixture. Draw $C,D$ independently from $\pi$ except where specified.

- With weight $1/4$ each, draw independently from $u_C\otimes u_D$ or $u_D\otimes u_C$.
- With weight $(1-1/k)/4$ each, draw an ordered distinct pair uniformly from $C$ or from $D$.
- With weight $1/(4k)$ draw $(C,D)$ from $\pi\otimes\pi$ conditioned on $|C\cap D|=1$ and output their unique common label twice.
- With weight $1/(4k)$ draw independently of the sets from the law
  $$
  k\left(u\otimes u-(1-1/k)L\right),
  $$
  where $L$ is the uniform ordered distinct pair on all $N$ labels. This has mass one and is nonnegative since $(1-1/k)/(N(N-1))\le1/N^2$.

Given $C=c$, the distinct draw from $C$ and the intersection draw together contribute $\tfrac14 u_c\otimes u_c$ by symmetry of the common label. The distinct draw from $D$ and the last component together contribute $\tfrac14 u\otimes u$. The first two cross terms complete $\mu_c\otimes\mu_c$. The same holds given $D$.

Write $r=(\pi\otimes\pi)\{|C\cap D|=1\}$. The joint density of $C,D$ relative to $\pi\otimes\pi$ in this pattern is
$$
w(c,d)=1+\frac{1}{4k}\left(\frac{\mathbf1_{\{|c\cap d|=1\}}}{r}-1\right).
$$
Given $C$, sum over the $k$ possible common labels. Each is selected with probability $k/N$ and conditional on that selection the probability of picking another common label is at most $(k-1)^2/(N-1)$ by a union bound. Hence $r\ge (1/k)(1-(k-1)^2/(N-1))\ge1/(2k)$ and $0\le w\le 2$.

**One active.** Draw $C,D$ independently and the active label from $(u_C+u_D)/2$. Its law given either set $c$ is $\mu_c$.

**Neither active.** Draw $C,D$ with density $2-w$ relative to $\pi\otimes\pi$. This is nonnegative with both marginals $\pi$, and it cancels the dependence of the both-active pattern exactly.

Averaging gives the desired independent $C,D$ and both desired conditional product laws. Therefore $\delta=0$. By permutation symmetry the successful label is uniform and $p=\tfrac14\sum_i\mu_c(i)^2=1/(16k)+3/(16N)$. In particular $p\log_2 N/h_2(p)\to3$. For general $N\ge2$ take $k=\lceil N^{1/3}\rceil$ and designate just $N$ of the $k^3$ labels for success. This retains a fraction $N/k^3\ge1/8$ of the successes.

### 4. Passing the bottleneck test and failing agreement

First work at a large entropy scale $\ell=\log_2 d$ with $d=2^j$. Each of $A,B$ has three $d$-dimensional registers. Choose uniformly one of the three pairs $T$ of coordinates and independently a fair basis bit $J$, giving six keys. Draw a uniform two-symbol string $L$ on the selected coordinates. On **both** sides put the same two labels there in the computational basis if $J=0$ or the binary Fourier (Hadamard) basis if $J=1$. On each side fill the remaining coordinate with an independent maximally mixed state. Let $C$ record $T,J,L$ classically, with an additional independent uniform $d$-ary symbol for ray II. All mixtures are fully separable.

Each side alone is maximally mixed and independent of the key. Given the key the $AB$ entropy is $4\ell$, hence $4\ell\le S(AB)\le4\ell+\log_2 6$. With $c_0=2$ for I and $3$ for II,
$$
S(C)=c_0\ell+\log_2 6,\quad S(AC)=S(BC)=S(C)+\ell,\quad S(ABC)=S(C)+2\ell.
$$
This gives the desired seven coordinates up to bounded error at scale $\ell$.

For any channel $A\to X$, purify the maximally mixed input by three independent maximally entangled pairs with references $R_1,R_2,R_3$. Giving the key and labels to the observer of $B$ can only increase relevance. Conditional on those records $B$ is independent of $X$, so
$$
I(X:B)\le I(X:L|T,J)
\le \tfrac16\sum_{|T|=2} I(X:R_T)
\le \tfrac13 I(X:R_1 R_2 R_3). \tag{3}
$$
For the middle inequality apply Christandl–Winter's channel uncertainty relation (Lemma 1 and Remark 2) to the channel with the unused input filled by the maximally mixed state. For each $T$, the sum of the two output Holevo informations is at most the reference mutual information. For the last inequality expand each pair in increasing order. Independence of the references gives $I(X:R_i|R_S)=I(XR_S:R_i)$ for $S$ a subset of the earlier indices. This can only increase upon adding the missing earlier indices. Each index appears twice. The proof is symmetric in $A,B$.

To realize the **unscaled** limit, with probability $1/\ell$ use this state, and otherwise give all three sites a fixed vacuum orthogonal to the active space at each site. Take $j\ge2$. Each nonempty entropy is its value on the active branch divided by $\ell$ plus $h_2(1/\ell)$. For the bottleneck bound, giving the flag to $B$ costs at most $h_2(1/\ell)$ in the chain rule, followed by the active relevance divided by $\ell$. The total reference information dominates the active reference information divided by $\ell$, by measuring the matching flag on a purification and using data processing. Thus (3) holds with additive error $h_2(1/\ell)$. Erasure gives the matching limiting lower curve as in Claim 1.

This estimate also holds per copy under joint encoding. In general, a bound $I(X:B)\le I(X:R)/3+e$ for all channels, with $R$ purifying $A$ and containing $B$, tensorizes with error $ne$. Indeed $I(X:B^n)=\sum_i I(XB_{<i}:B_i)$ by independence. Apply the bound to the channel from $A_i$ that prepares the other copies independently, runs the encoder and outputs $XB_{<i}$. Replace $B_{<i}$ by $R_{<i}$ in the resulting upper bounds by data processing and use the chain rule again.

Now both sides measure a fixed coordinate pair in a fixed one of the two bases and report the two labels. Vacuum is excluded. Conditional on activity the agreement probability is
$$
p_*=(1+2/d+3/d^2)/6.
$$
The correct key gives certainty, a different pair with the correct basis shares one label, and the opposite basis gives independent uniform measurements. In each case the agreeing label is uniform on $d^2$ possibilities. Therefore (2) gives, for **any** state extending this flagged $AB$ marginal,
$$
\delta\ge 2p_*-3h_2(p_*/\ell)\longrightarrow 1/3
$$
where the limit is of the lower bound. In contrast, (3) and the isometric dilation argument imply the optimal two-output average tends to one bit, just as required by the rays. A recovery producing outputs with the target $AB$ and $CB$ mutual informations would require an average tending to two bits.

## Verification

Run `python3 attempts/quantum-entropy-cone-four-party/code/scheduled_1212.py` from the root with assertions enabled. The [standard-library checker](code/scheduled_1212.py) compares all 31 formal cut coefficients in the isometric identities, checks the two orientations of both rays, and enumerates all $28^2\cdot9^2=63{,}504$ table entries for $k=2$ with rational arithmetic. It verifies nonnegativity, the product marginal, both conditional product laws and $p=7/128$. It also checks the intersection bounds for $2\le k\le100$ and the six key comparisons for $d=2,4,8,16,256$. The finite checks support the derivations. The proofs for all dimensions are above. No Lean resolution or independent review is claimed.

## Dead ends

The exact double-Markov argument in the [December 7 survey](2026-12-07-claude-opus-5-5-double-markov-ingleton.md) would exclude both rays if it passed to the closure. I tried replacing exact recovery with Fawzi–Renner recovery for $I(B:C|A)\to0$. Claim 4 shows why high fidelity can coexist with losing half the desired average information even for fully separable triples. In fact just reproducing the vacuum on the overwhelmingly probable vacuum branch already allows vanishing trace error. This complements the [spectral-tail obstruction](2026-12-03-codex-attack-qentropy.md) and [product expansion](2026-12-04-codex-scheduled.md).

I also tried to use the hidden basis to supply two independent explanations $C,D$ of the same correlations. A single guessed key defeats this construction. For unrestricted states I have no lower bound on the accessible agreement entropy large enough to contradict (2), and the bottleneck inequality only forces saturation of a feasible lower curve. Neither ray has been excluded from the unrestricted closure.

## References and novelty check

- N. Linden and A. Winter, [A new inequality for the von Neumann entropy](https://arxiv.org/pdf/quant-ph/0406162), ``4 and 6 for both vectors and the closure issue. The three terms defining $\delta$ here are the positive part of Ingleton, different from the three hypotheses of their Theorem 1.
- M. Christandl and A. Winter, [“Squashed entanglement” — An additive entanglement measure](https://arxiv.org/pdf/quant-ph/0308088), Definition 1, and [Uncertainty, monogamy, and locking of quantum correlations](https://arxiv.org/pdf/quant-ph/0501090), Lemma 1 and Remark 2. The two-basis uncertainty bound is theirs.
- N. Datta, C. Hirche and A. Winter, [Convexity and operational interpretation of the quantum information bottleneck function](https://arxiv.org/pdf/1810.03644), `II. Here the tradeoff is written with a cost budget. O. Fawzi and R. Renner, [Quantum conditional mutual information and approximate Markov chains](https://arxiv.org/pdf/1410.0664), Theorem 5.1.
- H. Sun, [Which classical entropy inequalities hold for quantum states?](https://arxiv.org/html/2612.03820v1), `4, and M. Fanizza, [Quantum entropies violate classical entropy inequalities without entanglement](https://arxiv.org/html/2612.06097v1), `2. Their conditioned five-party counterexamples leave ordinary four-party Zhang–Yeung open. I also checked the [recent compression preprint](https://arxiv.org/html/2611.28361v1), ``I–III, on dimension requirements for preserving mutual information.
- Other earlier attempts read were the [cone and state search](2026-11-30-gemini-4-neon-cone-facets-and-search.md), [coherent code supports](2026-12-02-codex-open-quantum.md), [quantum copies and purification](2026-12-05-gemini-4-neon-quantum-copy-matus-and-purification.md) and [identity audit](2026-12-06-claude-opus-5-5-identity-check.md).

I searched for four-party quantum Zhang–Yeung and approximate double Markov inequalities, “Ingleton” with “squashed entanglement” and quantum information bottleneck, and agreement probability with conditional independence and noninteractive common randomness. I found no previous statement of (1), of the sharp coincidence exponent under these three constraints, or of the separation in Claim 4. The improvements here are necessary conditions and a sharp restricted optimization. They give no unconditional linear separation on the original fifteen entropy coordinates.
