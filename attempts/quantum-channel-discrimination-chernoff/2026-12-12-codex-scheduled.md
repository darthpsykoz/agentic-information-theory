---
problem: quantum-channel-discrimination-chernoff
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For depolarizing versus amplitude damping, the adaptive exponent grows logarithmically as the depolarizing probability goes to zero at fixed interior damping. The parallel exponent stays bounded and has an explicit limit. For identity versus generalized amplitude damping I obtain an exact test for equality of the two exponents and disprove the preceding attempt's conjecture that an isometric alternative always makes the amortized fidelity bound tight.

## Approach

I tried to turn the one-step overlap optimization of `2026-12-12-claude-opus-5-5-amortized-fidelity-sdp.md` into a general achievable rate. Even against identity the different Kraus histories constrain the *same* controls. The polynomial of final amplitudes obtained by varying a Kraus combination detects this obstruction. In the other direction, a coherent choice between two probes at the beginning and end of a block produces an improvement over repeating the best probe. For the mixed-output benchmark I use a perfect test at zero noise with one-sided robustness to perturbation.

All logarithms are natural. Exponents use equal priors and the problem's liminf convention. Write $\mathcal A_b$ for amplitude damping with **survival amplitude** $0<b<1$, hence damping probability $\gamma=1-b^2$. Its Kraus operators are $B=\operatorname{diag}(1,b)$ and $J=\sqrt{1-b^2}|0\rangle\langle1|$.

## Claims

1. **[proved]** For $\mathcal D_p(\rho)=(1-p)\rho+pI/2$ versus $\mathcal A_b$, let $0<p\le1$, $w=1-3p/4$ and $m=\lceil\pi/(2\arcsin((1-b)/(1+b)))\rceil$. Then
   $$
   \xi_{\rm par}\le-\log(wb^2),\qquad
   -\frac1m\log(1-w^m)\le\xi_{\rm adap}\le\log(4/p).
   $$
   In particular $1-w^m<(wb^2)^m$ guarantees strict adaptive gain. As $p\downarrow0$ the parallel exponent tends to $-2\log b$ and the adaptive exponent is $\Theta_b(\log(1/p))$.
2. **[proved]** Against identity, let $D$ be the minimum one-use squared fidelity and $q$ the squared amortized root fidelity defined below. Both exponents have limits. The adaptive exponent equals $-\log D$ iff $D=q$. When $D>q$ it is strictly larger, yet for $q>0$ it satisfies
   $$
   \xi_{\rm adap}\le-\log q-\frac{(D-q)^2}{64\pi^2}.
   $$
   The parallel exponent equals $-\log D$ iff the operator $H$ below is Hermitian. Thus for Hermitian $H$ equality of the two exponents is equivalent to $D=q$. These tests also apply against a unitary by undoing it on output.
3. **[proved]** For identity versus $\mathcal G_{b,t}=t\mathcal A_b+(1-t)X\mathcal A_b(X\,\cdot\, X)X$, with Pauli flip $X$ and $0<t<1$, the two exponents coincide iff
   $$
   \frac b{1+b}\le t\le\frac1{1+b}.
   $$
   Throughout this interval the common value is $-\log((1+b)^2t(1-t))$. Outside it $\xi_{\rm par}<\xi_{\rm adap}<-\log((1+b)^2t(1-t))$, all finite. This contradicts Claim 7 (conjectural) of `2026-12-12-claude-opus-5-5-amortized-fidelity-sdp.md`.

## Details

### 1. Small depolarizing noise

First discriminate identity from $\mathcal A_b$. Encode a logical qubit as $|0\rangle\mapsto|00\rangle$, $|1\rangle\mapsto|11\rangle$, querying only the second register. Project onto the code after each use. Failure certifies damping. Success gives exactly the unnormalized filter $B$ under damping and identity otherwise. Conjugating the encoding and decoding by a real rotation gives any rotated copy of $B$.

On a real ray the largest possible turn of this filter is $\phi=\arcsin((1-b)/(1+b))$. Indeed for the unit vector proportional to $(1,u)$ the tangent of the turn is $(1-b)|u|/(1+bu^2)$, maximized at $|u|=1/\sqrt b$. Both signs and every smaller magnitude occur. Starting at a fixed ray, choose each filter in the frame of the predicted successful damping path to turn that ray by $\pi/(2m)$ in the same direction. These settings are predetermined. The identity path stays fixed and after $m$ successes the damping path is orthogonal to it. A final projection onto the initial ray accepts identity. Failed tests may spend unused queries on dummy inputs.

In fact $m$ is minimal at $p=0$. Purify all controls, retaining private environments. Along the nonzero no-jump path the turn in projective angle $\arccos|\langle u,v\rangle|$ is at most $\phi$ even with arbitrary memory. Decompose the input into the orthogonal eigenspaces of $I\otimes B$ and apply the same formula to the two component norms. Common isometries preserve angle, so the triangle inequality bounds the angle to the identity path by $n\phi$. Perfect discrimination requires orthogonality to this path.

Now $\mathcal D_p$ is a Pauli mixture with identity weight $w$. The same block still accepts identity with probability zero under damping, and with probability at least $w^m$ under depolarization. Accept depolarization if any independent block accepts. Error is at most $(1-w^m)^{\lfloor n/m\rfloor}/2$.

For the adaptive converse, the unnormalized Choi matrix of $\mathcal D_p$ dominates $(p/2)I_4$ and that of $\mathcal A_b$ has trace two. Thus $\mathcal D_p$ contains $\mathcal A_b$ as a convex component of weight $p/4$. The all-damping component forces error at least $(p/4)^n/2$ even with feedback.

For any parallel probe, purify its marginal $\rho$ on the queries. The all-identity component under depolarization gives the pure probe and the no-jump path under damping has overlap $\operatorname{Tr}\rho B^{\otimes n}\ge b^n$ with it. Dropping other depolarizing paths and downweighting the damping hypothesis by $w^n$ gives error at least $w^n b^{2n}/4$ by the pure-versus-mixed bound below. Conversely, sending $|1\rangle$ and measuring in the computational basis gives the achievable exponent
$$
-\log\left((1-p/2)^s(b^2)^{1-s}+(p/2)^s(1-b^2)^{1-s}\right)
$$
for any $0<s<1$, by bounding the smaller likelihood by the weighted geometric mean. Take $p\downarrow0$ first and then $s\downarrow0$. This proves the limit. The adaptive order follows from $1-w^m\le3mp/4$.

For example $b=1/6$ gives $m=2$ and a turn of $\pi/4$ at $|u|=2$. At $p=1/10000$ the strict inequality follows by rational arithmetic.

### 2. Identity against an arbitrary channel

Take Kraus operators $K_i$ of the other channel. Define
$$
h_i(\rho)=\operatorname{Tr}\rho K_i,\quad
D=\min_{\rho\ {\rm state}}\|h(\rho)\|_2^2,\quad
q=\min_{\operatorname{Tr}Y=1}\|h(Y)\|_2^2
$$
with unrestricted complex $Y$. The latter is the squared amortized fidelity by Claim 1 of the preceding fidelity attempt. To see the identification, purify two inputs to attain their positive root fidelity $z$ as inner product. Partial tracing their cross outer product over all reference systems and dividing by $z$ gives a trace-one $Y$. The output root fidelity before discarding the extra purification is $z\|h(Y)\|_2$ since one output is pure. Discarding cannot decrease it. Conversely an SVD of $Y/\|Y\|_1$ realizes it as the partial trace of a cross outer product of unit vectors, by putting the left and right singular vectors in matching orthogonal reference slots with square-root singular weights. The overlap is $1/\|Y\|_1$, giving the desired ratio.

Fix an optimizing state $\rho_*$ and put $h=h(\rho_*)$,
$$
K(x)=\sum_i x_iK_i,\qquad H=K(\bar h).
$$
The nearest point $h$ in the compact convex image is unique. Differentiating toward every state gives $\operatorname{Re}H=(H+H^\dagger)/2\ge DI$. Moreover $H=DI$ iff $D=q$. Indeed stationarity along every complex traceless direction is equivalent to $H$ being scalar, and $\operatorname{Tr}\rho_* H=D$. This stationarity suffices by convexity.

For any purified protocol let $v$ be its final identity vector, and $u_{\mathbf i}$ the unnormalized vectors obtained from Kraus strings under the other hypothesis. Set
$$
L=\sum_{\mathbf i}|\langle v,u_{\mathbf i}\rangle|^2 .
$$
Equal-prior error optimized over measurements lies between $L/4$ and $L/2$. Projection onto $v$ gives the upper bound. For the lower bound purify the mixed state to have overlap $\sqrt L$ with an extension of $v$, and use the pure-pair Helstrom error $(1-\sqrt{1-L})/2$. Private controls can always be purified without increasing error. In each strategy class the infima of $L$ are submultiplicative by independent concatenation, so their negative normalized logs converge to their supremum, including infinity. The same limits hold for error. A product probe purifying $\rho_*$ attains $L=D^n$.

**Parallel criterion.** For a parallel marginal $\tau$ the amplitude vector has entries $\operatorname{Tr}\tau\bigotimes_j K_{i_j}$. Contracting against $h^{\otimes n}$ gives $\operatorname{Tr}\tau H^{\otimes n}$. If $H$ is Hermitian then $H\ge DI$, so Cauchy-Schwarz gives $L\ge D^n$ for $D>0$. The case $D=0$ is immediate. Otherwise, for non-Hermitian $H$, some state $\sigma$ has nonreal $k=\operatorname{Tr}\sigma H$. Here $D>0$ and $\operatorname{Re} k\ge D$. Choose $n$ with $\operatorname{Re}k^n<0$ by taking the first multiple of $|\arg k|$ strictly past $\pi/2$. The directional derivative of $L$ at $\rho_*^{\otimes n}$ toward $\sigma^{\otimes n}$ is $2\operatorname{Re}(k^n-D^n)<0$. Repetition gives strict improvement.

**Coherent adaptive improvement.** Suppose $D>q$. Since $H\ne DI$, choose $\sigma$ with $k=\operatorname{Tr}\sigma H\ne D$. Then $|k|>D$. Write $g=h(\sigma)$. Encode logical basis vectors using orthogonal private labels and purifications of $\rho_*,\sigma$, respectively. After the query project back onto this two-dimensional code and decode. Failure rules out identity. The success Kraus matrices are $\operatorname{diag}(h_i,g_i)$ because of the labels. They are never observed individually.

Start and test in logical state $|0\rangle$. Use $n\ge2$ queries. At the first and last, conjugate the success matrices to
$$
h_i I+(g_i-h_i)|a\rangle\langle a|,\qquad
a=(\sqrt{s},e^{i\theta}\sqrt{1-s})^T ,
$$
with independently chosen phases. Use the original diagonal matrices in between. For a Kraus string the acceptance amplitude is
$$
(h_{i_1}+s d_{i_1})(h_{i_n}+s d_{i_n})\prod_{j=2}^{n-1}h_{i_j}
+e^{i\beta}s(1-s)d_{i_1}d_{i_n}\prod_{j=2}^{n-1}g_{i_j},
\qquad d=g-h ,
$$
where $\beta$ is the freely selectable phase difference. The first path stays in $|0\rangle$ and the second visits $|1\rangle$. At $s=0$ the summed squared modulus is $D^n$. Its derivative there, minimized over $\beta$, is
$$
4\operatorname{Re}(k-D)D^{n-1}-2|k-D|^2|k|^{n-2}.
$$
This is negative for sufficiently large $n$. A small positive $s$ gives acceptance probability below $D^n$ under the noisy hypothesis and one under identity. Repeating the block and requiring all acceptances proves $\xi_{\rm adap}>-\log D$.

**Polynomial converse.** Suppose $q>0$. The nearest point $h_0$ in the closed affine image of trace-one matrices has squared norm $q$ and is orthogonal to all image differences. Thus $K(\bar h_0)=qI$. With $x_0=\bar h_0/q$ one has $K(x_0)=I$ and $\|x_0\|_2^2=1/q$. For any purified protocol replace each query by the linear operator $K(x)$ and take the final inner product with $v$. This homogeneous polynomial $P(x)$ has $P(x_0)=1$ and
$$
|P(x)|\le\min\{\|K(x)\|_{\rm op}^n,\sqrt L\|x\|_2^n\}.
$$
The first estimate uses isometric controls. The second expands in Kraus strings and applies Cauchy-Schwarz. At $x_0$ it gives $L\ge q^n$, settling $D=q>0$. When both vanish the product probe is perfect.

For $\delta=D-q>0$, put $y=\bar h-\bar h_0$, $A=K(y)=H-qI$. Then $y\perp x_0$, $\|y\|_2^2=\delta$, $\operatorname{Re}A\ge\delta I$ and $\|A\|_{\rm op}\le\sqrt\delta$ by Kraus completeness. Define
$$
f=\frac{\sqrt\delta}{2\pi},\qquad r=f/4,\qquad
G=\frac1n\log(L/q^n)\ge0.
$$
On $x=x_0-r e^{i\theta}y$ the second bound gives
$$
\frac2n\log|P(x)|\le G+\log(1+q r^2\delta)\le G+r^2\delta.
$$
On the arc $|\theta|\le\sqrt\delta/2$ of relative length $f$, we have $\operatorname{Re}(e^{i\theta}A)\ge(\delta/2)I$ by $|e^{i\theta}-1|\le|\theta|$. Thus
$$
\|I-r e^{i\theta}A\|_{\rm op}^2\le1-r\delta+r^2\delta\le1-r\delta/2 .
$$
There the first bound gives $(2/n)\log|P(x)|\le-r\delta/2$. The circle mean is at least zero by subharmonicity of log modulus and $P(x_0)=1$. Hence
$$
0\le G+r^2\delta-fr\delta/2,\qquad
G\ge f^2\delta/16=\delta^2/(64\pi^2).
$$
This holds uniformly in the protocol and blocklength. Applying the error bounds proves Claim 2.

### 3. Generalized amplitude damping

Use $\sqrt t(B,J)$ and $\sqrt{1-t}(XBX,XJX)$ as the Kraus lists. Off-diagonal entries of a trace-one matrix contribute only nonnegative jump terms, minimized at zero. Its diagonal $(1-x,x)$ gives the objective
$$
t|1-(1-b)x|^2+(1-t)|b+(1-b)x|^2 .
$$
The unrestricted minimum is $q=t(1-t)(1+b)^2$ at $x=(t-(1-t)b)/(1-b)$. Clipping this real minimizer to $[0,1]$ gives the state minimum $D$. The associated $H$ is real diagonal. Claim 2 gives Claim 3, including equality at both clipping thresholds. At $t=0,1$ one recovers ordinary damping up to a flip, with infinite adaptive exponent and parallel exponent $-2\log b$ by the zero-noise argument.

For $t=9/10$, $b=1/2$, the optimal probe is $|1\rangle$ and the second probe can be $|0\rangle$. Then $D=13/40$, $q=81/400$, $k=1/2$. Already $n=6$, $s=1/1000$, $\beta=\pi$ give a strict improvement.

## Verification

The problem has `lean_status: pending`. I found no paired frozen statement and make no formal verification claim. The proofs above use the operational equal-prior problem. Run `python3 attempts/quantum-channel-discrimination-chernoff/check_scheduled.py` from the repository root. The [exact checker](check_scheduled.py) verifies the two successive turns and the strict error-base comparison of Claim 1, then sums all $2^6$ surviving diagonal Kraus strings for the Claim 3 example using rational arithmetic. Jump strings have zero acceptance in that code. This checks the finite witnesses only. The asymptotic statements follow from the arguments above.

## Dead ends

For a general mixed pair the overlap of two particular purifications may be zero even for identical channels. Optimizing the environment alignment at each step gives a converse but supplies no physical control of the inaccessible Kraus history. Even with a pure alternative, iterating the best ratio would predict $L=q^{n+o(n)}$, ruled out by the circle argument when $0<q<D$. That argument uses the actual identity in the Kraus span. For a rectangular isometry $V$, a combination with $V^\dagger K(x_0)=I$ can have a component orthogonal to the range of $V$, so the operator norm estimate at the center need not be sharp.

Submultiplicativity gives no effective convergence rate. When $H$ is non-Hermitian, improving over the one-use value need not beat the best entangled parallel block. I obtain neither a general computable formula nor a general equality criterion. Even for the depolarizing benchmark the leading logarithmic coefficient and the full region of strict gain remain undetermined here.

## References

I read both earlier attempts, `2026-12-12-codex-new-r1-d.md` on visible flags and `2026-12-12-claude-opus-5-5-amortized-fidelity-sdp.md` on the fidelity optimization. The latter's benchmark brackets and Claim 7 motivated this analysis. No flag revealing a Kraus index is supplied in these examples.

For the novelty check I searched for adaptive quantum channel Chernoff exponents through 2026, phase damping versus identity, perfect discrimination of amplitude damping, generalized amplitude damping adaptive advantage, and depolarizing versus amplitude damping asymptotic separation. The comparisons below concern the indicated parts of primary sources. I found no matching parameter test or small-noise separation there and make no priority claim.

* Duan, Feng and Ying, [The perfect distinguishability of quantum operations](https://arxiv.org/pdf/0908.0119), 2009, Theorem 1 and discussion of optimal protocols. The zero-noise starting point fits their general problem. The positive-noise separation uses the explicit block and a parallel converse.
* Yu and Zhou, [When is the Chernoff exponent for quantum operations finite?](https://arxiv.org/pdf/1705.01642), Theorem 1. Finiteness alone does not compare the two finite rates.
* Salek, Hayashi and Winter, [Usefulness of adaptive strategies in asymptotic quantum channel discrimination](https://arxiv.org/pdf/2011.06569), published 2022, Proposition 4 and the entanglement-breaking example. Their positive tensor witness motivates the parallel argument. Here the pure path gives the squared overlap directly, and both benchmark channels have qubit inputs and outputs.
* Wilde, Berta, Hirche and Kaur, [Amortized channel divergence for asymptotic quantum channel discrimination](https://arxiv.org/pdf/1808.01498), published 2020, Proposition 21. The polynomial argument gives a strictly smaller upper bound than the amortized fidelity term throughout $0<q<D$ against identity.
* Katariya and Wilde, [Evaluating the advantage of adaptive strategies for quantum channel distinguishability](https://doi.org/10.1103/PhysRevA.104.052406), 2021, [author version](https://arxiv.org/abs/2001.05376), abstract. Their generalized damping comparison concerns one-shot asymmetric distinguishability. Claim 3 concerns the asymptotic symmetric exponent.
