---
problem: quantum-capacity-two-pauli
date: 2026-12-12
attempter: codex-parallel-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

A fixed symmetric helper $\mathcal A_{10}$ gives positive one-use coherent information with $\mathcal N_p$ for every $p<1/3$. This extends the December 8 assisted bound from $0.3100982$ to the entire open interval in the Lean question, ruling out every converse dominating $Q_{\rm ss}$ there. The unassisted threshold and capacity curve remain open.

## Approach

I tried to prove zero capacity by comparing receiver and environment Holevo information with arbitrary quantum side information. Such an order tensorizes by replacing one output at a time, retaining the others as side information. For pure-state ensembles without side information the Holevo difference equals coherent information. I tested the order with a rare Bell state against a mixture of three other Bell states carrying nonorthogonal auxiliary vectors. The leading entropy term reduces the comparison to distances from three planes.

## Claims

1. **[proved]** For a qubit Pauli channel $N$ with three positive weights $w_0,w_1,w_2$ and one zero,
   $$
   Q^{(1)}(N\otimes\mathcal A_{10})>0
   \quad\Longleftrightarrow\quad Q_{\rm ss}(N)>0
   \quad\Longleftrightarrow\quad \sum_j w_j^2>1/2 .
   $$
   Here $\mathcal A_D$ splits the symmetric subspace of two $D$-dimensional systems between receiver and environment.
2. **[proved]** For the two-Pauli family the assisted positivity set is exactly $[0,1/3)$. At any unassisted zero in this interval, $\mathcal N_p$ and $\mathcal A_{10}$ superactivate. Complete less-noisy dominance by the complement fails throughout the interval.

## Details

**1. From support to assistance.** For a binary ensemble with ordinary output $\sigma$ and rare output $\tau$ of probability $\epsilon$, its Holevo information is
$$
\chi=\epsilon\log_2(1/\epsilon)\operatorname{Tr}(\Pi_{\ker\sigma}\tau)+O(\epsilon).
$$
Indeed positive eigenvalues of the mean change by $O(\epsilon)$. Those emerging from zero are $O(\epsilon)$ and sum to $\epsilon\operatorname{Tr}(\Pi_{\ker\sigma}\tau)+O(\epsilon^2)$. Differentiate the trace of the mean against the zero-cluster spectral projector, analytic by the resolvent contour formula and with off-diagonal derivative by $P^2=P$. Rescaling the small eigenvalues by $\epsilon$ leaves bounded entropy terms. The subtracted average entropy changes linearly.

Let $R$ be the classical label and $F$ a side system retained in both comparisons. Write $L_B,L_E$ for the kernel masses on $BF,EF$. If $L_B>L_E$ then $I(R;BF)>I(R;EF)$ for sufficiently small $\epsilon$. Purify the labeled input on $RAF$ by $P$, where $A$ enters $N$. Embed $F,P$ in orthogonal summands of $F\oplus P$ and symmetrize the purification by adding its swap on the two helper outputs and dividing by $\sqrt2$. Each marginal loses the cross terms and has two equally weighted orthogonal blocks. Thus the coherent information is
$$
\tfrac12[S(BF)+S(BP)-S(EF)-S(EP)]
=\tfrac12[I(R;BF)-I(R;EF)]
$$
by purity, as in Smith–Smolin–Winter (SSW), Lemma 1. The helper dimension is $\dim F+\dim P$.

**Bell inputs.** By a Pauli output translation take $P_j=(I,X,Z)_j$ and $V=\sum_j\sqrt{w_j}|j\rangle_E\otimes P_j$. Write $|K\rangle=(K\otimes I)|\Phi^+\rangle$ on $A$ and a side qubit. Choose real vectors $h,f_0,f_1,f_2$ in $\mathbb R^3$ with $h\ne0$. The rare input is $|I\rangle h$ and the ordinary input uniformly mixes $|H_i\rangle f_i$ with $(H_0,H_1,H_2)=(Y,Z,X)$, normalizing each ket separately and omitting zero vectors. Assume at least one $f_i$ is nonzero. The side qubit and vector register form $F$ of dimension six, and the labeled input has rank at most four.

Set $U=\mathbf1\mathbf1^T-2I_3$. Then
$$
\begin{aligned}
\|h\|^2 L_B&=\sum_j w_j\,\mathrm{dist}^2(h,\mathrm{span}\{f_i:i\ne j\}),\\
\|h\|^2 L_E&\le\sum_j w_j\left\|h-\sum_i U_{ji} f_i\right\|^2.
\end{aligned}\tag{1}
$$
Indeed the ordinary receiver support in Bell sector $P_j$ contains exactly the indicated vector span, since $P_j H_i$ is the missing Pauli up to phase exactly for $i=j$. For the environment, vectors obtained from the ordinary dilated inputs by arbitrary operators on $B$ span $B\otimes\operatorname{supp}\sigma_{EF}$ by Schmidt decomposition. Bound the squared distance of the unnormalized rare dilation to this space by subtracting the sum of the unnormalized ordinary dilations acted on by $-Y,Z,X$ respectively on $B$. In row $j$ the trial sum has Bell ket $|P_j\rangle$ with coefficients $\sqrt{w_j}U_{ji}$ on $f_i$, by Pauli conjugation. This proves the upper bound in the required direction.

**Why the strict gap exists.** Suppose the first right-hand side in (1) never exceeds the second. This holds trivially for zero $h$ or all $f_i=0$. It extends to $\mathbb R^4$ by projecting $h$ onto the span of the three $f_i$, since the perpendicular squared norm adds equally on both sides.

Write the first expression as the minimum of $\sum_j w_j\|h-\sum_i C_{ji}f_i\|^2$ over real $C$ with zero diagonal. Subtract the second expression. The difference before minimization is convex continuous in $C$ and linear in the Gram matrix of the four vectors. Every positive semidefinite trace-one Gram matrix is available. Sion's minimax theorem on this compact convex set gives a single $C$ making the difference nonpositive for all tuples. Indeed the infimum of the maximum is attained since testing the Gram matrix $I_4/4$ gives a coercive quadratic in $C$. Homogeneity removes the trace constraint.

In particular for scalar tuples, with $D=\operatorname{diag}(\sqrt{w_j})$,
$$
\|D(h\mathbf1-Cf)\|\le\|D(h\mathbf1-Uf)\|.
$$
Taking $h=1,f=\mathbf1$ gives $C\mathbf1=\mathbf1$. Taking $h=0$ shows $M=DCU^{-1}D^{-1}$ is a contraction. It fixes $v=D\mathbf1$ and has diagonal $1/2$ because $U^{-1}=(\mathbf1\mathbf1^T-I_3)/2$. Consequently $I-(M+M^T)/2$ is positive semidefinite with diagonal $1/2$ and annihilates $v$ (its quadratic form vanishes there). Its Gram vectors have equal lengths and sum to zero when weighted by $\sqrt{w_j}$. The three square roots must satisfy the triangle inequalities, which by Heron's identity imply $1-2\sum_j w_j^2\ge0$. This proves assisted positivity by contraposition.

Conversely, for $\sum_j w_j^2\le1/2$ the Bell-diagonal normalized Choi state has a symmetric extension by Chen et al., Theorem 1. This gives antidegradability by Stinespring uniqueness applied to the broadcast extension. Every product with a symmetric helper is antidegradable, so SSW Eq. (25) and Theorem 2 give zero assisted capacity.

**2. Direct check for equal errors.** For $0<p<1/3$ one can bypass minimax. In orthonormal coordinates take $h=(1,0,0)$, $f_i=(1,t d_i)$, and
$$
c=-(1+s^2)/s,\quad d_0=(c,0),\quad d_{1,2}=(c+s/2,\pm1/2),\qquad s,t>0 .
$$
The squared distances from zero to the lines through the other two $d_i$ are $b_0=(c+s/2)^2$ and $b_1=b_2=c^2/(1+s^2)$ by the two-dimensional determinant formula. The corresponding squared distances in (1) equal $t^2 b_j/(1+t^2 b_j)$ by minimizing $(1-u)^2+u^2t^2 b_j$ over the coefficient sum $u$. The rows of $Ud$ are $(c+s,0),(c,1),(c,-1)$. Thus the first right-hand side of (1) minus the second, divided by $t^2$, tends as $t\downarrow0$ to
$$
(1-p)(1+s^2/4)-p(2+s^2)=1-3p+(1-5p)s^2/4.
$$
Choose $s$ small first, then $t$, then $\epsilon$. At $p=0$ use the identity with a pure helper input. For $1/3\le p\le1$, $(1-p)^2+p^2/2\le1/2$, including the rank-two endpoint where the same Choi test applies. The helper alone is self-complementary. The strict Holevo comparison witnesses failure of complete less-noisy dominance directly (at zero noise use two orthogonal inputs).

## Verification

The explicit construction checks the minimax conclusion independently on the requested line. At $p=1/3$ the displayed limit is $-s^2/6$, consistent with the converse. All limits use fixed finite dimensions and the entropy expansion is taken last. No numerical certificate or independent review is claimed.

## Dead ends

The frozen statement asks for one $0<p<1/3$ with zero regularized **unassisted** coherent information for every realization of the specified map. All such realizations give the same output and complementary entropy by purification. The comparison route fails even for a classical binary label. Removing $F$ destroys the witness since all four Bell inputs have the same qubit marginal. The earlier fixed-block zero neighborhoods shrink with block length, so they supply no common $p$. The December 3 lower bound $p_0>0.2626123$ is unchanged.

## References

- SSW, [The quantum capacity with symmetric side channels](https://arxiv.org/html/quant-ph/0607039v3), Eqs. (25)–(27), flag construction and additivity. Chen et al., [Symmetric Extension of Two-Qubit States](https://arxiv.org/pdf/1310.3530), Theorem 1. Sion, [On general minimax theorems](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf), corollary following Theorem 3.4.
- Searched “two-Pauli quantum capacity threshold 2026 symmetric assistance”, “complete less noisy signed lift quantum channels necessity” and “symmetric side rank three qubit Pauli”. Checked Agarwal et al., [§§1.1–1.2](https://arxiv.org/html/2605.09138v2) (unassisted $2(0.118067)$), and Hirche, [Eqs. (1.9)–(1.11) and §3.2](https://arxiv.org/html/2610.03706v1) (order implications). I did not locate the rank-three assisted criterion there. No priority claim.
- Prior attempts read, in chronological groups
  - `2026-11-30-claude-opus-5-5-symmetric-rank2.md`, `2026-12-01-claude-opus-5-5-curvature.md`, `2026-12-01-codex-oscillator-transfer.md`, `2026-12-01-codex-tilted-oscillator.md`
  - `2026-12-02-claude-audit.md`, `2026-12-02-codex-open-codes.md`, `2026-12-02-gemini-4-neon-oscillator-audit-and-record.md`
  - `2026-12-03-codex-attack-two-pauli.md` (shadowing and lower bound), `2026-12-03-codex-next-quantum.md` (finite blocks), `2026-12-05-claude-opus-5-5-side-channel-dichotomy.md`, `2026-12-08-claude-opus-5-5-ssw-barrier.md` (extends its barrier and contradicts its proposed saturation below $1/3$).
