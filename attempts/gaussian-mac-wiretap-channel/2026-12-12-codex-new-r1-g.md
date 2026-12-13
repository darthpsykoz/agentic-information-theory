---
problem: gaussian-mac-wiretap-channel
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Tekin and Yener already settled the stated symmetric sum target. For the full region I find a positive-rate, equal-power counterexample to Dai and Ma's Gaussian Theorem 2 under their block-average constraints. I also obtain the limiting rate region when one power is much smaller than the other, including some nondegraded channels.

## Approach

Equal gain ratios allow stochastic degradation. For individual rates test whether the proposed bounds survive deterministic time sharing **across powers**. During a short interval user 1 can send a high-power randomized codeword that Bob decodes first, shielding a low-power user 2 at Eve.

## Claims

Write $C(x)=\tfrac12\log_2(1+x)$. All inner bounds give strong joint secrecy and all converses allow weak joint secrecy.

1. **[proved]** For $g_i=a h_i$ and $S=\sum_i h_i^2 P_i$, sum capacity is $[C(S)-C(a^2 S)]_+$. In particular the target is $[C(2P)-C(2g^2P)]_+$, with zero secure degrees of freedom for fixed $g\ne0$.
2. **[proved]** For $h_1=h_2=1$, $g_1=g_2=\sqrt{2/3}$ and $P_1=P_2=1/16$, achievable pairs with both rates positive violate the $R_2$ constraint of **both** branches of Dai and Ma's Theorem 2.
3. **[proved]** Fix $0<|g_1|<|h_1|$, $h_2\ne0$ and arbitrary finite $g_2$. Put $P_1=Q$, $P_2=p$, $0<Q\le Q_{\max}<\infty$, $p/Q\to0$ through positive powers, and $D(Q)=C(h_1^2Q)-C(g_1^2Q)$. In coordinates $(R_1/D(Q),R_2/C(h_2^2p))$ the region tends in Hausdorff distance to $[0,1]^2$, with error $O((p/Q)^{1/3})$. User 2 attains its ordinary first-order slope even when $|g_2|>|h_2|$, while user 1 retains asymptotically its solo secrecy rate in relative terms.

## Details

**Coding argument.** With independent centered Gaussian inputs of active powers $u,v>0$, the following corner is achievable in closure whenever both differences are positive,
$$
A=C\left(\frac{h_1^2u}{1+h_2^2v}\right)-C(g_1^2u),\qquad
B=C(h_2^2v)-C\left(\frac{g_2^2v}{1+g_1^2u}\right).
$$
Generate independent iid Gaussian books with a private uniform index per message at rates $r_1>I(X_1;Z|X_2)$ and $r_2>I(X_2;Z)$ just above threshold. Decode message and index for user 1 treating user 2 as noise, then subtract and decode user 2. Ensemble average error vanishes by Gaussian random coding when the total rates are below the respective first terms (bound second-stage error with the true first word subtracted).

Fix a message pair and let $L_i$ be its index counts in a block of length $m$. Expected divergence in bits of its induced Eve law from $P_Z^m$ is at most
$$
\mathbb E\log_2\left(1+\sum_{\emptyset\ne T\subseteq\{1,2\}}
\frac{2^{\imath(X_T^m;Z^m)}}{\prod_{i\in T}L_i}\right),
$$
where $\imath$ is log likelihood ratio against the output marginal. Condition on the sent words and output and apply Jensen to the mixture likelihood ratio, grouping index pairs by the set $T$ matching the sent indices. Averaging the other words gives the marginal likelihood ratio for $T$, with weight at most $1/\prod_{i\in T}L_i$. Every subset rate exceeds $I(X_T;Z)$ by independence and the chain rule. The bound vanishes exponentially by $\ln(1+x)\le x^s/s$ and subadditivity of the $s$ power for small $0<s<1$, since the single-use log moment $\log_2\mathbb E 2^{s\imath}$ has derivative $I$ at zero (Gaussian quadratic forms have exponential moments near zero). Averaging divergences bounds joint leakage. With slight power slack, book-average energies concentrate by the law of large numbers, so fixed books satisfying all requirements exist. Limits remove slack. With one book this gives the solo Gaussian secrecy difference whenever positive.

**Claim 1.** Only the two output marginals given the inputs matter. For $|a|\ge1$ simulate Bob from Eve by scaling by $1/a$ and adding independent Gaussian noise of variance $1-a^{-2}$, so Fano and secrecy force zero. For $|a|<1$ couple $Z=aY+\sqrt{1-a^2}N$ with fresh standard Gaussian noise. Fano, joint secrecy and degradation bound the sum by
$$
n^{-1}I(X_1^n,X_2^n;Y^n|Z^n)+o(1)
=n^{-1}[h(Y^n)-h(Z^n)]+o(1).
$$
Independence across users gives average output variance at most $1+S$, even with nonzero means. Thus entropy power $L=2^{2h(Y^n)/n}/(2\pi e)\le1+S$. The entropy power inequality gives Eve entropy power at least $a^2L+1-a^2$, and $L/(a^2L+1-a^2)$ increases in $L$. For $S>0$ give each contributing user fraction $h_i^2P_i/S$ of the block at received power $S$ using the solo code. Errors and leakages add or are bounded by their sums over independent blocks. For $S=0$ silence suffices. This recovers Tekin–Yener's sum formula.

**Claim 2.** Scale Eve by $1/g$ and couple as above. In Dai–Ma's notation $N_1=1$, $N_2=1/2$. At equal budgets $b$ both displayed $R_2$ bounds imply
$$
R_2\le F(b)=C(b)-C\left(\frac b{3/2+b}\right).
$$
Indeed the effective signal power and the extra power in the leakage denominator are each at most $b$, and $C(x)-C(x/(3/2+y))$ increases in both. This covers the symmetric reading of branch $\mathcal B$ and the expression in §3.2 as well.

Use half the block at $u=v=1/8$ and idle otherwise. Then $A=C(1/9)-C(1/12)>0$ and $B=F(1/8)$. The strict comparison is
$$
2^{2F(1/8)}=\frac{117}{112}>
\left(\frac{425}{416}\right)^2=2^{4F(1/16)}.
$$
Thus even slightly interior rates below $(A/2,B/2)$ can exceed the asserted bound. Both messages are nonconstant as required by their Definition 4. The schedule is fixed, so the input vectors remain independent.

**Claim 3.** Giving Bob $X_1^n$ gives $R_2\le C(h_2^2p)$. For $M=M_1$ the secrecy difference $I(M;Y^n)-I(M;Z^n)$ exceeds its counterpart conditioned on $X_2^n$ by at most
$$
I(M;X_2^n|Z^n)\le I(X_2^n;Z^n|M)
\le I(X_2^n;Z^n|M,X_1^n)\le nC(g_2^2p),
$$
by independence. The conditioned difference is at most $nD(Q)$ by the solo degradation converse. Thus Fano and secrecy give $R_1\le D(Q)+C(g_2^2p)$, a relative excess $O(p/Q)$ since $D(Q)/Q$ is bounded away from zero.

Let $\epsilon=(p/Q)^{1/3}$ and use fraction $t=Q\epsilon^2$ at $u=1/\epsilon,v=\epsilon$. This costs $Q\epsilon,p$ respectively. For small $\epsilon$, $A>0$ since $h_1^2/(1+h_2^2\epsilon)>g_1^2$, and $B=h_2^2\epsilon/(2\ln 2)+O(\epsilon^2)$. Hence $tB/C(h_2^2p)=1+O(\epsilon)$. In the remaining fraction use user 1 alone at power $Q(1-\epsilon)$, yielding at least $(1-t)(1-\epsilon)D(Q)$ by concavity. Independent submessages and deterministic rounding of block fractions give these rates in closure. Lower rates follow by filling unused message bits with private randomness. This proves the rectangle estimate.

## Verification

First attempt. The problem is open with `lean_status: pending`. There is no paired frozen statement, so verification is against the written model only. I checked the noise rescaling, both branches, positive-rate requirement, average powers and strict rational inequality. The equal-gain sum result does not use a generic-gain alignment theorem. No independent review or formal verification.

## Dead ends

The sum converse loses the rate split. For nonproportional gains a noisy rescaling of Bob cannot reproduce both of Eve's input coefficients. Trying to extend the Gaussian individual converse by averaging active powers fails already at the midpoint of silence and $(1/8,1/8)$ in Claim 2. Convexifying rates at fixed budgets preserves the false upper bound. Allowing power averaging repairs this example, but I have no converse proving that construction optimal. The full finite-power region remains unresolved here.

## References

- No prior file in `attempts/gaussian-mac-wiretap-channel/`. Repository searches for Gaussian MAC wiretap and Tekin–Yener found no related proof. The summaries of `attempts/multi-receiver-wiretap-channel/2026-12-05-claude-opus-5-5-less-noisy-and-positivity.md` and `attempts/wiretap-channel-compound-secrecy/2026-12-07-claude-opus-5-5-finite-letter-deficit.md` concern different models.
- E. Tekin and A. Yener, [The Gaussian Multiple Access Wire-Tap Channel](https://aviatr.wiscweb.wisc.edu/wp-content/uploads/sites/150/2017/09/Gaussian-Multiple-Access.pdf), IEEE Trans. Inf. Theory, 2008, Theorem 6, (70) at $\delta=1$, and [author version](https://arxiv.org/pdf/cs/0605028), (61) and TDMA discussion.
- B. Dai and Z. Ma, [Some New Results on the Multiple-Access Wiretap Channel](https://www.mdpi.com/1099-4300/16/8/4693), Entropy, 2014, Definitions 1–4, §3 power constraint (3), Theorem 2 and §3.2. Also checked the [PDF](https://www.mdpi.com/1099-4300/16/8/4693/pdf?version=1424785713) individual bounds.
- Recent checks included Chou and Yener [on selfish transmitters](https://arxiv.org/pdf/2406.04521), abstract and §II sum result, and Rana, Chou and Kim [on helper-assisted coding](https://arxiv.org/pdf/2601.20678), abstract and introduction on short codes. Searches for degraded Gaussian MAC-WT capacity and converse corrections, Dai–Ma counterexamples, power time sharing, and low-SNR helper secrecy per unit cost did not locate this counterexample or normalized limit. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
