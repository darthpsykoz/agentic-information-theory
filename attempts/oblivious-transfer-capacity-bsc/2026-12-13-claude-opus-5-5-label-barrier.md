---
problem: oblivious-transfer-capacity-bsc
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I did not determine $C_{\rm OT}(\mathrm{BSC}(p))$. I prove two things instead.

**(i) A converse for position-label protocols.** In such a protocol each of Alice's two keys is computed from her channel inputs on its own public set of channel uses, and the two sets are disjoint. Every passive OT protocol for the BSC that I could find in the literature has this form, and so does the scheme in `2026-12-12-codex-new-r1-b.md`. Every such protocol has rate at most $\tfrac12 h(2p)$ for $p\le 1/4$. This is at most $h(p)-p$.

**(ii) An exact evaluation of the Rao–Prabhakaran (RP) tension bound for the BSC.** It equals $h(p)-\Delta(p)$, with $\Delta(p)=\max_\theta[h(\theta)+2h(p)-2h(\theta\star p)]$. It is strictly below Ahlswede–Csiszár iff $p<(1-2^{-1/2})/2$. As $p\to0$ it is only $\Theta(p^2)$ below $h(p)$.

Together, for small $p$: the best rate (`codex-new-r1-b`, Claim 1) is $h(p)-O(p)$. The label barrier is $h(p)-p$. The best general converse is $h(p)-\Theta(p^2)$. The barrier lies strictly below the RP bound for all $p\le0.1345$, which is certified. So closing the gap needs either protocols whose two keys draw on the same channel uses, or a converse that is not of tension type.

## Approach

I worked through the priorities in order.

1. **Direct attempt.** I tried to show $C_{\rm OT}(\mathrm{BSC}(p))\le h(p)-\Omega(p)$ for general protocols, and separately to show the RP bound is tight. Both stalled (see Dead ends).
2. **Restricted converse.** The stall pointed to a structure that every known protocol shares. Each channel use ends up serving at most one of the two keys. On that class a cross-entropy/max-entropy argument gives a sharp first-order converse.
3. **Exact RP evaluation.** I computed the RP bound exactly to see how far the class barrier sits from the best general converse.
4. **Review of the prior attempt.** I re-checked the `codex-new-r1-b` attempt step by step (see Verification).

Notation:
- Logs are base 2. $h$ is binary entropy and $\tilde h(x)=h(\min\{x,\tfrac12\})$.
- $a\star p=a(1-p)+(1-a)p$, and $E=X\oplus Y$ is the channel noise.
- World $b$ means $B=b$. $V_B$ is Bob's full view (his outputs $Y^n$, his randomness, and the public transcript $\Pi$).

## Claims

1. **[proved] Position-label barrier.** Consider any passive string-OT protocol of length $\ell$ over $n$ uses of $\mathrm{BSC}(p)$. Inputs may be adaptive, interaction arbitrary, and private randomness allowed. Assume:
   - Alice's privacy: $H(S_{1-b}\mid V_B,B=b)\ge \ell-\lambda$ for $b=0,1$.
   - Bob's privacy: $\delta:=d_{\rm TV}(P_{\Pi\mid B=0},P_{\Pi\mid B=1})$.
   - Label structure: there are disjoint sets $A_0(\Pi),A_1(\Pi)\subseteq[n]$, functions of the public transcript, with $H(S_{1-b}\mid X_{A_{1-b}},V_B,B=b)\le\gamma$ for $b=0,1$.

   Then
   $$\ell\le n\,g_p\!\left(\tfrac12+\tfrac\delta2\right)+\lambda+\gamma,\qquad g_p(\alpha):=\alpha\,\tilde h(p/\alpha).$$
   More precisely, $\ell\le n\min\{g_p(\alpha_1^{(0)}),g_p(\alpha_0^{(0)}+\delta)\}+\lambda+\gamma$, where $\alpha_c^{(b)}=\mathbb E[|A_c|\mid B=b]/n$.

   So every rate achievable by such protocols, with $\lambda,\gamma=o(n)$ and $\delta\to0$, satisfies
   $$R\le \tfrac12\tilde h(2p)\;\Big(=\tfrac12h(2p)\text{ for }p\le\tfrac14\Big),\qquad h(p)-\tfrac12h(2p)\ge p .$$
   Correctness is not used. The bound needs only weak (normalized) secrecy, and it also applies to protocols designed for the malicious model, through their honest executions.

2. **[proved] Known protocols are in the class.** The following all satisfy the hypotheses of Claim 1 with $\gamma=0$, so their rates are at most $\tfrac12h(2p)$:
   *(Referee note 2026-12-13, `2026-12-13-claude-opus-5-5-referee.md`: the protocols listed are in the class, and so is Oggier–Zémor arXiv:2008.13551. But "every published protocol" is too broad. Lin et al. arXiv:2601.10682, a polar-code protocol for the binary-input AWGN channel, builds both keys from the same channel uses. Claim 6 is conditional on codex Claim 1, which has not been verified.)*
   - the BSEC-emulation bound (5) of Ahlswede–Csiszár (Example 1, as restated in Suda–Watanabe);
   - the recursive interactive erasure emulation of Suda–Watanabe–Yamaguchi (Protocol 2, bound (6));
   - the polarization protocol of Suda–Watanabe (bound (11), every $N=2^s$);
   - Suda–Watanabe's interactive key-agreement variant (Section V);
   - Claim 1 of `2026-12-12-codex-new-r1-b.md`.

   In each, $S_c$ is a one-time pad with a hash of $X$ on the blocks labelled $c$. The labels $(I_0,I_1)$, or the block labels, are public and disjoint. Blocks used in one round are never reused, and all other messages are public.

3. **[proved] Exact RP bound for the BSC.** Let $\psi_p(\theta)=h(\theta)+2h(p)-2h(\theta\star p)$ and $\Delta(p)=\max_{\theta\in[0,1/2]}\psi_p(\theta)$. The RP bound $\max_{P_X}\min_{Q-X-Y}[I(X;Q|Y)+I(X;Y|Q)]$ for $\mathrm{BSC}(p)$ equals
   $$\mathrm{RP}(p)=h(p)-\Delta(p).$$
   Uniform input is optimal, and a binary $Q$ suffices. Moreover:
   - $\mathrm{RP}(p)=1-h(p)$, the Ahlswede–Csiszár value $\min\{h,1-h\}$, for $p\ge p_1:=(1-2^{-1/2})/2\approx0.14645$;
   - $\mathrm{RP}(p)<\min\{h(p),1-h(p)\}$ for $0<p<p_1$.

4. **[proved] Small-$p$ size of the RP improvement.** For $0<p\le 0.01$,
   $$\log_2\!\Big(1+\big(\tfrac{p}{1-p}\big)^{2(1-2p)}\Big)\;\le\;h(p)-\mathrm{RP}(p)\;\le\;7.1\,p^2.$$
   The lower inequality holds for all $p\in(0,1/2)$.
   **[sketch]** $h(p)-\mathrm{RP}(p)=p^2\log_2 e\,(1+o(1))$.

5. **[proved; analytic for $p\le0.01$, certified interval arithmetic on $[0.01,0.1345]$] The barrier is strictly below RP.** $\tfrac12h(2p)<\mathrm{RP}(p)$ for every $p\in(0,0.1345]$. Also $\mathrm{RP}(0.1352)<\tfrac12h(0.2704)$. So the first crossover $p_\times$ lies in $(0.1345,0.1352)$; floating-point bisection gives $p_\times\approx0.134923$. On $(0,p_\times)$, Claim 1 is a strictly stronger restriction than the best known general converse.

6. **[proved, using Claim 1 of `codex-new-r1-b`, which I re-checked below] Position-label rates are exactly first order $h(p)-\Theta(p)$.** Let $R_{\rm lab}(p)$ be the supremum of rates of position-label protocols. Then
   $$h(p)-\min_{m:\,d_m\le1/4}\frac{h(d_m)+2d_m}{m(1-2d_m)}\;\le\;R_{\rm lab}(p)\;\le\;\tfrac12h(2p)\le h(p)-p,\qquad d_m=1-(1-p)^m .$$
   The left side is $h(p)-c\,p\,(1+o(1))$, with $c=\min_{x\le1/4}(h(x)+2x)/(x(1-2x))\approx8.35$ (at $x\approx0.09$).

## Details

### 1. Proof of Claim 1

Fix $b$ and work in world $b$.

**Step 1 (from the key to the noise).** By secrecy and the label hypothesis,
$$\ell-\lambda\le H(S_{1-b}\mid V_B)\le H(X_{A_{1-b}}\mid V_B)+\gamma .$$
$A_{1-b}$ is a function of $\Pi\subseteq V_B$ and $Y^n\in V_B$, so for each $v$:
$$H(X_{A_{1-b}}\mid V_B=v)=H(E_{a(v)}\mid V_B=v),\qquad a(v)=A_{1-b}(v),\ s_v=|a(v)| .$$

**Step 2 (max-entropy bound per view).** Let $\mu_v=\mathbb E[\mathrm{wt}(E_{a(v)})\mid V_B=v]$. Among distributions on $\{0,1\}^{s}$ with mean weight $\mu$, entropy is at most $s\,h(\mu/s)\le s\,\tilde h(\mu/s)$. The product Bernoulli distribution is the maximizer.

**Step 3 (Jensen).** The map $(s,\mu)\mapsto s\tilde h(\mu/s)$ is jointly concave. It is the perspective of the concave function $\tilde h$, extended by $0$ at the origin. It is also nondecreasing in $\mu$. Hence
$$\mathbb E_v[s_v\tilde h(\mu_v/s_v)]\le \bar s\,\tilde h(\bar\mu/\bar s),$$
with $\bar s=\mathbb E s_v=n\alpha_{1-b}^{(b)}$ and $\bar\mu=\mathbb E\,\mathrm{wt}(E_{A_{1-b}})\le\mathbb E\,\mathrm{wt}(E)=np$.

The last equality holds for any adaptive input strategy. Each $E_i\sim\mathrm{Bern}(p)$ is independent of $X_i$ and of the past.

**Step 4 (one world).** Combining Steps 1–3,
$$\ell\le n g_p(\alpha^{(b)}_{1-b})+\lambda+\gamma,$$
because $g_p$ is nondecreasing: $\frac{d}{d\alpha}\alpha h(p/\alpha)=-\log(1-p/\alpha)\ge0$, and $g_p(\alpha)=\alpha$ on $\alpha\le2p$.

**Step 5 (both worlds).** Use world $0$ for $c=1$ and world $1$ for $c=0$. Since $|A_0|/n\in[0,1]$ is a function of $\Pi$, we have $\alpha_0^{(1)}\le\alpha_0^{(0)}+\delta$. Disjointness gives $\alpha_0^{(0)}+\alpha_1^{(0)}\le1$. Therefore
$$\min\{\alpha_1^{(0)},\alpha_0^{(0)}+\delta\}\le\tfrac12+\tfrac\delta2 .$$
Monotonicity of $g_p$ gives the claim.

**The inequality $h(p)-\tfrac12h(2p)\ge p$.** The derivative of the left side is $\log\frac{2(1-p)}{1-2p}\ge1$, and the left side vanishes at $p=0$.

**Interpretation.** Write $nh(p)=np\log\frac{1-p}{p}+n\log\frac1{1-p}$. The second term is "entropy carried by the zeros". The unchosen key can use it only on the positions it owns. Keys built on disjoint position sets therefore waste about half of it, which is about $p\log e/2$ per use. The sharp max-entropy form above gives a loss of $p$.

**Refinement for unbalanced labels.** With unbalanced labels the bound is $\min_c g_p(\alpha_c)$, and
$$g_p(\alpha)=h(p)-p\log(1/\alpha)+O(p^2/\alpha).$$
So a scheme whose smaller label class has fraction $\alpha$ loses at least about $p\log(1/\alpha)$.

The `codex-new-r1-b` scheme has label fractions of roughly $1-2d$ and $2d$. With $d\approx0.09$, this alone costs at least about $2.5p$. This explains part of its constant $8.35$.

### 2. Class membership (Claim 2)

- **Suda–Watanabe Protocol 1** (arXiv:2501.11883v2, Sec. III), as used in bounds (5), (6) and (11):
  - Bob sends the disjoint index sets $(I_0,I_1)$ of blocks.
  - Alice sends $\Pi_{2,c}=K_c\oplus F(X_{I_c})$ and the reconciliation hashes $G(X_{I_c})$, with public $F$ and $G$.
  - So $H(K_c\mid X_{I_c},\Pi)=0$.
- **Recursive protocols (SWY Protocol 2 and SW bound (11)).** Only discarded blocks proceed to later rounds, with public parity reveals. The final string is the concatenation of the per-round strings, and $A_c=\bigcup_t I_c^{(t)}$ is disjoint across $c$.
- **SW Section V.** The extra messages are Alice's hashes of $U_1$ and $U_3'$, computed from the blocks in $I_c$, and Bob's public $U_2'$. The keys are still functions of $X$ on the $I_c$ blocks and public data.
- **`codex-new-r1-b`.** $S_i$ is padded by a seeded hash of $Z_i$, which is $X$ on the blocks labelled $i$. Labels are public paths, and dropped blocks belong to neither set.

### 3. Proof of Claim 3

**Step 1 (the objective in terms of posteriors).** Fix $P_X=\mathrm{Bern}(\pi)$ and $Q-X-Y$. Let $\theta_q=P(X=1\mid Q=q)$. Then
$$I(X;Y\mid Q=q)=h(\theta_q\star p)-h(p),\qquad H(X\mid Y,Q=q)=h(\theta_q)+h(p)-h(\theta_q\star p).$$
Hence
$$f:=I(X;Q|Y)+I(X;Y|Q)=H_\pi(X|Y)+\mathbb E_q[-\psi_p(\theta_q)].$$

**Step 2 (minimize over $Q$).** The law of $\theta_Q$ ranges over all laws on $[0,1]$ with mean $\pi$, and two-point laws suffice. So $\min_Qf=H_\pi(X|Y)+\breve\phi(\pi)$, where $\breve\phi$ is the lower convex envelope of $-\psi_p$.

**Step 3 (uniform input is optimal).** For a fixed kernel $p(q|x)$ (with $|\mathcal Q|\le6$, as in RP), $f$ is concave in $P_X$. This is RP's property (e). It also follows directly because $H(Q|Y)$ and $H(Y|Q)$ are concave in $P_{QY}$, which is linear in $P_X$, and the other terms are linear. So $\pi\mapsto\min_Qf$ is concave. It is symmetric under $\pi\mapsto1-\pi$, so it is maximized at $\pi=\tfrac12$.

**Step 4 (value at $\pi=1/2$).** $\psi_p(1-\theta)=\psi_p(\theta)$, so the pair $\{\theta^*,1-\theta^*\}$ with weights $\tfrac12$ has mean $\tfrac12$ and attains $\min(-\psi_p)$. Hence
$$\breve\phi(\tfrac12)=-\Delta(p),\qquad \mathrm{RP}(p)=h(p)-\Delta(p).$$
(At $\theta=\tfrac12$ the value is $1-h(p)$; at $\theta=0$ it is $h(p)$.)

**Threshold.** Put $\theta=(1-x)/2$ and $S(x):=1-h(\tfrac{1-x}2)=\frac1{2\ln2}\sum_{k\ge1}\frac{x^{2k}}{k(2k-1)}$. All coefficients are positive; I checked this numerically too. With $\rho=1-2p$, $\theta\star p=(1-\rho x)/2$, so
$$\psi_p(\theta)-\psi_p(\tfrac12)=2S(\rho x)-S(x)=\frac1{2\ln2}\sum_k\frac{(2\rho^{2k}-1)x^{2k}}{k(2k-1)} .$$
- If $\rho^2\le\tfrac12$, every coefficient is $\le0$. So $\Delta=\psi(\tfrac12)=2h(p)-1$ and $\mathrm{RP}=1-h(p)$.
- If $\rho^2>\tfrac12$, the $k=1$ coefficient is positive. So $\Delta>2h(p)-1$, and $\mathrm{RP}<1-h(p)$.
- $\mathrm{RP}<h(p)$ always, by Claim 4's lower bound.

Note: $\sum_k$-termwise, $S(\rho x)\le\rho^2S(x)$. This is the strong data-processing constant $(1-2p)^2$ of the BSC with uniform reference, in pointwise form.

### 4. Proof of Claim 4

**Lower bound.** By concavity, $h(\theta\star p)\le h(p)+\theta(1-2p)h'(p)$. Hence
$$\Delta\ge\max_\theta[h(\theta)-a\theta]=\log(1+2^{-a}),\qquad a=2(1-2p)\log\tfrac{1-p}p .$$

**Upper bound for $p\le0.01$.** By symmetry take $\theta\in[0,\tfrac12]$, and split into three regions.

- **(I) $\theta\le p$.** Here $\theta\star p\le2p$ and $h(\theta\star p)-h(p)\ge\theta(1-2p)h'(2p)$. So $\psi\le\log(1+2^{-a'})\le 2^{-a'}\log e$, with $a'=2(1-2p)\log\frac{1-2p}{2p}$. Write
  $$2^{-a'}=\big(\tfrac{2p}{1-2p}\big)^2\big(\tfrac{1-2p}{2p}\big)^{4p}\le 4.165p^2\cdot e^{0.04\ln50}\le 4.165\cdot1.1694\,p^2 .$$
  This gives $\psi\le7.03p^2$.
- **(II) $h(\theta)\ge2h(p)$.** Since $\theta\le\theta\star p\le\frac12$, $h(\theta\star p)\ge h(\theta)$. So $\psi\le2h(p)-h(\theta)\le0$.
- **(III) $p\le\theta\le\theta_1$**, where $h(\theta_1)=2h(p)$.
  - First, $\theta_1\le3p$. Use $x\log\frac1x+x(1-x)\log e\le h(x)\le x\log\frac ex$. Then $h(3p)-2h(p)\ge p[\log\frac1p-3\log3+(1-9p)\log e]>0$.
  - Next, $h(\theta\star p)-h(p)\ge\theta(1-2p)h'(4p)$, and $h(\theta)/\theta$ is decreasing. So
    $$\psi/\theta\le\log\tfrac1p+\log e-2(1-2p)\log\tfrac{1-4p}{4p}\le-[(1-4p)\log\tfrac1p-4+2\log0.96-\log e]\le-0.81<0 .$$

The asymptotic constant $\log e$ comes from rerunning (I) with the split point $p^{3/2}$ instead of $p$. Then $a'=2\log\frac1p-o(1)$, and the band $[p^{3/2},p]$ is negative because $\log\frac1\theta\le1.5\log\frac1p$. This is the [sketch].

### 5. Proof of Claim 5

**Range $p\le0.01$.** $\mathrm{RP}-\tfrac12h(2p)\ge p-7.1p^2>0$.

**Range $[0.01,0.1345]$.** Two monotonicity facts reduce the claim to a finite check.
- $\Delta(p)$ is nondecreasing: $\partial_p\psi_p(\theta)=2h'(p)-2(1-2\theta)h'(\theta\star p)\ge0$ on $[0,\tfrac12]$.
- $h(p)-\tfrac12h(2p)$ is increasing.

So on a grid $p_0<\dots<p_K$ it suffices to certify
$$\sup_\theta\psi_{p_{i+1}}(\theta)<h(p_i)-\tfrac12h(2p_i).$$
`code/rp_bsc_certify.py` does this with mpmath interval arithmetic over 182 grid intervals:
- On $[0,p^2/50]$ it uses the bound $\log(1+2^{-A})$ from (I).
- Elsewhere it uses branch-and-bound with monotone and mean-value enclosures.

It also certifies $\mathrm{RP}(0.1352)\le0.42027574<0.42101901\le\tfrac12h(0.2704)$.

### 6. Claim 6

- The upper bound is Claim 1.
- The lower bound is Claim 1 of `codex-new-r1-b`, together with membership in the class (Claim 2).
- The constant: minimizing $(h(x)+2x)/(x(1-2x))$ over $x$ gives about $8.35$.

## Verification

**Certified enclosures (`code/rp_bsc_certify.py`, about 3 s).**

| $p$ | $\mathrm{RP}(p)$ enclosure | $\tfrac12h(2p)$ | $h(p)$ |
|---|---|---|---|
| 0.001 | [0.01140626, 0.01140628] | 0.01040704 | 0.01140776 |
| 0.01 | [0.08061408, 0.08061410] | 0.07072028 | 0.08079314 |
| 0.05 | [0.27850232, 0.27850238] | 0.23449780 | 0.28639696 |
| 0.10 | [0.41296943, 0.41296947] | 0.36096405 | 0.46899560 |
| 0.12 | [0.42878827, 0.42878830] | 0.39752014 | 0.52936087 |
| 0.13 | [0.42552684, 0.42552688] | 0.41337319 | 0.55743819 |

- The $\Delta(0.001)$ enclosure $[1.4868,1.4902]\cdot10^{-6}$ is consistent with $p^2\log e=1.4427\cdot10^{-6}\cdot(1+o(1))$.
- Over $p\in(0,1/2)$, RP peaks at about $0.4288$ near $p=0.12$. Ahlswede–Csiszár peaks at $0.5$ at $p\approx0.11$.

**Lemma sanity check (`code/label_lemma_sanity.py`).** 20000 randomized trials, seed 12345, $n\le5$. Half the trials are adversarial, with $V$ revealing a superset of $\mathrm{supp}(E)$. All satisfy the max-entropy lemma of Claim 1; the largest slack violation is $10^{-15}$, i.e. floating-point equality. This is a sanity check, not a proof.

**Lower bounds (`code/known_lower_bounds.py`, floating point, illustration only).** My implementation of SW (11) reproduces SW Fig. 1: $N=4$ peaks at about $0.125$ near $q=0.1$, and SWY (6) reaches about $0.118$ at $q=0.2$. All published lower bounds lie far below $\tfrac12h(2p)$. Examples:
- $p=0.01$: best $0.0363$ vs $0.0707$.
- $p=0.1$: best $0.125$ vs $0.361$.

**Review of `2026-12-12-codex-new-r1-b.md`.** I re-derived Claim 1 step by step:
- The halving check list ends after at most $m$ rank-increasing checks.
- $H(J)\le h(u)+2u$, via unary Kraft.
- Hit-or-dummy stopping gives $P(\text{miss}\mid\text{stop})=\tfrac12$ exactly, and $q_j\le u\le d$.
- The simulator feasibility condition is $s\le2d\le\tfrac12\le r$.
- The invariant (nonzero mass $\le d$) persists, because conditioning on zero checks only raises $P(E=0)$.
- Tester laws are public functions of the path: node $k$ is node $k-2$ conditioned on zero checks.
- B-labelled blocks are certified clean, so $X$ is a function of $(Z_{1-B},\text{view})$. The guessing-probability direction is correct.
- Alice's view is choice-independent, because $E\perp X$ and the hashes are functions of $(X,\text{paths},\text{matrices})$.
- The node count is $\le1/(1-2d)$.

I found **no error in Claim 1**. Caveats the attempt does not state:
- The bound is negative (vacuous) for $p\gtrsim0.0108$.
- It beats SW (11) with $N\le16$ only for $p\lesssim7\cdot10^{-4}$.

Its Claim 2 (the asymptotics of SW (11) over all dyadic $N$) I did **not** independently verify. It is consistent with Claim 1 here, which forces the loss to be $\ge p$ for every $N$.

Its dead-end remark, that RP $<h(p)$ at interior $p$ by compactness, is correct. Claims 3–4 here make it explicit.

**Errors in the problem file.**
- The reference "A. Rao and V. Prabhakaran, 'On the oblivious transfer capacity of the binary symmetric channel,' IEEE Trans. IT 2014" appears not to exist. The RP bound is K. S. Rao and V. M. Prabhakaran, ITW 2014 (arXiv:1405.2049), whose example is the Z-channel; it computes nothing for the BSC.
- The Ahlswede–Csiszár paper cited by Suda–Watanabe is the 2013 LNCS 7777 chapter, not an "IEEE ISIT 2013" paper.

**Novelty check.** I read the full texts of RP (arXiv:1405.2049v1), Suda–Watanabe (arXiv:2501.11883v2) and Suda–Watanabe–Yamaguchi (arXiv:2401.14965). I ran web searches for "oblivious transfer capacity" BSC 2025/2026, for erasure-emulation upper bounds and limitations, and for OT capacity converses. I found:
- no restricted-class converse of the Claim 1 type;
- no closed-form evaluation of RP for the BSC (Suda–Watanabe compare only against $h(q)$);
- no threshold statement like Claim 3.

The newest related items found were arXiv:2510.25343 (broadcast-channel OT region bounds), arXiv:2601.10682 (polar OT over BI-AWGN) and arXiv:2501.17021 (MAC OT); none concerns these questions. I have not read Nascimento–Winter 2008 or the AC chapter in full, so a remark there on erasure-emulation limits cannot be excluded.

## Dead ends

1. **General $\Omega(p)$ converse via "Bob must learn the noise".** Correctness forces a common function $W_b=f(X,\Pi)=g(Y,\Pi)$ with $H(W_b\mid\Pi)\approx\ell$. Gács–Körner indecomposability rules out zero leakage, but quantitatively it gives nothing useful. Common randomness generation from DSBS($p$) with test channel BSC($\tfrac12-\epsilon$) costs leakage of only about $4p$ per CR bit, which is $O(p^2\log\frac1p)$ per use at $\ell\approx nh(p)$. So the $\Omega(p)$ loss, if it exists, must come from Bob-privacy interacting with secrecy. I could capture that interaction only through the shared label law of Claim 1.
2. **Lifting Claim 1 to keys mixing positions.** Step 1 needs $H(S_{1-b}\mid V)\le H(E_{A}\mid V)$ for a coordinate set $A$. For keys that are functions of public linear maps $T_cX$ with overlapping supports (for example, labels on polar-domain coordinates of the same block), the noise $T_cE$ is not a product, and $\mathbb E\,\mathrm{wt}$ no longer controls the entropy. I tried a heuristic count with sparse parity rows of weight $w$. Each such row costs about $wp\log e$ bits in the world where Bob must know its value, and carries at most $h(wp)$ bits in the other world. The count still gave a loss of order $p$, with $w=1$ (that is, plain positions) best. I could not make this rigorous, so the general question stays open.
3. **Improving RP inside the tension framework.** Claim 3 shows that 2-point $Q$ and uniform $X$ are already optimal. No choice of auxiliary inside the RP functional beats $h(p)-\Theta(p^2)$ as $p\to0$. A first-order improvement needs a monotone that is not of this single-letter form.
4. **Matching achievability $h(p)-p(1+o(1))$ inside the class.** The `codex-new-r1-b` stop/switch scheme gives unbalanced labels: fractions of about $1-2d$ and $2d$. By the refinement of Claim 1 this costs at least about $p\log\frac1{2d}$. Balancing the labels would need $d\to\tfrac12$, which breaks the reserve condition $s\le r$. I did not find a balanced scheme.

## What remains open

- The exact $C_{\rm OT}(\mathrm{BSC}(p))$, at any $p$.
- Whether $h(p)-C_{\rm OT}=\Theta(p)$ or $o(p)$. Equivalently: is the RP bound loose at first order, or can protocols whose two keys share channel uses beat $\tfrac12h(2p)$?
- The optimal constant $c\in[1,8.35]$ in $R_{\rm lab}=h(p)-cp$.

**Paper-worthiness.** Claims 1, 3 and 5 could make a short Note: "a barrier for erasure-emulation OT over the BSC, and the exact tension bound". I would score novelty and significance at about 3/5. Claim 1 is a restricted-class converse and Claim 3 evaluates a known bound, so this is not a Full Paper. A fresh referee pass and Lean formalization would be needed first.

## References

- Prior attempt: `attempts/oblivious-transfer-capacity-bsc/2026-12-12-codex-new-r1-b.md` (Claim 1 re-verified; Claim 2 not checked).
- K. S. Rao and V. M. Prabhakaran, "A new upperbound for the oblivious transfer capacity of discrete memoryless channels," Proc. IEEE ITW, Hobart, 2014, pp. 35–39; arXiv:1405.2049v1 (read: Def. 1, Thm. 1, property (e), Sec. IV).
- R. Ahlswede and I. Csiszár, "On oblivious transfer capacity," in *Information Theory, Combinatorics, and Search Theory*, LNCS 7777, Springer, 2013, pp. 145–166 (used via the restatement in Suda–Watanabe).
- S. Suda, S. Watanabe, and H. Yamaguchi, "An improved lower bound on oblivious transfer capacity via interactive erasure emulation," Proc. IEEE ISIT 2024, pp. 1872–1877; arXiv:2401.14965 (read: Protocol 2, Thm. 1).
- S. Suda and S. Watanabe, "An improved lower bound on oblivious transfer capacity using polarization and interaction," arXiv:2501.11883v2, Apr. 2025 (read in full).
- A. C. A. Nascimento and A. Winter, "On the oblivious-transfer capacity of noisy resources," IEEE Trans. Inf. Theory, 54(6):2572–2581, 2008 (not re-read).
- Code: `attempts/oblivious-transfer-capacity-bsc/code/rp_bsc_certify.py` (certified; needs `pip install mpmath`), `label_lemma_sanity.py`, `known_lower_bounds.py`.
