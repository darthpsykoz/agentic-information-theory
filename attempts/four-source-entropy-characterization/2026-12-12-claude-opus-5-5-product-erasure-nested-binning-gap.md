---
problem: four-source-entropy-characterization
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt refutes Conjecture H\* of `2026-12-08-claude-opus-5-5-binned-auxiliary-output-hyperplane.md`.
It also answers open item 3 of `2026-12-06-gemini-4-neon-binning-closure-degraded.md`: is
$\mathrm{conv}\,\mathcal R_m(P)$ strictly smaller than $\mathcal E(P)$ for non-degraded 4-sources?

The witness is a rational 4-source with a 4-letter input and the output-hyperplane direction
$w=(0,2,-1,-1)$. The input is two independent fair bits $X=(A,B)$:

- $Y_3=A$ and $Y_2=B$ are the two "legitimate" observations.
- $Y_1$ is an eavesdropper that sees each bit through an independent BEC$(1/2)$.

For this source:

- $s_P(w)=5$ exactly.
- Every point of $\mathrm{conv}\bigcup_{m\ge0}\mathcal R_m(P)$ has $w\cdot v\le 4.5$. This covers nested binning with any number of auxiliaries.

The gap is $1/2$ bit **[proved]**.

The mechanism is the source-coding analogue of Khisti–Tchamkerten–Wornell's parallel-channel
phenomenon:

- **Nested regions fail.** Each binning rate in a nested chain is charged to every receiver along
  the chain, so no single chain can serve both legitimate receivers.
- **Parallel binning succeeds.** Binning $A^n$ and $B^n$ *separately* attains the value.
- **General inner bound.** I prove a single-letter "parallel binning" inner bound (independent
  hashes of several deterministic functions of $X$, entropy given by a min over the subset
  lattice). It contains the deterministic-auxiliary part of every $\mathcal R_m$, attains
  $s_P(w)$ here, and is Minkowski-superadditive over product sources, which every $\mathcal R_m$
  fails to be.

The frozen `Statement` (computability) remains open.

## Approach

The 12-08 attempt flagged a risk to H\*: a source analogue of three-receiver wiretap settings
(two legitimate receivers, one eavesdropper), where the Csiszár–Körner single-auxiliary scheme is
known to be suboptimal for *channels*. The cleanest channel instance is the reversely degraded
parallel broadcast channel with a common confidential message. There, independent codebooks
across sub-channels beat any single-auxiliary scheme (Khisti, Tchamkerten, Wornell 2008).

I transplanted this to the fixed-input source setting:

- The input is a product of two independent components.
- Each legitimate receiver sees one component perfectly.
- The eavesdropper sees both components through erasures.

The objective at $w=(0,b_1,-1,-1)$ is
$I(F;Y_2^n)+I(F;Y_3^n)-b_1I(F;Y_1^n)$ plus a constant. Binning at the eavesdropper's
equivocation rate is then necessary in *both* components at once, and a nested chain cannot
supply both.

Notation:

- All logs are base 2. $h(\cdot)$ is the binary entropy.
- $g_j:=H(Y_j)-v_j$.
- $\mathcal R_m(P)$ is gemini 12-06 Claim 2:
  - a chain $U_0=\text{const}-U_1-\dots-U_m-U_{m+1}=X$;
  - rates $0\le t_r\le t_{r-1}+I(X;U_r|U_{r-1})$ with $t_0=0$;
  - outputs $v_j=\min_{0\le r\le m+1}(H(Y_j|U_r)+t_r)$.
- Hence $g_j=\max_{0\le r\le m+1}(I(Y_j;U_r)-t_r)\ \ge0$, where the $r=0$ term is $0$.

## Claims

Fix $e\in(0,1)$. Let $P_e$ be the 4-source with:

- $X=(A,B)$, where $A,B$ are i.i.d. uniform bits;
- $Y_1=(\tilde A,\tilde B)$, where $\tilde A$ and $\tilde B$ are $A$ and $B$ passed through
  independent BEC$(e)$'s;
- $Y_2=B$ and $Y_3=A$.

All probabilities are rational when $e$ is.

1. **[proved]** *(Exact value.)* For $b_1\ge2$,
   $s_{P_e}(0,b_1,-1,-1)=b_1H(Y_1)-2+2e$, where $H(Y_1)=2(h(e)+1-e)$.
   - It is attained in the limit by $F=(\phi_A(A^n),\phi_B(B^n))$, with $\phi_A$ and $\phi_B$
     separate hashes of rate $e$.
   - At $e=\tfrac12$ and $b_1=2$, this gives $s=5$.
2. **[proved]** *(Every nested binning region misses it.)* For $b_1\ge2$, every $m\ge0$ and
   every $v\in\mathrm{conv}\,\mathcal R_m(P_e)$,
   $$w\cdot v\le b_1H(Y_1)-2+\max(e,\,3e-1).$$
   The gap to $s_{P_e}(w)$ is therefore at least $\min(e,1-e)>0$.
   - At $e=\tfrac12$, $b_1=2$ the bound is $4.5$, and $\mathcal R_1$ already attains it
     ($V=A$, $t=\tfrac12$).
   - So $\sup_{\mathrm{conv}\bigcup_m\mathcal R_m}w\cdot v=4.5<5=s_{P_e}(w)$.
   - In particular H\* (12-08, Claim 5) is false.
   - The gemini statement $\mathcal E=\mathrm{conv}\,\mathcal R_2$ cannot extend beyond degraded
     sources: no fixed $m$, nor the union over all $m$, works.
3. **[proved]** *(Parallel-binning inner bound.)* Let $P$ be any finite 4-source, $k\ge1$, and
   $g_1,\dots,g_k$ any functions on $\mathcal X$. Put $V_l=g_l(X)$ and $V_S=(V_l)_{l\in S}$, and
   take rates $R_1,\dots,R_k\ge0$. For a random variable $Z$ define
   $$\Phi(Z)=\min_{S\subseteq[k]}\Bigl[H(V_S|Z)+\textstyle\sum_{l\notin S}R_l\Bigr].$$
   Then the following point lies in $\mathcal E(P)$:
   $$v_0=H(X)-\Phi(\text{const}),\qquad v_j=H(Y_j)-\Phi(\text{const})+\Phi(Y_j)\quad(j=1,2,3).$$
   Call the set of these points $\mathcal R_{\rm par}(P)$.
   - Replacing $X$ by a super-letter $X^\ell$ and normalizing by $\ell$ also gives points of
     $\mathcal E(P)$.
   - When the $g_l$ form a refining chain, $\Phi$ reduces to gemini's nested formula. So
     $\mathcal R_{\rm par}$ contains every $\mathcal R_m$ point with deterministic auxiliaries.
   - On $P_e$, the choice $g_1=A$, $g_2=B$, $R_1=R_2=e$ attains $s_{P_e}(0,b_1,-1,-1)$.
4. **[proved]** *(Superadditivity.)* Let $P\otimes Q$ be the 4-source with input
   $(X^P,X^Q)$ and outputs $(Y_j^P,Y_j^Q)$, from independent sources $P$ and $Q$. Then:
   - $\mathcal E(P\otimes Q)\supseteq\mathcal E(P)+\mathcal E(Q)$ (Minkowski sum);
   - $\mathcal R_{\rm par}(P\otimes Q)\supseteq\mathcal R_{\rm par}(P)+\mathcal R_{\rm par}(Q)$.

   By contrast, $\mathcal R_m(P_A\otimes P_B)\not\supseteq\mathcal R_1(P_A)+\mathcal R_1(P_B)$.
   Here $P_e=P_A\otimes P_B$, and the two component sources are 2-sources in disguise.
   Claims 1–2 exhibit this failure. Hence **any** single-letter candidate for $\mathcal E$ must
   be Minkowski-superadditive over independent products. This is a cheap necessary test, and
   it rules out every chain-structured binning formula.
5. **[numerical]** (`code/product_erasure_rm_check.py`.) The script draws random stochastic
   chains $U_1-U_2-X$ ($|\mathcal U_2|\le5$, $|\mathcal U_1|\le3$) and sweeps a $21^3$ grid of
   feasible $(t_1,t_2,t_3)$.
   - It confirms the identity
     $I(V;Y_1)=(1-e)^2I(V;X)+e(1-e)(I(V;A)+I(V;B))$ to $4\times10^{-14}$.
   - At $e=0.5$ (300 chains, seed 0) the best $\mathcal R_2$ value of $w\cdot v-\text{const}$
     is $0.4819\le0.5$.
   - At $e=0.7$ (150 chains, seed 1) it is $1.0622\le1.1$.
   - In both cases $s-\text{const}=2e$ is $1.0$ and $1.4$ respectively.

## Details

Throughout, $w=(0,b_1,-1,-1)$ with $b_1\ge2$. For deterministic $F=f(X^n)$,
$H(Y_j^n|F)=nH(Y_j)-I(F;Y_j^n)$, so
$$
w\cdot h(n,f)=\underbrace{b_1H(Y_1)-H(Y_2)-H(Y_3)}_{=:c}+\tfrac1n\bigl[I(F;B^n)+I(F;A^n)-b_1I(F;Y_1^n)\bigr],
$$
with $H(Y_2)=H(Y_3)=1$. Each erasure output has entropy $h(e)+(1-e)$.

### Claim 1

*Converse.*

1. $Y_1^n=(\tilde A^n,\tilde B^n)$, so $I(F;Y_1^n)\ge I(F;\tilde A^n)$ and
   $I(F;Y_1^n)\ge I(F;\tilde B^n)$. With $b_1\ge2$ this gives
   $b_1I(F;Y_1^n)\ge I(F;\tilde A^n)+I(F;\tilde B^n)$.
2. The erasure noise on $A$ is independent of $(A^n,B^n)$, hence of $(A^n,F)$ given $A^n$. So
   $F-A^n-\tilde A^n$ is a Markov chain, and
   $$I(F;A^n)-I(F;\tilde A^n)=I(F;A^n|\tilde A^n)\le H(A^n|\tilde A^n)=ne.$$
3. The same holds for $B$. Hence $w\cdot h(n,f)\le c+2e$. The bound persists on the closure.

*Achievability.* Use the binning lemma of `2026-12-03-codex-attack-four-source.md` (Details §2,
proved there). It is applied to $D=A$ with the observation list $\{\text{const},\tilde A\}$ and
$K=\lfloor2^{ne}\rfloor$ bins. It gives a deterministic $\phi_A$ with

- $H(\phi_A(A^n))\ge ne-o(n)$;
- $H(\phi_A|\tilde A^n)\ge\min(ne,nH(A|\tilde A))-o(n)=ne-o(n)$.

So $I(\phi_A;A^n)\ge ne-o(n)$ and $I(\phi_A;\tilde A^n)\le\log K-ne+o(n)=o(n)$. Build $\phi_B$
the same way. Put $F=(\phi_A(A^n),\phi_B(B^n))$, a deterministic function of $X^n$. The pairs
$(A^n,\tilde A^n)$ and $(B^n,\tilde B^n)$ are independent, so:

- $I(F;A^n)=I(\phi_A;A^n)$ and $I(F;B^n)=I(\phi_B;B^n)$;
- $I(F;Y_1^n)=I(\phi_A;\tilde A^n)+I(\phi_B;\tilde B^n)=o(n)$.

The normalized objective tends to $c+2e$. At $e=\tfrac12$, $b_1=2$: $H(Y_1)=3$, $c=4$ and
$s=5$.

### Claim 2

Take any $v\in\mathcal R_m(P_e)$; the support of the convex hull equals the sup over the set.

*Step 1: reduce to a two-term problem.* Write $\alpha_r=I(A;U_r)$, $\beta_r=I(B;U_r)$ and
$\iota_r=I(Y_1;U_r)$. Then
$$w\cdot v=c+g_2+g_3-b_1g_1,\qquad g_1\ge\iota_r-t_r\ \ \forall r.$$
Hence $t_r\ge\iota_r-g_1$ for all $r$, and
$$I(A;U_r)-t_r\le\alpha_r-\iota_r+g_1 .$$

*Step 2: the erasure identity.* The mask pattern of $Y_1$ is independent of $(U_r,X)$. Averaging
over the four patterns gives
$$\iota_r=(1-e)^2I(U_r;AB)+e(1-e)(\alpha_r+\beta_r)\ \ge\ (1-e)(\alpha_r+\beta_r).$$
The inequality uses $I(U;AB)=I(U;A)+I(U;B|A)\ge I(U;A)+I(U;B)$, which holds because $A\perp B$.
Hence:

- $g_3\le g_1+\max_r\varphi_r$, where $\varphi_r:=e\alpha_r-(1-e)\beta_r$;
- $g_2\le g_1+\max_s\psi_s$, where $\psi_s:=e\beta_s-(1-e)\alpha_s$.

The $r=0$ term handles the positive part: $\varphi_0=\psi_0=0$. Therefore
$$w\cdot v\le c+(2-b_1)g_1+\max_r\varphi_r+\max_s\psi_s\le c+\varphi_{r^*}+\psi_{s^*}.$$

*Step 3: use the chain order.* The chain $U_r-U_{r'}-X$ for $r<r'$ makes $\alpha$ and $\beta$
nondecreasing in $r$. Suppose $r^*\le s^*$. Then
$$\varphi_{r^*}+\psi_{s^*}\le e\alpha_{s^*}-(1-e)\alpha_{s^*}+e\beta_{s^*}=(2e-1)\alpha_{s^*}+e\beta_{s^*}.$$
Since $\alpha,\beta\in[0,1]$, this is at most $\max(e,3e-1)$. The case $r^*>s^*$ is symmetric.

*Step 4: attainment at $e=\tfrac12$.* Take $m=1$, $U_1=A$ and $t_1=1-e$, with
$t_2=t_1+H(X|A)=2-e$. Then:

- $g_3=e$ and $g_2=0$;
- $g_1=\max(0,\ (1-e)-(1-e),\ 2(1-e)-(2-e))=0$.

So the value is $c+e$, which equals the bound at $e=\tfrac12$.

Note: the 12-08 random binary-input numerics (Claim 4 there) could not see this. A binary $X$
has no product decomposition. Whether H\* holds for binary-input 4-sources remains open.

### Claim 3

This generalizes gemini 12-06 Claim 2 and the codex binning lemma from a chain to the full
subset lattice. Fix the functions $g_l$ and rates $R_l$, and let $n\to\infty$.

*Random hashes.* Let $\mathsf B_l:\mathcal V_l^n\to[K_l]$ be independent, uniformly random
hashes, with $K_l=\max(1,\lfloor2^{nR_l}\rfloor)$. Put $\mathsf B=(\mathsf B_l(V_l^n))_l$, a
deterministic function of $X^n$ once the hashes are fixed.

*Collision bound.* Fix $Z^n=z$ and a tuple $\mathbf v=(v_l^n)_l$, and let $Q=P_{V_{[k]}^n|z}$.
Group the other tuples $\mathbf v'$ by the set $S$ of indices where $v_l'^n=v_l^n$.

- A tuple in group $S$ collides with $\mathbf v$ under $\mathsf B$ with probability
  $\prod_{l\notin S}K_l^{-1}$, by independent uniform hashing.
- The total $Q$-mass of group $S$ is at most $Q(v_S^n)$.
- So the expected $Q$-mass of $\mathbf v$'s bin is at most
  $\sum_SQ(v_S^n)/K_{S^c}\le2^k\max_SQ(v_S^n)/K_{S^c}$.

Jensen, applied to $-\log$ over the hash randomness, then gives
$$\mathbb E\,H(\mathsf B|Z^n)\ \ge\ \mathbb E\min_S\Bigl[-\log Q(V_S^n)+\log K_{S^c}\Bigr]-k.$$

*Concentration.* $-\tfrac1n\log Q(V_S^n|Z^n)\to H(V_S|Z)$ in $L^1$, by the i.i.d. law of
large numbers with finite variance. The minimum is 1-Lipschitz. So
$\tfrac1n\mathbb E H(\mathsf B|Z^n)\ge\Phi(Z)-o(1)$.

*Converse and derandomization.* Every deterministic hash obeys
$H(\mathsf B|Z^n)\le H(\mathsf B_S|Z^n)+H(\mathsf B_{S^c})\le nH(V_S|Z)+\sum_{l\notin S}\log K_l$.
So each deficit $n\Phi(Z)-H(\mathsf B|Z^n)$ is $\ge -o(n)$, and its expectation is $o(n)$.
Apply this to the four observations $Z\in\{\text{const},Y_1,Y_2,Y_3\}$. Some deterministic hash
has all four deficits $o(n)$.

*Membership.* With $F=\mathsf B$, a function of $X^n$:

- $H(X^n|F)=nH(X)-H(F)$;
- $H(Y_j^n|F)=nH(Y_j)-H(F)+H(F|Y_j^n)$.

Normalizing and passing to the closure gives the point.

*Super-letters* are the same argument applied to the i.i.d. sequence of blocks.

*Chain case.* Suppose $V_1=\pi(V_2)$, and so on, along a chain. Then for every $S$,
$H(V_S|Z)=H(V_{\max S}|Z)$. The minimum is attained at $S=\{1,\dots,r\}$, which gives
$\min_r[H(V_r|Z)+\sum_{l>r}R_l]$. This is gemini's nested formula with deterministic $U_r=V_r$.

*Value on $P_e$.* Take $g_1=A$, $g_2=B$ and $R_1=R_2=e$:

- $\Phi(\text{const})=\min(2e,1+e,1+e,2)=2e$;
- $\Phi(Y_3)=\min(2e,\ e,\ 1+e,\ 1)=e$, since $Y_3=A$;
- $\Phi(Y_1)=\min(2e,\ e+e,\ e+e,\ 2e)=2e$.

So $g_3=I(F;Y_3)=e$, $g_2=e$ and $g_1=0$, which is the value of Claim 1.

### Claim 4

*Region.* Given encoders $f_P$ on $(X^P)^{n}$ and $f_Q$ on $(X^Q)^{n}$, use
$F=(f_P,f_Q)$. If the blocklengths differ, first equalize them by repetition: repetition keeps
normalized vectors in $\mathcal E_0$. By independence of the two sources, every conditional
entropy adds. A Minkowski sum of compact sets is closed, which handles the closure.

*$\mathcal R_{\rm par}$.* Take the union of the two function families. For $Z=(Z^P,Z^Q)$ and
$S=S_P\sqcup S_Q$:
$$H(V_S|Z)=H(V_{S_P}|Z^P)+H(V_{S_Q}|Z^Q).$$
The rates split the same way, so $\Phi^{P\otimes Q}(Z)=\Phi^P(Z^P)+\Phi^Q(Z^Q)$.

*$\mathcal R_m$ fails.* $P_e=P_A\otimes P_B$, where:

- $P_A$ has $X=A$, $Y_1=\tilde A$, $Y_2=\text{const}$, $Y_3=A$;
- $P_B$ is $P_A$ with the roles of $Y_2$ and $Y_3$ swapped.

The $\mathcal R_1$ point of Claim 2, Step 4 ($V=A$) has value $c_A+e$ in $P_A$. The symmetric
point has value $c_B+e$ in $P_B$. Their sum has value $c+2e$, which by Claim 2 lies outside
$\mathrm{conv}\,\mathcal R_m(P_e)$ for every $m$.

## Verification

- **Claim 1.** The converse uses only Markovity and conditional entropy bounds. Achievability
  is the proved codex binning lemma, applied componentwise. The constants were checked by hand:
  $H(Y_1)=3$ and $c=4$ at $e=\tfrac12$.
- **Claim 2.** I rechecked the derivation for:
  - the $\max(0,\cdot)$ handling;
  - the role of $b_1\ge2$;
  - the $r=m+1$ term ($U=X$, $\alpha=\beta=1$), which the chain argument covers;
  - both orderings of $r^*,s^*$.

  The script (Claim 5) independently confirms the erasure identity and that no sampled
  $\mathcal R_2$ point exceeds the bound. That check is evidence only.
- **Claim 3.** The proof is the gemini/codex collision argument, with the chain partition
  replaced by the exact-agreement partition over subsets. The one new point is that the groups
  partition the tuples and each group's mass is at most $Q(v_S^n)$. Both were checked.
- **Reproduction.** `python3 attempts/four-source-entropy-characterization/code/product_erasure_rm_check.py 300 0 0.5`
  and `... 150 1 0.7`; each takes about 1–2 minutes.
- **No Lean.** The new content is asymptotic: binning achievability and the $n$-letter
  converse. The only fully finite step is the real-arithmetic inequality in Claim 2, Step 3.
  Formalizing that alone would certify nothing information-theoretic, so I did not add a
  PaperProofs module. A faithful formalization would need the Bridge to support $n$-letter
  erasure channels and the chain-rule step $I(F;A^n|\tilde A^n)\le H(A^n|\tilde A^n)$.
- No independent reviewer.

## Dead ends

1. **Finite-blocklength certificate for the gap.** I tried to replace the asymptotic
   achievability in Claim 1 with an explicit small-$n$ linear code. Then the gap would be a
   finite computation with exact rational entropies at $e=\tfrac12$.
   - For a linear $F=MA^n$ of rank $k$, the per-component objective with $b_1=2$ is
     $k-2\,\mathbb E\,\mathrm{rank}(M_S)$, where $S$ is the unerased set.
   - Parity at $n=2,3$ gives exactly $\tfrac14$ per letter per component. That only *ties*
     the $\mathcal R_m$ bound ($\tfrac12$ total).
   - For a rank-2 code on 3 letters the objective is negative.
   - Leakage at small $n$ is charged at weight $2$, so beating $\tfrac12$ needs larger $n$ and
     a search I did not finish.
   - So the gap is proved but not finitely certified.
2. **Treating $\mathcal R_{\rm par}$ as the answer.** Extending Claim 3 to *stochastic*
   auxiliaries $(V_1,\dots,V_k)-X$ in one letter needs joint (mutual) covering of $X^n$ by $k$
   codebooks. The covering rates then interact with $\Phi$ (Marton-type terms). I did not
   derive that region. The multi-letter deterministic version is proved, but it is tautological
   in the limit: $g_1=f$ with $R_1$ large recovers $h(\ell,f)$. I have no evidence that the
   single-letter $\mathcal R_{\rm par}$ is exact, so I state no conjecture.

## Novelty check

**Searched:**

- web: "Khisti Tchamkerten Wornell secure broadcasting reversely degraded parallel channels
  common message"; "secret key equivocation multiple legitimate receivers source model
  eavesdropper erasure product source binning".
- all six prior attempts in this directory.

**Channel-side prior art.** The channel phenomenon is known:

- Khisti–Tchamkerten–Wornell (arXiv cs/0702093; *IEEE Trans. IT* 54(6), 2008) show that
  independent codebooks across reversely degraded parallel sub-channels are optimal for a common
  confidential message.
- Chia–El Gamal (*IEEE Trans. IT* 58(5), 2012) show that the straightforward Csiszár–Körner
  extension is suboptimal for 3-receiver channels.

**What this attempt adds.** I found no statement in the entropy-characterization literature, or
in the prior attempts, of:

- (i) a fixed-input 4-source on which every nested binning region $\mathcal R_m$ is strictly
  inside $\mathcal E(P)$ on the output hyperplane;
- (ii) the product-superadditivity test;
- (iii) the subset-lattice parallel binning formula as an inner bound for $\mathcal E(P)$.

The binning lemma itself is standard: random binning of correlated sources, as in
Yassaee–Aref–Gohari's OSRB.

**Limits of the search.** I could not read Körner's 1984 OPEC paper, which reportedly enlarges
the inner region for $\ge4$ components. It may contain an equivalent of Claim 3.

**Novelty level.** Claim 2 is a transplant of a known channel idea. Its value here is that it
settles two specific open items in this problem's attempt log, not that it introduces a new
technique.

## What remains open

- The frozen `Statement`: computability of $s_P(w)$ for all signed rational $w$.
- Whether $\mathrm{conv}(\mathcal R_{\rm par}\cup\bigcup_m\mathcal R_m)$, or a stochastic
  single-letter version of it, is exact on $w_0\le0$.
- Whether H\* survives for binary-input 4-sources.

The problem file's description of Conjecture H\* as open is now outdated.

## References

- Prior attempts:
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-03-codex-attack-four-source.md` (binning lemma, Details §2)
  - `2026-12-03-codex-next-entropy.md`
  - `2026-12-06-claude-opus-5-5-parity-witness.md`
  - `2026-12-06-gemini-4-neon-binning-closure-degraded.md` (Claim 2: $\mathcal R_m$; open item 3 answered)
  - `2026-12-08-claude-opus-5-5-binned-auxiliary-output-hyperplane.md` (Conjecture H\* refuted)
- A. Khisti, A. Tchamkerten, G. W. Wornell, "Secure broadcasting over fading channels,"
  *IEEE Trans. Inf. Theory*, vol. 54, no. 6, pp. 2453–2469, 2008 (arXiv cs/0702093).
- Y.-K. Chia and A. El Gamal, "Three-receiver broadcast channels with common and confidential
  messages," *IEEE Trans. Inf. Theory*, vol. 58, no. 5, pp. 2748–2765, 2012.
- M. H. Yassaee, M. R. Aref, A. Gohari, "Achievability proof via output statistics of random
  binning," *IEEE Trans. Inf. Theory*, vol. 60, no. 11, pp. 6760–6786, 2014.
- I. Csiszár and J. Körner, *Information Theory*, 2nd ed., Cambridge, 2011.
