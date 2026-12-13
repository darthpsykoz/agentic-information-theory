---
problem: isac-mac-capacity-distortion
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I characterize a class with deterministic partial cribbing and independent state components by charging interactive sensing against the two cribbing entropies. On one binary MAC the zero-distortion sum capacity is $1-(\log_2 e)/4$, whereas Liu et al.'s inner and outer bounds give 0 and 1. Even applying their inner bound to arbitrary causal strategies of any fixed finite length leaves a strict gap.

## Approach

I tried to close the general region by grouping channel uses into strategies and applying the joint compression formula of Liu et al. The obstruction comes from sensing itself. An echo can give each encoder a different part of the state and let them exchange information about it. The receiver knows the entire state, so it can predict the indices of a deterministic interactive source code. The other encoder still needs room to receive those indices.

## Claims

1. **[proved]** For $S=(A_1,A_2)$ with independent components, $G_j=g_j(X_j)$, $Z_j=(A_j,G_{3-j})$, arbitrary $W(y\mid x_1,x_2,s)$ and bounded distortions, the region is the closure of the following union. Use independent uniform messages throughout. Choose a finite interactive transcript $L$ on one state sample, starting with independent public randomness and followed by finitely many alternating messages drawn from kernels of the speaker's component and the transcript so far. Use reconstructions from $(A_j,L)$ meeting $D_j$, and let $c_j=I(A_j;L)$. Separately choose $P_U P_{X_1|U}P_{X_2|U}$ with finite $U$, independent of $S$. Write $G=(G_1,G_2)$ and split $R_j=b_j+p_j$ into nonnegative rates. Require
   $$
   b_j+c_j\le H(G_j|U),\qquad R_1+R_2\le I(X_1,X_2;Y|S),
   $$
   $$
   \sum_{j\in J}p_j\le I(X_J;Y|S,U,G,X_{J^c})
   \quad(\varnothing\ne J\subseteq\{1,2\}).
   $$
   The transcript length is unbounded in this union.
2. **[proved]** Take independent fair $A_1,A_2$, binary $G_j=X_j$, $Y=X_1\oplus X_2$ and $d_j(s,\hat s)=\mathbf1\{a_1a_2\ne\hat a_1\hat a_2\}$. At $D_1=D_2=0$ the maximum sum rate is $C_*=1-(\log_2 e)/4$, attained symmetrically. With at most $t\ge1$ messages in Claim 1, even after closure the sum is at most $C_*-1/(192t^2\ln 2)$.
3. **[proved]** On the same example Liu et al. [1, Thms. 1, 3] give the two values in the Summary. Let $\mathcal L_k$ apply [1, Thm. 1] to a $k$-use channel whose inputs are deterministic causal echo strategies, outputs are $(Y^k,S^k)$ and local echo blocks, and losses are block averages. Divide rates by $k$ and allow closed convexification. Then at zero distortion
   $$
   \sup_{\mathcal L_k}(R_1+R_2)\le C_*-\frac{1}{192(2k+2)^2\ln 2}.
   $$
   Nevertheless the closure of the union over $k$ gives the operational region for any finite channel in the question.

## Details

**1. Converse.** Write $T$ for the transcript of both cribbed sequences, serialized in time order, and $T_{<i}$ for all previous pairs. Conditional on any prefix the two private records $(A_j^n,M_j)$ remain independent. Indeed consistency with the prefix is a separate test on each record. Thus with independent uniform time $I$ and $U=(I,T_{<I})$ the current inputs have the required product law, independent of the fresh state. By the entropy chain rule,
$$
nH(G_j|U)=I(A_j^n,M_j;T)
= I(A_j^n;T)+I(M_j;T|S^n).
$$
Only that speaker's turns contribute, and the other state component can be added in the last conditioning by independence both before and after observing $T$.

Set $nb_j=I(M_j;T|S^n)$ and $np_j=H(M_j|T,S^n)$. Conditional independence and Fano give
$$
n\sum_{j\in J}p_j\le I(M_J;Y^n|T,S^n,M_{J^c})+o(n).
$$
In the first output entropy keep only $(S_i,T_{<i},G_i,X_{J^c,i})$ at each time, where $G_i$ denotes the pair. The opposite inputs are determined by the conditioning. The subtracted entropy is exactly the sum of channel noise entropies since echoes contain no receiver noise. This gives the private inequalities. Fano without $T$ gives the total rate cut by memorylessness and dropping time from the first entropy.

For the sensing protocol publicly choose a uniform coordinate $i$, privately simulate the other coordinates and messages independently at the two ends, and run the transcript. This gives
$$
c_j=n^{-1}\sum_i I(A_{j,i};T)\le n^{-1}I(A_j^n;T)
$$
by independence across time. Private simulation coins can be discarded for reconstruction by taking a best response given the local sample and transcript. Indeed the prefix argument also holds with private coins included, so these coins convey no further information about the opposite sample. This proves the converse up to vanishing slack, removable by reducing each positive rate part by up to the maximum slack.

**1. Achievability.** A fixed protocol can be implemented on many samples by deterministic interactive source coding at directional rates arbitrarily close from above to $c_j$. For each successive message $V$ after prefix $F$, use a conditional covering codebook drawn from $P_{V|F}$ and send the first index jointly typical with $(A_j,F)$ at rate $I(A_j;V|F)+\epsilon$. Conditional typicality (the Markov lemma for the first successful draw) preserves joint typicality with the opposite component since $V-(A_j,F)-A_{3-j}$. The rates telescope by conditional independence. Public randomness is a fixed typical schedule. At a zero-information turn the kernel on support depends only on $F$, so use a shared codeword with no index. Fix the codebooks by averaging the probability of atypicality. This is the independent-source case of [2, §VII].

Use equal long blocks. In block $r$ send turn $\ell$ of the source code for state block $r-\ell$, for every $\ell$ with a valid block, padding missing indices. This respects strict causality and costs at most $c_j+o(1)$ per direction as covering slack tends to zero. With error-free exchange the receiver can simulate **every** index from $S^n$, including default choices.

Modify the partial cribbing code of [3, Case A]. In each block independently generate an i.i.d. $U$ word indexed by the previous pair of fresh $b$-messages. Under it generate conditionally independent $G_j$ words indexed by the fresh $b_j$-message and that user's packed sensing indices. Under each such word generate $X_j$ satellites indexed by the fresh $p_j$-message according to $P_{X_j|U,G_j}$. Cribbing recovers the exact $G_j$ word. Given the cloud, the probability of a collision for a typical word is at most $2^{m(b_j+c_j-H(G_j|U)+o(1))}$ for block length $m$ and vanishing covering slack. This bound uses independence of the current codebook from the intended indices. Analyze the ideal exchange and union bound the first error.

Start and end with fixed previous and final fresh common indices, respectively. Decode backwards, knowing the current fresh common pair and simulated sensing indices. With the correct previous pair, wrong private subsets give exactly the conditional packing inequalities in Claim 1. For a wrong previous pair the entire candidate cloud and its selected satellites are independent of the true output given the state sequence, with marginal i.i.d. input law $P_{X_1X_2}$. Joint typicality thus costs exponent $I(X_1,X_2;Y|S)$ against at most $2^{m\sum_j(b_j+p_j)}$ candidates. These tests use the ideal indices, so no conditioning on successful future decoding is required. Averaging gives deterministic codes. For fixed turn count first take long blocks, then many blocks, ignoring the last turn-count worth of state blocks. To obtain strict slack scale positive message rates down and skip a vanishing fraction of source samples before taking limits. Bounded loss handles skips and errors. Zero loads require no packing or collision test.

**2. The AND boundary.** Full cribbing forces $p_j=0$. Fair independent inputs give both entropy budgets 1 and the total cut 1. Ma and Ishwar [2, §V-A, (6)] achieve limiting sum cost $1+(\log_2 e)/4$ for the fair AND problem. Their alternating auxiliaries are protocols as above since the posterior stays product, so conditional and unconditional directional information agree. Mixing with swapped speakers equalizes the costs. Each is at most one, yielding the asserted rates in closure.

Here is a quantitative converse allowing vanishing expected distortion. At a protocol prefix write $p,q$ for the two posterior probabilities of one. They are independent Bernoulli parameters by the same rectangle argument. Each turn changes only one parameter, preserving its conditional mean. With binary entropy $h$, the rate reduction from [2] is
$$
F(p,q)=(1-q)h(p)-q\log_2 p-q(1-p)\log_2 e\quad(p\ge q),
$$
extended symmetrically and continuously. It equals $C_*$ at the initial point. For fixed $0<q<1$ it is affine below $q$, joins with matching derivative, and above $q$ has
$$
-F_{pp}=\frac{p-q}{p^2(1-p)\ln 2}.
$$
Consequently the tangent loss on moving $p$ to $p'$ is at least $[(p'-\max(p,q))_+]^3/(6\ln 2)$ by integrating curvature from $\max(p,q)$ to $p'$ when positive. This also holds at $q=0$ by the entropy formula. At $q=1$ the bound is zero, and a moving coordinate already at an endpoint stays there. Summing conditional Jensen losses and using the power mean inequality pathwise gives, for final parameters $P,Q$,
$$
C_*-\mathbb E F(P,Q)\ge
\frac{\mathbb E[(\max(P,Q)-1/2)_+^3]}{6t^2\ln 2}.
$$
The sum rate is at most $2-c_1-c_2=\mathbb E[h(P)+h(Q)]$. The two best losses are $P\min(Q,1-Q)$ and $Q\min(P,1-P)$. Along vanishing distortion any weak subsequential limit on the compact square therefore lies on the axes and $(1,1)$, where $F=h(P)+h(Q)$. The mass at $(1,1)$ is $1/4$ since $\mathbb E[PQ]=1/4$. Continuity now gives the stated gap, or just the nonnegative Jensen loss for unbounded $t$. This argument supplies an explicit constant for this prior, in the spirit of [4].

**3. Transferring the obstruction.** In [1] set both sensing targets to the full state and include the state in the receiver output. In (9) on the strategy channel write $F_0=(U,U_1,U_2)$, $K_j$ for the input tree, $V_j=V_{j,c}$, $A=A_1^k$, $B=A_2^k$, and $T$ for both transmitted words. Given $F_0$ the trees are independent, and all these initial choices are independent of $(A,B)$. Given $(B,K_2)$ the second echo block and $T$ determine each other. Regard $F_0$ as public, draw trees privately, exchange the $2k$ input bits in order, then send $V_1,V_2$ from their prescribed local kernels. This simulates the estimators of (7) with $2k+2$ turns.

Put $E=(B,K_2)$. In (10a) the first positive term is $I(U_1;T|E,U,U_2)$ and the common compression debit is
$$
I(V_1;A,K_1|F_0,E,T).
$$
The first branch of the minimum is at most
$$
H(T|F_0,E,A)+I(K_1;V_1|F_0,E,A,T).
$$
Indeed drop the nonnegative private debit, give the decoder $(A,B,T)$ in addition to $K_2$, and use independence of $K_1$ from $(A,B,K_2)$ given $F_0$. The receiver output is then determined and both second-user descriptions are generated locally from known variables with independent coins. The last term cancels in the common debit. Thus
$$
kR_1\le H(T|E,U,U_2)-I(A;T,V_1|F_0,E)
\le k-I(A;T,V_1,V_2|F_0).
$$
Here only the first word is unknown given $E$, and $E$ is independent of $A$ given $F_0$ and suffices with $(F_0,T)$ to simulate $V_2$. Exchange users for the other bound. The public coordinate simulation of Claim 1 gives $R_j+c_j\le1$ with at most $2k+2$ turns. Public mixing handles convexification and Claim 2 handles closure.

For $k=1$ the two input bits precede either observation. Given $F_0,T$, $V_1$ depends only on the first state bit. When the second bit is one the second estimator must recover the first, so by independence its optimal first-bit error from $(F_0,T,V_1)$ is at most $2D_2$. Binary Fano forces $R_1\to0$, and likewise $R_2$. The origin uses constant $U$, $U_j=X_j$ independent fair and $V_j=A_j$, private descriptions constant in (9)–(12). In [1, (17)–(23)] take constant auxiliaries and fair independent inputs. The echoes jointly reveal both states and inputs, each sensing information budget is 2 bits for target $S$, dependence balance holds with equality, and the receiver sum cut is 1.

Finally [1, Thm. 1] gives achievability on the memoryless strategy channel, implemented by executing its trees. Time sharing preserves achievability. Conversely any length-$k$ operational code induces independent random trees from its messages. With constant auxiliaries and descriptions [1] contains the ordinary independent-input MAC pentagon for these trees. Fano puts the code rates within vanishing slack of it as error vanishes, since the channel depends on messages only through trees. Given one's tree, residual message randomness is independent of states and echoes, so a best tree-and-echo estimator loses nothing. This proves the union assertion.

## Verification

First attempt, no prior file in this directory. The problem is open with `lean_status: pending`, so there is no frozen statement to compare or verify. I checked the written model, including receiver CSI, strict delay, end-of-block estimates and the closure at zero distortion. The AND loss is a permissible pseudometric on state pairs. I rechecked the cancellation with private descriptions present and the limiting posterior argument. No numerical evidence or formal verification is used.

## Dead ends

Conditioning on a general joint echo history need not preserve independence. Even a noiseless XOR of two fair inputs makes them dependent given the echo. Moreover, if state observations include noise unknown to the receiver, it cannot generally simulate the sensing indices for backward decoding. The finite-length separation rules out the specified strategy extension of [1] and bounded interactive protocols in Claim 1. It does not exclude unrelated finite auxiliary formulas. The general computable characterization and Gaussian target remain open.

## References

- [1] Liu, Li, Liu, Ong and Yener, [Fundamental Limits of Multiple-Access Integrated Sensing and Communication Systems](https://arxiv.org/pdf/2205.05328v4), June 2025 author version, [journal record](https://doi.org/10.1109/TIT.2025.3553111). Checked Theorems 1–3 and the equations cited above. The finite-strategy extension is defined here.
- [2] Ma and Ishwar, [The Infinite-message Limit of Two-terminal Interactive Source Coding](https://arxiv.org/pdf/0908.3512v4), §§V-A, VII, especially (6), (10).
- [3] Permuter and Asnani, [Multiple Access Channel with Partial and Controlled Cribbing Encoders](https://arxiv.org/pdf/1103.4007), Theorem 1, (7), strictly causal case.
- [4] Braverman, Garg, Pankratov and Weinstein, [From Information to Exact Communication](https://eccc.weizmann.ac.il/report/2012/171/), abstract on the inverse-square round penalty for AND. Also checked the MAC block exchange in [Ahmadipour and Wigger](https://perso.telecom-paristech.fr/wigger/Mehrasa-JSAIT.pdf), (15).
- Related repository leads were `mac-with-feedback/2026-12-03-codex-attack-mac-feedback.md` and `mac-with-feedback/2026-12-05-sol-lean-prover.md` on finite horizons, and `two-way-lossy-source-coding-computability/2026-12-06-gemini-4-neon-round-convergence-rate.md` and `2026-12-08-claude-opus-5-5-three-messages-beat-two.md` on AND versus source reproduction. Web searches included “ISAC MAC capacity distortion collaborative sensing 2026”, “cribbing integrated sensing and communication”, “interactive MAC joint compression capacity distortion”, and “AND information complexity bounded rounds”. I found no matching ISAC separation in the sources checked. Priority is unverified.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
