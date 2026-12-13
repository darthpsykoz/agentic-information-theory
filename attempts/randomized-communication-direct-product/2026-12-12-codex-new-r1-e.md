---
problem: randomized-communication-direct-product
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I derive a variational formula for the optimal worst-case success exponent at every communication rate, with a converse valid at every block length. It reduces the conjecture to a uniform single-copy inequality for arbitrary finite sequences of auxiliary variables. I cannot prove that inequality for all total functions.

## Approach

Suruga identifies the threshold for each fixed problem. His exponent can depend on the problem, and the continuity step in Lemma 5.1 charges for input length. I keep the two conditional information costs of each message separately. Resampling the public seed conditional on success **at each input** preserves the independent input law. In the other direction, a random ordering and hashing of conditional type classes implements even auxiliary laws that violate protocol locality, paying in success probability.

## Claims

Use binary logs and nonempty finite alphabets. Write $p_k(C)$ for optimal minimum success with $C$ bits. Allow either Bob alone to output or both players to output locally, requiring both correct for success. Write $R=R_{1/3}(f)$ in the same convention.

For $(X,Y)\sim\mu$, take **any** finite sequence $V=(V_1,\ldots,V_m)$ of finite variables jointly distributed with the pair, including the empty sequence. Put $F=f(X,Y)$ and
$$
a_t=I(X;V_t\mid Y,V_{<t}),\qquad b_t=I(Y;V_t\mid X,V_{<t}).
$$
Let $h=H(F\mid Y,V)$ for Bob alone, or the maximum of this and $H(F\mid X,V)$ for both. Define
$$
L=h+\sum_t\min(a_t,b_t),\qquad U=h+\sum_t\max(a_t,b_t).
$$

1. **[proved]** For every $r\ge0$,
   $$
   E_f(r):=\sup_\mu\inf_{V\mid X,Y}\max\{L,U-r\}
   =\lim_{k\to\infty}-k^{-1}\log p_k(\lfloor kr\rfloor).
   $$
   Each term before taking the limit is at least $E_f(r)$.
2. **[proved]** The stated conjecture is equivalent to the existence of absolute $\delta,\alpha>0$ such that for all total Boolean $f$,
   $$
   \sup_\mu\inf_{V\mid X,Y:\ L\le\delta} U\ \ge\ \alpha R.
   $$
   The conjecture with transcript-announced outputs is equivalent as well.

## Details

**1. Converse.** Fix a protocol of minimum success $p>0$. Use a finite public seed $S$ selecting a deterministic tree (make private coins public and group identical trees). Draw $k$ pairs independently from $\mu$, then draw $S$ from its original law conditioned on success for this input. Under the resulting law,
$$
I(S;X^k,Y^k)\le \mathbb E D(P_{S\mid X^k,Y^k}\Vert P_S^{\rm original})
\le \log(1/p).
$$
Represent the transcript by scheduled bits, inserting constant dummy bits to alternate speakers and pad terminated paths. For example use $C$ pairs of slots with just one active speaker per pair before termination, determined by seed and history.

Choose $J$ independently uniform on $[k]$. Use the pair at $J$ and auxiliaries starting with $(J,X_{<J},Y_{>J})$, then $S$, then the scheduled bits. The first auxiliary costs zero by independence. For an accounting step only, append the whole output vector $O=F^k$ as a message from an output party. This is deterministic given that party's full input, seed and transcript under the changed law.

Write $W=(S,\text{scheduled bits},O)$, $D_i=(X_{\le i},Y_{>i})$ for $0\le i\le k$, and $B_i=(X_{\le i},Y_{\ge i})$ for $1\le i\le k$. For a component $M$ of $W$ with preceding components $P$, its two costs satisfy
$$
k(a,b)=\sum_{i=1}^k
\left(H(M\mid D_{i-1},P)-H(M\mid B_i,P),\
H(M\mid D_i,P)-H(M\mid B_i,P)\right).
$$
Thus $k(a-b)=H(M\mid Y^k,P)-H(M\mid X^k,P)$. For an Alice bit $a\ge b$, and for a Bob bit $b\ge a$. Summing $k|a-b|$ over scheduled bits gives at most $C$ since only active slots contribute, each at most one bit conditional on the history.

Charge $b$ for Alice messages and $a$ for Bob messages, assigning the seed to whichever sender charges **more**. In the preceding sum each sender retains all interior $D_i$ terms and one boundary term. The latter vanishes by determinism except for the seed, where it is at most $H(S)$. Hence $k$ times the total charge is at most
$$
H(S)+\sum_{i=1}^{k-1}H(W\mid D_i)-\sum_{i=1}^k H(W\mid B_i)
\le H(S)-H(W\mid X^k,Y^k)=I(S;X^k,Y^k).
$$
Indeed, joining the $B_i$ from left to right, each new set intersects the preceding union in $D_{i-1}$ for $i>1$. Entropy submodularity with $W$ included gives the inequality after subtracting the input-only identity. The latter is exact because each independent pair occurs together in its own $B_i$, with the extra single-coordinate entropies canceled by the separators.

For Bob's appended message the charge $I(X_J;O\mid Y_J,V)$ dominates $H(F_J\mid Y_J,V)$ since $O_J=F_J$ and $J$ is in $V$. For both outputs repeat the same argument appending Alice's vector instead. All earlier charges are unchanged, so their sum plus $h$ is at most $k^{-1}\log(1/p)$. This covers $L$, and adding $C/k$ covers $U$ by the scheduled-bit bound. Take the infimum and supremum as stated.

**1. Achievability.** First suppose the exact joint empirical distribution of the inputs is known and extend it to a joint type on $(X,Y,V)$. Evaluate all costs under this type. For message $t$ let the sender be Alice if $a_t\ge b_t$, Bob otherwise. Allocate real rates $0\le r_t\le |a_t-b_t|$ totaling $\min(r,\sum_t |a_t-b_t|)$, using $\ell_t=\lfloor kr_t\rfloor$ bits. The schedule is fixed even if the players' local histories diverge.

Suppose the players agree so far and the sequences have the prescribed joint type through $t-1$. For Alice sending, let $A$ be the candidate length-$k$ message strings of the required marginal type with her input and history, $B$ the corresponding set for Bob, and $G\subseteq A\cap B$ the strings giving the full prescribed joint type through $t$. Use a fresh public uniform ordering of all strings and independent uniform $\ell_t$-bit colors. Alice sends the color of the first string in $A$. Bob takes the first in $B$ of that color. Use arbitrary defaults on failures.

For each $g\in G$ it suffices that $g$ come first in $A$ union the elements of $B$ of its color. These events are disjoint. Averaging the reciprocal of the union size by Jensen gives probability of a good common choice at least
$$
\frac{|G|}{|A|+2^{-\ell_t}|B|}.
$$
Writing $Z=V_{<t}$, the normalized log sizes of $A,B,G$ are respectively $H(V_t\mid X,Z),H(V_t\mid Y,Z),H(V_t\mid X,Y,Z)$ up to $O(\log(k+1)/k)$ for fixed alphabets. This follows by multiplying multinomial coefficients over conditioning cells and using $\log n!=n\log n-n\log e+O(\log(n+1))$. Thus the negative normalized log probability is at most $\max(b_t,a_t-r_t)+o(1)$, with roles reversed for Bob. The two cases give $\max(a_t,b_t)-r_t+o(1)$.

Finally Bob can guess uniformly from the conditional type class of $F$ given his input and history. For both players, use one fresh public ordering of output strings and take each side's first compatible string. The true string comes first in the union with probability at least the reciprocal of the sum of the two class sizes. This costs at most $h+o(1)$ in exponent. Multiplying the conditional guarantees gives exponent at most $U-\sum r_t+o(1)=\max(L,U-r)+o(1)$.

To make this uniform, fix $\eta>0$. At each input law choose a finite conditional kernel within $\eta$ of its infimum, extending it arbitrarily on null pairs. For this fixed kernel the objective is continuous in the input law, so it is at most $E_f(r)+2\eta$ on a neighborhood. Compactness gives a finite list covering the simplex. Guess the joint input type uniformly by public coins, costing at most $|\mathcal X||\mathcal Y|\log(k+1)/k$ in exponent. For each guess choose a covering kernel and round its counts within each input cell to integers preserving the cell total (round down then distribute the remainder). Joint probabilities change by $O(1/k)$ per entry. Continuity and all type estimates are uniform over the finite list. Conditional on guessing right the construction applies to every arrangement of that type. Total bits never exceed $\lfloor kr\rfloor$. Let $k$ grow and then $\eta$ decrease to zero.

**2. Equivalence.** Ignore $R=0$, where the lower bounds are vacuous. If the conjecture holds, take $r=c'R/2$. Claim 1 gives $E_f(r)\ge c$. Choose a law whose infimum exceeds $c/2$. Every $V$ with $L\le c/4$ then has $U>r+c/2$, proving necessity. Conversely, under Claim 2's inequality choose a law whose constrained infimum exceeds $3\alpha R/4$. At $r=\alpha R/2$ this gives $E_f(r)\ge\min(\delta,\alpha/4)$ since $R\ge1$. Use half this exponent in the conjecture to avoid equality at the success threshold.

For the convention comparison use both local outputs. Announcing costs at most one extra bit per instance, and for nonconstant functions both single-copy complexities are positive and within a factor two. A direct product lower bound for announced outputs thus transfers to both local outputs for sufficiently large $R$, and the reverse transfer is immediate. For bounded positive $R$, fix one player's input so the other input can vary the answer (some row or column is nonconstant). For the fixed player to be correct on one representative per output vector, each deterministic tree covers at most $2^C$ of $2^k$ representatives. Thus $p_k(C)\le2^{C-k}$, covering the bounded range. The same comparison works for Bob alone when $f$ depends on Alice. Otherwise Bob's complexity is zero and the announced version has the elementary counting bound for nonconstant $f$.

## Verification

First attempt, no prior filenames in this directory. The problem was open with `lean_status: pending` and no paired frozen statement. I checked the written worst-case public-coin question only. No formal or independent verification. I rechecked the seed boundary, $k=1$ (empty separator sum), zero-bit colors, null cells and integer budgets. For $f(x,y)=x$ on bits with Bob output, counting gives exponent $(1-r)_+$, attained by sending a prefix and guessing the rest. The formula agrees by taking uniform independent inputs for the lower bound ($U\ge h+I(X;V\mid Y)=1$) and $V=X$ for the upper bound.

## Dead ends

I tried to round the auxiliary law directly to a low-cost single-copy protocol. Sampling each message from the more informative side's local conditional costs exactly $\sum_t\min(a_t,b_t)$ in forward KL by the chain rule. This controls error by total variation, but transferring internal information by entropy continuity incurs a term proportional to input length. Even for a constant function a protocol revealing a uniform $n$-bit input with probability $\epsilon$ has information $\epsilon n$ and is within $\epsilon$ in total variation of one never revealing it. This only obstructs that continuity argument. The planted lift below also gives no worst-case counterexample because off the planted support different valid leaves can encode different bits. The missing step is the uniform comparison in Claim 2.

## References

- Related files consulted include `attempts/randomized-communication-direct-sum/2026-12-12-codex-new-r1-g.md` (global error and opposite input orders) and `attempts/interactive-info-complexity-compression/2026-12-12-codex-scheduled.md` (distributional planted lift).
- Daiki Suruga, [The Exact Communication Threshold for Parallel Repetition](https://arxiv.org/pdf/2611.01339), v1, §§1, 4–5, especially Theorem 1.1, Construction 5.1 and (37)–(40). The mixed prefixes and neighboring-message cancellation come from this proof. The result here targets the entire worst-case exponent curve beyond the fixed-problem threshold.
- Shun Watanabe, [Tight Exponential Strong Converses for Lossy Source Coding with Side-Information and Distributed Function Computation](https://arxiv.org/pdf/2504.16380), v1, introduction, Theorem 1 and Corollary 1, (6). The one-way i.i.d. formula contains the analogous conditional information penalty and positive part. Here interaction is unrestricted and exact input types handle worst-case success.
- Also checked the [Sherstov abstract](https://arxiv.org/abs/2611.30432) on bounded-error information XOR and direct sum, and the [Jain–Pereszlényi–Yao abstract](https://arxiv.org/abs/1201.1666) on bounded rounds. Searches included “randomized communication strong direct product total functions”, “parallel repetition information complexity exact threshold”, “strong converse exponent interactive function computation”, and “two-way Kaspi strong converse exponent”. I found no matching unrestricted worst-case exponent formula in the sources checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
