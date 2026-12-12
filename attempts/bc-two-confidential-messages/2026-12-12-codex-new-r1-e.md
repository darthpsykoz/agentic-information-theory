---
problem: bc-two-confidential-messages
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I prove that a class extending semi-deterministic channels adds its secrecy region exactly to that of **any** parallel partner. A product of two oppositely oriented erased Blackwell channels then gives a strict counterexample to tightness of the Liu–Marić–Spasojević–Yates (LMSY) **outer** bound. Their inner bound is exact on this example and remains unresolved in general.

## Approach

I tried to factor the two LMSY rates simultaneously over arbitrary products. Both rates admit the same conditional mutual information penalty. A chain rule places the entire penalty on one factor, leaving a relaxed pair on the other. A deterministic statistic and a less-noisy comparison suffice to realize that relaxed pair.

## Claims

1. **[proved]** Write $W:X\to(Y,Z)$ and suppose $S=f(X)=g(Y)$ almost surely for every input. On each fiber $f^{-1}(s)$ assume $Z$ is less noisy than $Y$, i.e. $I(A;Y)\le I(A;Z)$ for every $A-X-(Y,Z)$ supported there. Then $\mathcal C(W)$ is the convex hull of the nonnegative rectangles
   $$
   R_1\le H(S|Z,V),\qquad R_2\le I(V;Z)-I(V;Y),
   \qquad V-X-(Y,Z),\quad |V|\le|\mathcal X|+2.
   $$
   Moreover $\mathcal C(W\times K)=\mathcal C(W)+\mathcal C(K)$ (Minkowski sum) for every finite DM-BC $K$. The same additivity holds for the closed LMSY inner regions. Either orientation is allowed independently for each such factor.
2. **[proved]** For every $0<p<1$, take $X=(S,T)\in\{00,01,10\}$, $Y=S$ and $Z$ equal to $T$ with probability $p$ and an erasure otherwise, independently of the input. On the product with its receiver reversal, LMSY (12) strictly overestimates sum capacity, as does Goldfeld–Kramer–Permuter (27) at zero leakages and zero common rate.
3. **[proved]** For any channel and any $S=f(X)$, let $\delta=\max_{P_X}H(S|Y)$ and let $\epsilon$ be the largest fiber supremum of $I(A;Y)-I(A;Z)$ in Claim 1. Each capacity pair is within downward losses of at most $(\delta+\epsilon,\delta)$ of an LMSY pair using $S$ as first auxiliary, allowing time sharing and dropping either auxiliary.

## Details

**Proof of 1.** Use bits. For finite $(U,V)-X-(Y,Z)$ write
$$
F_W=(I(U;Y|V)-I(U;Z|V),\ I(V;Z)-I(V;Y)),\qquad
r_W=F_W-(1,1)I(U;V|Y).
$$
The chain rule gives exactly LMSY (14), e.g. $r_1=I(U;Y)-I(U;V,Z)$. Let $L(W)$ be the closed convex downward hull in the nonnegative quadrant of the coordinatewise positive parts of $r_W$. Clipping a negative first rate is legitimate since replacing $U$ by a constant gives $(0,F_2)$, and symmetrically for the second. Thus this is precisely the closed time-shared inner region (time sharing can be copied into both auxiliaries).

For arbitrary factors $W,K$ with outputs $(Y,Z),(Y',Z')$ and arbitrary correlated inputs and auxiliaries, there is an exact vector identity
$$
r_{W\times K}=F_W\mid Z' + r_K\mid Y,
$$
where the bar conditions every information term and averages. Indeed insert the intermediate observation $(Y,Z')$ between $(Z,Z')$ and $(Y,Y')$ in both differences of $F$, then subtract $(1,1)I(U;V|Y,Y')$. Product noise ensures that conditioning on the other factor's output preserves each local channel law.

On $W$, adjoining $S$ to $U$ increases the first difference by $I(S;Y|U,V)-I(S;Z|U,V)=H(S|Z,U,V)\ge0$. Hence
$$
F_1\le H(S|Z,V)+I(U;Y|S,V)-I(U;Z|S,V)\le H(S|Z,V).
$$
The last step applies the fiber hypothesis separately at each $(s,v)$. Replacing $U$ by $S$ attains the displayed rectangle corner in $r_W$ since $I(S;V|Y)=0$. If $F_2<0$, taking $V$ constant cannot decrease the first bound. Preserving $P_X$ and the averages of $H(S|Z,V=v)$ and $H(Y|V=v)-H(Z|V=v)$ takes at most $|\mathcal X|+2$ points by Carathéodory. The resulting union is compact, and three time shares suffice.

Thus $L(W)$ equals the stated hull. The identity, applied at each conditioning value and then averaged, gives $L(W\times K)\subseteq L(W)+L(K)$ by downward closure. Independent auxiliary pairs give the reverse inclusion. For operational capacity use
$$
\mathcal C(B)=\overline{\bigcup_{n\ge1} n^{-1}L(B^n)}.
$$
Indeed LMSY on super-symbols gives achievability. Conversely set $(U,V)=(M_1,M_2)$ in the block expression. Fano and weak leakage give $r_1\ge nR_1-o(n)$ since $I(M_1;Z^n,M_2)\le I(M_1;Z^n)+H(M_2|Z^n)$, and likewise for $r_2$. This uses precisely the given union-error criterion (equivalent to vanishing marginal errors). Removing the $n$ copies of $W$ one at a time gives $L((W\times K)^n)=nL(W)+L(K^n)$. Taking closures proves the assertion, including $\mathcal C(W)=L(W)$ by taking a trivial partner. Swapping both receivers and auxiliaries gives the other orientation.

For example, the hypothesis allows a noisy $Y=(S,\mathrm{BEC}_{1/2}(T))$ and $Z=\mathrm{BEC}_{1/4}(T)$ on two input bits (subscripts are erasure probabilities). On each fiber degradation gives the comparison, while varying either bit alone witnesses opposite preferences.

**Proof of 2.** For the given factor put
$$
b=H(S|Z)+pI(V;T)-I(V;S),\quad d=I(S;V|Z),\quad
B=\max b,\quad C=\max(b-d)
$$
over $P_{V,S,T}$ on the allowed inputs. Both maxima exist by the same support argument. Claim 1 gives component sum capacity $C$ (negative second coordinates are dominated by constant $V$), hence product sum capacity $2C$.

Take a maximizer for $B$ and an independent primed copy on the reversed factor. Use constant cloud and auxiliaries $(S,V')$ and $(V,S')$. On the first factor the two unconditional advantages are $a=H(S|Z)$ and $c=pI(V;T)-I(V;S)$. Conditioning each on the opposite auxiliary changes them to $a-d$ and $c+d$ by the chain rule. On the reversed copy they swap. Thus each user's two LMSY (12) bounds both equal $a+c=B$. The additional individual and sum constraints in (27) follow by dropping nonnegative leakage terms from the corresponding individual inequalities and adding one conditional and one unconditional inequality.

It remains to show $C<B$. Take independent fair $S$ and Bernoulli$(q)$ variable $V$, $T=(1-S)V$, $q=1/4$. Then $b=1+p[h_2(q)/2-q]>1$ since $h_2(1/4)>1/2$. Equality $C=B$ would require a maximizer with $d=0$. But
$$
d=(1-p)I(S;V)+pI(S;V|T).
$$
If $S$ is constant then $b\le p$. Otherwise $V$ is independent of $S$ and conditionally independent of $S$ given $T$. Since $S=1$ forces $T=0$, we have $P_{V|T=0}=P_{V|S=1,T=0}=P_V$. Binary $T$ forces independence of $V,T$ even if $T$ is constant. Thus $b\le1$, a contradiction.

**Proof of 3.** Without recoverability, expanding with $S$ gives
$$
F_1=I(U;S|Z,V)-I(U;S|Y,V)+I(U;Y|S,V)-I(U;Z|S,V)
\le H(S|Z,V)+\epsilon.
$$
The LMSY pair with $(S,V)$ is $(H(S|Z,V)-H(S|Y),F_2-I(V;S|Y))$. This gives the losses pointwise, with clipping as above. Iterating the product identity down to the trivial channel writes any block pair as a sum of averaged $F$ pairs. Divide by blocklength and take closure. Compactness follows as before, preserving also the average $H(S|Y,V=v)$ (one extra support point). The fiber suprema are finite-dimensional by preserving the input law and the average conditional output entropy difference given $A$.

## Verification

First attempt, no prior filename. The problem is open with `lean_status: pending` and no paired frozen statement. I checked the mathematical formulation only. I rechecked the product identity with correlated inputs, the axis cases, and the strictness argument (both erasure outcomes must have positive probability). No numerical evidence or formal verification is used.

## Dead ends

For unrestricted $W$ the split leaves $F_W$ instead of $r_W$. On the receiver reversal of the erased example, $F$ at auxiliaries $(V,S)$ equals $(c+d,a)$. Its sum can therefore reach at least $B>C$. This defeats a universal replacement of the relaxed factor by its own capacity region. It gives no violating block inner point since the other factor must still pay the joint penalty.

## References

- Liu, Marić, Spasojević and Yates, [arXiv text](https://arxiv.org/pdf/cs/0702099), Theorems 3–4, (11)–(14) and Example 1.
- Goldfeld, Kramer and Permuter, [arXiv v3](https://arxiv.org/pdf/1504.06136v3), Theorems 3–4, (27), (29) and Corollary 7. Their semi-deterministic case takes $S=Y$.
- Geng, Gohari, Nair and Yu, [product broadcast channels](https://arxiv.org/pdf/1105.5438), Theorem 1 and Claims 2–3. Their reverse-product separation concerns ordinary private messages and inspired the test here.
- Belzig, Ghosal, Salek and Smith, [September 2026 preprint](https://arxiv.org/pdf/2609.26750), abstract, introduction and deterministic classical discussion, for the related regularized and conditional strong-secrecy setting.
- I searched for “mutually confidential messages” with “capacity” and “2026”, “reversely semi-deterministic” with “secrecy”, and “additivity” with “broadcast channel with confidential messages”. I found no corresponding arbitrary-partner result or separation in the sources checked. No priority claim. The related repository file `attempts/broadcast-channel/2026-12-12-claude-opus-5-5-corner-dual.md` concerns one leakage at an ordinary capacity corner.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
