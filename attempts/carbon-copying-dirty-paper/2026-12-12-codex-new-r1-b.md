---
problem: carbon-copying-dirty-paper
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For equal state variances and equal noise variances, a converse matches the Khisti–Erez–Lapidoth–Wornell (KELW) achievable rate at every power. The key is to reveal the state average and bound the two output entropies together so that the input correlations cancel. I also obtain exact regions with unequal state powers or unequal noises. The general five-parameter problem remains open.

## Approach

Write $N_k=\sigma_k^2$ and use bits. First try to meet the weaker receiver's state-revealed bound with one Costa auxiliary. When that fails, switch to the sum of the two Fano inequalities. Reveal enough state information to leave opposite residuals, then couple the noises to optimize a lower bound on the joint conditional entropy.

## Claims

1. **[proved]** Suppose $N_1=N_2=N$. Put $T=P+N$, $d=(Q_1+Q_2)/4$, $b=Q_1Q_2/(Q_1+Q_2)$ and define
   $$
   F(q)=
   \begin{cases}
   \tfrac12\log_2((T+q)/(N+q)),&0\le q\le N,\\
   \tfrac12\log_2((T+q)/(2\sqrt{Nq})),&N<q<T,\\
   \tfrac14\log_2(T/N),&q\ge T.
   \end{cases}
   $$
   Then $F(d)\le C_0\le F(b)$. In particular $C_0=F(Q/2)$ for $Q_1=Q_2=Q$, and $C_0=\tfrac14\log_2(T/N)$ whenever $b\ge T$.
2. **[proved]** Label receivers so $N_1\ge N_2$. If
   $$(P+N_1+Q_1)(P+N_2+Q_2)\le (P+N_1)^2,$$
   then $C_0=\tfrac12\log_2(1+P/N_1)$.

## Details

**1. Converse.** Let $A=(S_1+S_2)/2$ and $D=(S_1-S_2)/2$. Gaussian regression gives
$$
D=\frac{Q_1-Q_2}{Q_1+Q_2}A+B,\qquad B\perp A,\quad \operatorname{Var} B=b.
$$
Realize $B=B_0+L$ with independent Gaussian parts of variances $q=\min(b,T)$ and $b-q$, independent of $A$. This preserves the original state law. Give $G=(A^n,L^n)$ to both decoders, keeping the original encoder. After subtracting known shifts the outputs are
$$
V_1=X^n+B_0^n+Z_1^n,\qquad V_2=X^n-B_0^n+Z_2^n.
$$
We may change the noise coupling since each decoder's error depends only on its marginal and the union bound controls joint failure. Use $Z_1=Z_c+Z_e$, $Z_2=Z_c-Z_e$ with independent white Gaussian components independent of all message and state variables, of variances
$$
e=(N-q)^+/2,\qquad c=N-e
$$
for $Z_e,Z_c$ respectively. Zero variance means a constant.

Since $G$ is independent of the message $M$, Fano and subadditivity give
$$
2n(R-o(1))\le h(V_1|G)+h(V_2|G)-h(V_1,V_2|M,G).
$$
The sum of the two expected squared norms is at most $2n(T+q)$, even if $X^n$ depends arbitrarily on the entire state pair. Drop conditioning, apply Gaussian maximum entropy with the trace bound, and average the two logarithms to bound the positive terms by $n\log_2(2\pi\mathrm e(T+q))$.

For the negative term take the half-sum $H=X^n+Z_c^n$ and half-difference $J=B_0^n+Z_e^n$. The inverse transformation has absolute determinant $2^n$. Since $J$ is independent of $(M,G)$,
$$
\begin{aligned}
h(V_1,V_2|M,G)
&=n+h(J)+h(H|J,M,G)\\
&\ge n+h(J)+h(Z_c^n)\\
&=n\log_2(2\pi\mathrm e\,2\sqrt{c(q+e)}).
\end{aligned}
$$
The inequality further conditions on $X^n$, with $Z_c^n$ still independent of everything conditioned upon. Thus the denominator in the rate bound is $2\sqrt{c(q+e)}$, equal to $N+q$ below $N$ and $2\sqrt{Nq}$ above. Substitution of $q=\min(b,T)$ gives $F(b)$.

**1. Achievability.** KELW Theorem 4 gives the symmetric construction. Here is the extension allowing $A,D$ to be correlated. For $0\le t\le P$, take independent Gaussian $X_a,X_t$ of powers $P-t,t$, independent of $S=(A,D)$, and send $X=X_a+X_t$. In two equal halves send fresh common parts and repeat the same remaining part, targeting receiver $j=1,2$ in its respective half. Use
$$
U=X_a+\alpha A,\quad \alpha=\frac{P-t}{T+d},\qquad
W_j=X_t+\beta(S_j-\alpha A),\quad \beta=\frac{t}{N+t}.
$$
Both decode the $U$ codeword, then receiver $j$ decodes $W_j$ in its half. The common layer supports
$$
\min_k I(U;Y_k)-I(U;S)\ge \tfrac12\log_2\frac{T+d}{N+t+d}.
$$
Indeed $h(U|S)=h(X_a)$ and $h(U|Y_k)\le h(U-\alpha Y_k)$, whose residual variance is $(1-\alpha)^2(P-t)+\alpha^2(t+d+N)$. For the repeated layer,
$$
I(W_j;Y_j|U)-I(W_j;S|U)\ge\tfrac12\log_2(1+t/N),
$$
using $h(W_j|U,S)=h(X_t)$ and subtracting $\beta(Y_j-U)$ to leave $(1-\beta)X_t-\beta Z_j$.

In each half bin i.i.d. $U$ words with excess rate just above $I(U;S)$. For each word pre-generate bins of conditionally independent $W_j$ words given $U$ with excess rate just above $I(W_j;S|U)$. In each layer choose the first word jointly typical with the state and preceding layer, testing empirical second moments. For typical previous variables the target conditional Gaussian draw passes with probability tending to one, by concentration of the independent Gaussian innovations. On this set the log likelihood ratio of target to codebook law per symbol is within arbitrarily small tolerance of the corresponding excess-rate threshold, by the Gaussian density formula. Thus covering succeeds, and adding independent noise preserves typicality.

For packing, the same density comparison with output replacing state bounds a wrong word's typicality probability by $2^{-m(I-\epsilon)}$ at half-length $m$, with $I=I(U;Y_k)$ or $I(W_j;Y_j|U)$. Even earlier words in the selected bin cost at most a factor two. Given the state, selected indices and words, these earlier words are conditioned only on failed covering. This event has probability at least half per word for large $m$ since both active covering informations are positive. Hence total rates below the respective output informations suffice. Use separate codebooks across halves and a union bound, then fix a good code. Use power slack, check empirical power at encoding and send zero on failure, then take limits. Omit zero-power layers. The resulting rate is at least
$$
\tfrac12\log_2\frac{T+d}{N+t+d}+\tfrac14\log_2(1+t/N).
$$
Taking $t=\min(P,(d-N)^+)$ gives $F(d)$.

**2.** Revealing both states to receiver 1 gives the AWGN upper bound by Fano and Gaussian maximum entropy. For achievability use the common bin alone with $X\sim\mathcal N(0,P)$ independent of $S$, $a=P/(P+N_1)$ and $U=X+aS_1$. Gaussian conditioning gives
$$
\operatorname{Var}(U|Y_1)=\frac{PN_1}{P+N_1},\qquad
\operatorname{Var}(U|Y_2)=P+a^2Q_1-\frac{P^2}{P+N_2+Q_2}.
$$
The second is at most the first precisely under the stated inequality. Since $h(U|S)=h(X)$, the smaller binning rate attains the upper bound in the limit. Continuity from smaller powers suffices even on the boundary.

## Verification

The problem was open with no earlier attempt files. `lean_status: pending` and no paired Lean statement found, so this checks the mathematical model only. No formal or independent verification.

I rechecked the converse with a state-dependent input. The cross terms $\pm 2\mathbb E\langle X^n,B_0^n\rangle$ cancel before applying Jensen. At $q=N$ the two denominators are $2N$, and at $q=T$ the middle expression gives $\tfrac14\log_2(T/N)$. Also $d-b=(Q_1-Q_2)^2/[4(Q_1+Q_2)]\ge0$ and $F$ is nonincreasing. At $(P,Q_1,Q_2,N_1,N_2)=(1,1,1,1,1)$ the exact rate is $\tfrac12\log_2(5/3)$ versus $1/2$ from the interference-free cap combined with KELW Theorem 3 or Rini–Shamai Theorem III.1. At $(1,4/3,1,3,1)$ claim 2 holds with equality in its hypothesis.

## Dead ends

The receiver-1 Costa choice fails the second packing constraint for every equal-noise positive-state tuple. Conversely, revealing $A$ when the state powers differ leaks information about $D$, reducing its variance from $d$ to $b$. The gap is real for these bounds whenever $Q_1\ne Q_2$ and $b<T$. With unequal noises the independent sum and difference noise construction forces equal marginal variances, so it cannot directly settle the remaining cases.

## References

- No prior filenames under `attempts/carbon-copying-dirty-paper/`. Repository searches for carbon copying, Khisti and dirty paper found no matching converse. `attempts/dirty-mac-independent-states/2026-12-12-codex-new-r1-b.md` concerns separate encoders.
- [Khisti, Erez, Lapidoth and Wornell, IEEE Trans. Inf. Theory, 2007](https://sia.mit.edu/wp-content/uploads/2015/04/2007-khisti-erez-lapidoth-wornell-it.pdf), published Sec. IV, Theorems 3–6, especially (19b) and the noise coupling in the converse. The symmetric lower bound is theirs.
- [Rini and Shamai, arXiv:1707.02398](https://arxiv.org/pdf/1707.02398), model, Theorem III.1 and (18), including state-power monotonicity. Also checked the [2018 K-user GBC-SKT abstract](https://doi.org/10.1049/iet-com.2017.0300) on approximate capacity.
- [Nair, El Gamal and Chia, author manuscript](https://staff.ie.cuhk.edu.hk/~cnair/pub/papers/manuscripts/GP-compound.pdf), (1), Theorem 1 and Sec. IV-B (switched Gaussian channel). [Piantanida and Shamai](https://arxiv.org/pdf/1004.4917), Sec. IV (scaled single state).
- Web and arXiv searches included “carbon copying onto dirty paper exact capacity Gaussian”, “carbon copy onto dirty paper” with 2025–26, “unequal noises”, “genie”, “hypercontractivity”, and “GBC-SKT unequal state variances”. I found no matching all-power symmetric converse in the sources checked. No priority claim.
