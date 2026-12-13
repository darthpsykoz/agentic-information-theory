---
problem: mismatched-decoding-capacity
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For positive metrics I obtain multi-letter LM tightness for every full-support DMC and every binary-input DMC, including zero transitions in the binary case. Resampling outputs with probability $n^{-1/2}$ controls every feasible LM coupling. I also separate lower approximation from two-sided computation when entries are given by approximation algorithms.

## Approach

Use a uniform input on a reliable code. An LM competitor can depend on the entire output and use rare decoding errors to pay for losses elsewhere. After drawing it, perturb the output slightly toward a channel favoring competitors. Reliability survives, so the expected gain remains small. This forces agreement in almost every coordinate up to proportional metric rows.

## Claims

Use bits, $s_x(y)=\log_2 q(x,y)$ with $q>0$, $S_x=\operatorname{supp}W(\cdot\mid x)$ and $L=\sup_k R_{\rm LM}^{(k)}$. Write $u(x)$ for the class of $x$ modulo constant differences of score rows on the entire output alphabet.

1. **[proved]** $C_q(W)=L=\lim_k R_{\rm LM}^{(k)}$ if there are probability vectors $V_x$ supported on $S_x$, numbers $a_x$ and $c>0$ satisfying
   $$
   \langle V_x,s_z-s_x\rangle\ge a_z-a_x+c\,\mathbf1\{u(z)\ne u(x)\}
   \qquad(x,z\in\mathcal X). \tag{A}
   $$
   Equality also holds if $s_z(y)-s_x(y)\le a_z-a_x$ for all $x,z$ and $y\in S_x$ for some $a$.
2. **[proved]** These tests cover all full-support channels and all binary-input channels. The first also covers channels having a common subset of the row supports on which restriction preserves all distinctions between score rows modulo constants.
3. **[proved]** On the classes in Claim 2, capacity is uniformly lower semicomputable from fast Cauchy names of $W,q$. Even for a fixed positive binary channel there is no uniform upper semicomputation in this model, including under a promise of rational metric entries.

## Details

**Claim 1.** Block LM achievability gives $C_q(W)\ge L$ (Csiszár–Narayan, Proposition 1 and (16)–(17), with distance $-s$ up to a constant). For convergence use $m$ independent copies of a fixed $k$-block input and pad to $n=mk+r$, $0\le r<k$, with fixed letters. In any feasible joint law the padding contributes the true expected score. Averaging the $m$ block marginals gives a feasible $k$-block law. Whole-word mutual information dominates the sum over blocks by input independence and conditional entropy subadditivity. This sum dominates $m$ times the information of the average law by convexity at fixed input. Let $n$ grow and optimize over $k$ and its input law.

Expurgate at most half the messages for maximal error $\epsilon=o(1)$, then retain a largest constant-composition subcode, losing in total at most $1+|\mathcal X|\log_2(n+1)$ bits. Let $X$ be a uniform surviving word, $Y\sim W^n(\cdot\mid X)$ and $s(x,y)=\sum_i s_{x_i}(y_i)$ for words. Draw $Z$ conditionally on $Y$ according to any feasible block LM law. Thus $Z$ is uniform on the same code and
$$
\mathbb E[s(Z,Y)-s(X,Y)]\ge0.
$$
Under the second test in Claim 1 the difference is bounded above by $\sum_i(a_{Z_i}-a_{X_i})=0$. Hence the scores tie almost surely. On decoding success the decoder therefore recovers $Z$, giving $H(Z\mid Y)=o(n)$ by Fano.

For (A) set $t=n^{-1/2}$. Independently at each coordinate, with probability $t$ replace $Y_i$ by a fresh draw from $V_{X_i}$, using randomness independent of $(X,Y,Z)$. Call the result $Y'$. Given $X$ its law is $W_t^n$ for $W_t=(1-t)W+tV$. Put
$$
D=\max_x\sum_{y\in S_x}\frac{(V_x(y)-W(y\mid x))^2}{W(y\mid x)}.
$$
For each sent word the likelihood ratio of $W_t^n$ to $W^n$ has second moment at most $(1+t^2D)^n\le e^D$ under $W^n$, by multiplication. Cauchy–Schwarz bounds each perturbed error by $p=e^{D/2}\sqrt{\epsilon}=o(1)$.

Fix $X=x$. Let $G=\max_{z\text{ in code}}[s(z,Y')-s(x,Y')]$, including $x$ itself. Then $G\ge0$ and $\Pr(G>0\mid x)\le p$. Changing one output changes $G$ by at most $B=4\max_{x,y}|s_x(y)|$. Exposing independent coordinates gives $\operatorname{Var}(G\mid x)\le nB^2$ by summing variances of the martingale increments, each bounded in magnitude by $B$. Thus $(\mathbb E[G\mid x])^2\le p\mathbb E[G^2\mid x]$ implies $\mathbb E G\le B\sqrt{np/(1-p)}$ for $p<1$.

Keep the original competitor fixed during resampling. With $d_H$ denoting Hamming distance and $u$ applied coordinatewise,
$$
\begin{aligned}
\mathbb E G
&\ge (1-t)\mathbb E[s(Z,Y)-s(X,Y)]
 +t\sum_i\mathbb E\langle V_{X_i},s_{Z_i}-s_{X_i}\rangle\\
&\ge tc\,\mathbb E d_H(u(X),u(Z)).
\end{aligned}
$$
The potentials cancel. Thus the mean fraction of class disagreements is at most $(B/c)\sqrt{p/(1-p)}=o(1)$ uniformly over feasible laws.

The map $u$ on words is injective on the surviving code. Two words with the same class sequence have constant score difference, so one would have error one, including in the tie case. Estimate $u(Z)$ by applying $u$ to the original decoder on $Y$ with arbitrary tie resolution. Its average symbol error $\delta$ is at most $\epsilon$ plus the mean disagreement fraction. By the chain rule, symbolwise Fano and concavity,
$$
H(Z\mid Y)=H(u(Z)\mid Y)\le n[h_2(\delta)+\delta\log_2|\mathcal X|]=o(n).
$$
This holds trivially for one class. For either test every feasible $I(Z;Y)$ is at least the log surviving code size minus $o(n)$. Dividing by $n$ proves the converse.

**Claim 2.** Let $T\subseteq\bigcap_x S_x$ be nonempty and distinguish the classes as stated. Write $s_x|_T=m_x\mathbf1+r_x$ with $m_x$ the uniform mean. Take $V_x$ uniform on $T$ minus $\lambda r_x$ there, zero elsewhere, for sufficiently small $\lambda>0$. With $a_x=m_x-\lambda\|r_x\|^2/2$,
$$
\langle V_x,s_z-s_x\rangle=a_z-a_x+\tfrac{\lambda}{2}\|r_z-r_x\|^2.
$$
Finiteness gives (A), with arbitrary $c>0$ for one class. Full support permits $T=\mathcal Y$.

For binary input put $d=s_1-s_0$, $b=\max_{S_0}d$, $l=\min_{S_1}d$. If $b>l$, take point masses at the respective extrema and $a_1-a_0=(b+l)/2$, $c=(b-l)/2$. If $b\le l$, any $a_1-a_0\in[b,l]$ gives the second test. In particular the channel and metric in Scarlett et al. (9) have $b=0$, $l=-1$. Their strict one-letter gap therefore implies a strict improvement at some finite block length.

**Claim 3.** The LM dual (Scarlett et al., (2.16)) takes the supremum of
$$
\frac1k\mathbb E\log_2
\frac{2^{v s(X,Y)+f(X)}}{\sum_z P(z)2^{v s(z,Y)+f(z)}}
$$
over block inputs $P$, $v\ge0$ and real block functions $f$, with the true channel inside the expectation. Enumerate all $k$ and rational parameters including rational input laws. Positivity gives computable continuous values for fixed parameters, and density preserves the supremum. Dovetail increasingly accurate rational lower estimates and take running maxima starting at zero.

Fix a BSC of crossover $1/4$ and let $q(x,y)=1+\theta\mathbf1\{x=y\}$. For $\theta=0$ every comparison ties. For $\theta>0$ the decoder is ML and capacity is $1-h_2(1/4)>0$ (ML ties cost at most a factor two in average error against uniform tie breaking). Set $\theta=2^{-j}$ if a given machine first halts at step $j$, zero otherwise. Simulating $m$ steps supplies an approximation within $2^{-m}$. Convergent upper bounds would semidecide nonhalting by eventually falling below half the positive capacity. This elementary obstruction concerns access by approximations, even with rational values. It leaves exact rational input tables untouched.

## Verification

First attempt, no prior filenames in this directory. The problem is open with `lean_status: pending` and no paired frozen statement. I checked against the mathematical maximum-product rule with pessimistic ties. No Lean verification or independent review. I checked the likelihood ratio conditional on each sent word, the use of the original $Y$ in Fano, the constant-row degeneracy and the binary boundary $b=l$. No numerical computation is used.

## Dead ends

Resampling toward a uniform law can give zero drift. Moving against each centered score row supplies strict drift, but may put mass outside $S_x$, invalidating the second-moment bound. For example take $s_x(y)=\mathbf1\{x=y\}$ on three symbols with supports $S_0=S_1=\{0,1\}$ and $S_2=\{2\}$. Adding (A) for $0\to2$ and $2\to0$ gives a left side at most $-1$ against $2c$. The second test also fails by comparing $0,1$ at outputs $1,0$ respectively. This obstructs the tests alone. General sparse channels with positive metrics, metrics with zeros, and an effective stopping rule for exact rational data remain outside this argument.

## References

- I. Csiszár and P. Narayan, [Channel Capacity for a Given Decoding Metric](https://user.eng.umd.edu/`prakash/Csiszar%20%26%20Narayan-IT%201995.pdf), published 1995, §III (16)–(17), Lemma 2 and following remark, §V Problem 5.
- A. Somekh-Baruch, [Converse Theorems for the DMC with Mismatched Decoding](https://arxiv.org/pdf/1805.10695), Theorem 3 and Corollary 2. The soft converse requires error small relative to score spacing. Claim 1 needs only vanishing error on its stated classes.
- J. Scarlett et al., [Information-Theoretic Foundations of Mismatched Decoding](https://guillen.eng.cam.ac.uk/files/books/fnt_mismatch.pdf), §§2.5, 2.7 and 8.3, and [A Counter-Example to the Mismatched Decoding Converse](https://arxiv.org/pdf/1508.02374), §II (9)–(11).
- J. Scarlett, [Diagnosing the Refuted Mismatched Decoding Converse for Binary-Input Channels](https://arxiv.org/pdf/2609.28109), introduction and §1.2 on the one-letter refutation and multi-letter question. F. Molina and A. Guillén i Fàbregas, [Mismatch Capacity under Stochastic Decoding](https://arxiv.org/pdf/2604.17964v2), introduction and (30)–(32), for the stochastic rule.
- H. Boche and C. Deppe, [Computability of the Zero-Error Capacity of Noisy Channels](https://arxiv.org/pdf/2010.06873), Lemma 21 and Theorem 22 for the computable-sequence obstruction adapted in Claim 3.
- Related local work under `attempts/` includes `zero-undetected-error-capacity/2026-12-02-codex-cat.md` on channel mixtures with revealed positions, `zero-undetected-error-capacity/2026-12-12-codex-serial-r1.md` on pentagon block rates and `undetected-error-exponent-dmc/2026-12-03-codex-wave-undetected.md` on constant margins.
- Searches included “Csiszár–Narayan conjecture full support mismatch capacity”, “mismatched decoding soft converse margin product space 2026”, “mismatch capacity resampling” and “computability mismatch capacity Boche”. I found no matching resampling converse in the sources checked. No priority claim.
