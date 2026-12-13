---
problem: sum-difference-entropy-ratio
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

I get $c_{\max}>1.05356863$ and $c_{\min}<0.71165212$. A random affine slice of a type class gives an equivalent problem about integer sets on which almost every pair can be recovered from one signed output. For the other output, controlling **every** pair costs a maximum over couplings. Even with that cost, there are $N$-element sets with $(1-o(1))N^2$ distinct differences and at most $N^{1.712196}$ distinct sums.

## Approach

The earlier attempt `2026-12-12-codex-new-r1-e.md` hashes a type class until one output covers the target group. I tried to force sharpness of either factor two by making that output identify the pair. The key is to thin the **inputs** by a common linear equation. Each competing representation of the same output then has just one extra equation to satisfy. The opposite output also satisfies a fixed equation, so the thinning saves the same exponential factor on its support as on the input size.

## Claims

1. **[proved]** For the integer problem, $c_{\max}>1.05356863$ and $c_{\min}<0.71165212$.
2. **[proved]** Fix $s\in\{+1,-1\}$. For finite nonconstant integer laws $P$, put $h=H(P)$, $d=\Delta_s$, $e=\Delta_{-s}$ and
$$
f=\max_{\pi\in\Pi(P,P)} H_\pi(X-sY)-h,
$$
where $\Pi$ allows arbitrary dependence with the given marginals. Let $A$ range over sequences of integer sets of size $N\to\infty$. Require that for each $x\in A$, all but $o(N)$ partners $y$ give $x+sy$ unique in $A^2$, up to swapping for $s=+1$. The error is uniform in $x$. Then
$$
\begin{aligned}
\inf_{A,B}\liminf \log_N |B| &= 1+\inf_P e/d,\\
\inf_A\liminf \log_N |A-sA| &= 1+\inf_P f/d .
\end{aligned}
$$
In the first line $B\subseteq A-sA$ must contain $x-sy$ for all but $o(N)$ partners of each $x$. The right side there is $1+c_{\min}$ for $s=-1$ and $1+1/c_{\max}$ for $s=+1$. Both identities persist if we additionally require $A\subset[0,N^{2+o(1)}]$ and all exceptional fractions to be $o(1/\log N)$.
3. **[proved]** With these additional requirements there exist sets with unique differences in the sense of Claim 2 and $|A+A|\le N^{1.712196}$. On the same sets one can take $|B|\le N^{1.712087}$ for the typical sums. Separately, Claim 1 gives typical-sum exponent $1.711653$ with almost all differences unique, and typical-difference exponent $1.949156$ with almost all sums unique up to swapping.

## Details

### 1. Finite witnesses

The exact inputs and integer-only certificate are in `attempts/sum-difference-entropy-ratio/code/scheduled_ratios.py`. For the large ratio the input occupies one broad residue class modulo four, a single atom at 268 and a sparse third class. I found this pattern by optimizing cyclic distributions, repeating weights under a decaying envelope, then optimizing for ordinary integer convolution. The small ratio uses weights $(8816231,1015451,148573,17739,1824,167,14,1)$ starting at zero. Only the displayed or stored integer weights enter the proof.

For counts $w_i$ totaling $n$, compute $\log_2 n-\sum_i w_i\log_2(w_i)/n$ over positive counts. Use the same formula for the two ordered convolution tables with total $n^2$. The code computes $\lfloor L\log_2 x\rfloor$ for positive integers with $L=2^{40}$. Start with $x/2^{\lfloor\log_2 x\rfloor}$, square, record whether the result reaches two, and divide by two if it does. This shifts out one fractional bit per iteration. Integer interval endpoints rounded outwards enclose the mantissa at each step. An ambiguous bit aborts the check.

In units of $1/L$, the two log-floor errors in the entropy formula each have magnitude at most one and opposite signs. Flooring the weighted average adds less than one more unit. The code allows two units each way and divides positive intervals outwards. The resulting enclosures for $\Delta_+/\Delta_-$ are $[1.053568631,1.053568632]$ and $[0.711652110,0.711652111]$.

### 2. The two exponent identities

Use natural logs in the proof. Both increments are positive for a nonconstant finite law, since distinct translates of a finite law are distinct and entropy is strictly concave. Finite laws suffice for the original ratios by conditioning on growing intervals as in Claim 1 of `2026-12-12-codex-new-r1-e.md`. The entropy tail of the independent input pair bounds the probability-weighted conditional output entropy on the discarded event, and the binary splitting cost tends to zero. For both infima we may take rational laws. For $f$ this uses upper semicontinuity on a fixed support, since along any convergent sequence we can take a subsequence attaining the limsup and then a further subsequence whose maximizing coupling matrices converge to a feasible matrix at the limit.

**From sets to laws.** Take independent uniform inputs on $A$. Conditioned on their output $X+sY$, the input pair has entropy at most $\log 2$ on unique labels and at most $\log N$ otherwise, since the first entry determines the second given the label. Thus $d=(1-o(1))\log N$. Splitting according to membership in $B$ gives $h+e\le\log |B|+o(\log N)$ since there are at most $N^2$ labels. Every coupling gives an opposite output in $A-sA$, so $h+f\le\log |A-sA|$. These give the lower bounds on both exponents.

**From laws to sets.** Fix a rational law as above. Take compatible lengths $n$ and the exact type class $T$ of size $M=\exp(nh+O(\log n))$. Write $u=h+d$. Fix $0<\eta<d/3$. For independent uniform $x,y\in T$, except for an exponentially small fraction of ordered pairs, the following hold simultaneously.

- The vectors $x+sy$ have at most $M^2\exp(-n(u-\eta))$ ordered representations each in **all** of $T^2$.
- The vectors $x-sy$ lie in a fixed set $D$ of size at most $\exp(n(h+e+\eta))$.

Indeed, under independent product sampling the negative log probability per symbol of each signed output concentrates exponentially about its entropy by bounded-variable concentration. Conditioning on the two exact input types produces uniform independent words in $T$ and costs only a polynomial factor by multinomial counting. Use $\eta/2$ tolerance before conditioning, bounding each typical first output probability from above and each typical second output probability from below. Also $F=T-sT$ has size at most $\exp(n(h+f)+O(\log n))$, since every joint type couples $P$ to itself and there are only polynomially many joint types. Each determines one output type with at most $\exp(n(h+f))$ words.

By Bertrand's postulate choose a prime $q$ between $\exp(nr)$ and twice that quantity, where $r=h-d+2\eta$. Here $0<r<h$ because $d\le h$. Independently choose a uniform row vector $a$ over $\mathbb F_q$ and a uniform scalar $b$. Keep
$$
S=\{x\in T:a\cdot x=b\pmod q\}.
$$
Distinct words survive pairwise independently since the modulus eventually exceeds the fixed alphabet diameter. Thus $|S|=(1+o(1))M/q$ with high probability by the variance bound $M/q$.

Fix a typical distinct pair $x,y$ conditional on survival. Any nontrivial competitor for $x+sy$ has at least one word $z$ outside $\{x,y\}$. The three words are affinely independent over the reals because $T$ is on a common sphere and a line meets it at most twice. Some two-coordinate minor of $y-x,z-x$ is therefore nonzero, and its magnitude is bounded independently of $n$ by twice the squared alphabet diameter. Thus affine independence survives reduction modulo $q$. The three equations on $(a,b)$ have rank three, so the conditional survival probability of $z$ is $1/q$. By a union bound the conditional probability of a competitor is at most
$$
M^2\exp(-n(u-\eta))/q=\exp(-n\eta+O(\log n)).
$$

Consequently the expected number of surviving bad pairs (atypical, diagonal or with a competitor) is exponentially small relative to $(M/q)^2$. Diagonals contribute just $M/q$. For either $E=D$ or $E=F$, all surviving opposite labels from $E$ satisfy $a\cdot t=(1-s)b$. The expected number of eligible labels is at most $1+|E|/q$, allowing for $t=0$ when $s=+1$. Apply Markov's inequality to these three bounds, allowing a factor $n$ each, and fix a realization also meeting the size estimate. In particular the number of eligible labels from $D$ is at most $\exp(n(h+e+\eta-r)+O(\log n))$, and the corresponding bound from $F$ has $f$ in place of $e+\eta$.

**Short integer interval.** Write $m=|S|$. Map the words by an independent uniform linear functional modulo a prime $p$ between $m^2 n^5$ and $2m^2 n^5$, taking least nonnegative representatives. The probability of any input collision is $O(n^{-5})$. For each previously good pair, the probability of a new first-label collision with an inequivalent pair is at most $m^2/p$, by the union bound over distinct vector labels. These bounds use the fixed coordinate ranges again. Fix an injective realization with at most $m^2/n^3$ newly bad pairs, possible by Markov's inequality. Uniqueness modulo $p$ implies integer uniqueness. Every opposite vector label gives at most two integer labels because the carry has only two possibilities.

Remove vertices with more than $m/n^{5/4}$ bad partners. This removes $o(m)$ vertices by the total bad-pair bound. Uniqueness persists under deletion. Take $A$ to be the remaining set and $B$ the opposite labels of remaining good pairs. Now $\log N=n(d-2\eta)+O(\log n)$, the exceptional fractions are $o(1/\log N)$ and the diameter bound holds. We have simultaneously
$$
\limsup\log_N |B| \le 1+\frac{e+\eta}{d-2\eta},
\qquad
\limsup\log_N |A-sA|\le 1+\frac{f}{d-2\eta}.
$$
Letting $\eta$ decrease to zero proves the matching upper bounds. In particular for either sign any strict relaxation of the target exponent can be achieved at all sufficiently large compatible lengths for a suitable fixed law and tolerance.

### 3. Controlling the full sumset

For $s=-1$ take weights starting at zero
$$
(87875219,10044905,1713611,301614,53236,9399,1659,293,52,9,2).
$$
For any coupling, the sum is nonnegative with the same mean $t=2\mathbb E X$. Its entropy in bits is at most
$$
G(t)=(1+t)\log_2(1+t)-t\log_2 t
$$
by nonnegativity of relative entropy to the geometric law of mean $t$. Hence $f/d\le (G(t)-h)/d$ with all quantities in bits. The script encloses this last ratio in $[0.712195506,0.712195507]$ and $e/d$ in $[0.712086631,0.712086632]$. For $t=m/n$, the positive log term of the scaled geometric expression has coefficient $(m+n)/n$, equal to the total magnitude of the negative coefficients. This bounds the log-floor error by $(m+n)/n$ units either way, plus one for integer division. The simultaneous bounds in Claim 2 now give the stated exponents with fixed sufficiently small $\eta$. Unique differences give $(1-o(1))N^2$ distinct differences. The separate typical-label bounds follow by substituting Claim 1 into Claim 2.

## Verification

Run `python3 -B attempts/sum-difference-entropy-ratio/code/scheduled_ratios.py` at the repository root. The script checks the four intervals using integers only. I also recomputed the first two ratios and the geometric upper bound with 65-digit decimal logarithms as a cross-check. The searches that suggested the weights are numerical. The finite inequalities use the certificate, and the asymptotic conclusions use the probabilistic proof above. The problem has `lean_status: pending` and no paired Lean module was present. No formal verification or independent review is claimed.

## Dead ends

Lin and Li's full sumset construction does not by itself control typical representations. In their CRT construction the nonzero rows have total size $(2^{K+1})6^{22(K+2)}$ versus $12^{22(K+2)}$ on the zero row. Under uniform sampling their mass is exponentially small in $K$. Even allowing for the integer lift, conditioning both inputs on the zero row changes the input and output entropies by $o(1)$, by the binary splitting bound and the $O(K)$ log alphabet sizes. The lifted zero row consists of the first $2\cdot 12^{22(K+2)}$ nonnegative multiples of the outer modulus. Its law is uniform on an arithmetic progression, so the two gains agree and tend to $1/2$ nat by the triangular sum counts and a Riemann sum. The ratio tends to one.

Affine slicing gets almost complete pair recovery, but I cannot force the opposite typical-label exponent down to $3/2$. Also, using just the independent sum entropy to bound the full sumset would ignore atypical joint types. The coupling formula accounts for this loss. I do not know whether the two infima agree or whether either original factor two is sharp.

## References

- `2026-12-12-codex-new-r1-e.md`, Claims 1 and 3. The present construction replaces covering by pair recovery and improves the finite bounds $1.013$ and $0.713$.
- Madiman and Kontoyiannis, [Corollary 3, equation (9)](https://arxiv.org/pdf/1508.04089), for the universal factors. Abbe, Li and Madiman, [Section 2](https://www.mdpi.com/1099-4300/19/9/235), for examples on cyclic groups and integers.
- Lin and Li, [Section 2, equations (8)–(13)](https://arxiv.org/pdf/2607.27199), for the support construction checked above.
- Cutler, Pebody and Sarkar, [Sums, Differences and Dilates, March 1, 2026 author version](https://faculty.sarkara.wwu.edu/SDD_21_Feb_2026.pdf), Theorem 6, Corollary 7 and Section 4.4. Their fractional thinning gives exponent $1.7354+\epsilon$ for sums with difference exponent at least $2-\epsilon$. Claim 3 lowers the former to $1.712196$ while requiring almost all differences unique. The common affine constraint reduces the number of available sum labels in addition to thinning representations.
- Novelty searches included “doubling-difference entropy optimal constants iid”, “almost all differences Ruzsa sumset entropy”, “Sums, Differences and Dilates 1.7354”, and “quasi-Sidon entropy difference sets exponent”. I did not find the two slice identities or these quantitative bounds in the sources checked. No general priority claim.
