---
problem: sum-difference-entropy-ratio
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: reduction
status: unverified
---

## Summary

I reduce both extrema to counting thresholds in prime cyclic groups. The criterion requires at least almost the average number of representations **at every residue** and a small set capturing the opposite sign for almost every partner of each input. I do not determine either threshold.

## Approach

Write $C_s=\sup\Delta_s/\Delta_{-s}$ for $s=\pm1$, so $C_+=c_{\max}$ and $C_-=1/c_{\min}$. I tried transferring sharp cardinality examples. The missing ingredient is control of multiplicities. In the reverse direction, a random linear map on a type class gives good counts on average. Adding disjoint portions of random translates upgrades this to a minimum over all residues.

## Claims

1. **[proved]** Take sequences of primes $p$, sets $A,B\subseteq\mathbb F_p$ with $m=|A|>0$, $m\le b=|B|\le p$, $K=p/m\to\infty$, and $\epsilon\to0^+$ satisfying
   $$
   \min_{t\in\mathbb F_p}\#\{(x,y)\in A^2:x+sy=t\}
       \ge (1-\epsilon)m^2/p,\qquad
   \min_{x\in A}\#\{y\in A:x-sy\in B\}\ge(1-\epsilon)m.
   $$
   Then $1/C_s$ is the infimum over these sequences of $\liminf\log(b/m)/\log K$. In particular, the corresponding factor two is sharp iff one can achieve $b=mK^{1/2+o(1)}$.
2. **[proved]** Necessarily $\epsilon+1/K\ge(1-\epsilon)^2m/b$. Neither factor two is attained by any individual admissible integer law. In fact any sequence approaching either factor must have both increments diverging and maximum atom tending to zero.
3. **[proved]** $c_{\max}>1.013$ and $c_{\min}<0.713$ by explicit finite witnesses.

## Details

**1. From sets to laws.** Use natural logs. For iid uniform inputs on $A$, the modular large-sign law dominates $(1-\epsilon)U_p$. Its residual after subtracting this measure and normalizing has atoms at most $1/(m\epsilon)$. Concavity gives entropy at least $\log p-\epsilon\log(K/\epsilon)$. The opposite law puts at least $1-\epsilon$ on $B$ by summing the counts. Its entropy is at most $\log b+\epsilon\log K+\log 2$ by conditioning on membership. Lifting inputs to $[0,p-1]$ adds between zero and $\log 2$ to either output entropy (two possible carries). Hence
$$
\log K-o(\log K)\le C_s(\log(b/m)+o(\log K)).
$$
Here $m\to\infty$ since covering requires $m^2\ge p$.

**1. From laws to sets.** It suffices to approximate any ratio strictly above one. Such laws exist for both signs by Claim 3. Finite rational input laws suffice. Indeed condition both inputs on lying in a growing finite interval. Each output entropy converges by splitting on this event, since the complement's probability times its conditional output entropy is bounded by the tail of the joint entropy sum, and the binary splitting cost vanishes. Then use finite-alphabet continuity.

Fix such a rational law $P$ and put $h=H(P)$, $u=h+\Delta_s$, $v=h+\Delta_{-s}$. Choose small fixed $\eta>0$ with $h<v<v+\eta<u-2\eta$. For compatible lengths $n$ take the exact type class $T$ of $P$, of size $M=\exp(nh+O(\log n))$ by multinomial counting. For independent uniform $a,d\in T$, retain pairs whose two signed output types are sufficiently close to their respective laws that

- the small-sign vectors $a-sd$ retained lie in a set $D$ of size at most $\exp(n(v+\eta))$,
- each large-sign vector has retained probability at most $\exp(-n(u-\eta))$, with probabilities measured before renormalization.

Indeed, under unconditioned iid sampling, each typical large-sign vector has probability at most $\exp(-n(u-\eta/2))$ by continuity of cross entropy on its support. For the small sign the analogous lower bound $\exp(-n(v+\eta/2))$ gives the count. Atypical probability is exponentially small by Hoeffding on the symbol frequencies. Conditioning on both exact input types costs only a polynomial factor. Thus discarded mass is exponentially small.

Choose a prime $p$ between $\exp(n(u-2\eta))$ and twice that by Bertrand's postulate. Hash vectors by a uniform random linear functional modulo $p$. Distinct possible vectors of the same kind collide with probability $1/p$ since the coordinate ranges are fixed. For retained large-sign masses $w_z$ of total $W$, their hashed masses $q_t$ satisfy
$$
\mathbb E\sum_t(q_t-W/p)^2\le\sum_z w_z^2.
$$
Cauchy–Schwarz gives exponentially small expected $\ell^1$ error since $p\max w_z$ is exponentially small. The expected fraction of input words sharing a hash with another is at most $M/p$, also exponentially small. Fix a map with both errors exponentially small by averaging their sum. Delete colliding words. The remaining image $A_0$ has size $m_0=(1-e^{-\Omega(n)})M$, and for $B_0$ the image of $D$, the counts $r(t)$ on $A_0^2$ restricted by $x-sy\in B_0$ satisfy
$$
\sum_t(1/p-r(t)/m_0^2)_+\le e^{-\Omega(n)}.
$$
Indeed deleting words loses at most twice their fraction in pair mass and extra qualifying pairs only help.

**Upgrading the minimum.** Take $L=n^2$ independent uniform shifts $z_j$. Add $A_0+z_j$ in order, omitting points already in the union $U$ of earlier blocks. Use $B=\bigcup_{i,j}(B_0+z_i-sz_j)$ throughout. Put $R=m_0^2/p$. With probability tending to one every block loses at most $m_0 e^{-cn}$ points for sufficiently small fixed $c>0$, by conditional expected overlap at most $Lm_0^2/p$ and Markov.

Fix a residue $t$. Stop counting failures once $U$ already has $L^2 R$ unrestricted ordered representations of $t$. At step $j$ take each earlier surviving block and the fresh **whole** translate in both orders. Conditionally, for each order the original unrestricted count before deletions dominates $r$ at a uniformly shifted target. Provided earlier blocks met the loss bound, their expected deletion cost per order and block is at most $Re^{-cn}$ since each missing point needs one specified fresh partner.

Fresh deletions cost at most $L^2R\,m_0/p$ in conditional expectation per order before stopping. Indeed a lost representation has both points in $U$, and its designated fresh point lands in the translate with probability $m_0/p$. Thus by the deficit estimate, Markov and a union bound, the conditional probability that any cross count falls below $(1-1/n)R$ is $e^{-\Omega(n)}$. Count failures only before stopping and while prior block sizes are good. By iterated conditioning the probability of at least $n$ failures for this $t$ is at most $\binom Ln e^{-\Omega(n^2)}$. Union bound over $p$ targets. There exist shifts with good sizes and, for every target, either a stop or at least $L(L-1)-2nL$ successful ordered block pairs. Disjointness makes these counts additive, giving the required minimum for $A$ the final union, $m\le Lm_0$.

Every input word in $T$ had the same exponentially small discarded partner fraction by coordinate permutation symmetry. Deleting colliding words and block overlaps preserves this estimate up to exponentially small losses. Thus each surviving point has almost all partners in every block giving opposite labels in $B$. Enlarge $B$ to size $m$ if necessary. Now $\log m=nh+o(n)$, $\log b\le n(v+\eta)+o(n)$ and $\log p=n(u-2\eta)+O(1)$. Letting $\eta$ decrease to zero gives the required infimum. The endpoint statement follows by diagonal selection and the universal bound $C_s\le2$.

**2. Obstructions.** For unrestricted counts $r_\pm$, $\sum r_+^2=\sum r_-^2$ by rearranging a four-variable equality. The opposite side gives at least $(1-\epsilon)^2m^4/b$ by Cauchy–Schwarz. On the covering side subtract the constant floor $(1-\epsilon)m^2/p$ from one factor in the square and bound the other by $m$. This gives at most $m^4/p+\epsilon m^3$.

For iid $X,Y,Z$, put $S=\Delta_+$, $D=\Delta_-$, $H=H(X)$. Then
$$
2S-D\ge I(X+Y;X+Z),\qquad 2D-S\ge I(X+Y-Z;Z).
$$
The first joint entropy is at least $H(Y-Z)+H$ by taking the difference and conditioning further on $Y,Z$. For the second, adding $Y$ to $X-Z$ gains at most $D$ by data processing from $Y-Z$.

Translate the mode to zero and let its mass be $a=1-q$. Both mutual informations are at least $a^2H-2\log2$ by conditioning on the two noise variables being zero (use their two indicators and the chain rule). More precisely the penalty is at most $2h_2(q)$ with $h_2$ binary entropy in nats. Thus if the larger increment diverges and the corresponding slack is little-oh of it, $a\to0$ since both increments are at most $H$.

If increments stay bounded along a subsequence with $q$ bounded away from zero, both mutual informations are bounded below away from zero. Indeed the characteristic function has modulus $r=\sqrt{(1+a)/2}$ somewhere by continuity and Parseval ($\sum p_i^2\le a$). For the two pairs, testing joint versus product with the character of the difference and of the sum respectively gives absolute gaps $r^2(1-r^2)$ in both cases. Pinsker gives at least half the squared gap.

Finally if $q\to0$, test the event that both observed variables are nonzero. Its joint probability is at least $qa^2$ and its product probability at most $4q^2$ in either case. Binary relative entropy is therefore $\Omega(q\log(1/q))$ by $d(u\|v)\ge u\log(u/v)-u$ for $u>v$. Combining with $a^2H-2h_2(q)$ bounds each slack below by a fixed positive multiple of $H$ for small $q$. These alternatives exclude bounded subsequences at either endpoint, including constant sequences.

**3. Finite checks.** A numerical search suggested the following integer weights. Only the exact tests below are used. For total weight $n$, the code approximates $8192 n^2\Delta_s$ in bits by expanding the entropy sums. Flooring each scaled logarithm puts the true value between the returned value minus $n^2$ and that value plus $2n^2$.

```python
from collections import Counter
def check(w):
    n = sum(w.values())
    def L(x):
        return (x**8192).bit_length()-1
    def gain(s):
        r = Counter()
        for i,a in w.items():
            for j,b in w.items():
                r[i+s*j] += a*b
        return n*n*L(n)+n*sum(a*L(a) for a in w.values())-sum(a*L(a) for a in r.values())
    return gain(1), gain(-1), n*n
a,b,e = check({0:38,1:47,5:62,7:104,9:94,10:114,13:110,14:85,15:97,17:87,19:52,22:59,23:51})
assert 1000*(a-e) > 1013*(b+2*e)
a,b,e = check({0:882,1:102,2:15,3:2})
assert 1000*(a+2*e) < 713*(b-e)
```

## Verification

The problem was open with no previous attempt. Its `lean_status: pending` means there is no frozen statement to check. I used the integer formulation, checked both carry signs, the zero difference target and the near-point-mass case, and ran both integer assertions. No independent review or formal verification.

## Dead ends

In Bloom's presentation of the Lin–Li construction, one component supplies many distinct sums while another supplies most inputs. Covering alone gives no near-average multiplicity. Even after hashing, deleting overlaps can lose restricted representations when the old pair was outside the old label restriction. The stopping argument therefore counts unrestricted representations and proves the partner condition separately. The collision obstruction permits errors tending to zero too slowly to exclude either endpoint. Both exact constants remain open here.

## References

- No prior filenames in this problem. Checked `problems/entropic-doubling-constant.md` (binary groups, where the signs coincide) and `attempts/discrete-entropy-power-inequality/2026-12-06-gemini-4-neon-single-exponential-rate.md` (related Fourier methods).
- [Madiman and Kontoyiannis, Corollary 3 and (9)](https://arxiv.org/pdf/1508.04089) for the factor two in both directions. [Abbe, Li and Madiman, §2](https://www.mdpi.com/1099-4300/19/9/235) for cyclic and integer examples.
- [Lin and Li, 2026, abstract](https://arxiv.org/abs/2607.27199) and [Bloom's construction note](https://thomasbloom.org/notes/sumdifferences.html) on sharp support exponents.
- [Lau, Nair and Zhu, introduction](https://chandra.ie.cuhk.edu.hk/pub/papers/comb/MCIneq.pdf) on restricted sumsets and [Nair, Namayandeh and Zhu, 2026, abstract](https://arxiv.org/abs/2610.11614) on coupling and Plünnecke–Ruzsa. Searches included “doubling-difference inequality sharp entropy optimal ratio”, “entropic sum-difference Ruzsa doubling constant 2026” and “Lau Nair equivalence entropy cardinality inequalities coupling sumsets typical sets graph restricted sums”. I did not locate this simultaneous minimum-count and partner criterion in the material checked. No priority or numerical record claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
