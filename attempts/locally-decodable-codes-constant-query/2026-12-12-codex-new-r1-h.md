---
problem: locally-decodable-codes-constant-query
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

For four adaptive queries and 20% corruption, success above 55.2% forces near-cubic length, and above 60.4% forces exponential length. For linear encoders the exponential conclusion already holds above 55.2%. I give two correctness thresholds for every fixed query count, leaving the arbitrary-advantage problem open.

## Approach

I tried to erase all short recovery parities by conditioning a random linear map on the target. Four-term recoveries obstruct this even when every shorter recovery has been removed. Instead, use the residual parity bias as a correctness threshold. For nonlinear codes, mixing with an opposite-target codeword gives the same factor on the highest degree. A correction for biased coordinates handles the top **two** degrees simultaneously.

## Claims

Fix $q\ge4$, $0<\delta\le1/4$, and $0<\varepsilon\le1/2$. Write
$D_j=(1-2\delta)^j-(2\delta)^j$ and $L_t(n)=n^{1-2/t}\log(2n)$.
Constants can depend on the fixed parameters. Both general bounds allow arbitrary binary encoders and adaptive decoders.

1. **[proved]** If $2\varepsilon>D_q$, then $k=O(L_{q-1}(n))$.
2. **[proved]** If $2\varepsilon>(1-2\delta)^{q-1}-\delta^{q-1}$, then $k=O(L_{q-2}(n))$.
3. **[proved]** For linear four-query codes put $p=2^{-\lceil\log_2(1/\delta)\rceil}$ and $B=1-6\delta+12\delta^2-8[p^2+3(\delta-p)^2]$. If $2\varepsilon>\max(D_4,B)$, then $k=O(\log(2n))$. The $D_4$ term is unavoidable for the conditioned hashes below on a minimal recovery of size four.

## Details

**Common preparation for Claims 1 and 2.** Work in signs. Suppose along a sequence $k/L_t(n)\to\infty$, where $t=q-1$ or $q-2$. Injectivity gives $k\le n$. For arbitrarily small fixed $\lambda>0$, choose a nonempty message subset $A$ maximizing
$$
 n^{-1}\|\mathbb E_A F\|^2+\lambda\log(|A|/2^k)
$$
for encoded vector $F$ under the uniform law on $A$. Its density is at least $e^{-1/\lambda}$. For any binary split of $A$, averaging the two maximality inequalities bounds the expected squared change of mean by $n\lambda\log 2$. Splitting on $F_j$ gives $\sum_l\operatorname{Cov}(F_j,F_l)^2/\operatorname{Var}(F_j)$ for this change when nonconstant. Hence $\|\operatorname{Cov}(F)\|_F^2\le n^2\lambda\log 2$.

For arbitrarily small fixed $\eta>0$ we can choose a target $Z=X_i$ and overwrite at most $\eta n$ coordinates with constants so that
$$
 |\mathbb E_A Z F_U|\le\eta\qquad (|U|\le t)
$$
on surviving positions, writing $F_U=\prod_{j\in U}F_j$. Here are details justifying the use of matching bounds after conditioning. Entropy subadditivity excludes just $O_\eta(1/\lambda)$ targets for the empty set. For each other target take a maximal disjoint family of violating sets. Its union suffices unless it has more than $\eta n$ vertices. If all fail, each has $\Omega_{t,\eta}(n)$ disjoint sets of one correlation sign. Pad to size $t$ with distinct constant coordinates within each matching, using a common pool of $tn$ dummies, and retain equally many edges in each. For $K\sim k$ targets on $N=(t+1)n$ vertices the function
$$
 V(b)=\max_{x\in\{\pm1\}^N}\sum_i b_i\sum_{U\in H_i}x_U
$$
therefore has expectation $\Omega(NK)$ under $A$ with $b_i$ the correspondingly signed target bits. Indeed use the actual encoding and dummies. Under uniform independent signs each bit changes $V$ by at most $2N$, so the bounded differences inequality gives $\mathbb E V=\Omega(NK)$ there too. Otherwise an upper deviation of order $NK$ has probability $\exp(-\Omega(K))$, still negligible after conditioning on $A$, and $V\le NK$.

For odd $t$, Janzer–Manohar §4 (Lemma 4.1 and Theorems 4.2–4.3 combined in the proof of Theorem 1) gives $K=O(L_t(N))$ from this expected maximum with constant matching density. For even $t$, take $\ell=1$ for $t=2$ and $\ell=\lfloor h N^{1-2/t}\rfloor$ otherwise, for sufficiently small fixed $h=h(t)>0$. On $\ell$-sets connect $S$ to $S\triangle U$ whenever $U\in H_i$ meets $S$ in $t/2$ points. Retain the pair only if neither endpoint has another such edge of color $i$. Given a particular eligible $U$ for uniform $S$, the remaining $\ell-t/2$ points are uniform outside $U$ and unchanged at the other endpoint. A union bound over disjoint edges costs zero for $t=2$ and at most $O_t(N(\ell/N)^{t/2})\le 1/2$ otherwise, so the retained symmetric matching matrix $M_i$ has the same average degree $d=\Theta(1)$ for every color by symmetry, $|H_i|=\Theta(N)$ and eligibility probability $\Theta_t((\ell/N)^{t/2})$. The vector $(x_S)_S$ in the Rayleigh quotient gives
$d V(b)/|H_1|\le\|\sum b_iM_i\|$ since edges within each color have equal multiplicity. Matrix Khintchine (Janzer–Manohar Fact 3.6) bounds the expected norm by $O(\sqrt{K\ell\log N})$, again impossible. This proves the overwrite assertion.

**Corruption and budget.** Take $0<r<\delta$ close to $\delta$, $a=1-2r$. Reweight the two target classes equally and independently draw $F,G$ from the prior conditioned on targets $Z,-Z$ respectively, given a fair $Z$. Write $m_j=\mathbb E_A F_j$. On surviving coordinates produce independent signs given the words with means
$$
 a F_j+b G_j-cm_j .
$$
For Claim 1 use $b=2r,c=0$. For Claim 2 use
$$
 b=r,\qquad c=\frac{a^{q-1}b-b^{q-1}a}{a^{q-1}-b^{q-1}}.
$$
Here $0\le c\le b$, so $a+b+c\le1$. Conditional moments through degree $t$ differ from the prior moments by $O(\eta)$ by the overwrite assertion, including its bias bound. Thus the mean flip probability given $Z$ is $r-(b-c)m_j^2/2+O(\eta)$.

Each conditional covariance matrix is dominated in positive semidefinite order by three times the prior covariance by total covariance for $\eta<1/3$. Its Frobenius norm is thus $O(n\sqrt\lambda)$. For distinct surviving positions $j,l$ the covariance of flip indicators given $Z$ is bounded in absolute value by a constant times the sum of the absolute conditional covariances of $F_j,F_l$ and $G_j,G_l$. Indeed the conditional flip means are $(1-a-bF_jG_j+cm_jF_j)/2$ and the two copies are independent given $Z$. Summing by Cauchy–Schwarz, the variance of the flip count divided by $n^2$ is $O(\sqrt\lambda+1/n)$. Taking $\eta$ sufficiently small relative to $\delta-r$, then $\lambda$ sufficiently small and $n$ large, Chebyshev makes the probability of exceeding the budget arbitrarily small even including overwrites. On overflow return the clean word.

**Decoder correlation.** Fix a seed, substitute overwritten constants, and write the decision tree as a multilinear polynomial $P$ on surviving signs. After pruning repeated queries, each leaf contributes a signed product of at most $q$ factors $(1\pm y_j)/2$. Thus the coefficient absolute sum is at most $2^q$. Before overflow repair, calculate target correlations termwise. We may replace lower moments through degree $t$ by their common prior values at total cost $O_q(\eta)$, by expanding the products. Write $T_U$ for the half-difference of the two conditional clean moments (positive target first).

For Claim 1 only degree $q$ can contribute, with correlation $(a^q-b^q)T_U$, since every split between copies uses only smaller moments. For Claim 2 the same formula holds at degree $q-1$. At degree $q$ the extra term is
$$
 [a^{q-1}(b-c)-b^{q-1}(a-c)]\sum_{j\in U}m_j T_{U\setminus\{j\}},
$$
zero by design. If $C_j$ denotes the clean target correlation of the degree-$j$ part of $P$ under the fair prior, evaluating $P(F)$ and $P(-F)$ gives $|C_{q-1}|+|C_q|\le1+O_q(\eta)$ in Claim 2 by opposite parity. In Claim 1 simply $|C_q|\le1+O_q(\eta)$. For Claim 2, $a^q-b^q\le a^{q-1}-b^{q-1}$ since $2r a^{q-1}\ge(1-r)b^{q-1}$ (use $a\ge2b$ and $2a\ge1-r$). Thus the averaged correlation is at most the stated threshold with $r$ replacing $\delta$, plus arbitrarily small error. Worst-case decoding requires at least $2\varepsilon$ after repair. Continuity contradicts either strict gap.

**Claim 3.** Use the linear projection and pair cover of §Details in `2026-12-03-codex-scheduled.md` under the three-query problem. In brief, project generator labels modulo a subspace built by absorbing nonzero cosets of multiplicity at least $\tau n$, costing at most $1/\tau$ dimensions. Use a uniform functional on the quotient as message. When $k/\log(2n)\to\infty$ a surviving basis target $v$ has all singleton and pair representations covered by $o(n)$ positions. Indeed append $n$ zero labels, pair classes differing by each basis vector, and take the smaller side (choose $v$ over zero). The sum of cover sizes is at most $n\log_2(2n)$ by bounding twice the smaller conditional probability by binary entropy and summing conditional entropies given all other basis coordinates of a random label. Overwrite the cover by zeros and leave projected zeros alone.

At radius $r<\delta$ use $p$ evaluated at $r$. Map labels by a uniform linear hash into a binary space of order $1/p$, conditioned on mapping $v$ to $w$ outside a fixed hyperplane $K$. Flip each distinct active label independently given the hash, with probability $f$ at its image, sharing the result across repetitions. Use $f(w)=1$, $f(w+u)=(r-p)/p$ for $0\ne u\in K$, zero elsewhere. Single images are uniform and distinct active images pairwise independent by the cover. The flip count has mean at most $rn$ and variance at most $\tau n^2$, so small $\tau$ permits the same overflow repair.

By orthogonality only label subsets summing to $v$ contribute to target correlation. After pruning repeated labels they have size three or four and are minimal (no zero labels). Their labels are independent since any dependence would shorten the representation. Images are therefore uniform subject to sum $w$. For triples the all-flip probability is $p^2+3(r-p)^2$ by counting zero or two offsets $u$, giving parity bias $B(r)$. For quadruples all proper subsets are independent and all four flips are impossible since four points of $w+K$ sum into $K$. Thus the bias is
$$
 1-8r+24r^2-32r^3=D_4(r).
$$
Any common flip function of mean $r$ in this model adds sixteen times the all-flip probability to this expression, proving the obstruction. If $B(r)<0$, mix the whole experiment with one using $f=2r\,\mathbf1_{w+K}$. This keeps the fourth bias and gives third bias $D_3(r)\ge0$ (all-flip probability $2r^3$), allowing zero third bias. A path has at most one contributing subset since two distinct triples would imply equal labels and a triple nested in a quadruple would imply a zero label. A leaf of depth $l$ therefore contributes at most $2^{-l}\max(B(r),D_4(r))$ in absolute value. Sum over leaves and take $r\uparrow\delta$ as before, using continuity across dyadic endpoints.

## Verification

The assigned problem is open with `lean_status: pending`. No frozen statement exists. I checked the mathematical formulation including adaptivity and worst-case errors, without Lean or independent review. At $\delta=1/5$, $D_4=13/125$, $(1-2\delta)^3-\delta^3=26/125$, and $B=1/50$. Thus Claim 1 gives $n=\Omega((k/\log k)^3)$ above $69/125$ success. Claim 2 gives exponential length above $151/250$, and Claim 3 above $69/125$. These are exact substitutions. At $\delta=1/4$ the first threshold vanishes, where distance arguments already apply. No equality case at a positive threshold is inferred.

## Dead ends

For $r<1/4$, $D_4(r)>0$ even after optimizing the fourfold flip event. This defeats universal cancellation by the common conditioned hash on minimal quadruples. Applying the opposite-target mixture directly one degree lower also leaves a term involving biased singletons, which is why Claim 2 spends part of the available range on $cm_j$. Neither argument rules out polynomial length at small fixed advantage, or proves the unrestricted four-query superquadratic bound.

## References

No earlier attempt existed for this problem. In `attempts/locally-decodable-codes-3-query/` I used `2026-12-03-codex-scheduled.md` for linear hashes and `2026-12-12-codex-scheduled.md` for the concentrated prior. Related approaches include `2026-12-02-codex-open-codes.md` (projection), `2026-12-03-codex-attack-ldc.md` (neutralization), `2026-12-05-gemini-4-neon-opposite-target-nonlinear-3ldc.md` (opposite targets), `2026-12-06-claude-opus-5-5-audit-correlated-hash.md` (audit) and `2026-12-07-claude-opus-5-5-local-kernel-barrier.md` (weak triples).

I searched for “2026 four query locally decodable codes lower bound superquadratic”, “constant query LDC polynomial length” and “four-query higher correctness corruption Gál Mills”. I found no matching two-degree cancellation or four-query thresholds in the sources checked. No priority claim.

- [Janzer and Manohar](https://arxiv.org/pdf/2411.14276), §§2–4, especially Fact 3.6 and the expected-maximum calculation. Their general exponent $q/(q-2)$ becomes $(q-1)/(q-3)$ in Claim 1 under the correctness hypothesis. I also checked [Basu et al.](https://arxiv.org/pdf/2411.14361) §2 on even covers and [Alrabiah et al.](https://arxiv.org/pdf/2308.15403) §3 on three-query refutation.
- [Cheraghchi, Gál and Mills](https://eccc.weizmann.ac.il/report/2012/172/revision/1/download/), Theorems 9 and 11 and §4.1, give length-independent correctness bounds for nonadaptive decoding. [Gál and Mills](https://eccc.weizmann.ac.il/report/2011/030/download/) concern three queries (checked abstract). Independent flips alone in the two proofs above give the larger thresholds $(1-2\delta)^q$ and $(1-2\delta)^{q-1}$.
- [Huczynska, Rakhmonov and Yip](https://arxiv.org/html/2609.07855v1), Theorem 1.5 and Proposition 5.2 on additive tuples. Only the explicit three-term count is needed here.
- [Ball, Podolskii and Prior](https://arxiv.org/pdf/2612.15483), Theorem 3 and open questions, report three-query binary length at most $2^{2^{O((\log\log k)^2)}}$. This upper estimate does not yield polynomial length. [Janzer and Manohar, TR26-291](https://eccc.weizmann.ac.il/report/2026/291/) (abstract) concerns linear local correction.
