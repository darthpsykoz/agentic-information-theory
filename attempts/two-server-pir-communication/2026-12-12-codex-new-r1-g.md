---
problem: two-server-pir-communication
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain an $\Omega(\log^2 n/\log\log n)$ communication lower bound if even one server can compute its answers with polylogarithmically many adaptive parity probes on average. The other server and reconstruction are arbitrary, and the restricted server can also use a shared polylogarithmic string of arbitrary database advice. Both general targets remain open.

## Approach

All logarithms are base two. I tried to extract linear recovery from unrestricted decoding to use Ragavan's polynomial method. A short answer can have very complicated fibers. Instead, sample several requests sharing a first query, intersect the second server's affine cells at one random database, and charge the rank of the requested bits modulo the intersection constraints to entropy. Leaving one request out makes the resulting spaces local to the two queries.

## Claims

1. **[proved]** Let $X$ be uniform on $\mathbb F_2^n$, independent of the random request $E=(i,u,v)$ consisting of a uniform target and the two queries. Let $G$ be a set of requests of probability $\delta>0$. For each $u$ take a statistic $U_u(X)$ of entropy at most $h$. For each $v$ take a selector $Z_v(X)$ and, for each selector value, a partition of the whole cube into affine subspaces. Write $T_v$ for the cell containing $X$ in the selected partition and $W_v$ for its normal space. Suppose, averaged over $E\mid G$,
   $$
   \mathbb E_E[H(Z_v\mid U_u)+H(X_i\mid U_u,Z_v,T_v)]\le 1-\gamma,
   \qquad \mathbb E_{E,X}\dim W_v\le d
   $$
   with $0<\gamma\le1$. Entropies inside the average are for fixed requests. Put $t=\max(1,\lceil 2h/\gamma\rceil)$ and $\ell=\lceil 4t(d+1)/\gamma\rceil$. There exist fixed spaces $L_u,R_v$ of dimension at most $\ell$ with $e_i\in L_u+R_v$ on request mass at least $\delta\gamma/4$.
2. **[proved]** Under Claim 1’s hypotheses, for worst-case total cost $C$ in the problem and every integer $k\ge1$,
   $$
   \log(\delta\gamma n/4)\le (C+1)/k+\log\binom{\ell+k}{k}+7\log(\ell+k).
   $$
   Thus if $\delta\ge n^{-1+\kappa}$ for fixed $\kappa>0$, and $h,d,1/\gamma$ are polylogarithmic, then $C=\Omega(\log^2 n/\log\log n)$. Even $h,d,1/\gamma=n^{o(1)}$ suffice for $C=\omega(\log n)$.
3. **[proved]** In particular the summary holds even if the adaptive computation is required only on second queries of mass at least $n^{-1+\kappa}$, with average probe count there under uniform databases. The fixed linear sketch hypothesis of Ragavan's Remark 11.10 need not hold for such answer functions.

## Details

**1.** Draw $u$ from its law given $G$, then $t$ independent pairs $(i_j,v_j)$ from the law given $u,G$. For now fix these draws. Evaluate all statistics at the **same** $X$. Write $U=U_u$, $Z=(Z_{v_j})_j$, $T=(T_{v_j})_j$, $D=\sum_j W_{v_j}$, $Y=(X_{i_j})_j$, and
$$
r=\dim(D+\operatorname{span}\{e_{i_j}:j\le t\})-\dim D.
$$
For fixed selectors the joint cells partition the cube by nonempty intersections. Each intersection has uniform mass $2^{-\dim D}$. Even given $U,Z$, its actual conditional law on cell labels has entropy at most its cross entropy against these masses, so $H(T\mid U,Z)\le\mathbb E\dim D$. This avoids assuming uniformity after revealing nonlinear selectors. Since the statistics are deterministic,
$$
n-H(U,Z)-\mathbb E\dim D\le H(X\mid U,Z,T)
\le H(Y\mid U,Z,T)+n-\mathbb E(\dim D+r).
$$
The last bound counts the possible databases after fixing the target bits in the intersection. Subadditivity and conditioning now give
$$
\mathbb E r\le h+\sum_j[H(Z_{v_j}\mid U)+H(X_{i_j}\mid U,Z_{v_j},T_{v_j})].
$$
After averaging over draws this is at most $h+t(1-\gamma)$. At most $r$ target vectors lie outside $D$ plus the span of **all other** target vectors, since those indispensable vectors are independent modulo $D$. By exchangeability the last target is therefore covered with probability at least $\gamma-h/t\ge\gamma/2$.

Use one common random $X$ for all queries. Independently of it, preselect the first $t-1$ draws for each eligible $u$ using the conditional law above. Set
$$
L_u=\sum_{j<t}(W_{v_j}+\langle e_{i_j}\rangle),\qquad R_v=W_v.
$$
On a fresh request given $G$ this reproduces the last-target experiment. The expected sum of dimensions is at most $t(d+1)$. Replace each oversized space by zero, losing at most $\gamma/4$ probability by Markov, and set unused spaces to zero. Fix the random choices by averaging. These are now constant spaces independent of the actual database, proving the claim.

**2.** Use bases padded to $\ell$ as linear answer matrices on a new database. On covered requests the unit-vector identity gives exact linear reconstruction. Apply Ragavan §11.2–11.3 with the covered event in place of the event in Remark 11.10. Explicitly, for $m$ first queries and $B=\binom{\ell+k}{k}$, choose $s=\lceil 2m^{1/k}(\ell+k)\rceil$, so $\binom{s}{k}>mB$. Project $e_i$ to $(\xi_i^s,\ldots,\xi_i^{2s-1})$ over the rational function field in independent indeterminates $\xi_1,\ldots,\xi_n$ over $\mathbb F_2$. On each covered request fix a decomposition of $e_i$ and project both summands. As in Lemma 11.3 a nonzero homogeneous multilinear polynomial of degree $k$ vanishes on all projected first-query spaces, since substitution of a basis combination imposes at most $B$ coefficient constraints per space. Follow its $k$ successive derivatives along a nonzero monomial, alternating servers, on each covered request. From zero to a nonzero constant there must be a zero-to-nonzero step. For each step and fixed receiving query, Lemma 11.6 bounds the possible targets witnessing that step by $(2sk+1)B$, using only the identities on witnessing pairs. Under the **original** law each target is uniform given either query by privacy. A union bound gives $\delta\gamma n/4\le k(2sk+1)B$. As in Corollary 11.7 the right side is at most $9m^{1/k}(\ell+k)^3B$, and $m<2^{C+1}$ even with variable lengths. This proves the displayed inequality.

For $L=\log(\delta\gamma n/4)=\Omega(\log n)$ and $\log(\ell+2)=o(L)$, Ragavan's Lemma 11.8 gives $C+1=\Omega(L^2/\log(2+\ell/L))$, yielding both conclusions.

**3.** Let $G$ select the specified second queries. Take $Z_v$ to be the same advice string for every $v$ and include it alongside the first answer in $U_u$. For $a$ advice bits we may take $h=C+1+a$, since the first answer has fewer than $2^{C+1}$ possible strings. Each probe reads a parity of database bits chosen using the query, advice and previous outcomes. For fixed advice, the resulting decision tree (completed arbitrarily on unreachable branches) partitions the cube by leaf transcripts with codimension at most the number of probes. The cell and advice determine the answer, so exactness gives $\gamma=1$ (fix any realizing seed per request). If $C\ge\log^2 n$ we are done, otherwise Claim 2 applies. With the same advice, Claim 1 also permits approximate prediction of the target from these statistics with average error $p<1/2$, taking $\gamma=1-H_2(p)$ by binary Fano and concavity.

For separation, use $b$ address bits to select one of $M=2^b$ disjoint two-bit data blocks and return that block, taking $b$ maximal with $b+2M\le n$. For $n\ge 2$ this costs $b+2$ probes and $M=\Theta(n)$. Even revealing the address alongside any fixed $\rho$ linear measurements leaves answer entropy at least $2-\rho/M$. Indeed, after fixing the address the measurements on data have the same matrix for every address, up to offsets. The sum of their mutual informations with the independent blocks is at most $\rho$ by subadditivity of conditional entropy. Thus polylogarithmic fixed sketches fail the one-bit threshold. This separates answer hypotheses only.

## Verification

First attempt. The problem was open and the attempt directory absent. The entry has `lean_status: pending` and no paired frozen statement was found. I checked against the written one-round, exact, marginally private model only. I rechecked repeated targets, $t=1$ (empty sum), nonuniform queries, and the loss of privacy upon conditioning on $G$. Only the extraction uses that conditioned distribution. No computation or formal verification was used.

## Dead ends

Taking the answer fibers themselves as cells fails even for a single bit. For $n=2m$, the inner product of two $m$-bit halves has bias at most $2^{d-m}$ on every affine cell of codimension at most $d$. Indeed every normalized Walsh coefficient of its sign has magnitude $2^{-m}$ by summing over one half, and the normalized cell average sums at most $2^d$ signed coefficients. Thus a shallow affine partition alone cannot even predict this answer with appreciable advantage. This does not exclude exploiting the other answer or selectors. I cannot prove Claim 1's hypotheses for arbitrary short protocols, or reduce the quasi-polylogarithmic upper bound to polylogarithmic.

## References

- No earlier filenames under `attempts/two-server-pir-communication/`. Checked `problems/pir-code-redundancy-constant.md` and `problems/locally-decodable-codes-3-query.md` for related models and searched attempts for Ragavan, parity decision trees and affine partitions.
- S. Ragavan, [Doubly-Efficient 2-Server PIR with Quasi-Polylogarithmic Communication, v2](https://hexagonmath.org/pdf/2612.01006v2), Theorem 1.1, §11 and §12. The extension here replaces a fixed linear sketch in Remark 11.10 by variable affine cells and allows the entropy budget in Claim 1. I found no matching statement in web searches for two-server PIR lower bounds with nonlinear answers, adaptive parities, parity decision trees or affine partitions. No priority claim.
- K. Lee, [ePrint 2026/1959, abstract via Open Cryptology](https://opencryptology.org/2026/1959), reports $(6-o(1))\log n$. The problem file misattributes this identifier.
- M. Ball, V. Podolskii and M. Prior, [arXiv:2612.15483v1, abstract](https://arxiv.org/abs/2612.15483v1), reports $2^{O((\log\log n)^2)}$ communication, also the order in Ragavan's Theorem 1.1. These recent preprint bounds are cited for context.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
