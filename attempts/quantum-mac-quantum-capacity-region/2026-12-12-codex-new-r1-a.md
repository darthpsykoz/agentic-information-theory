---
problem: quantum-mac-quantum-capacity-region
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain the full single-letter region for a class of degradable QMACs with local symmetries, including arbitrary joint leakage from a product basis. A degradable example needs unbounded block length for an exact intercept despite this computable formula. Separately, a nondegradable two-qubit family has a strict simultaneous-rate gain over every prescribed finite cutoff, using a prior single-user estimate. General computability remains open.

## Approach

I first tried to turn the regularization into an approximation algorithm by bounding each block pentagon by the sum of its marginal pentagons. The missing step concerns the purifying references. Local averaging can make them split across uses **inside the environment marginal**, which suffices for all three bounds. For the opposite direction I use a controlled gate to let either sender transmit almost perfectly alone while making their sum sensitive to a long repetition code.

## Claims

1. **[proved]** Let the QMAC be degradable, with complement $M$ to $E$. Split each input as $A_i=\bigoplus_x V_{ix}$ with projectors $P_{ix}$ and dimensions $d_{ix}$. Assume $M$ kills off-diagonal blocks between distinct sectors of either sender, and independent local unitary averages implementing
   $$
   T_i(\rho)=\sum_x \operatorname{Tr}(P_{ix}\rho) P_{ix}/d_{ix}
   $$
   act covariantly on $M$ (each averaging unitary induces an output unitary on $E$). Then the capacity region is obtained by taking the convex hull of the **triples of right sides** for one-use independent mixtures of the $P_{ix}/d_{ix}$ with pure local purifications, then imposing the three rate inequalities and nonnegativity. This gives matching computable outer bounds for computably specified data.
2. **[proved]** A degradable example with input dimensions $(3,5)$ has region $Q_1+(Q_1+Q_2)/\log_2 3\le1$ in the positive orthant including its boundary. No finite normalized block region attains the first intercept.
3. **[proved]** For all sufficiently small $\delta>0$ the two-qubit input, two-qubit output channel below has nonrectangular region, is nondegradable and cannot be factored into two qubit channels even with joint input and output unitaries. Every normalized pentagon through length $e^{-128}/(4\delta^2)$ has sum rate at most $1+\delta^2/16$, yet length $\lceil2/\delta^2\rceil$ permits positive rates for both with sum above $1+\delta^2/10$. Both local input densities can be entangled across uses. This uses the second claim and long-block calculation of [2026-12-11-codex-three.md](../quantum-capacity-single-letter/2026-12-11-codex-three.md), still unverified.

## Details

**1. Converse and matching formula.** Use bits and the pure product encodings of Yard–Devetak–Hayden (YDH), Theorem 2. By purity the three right sides are
$F_S=H(R_S|E)$ for $S=1,2,12$, also at block length $n$ with $E^n$. Each is separately concave in each sender's input density. For the sum this follows from degradability. For a singleton, varying the named sender gives coherent information of the channel to $B^n R_{\rm other}$ with the other purification fixed. This channel is degradable by discarding the extra reference and degrading $B^n$. In either case a degrading isometry $B'\to E'G$ rewrites coherent information as $H(G|E')$, concave by strong subadditivity. Varying the other density instead gives conditional entropy of an affine state on $R_S E^n$. In particular the bounds are nonnegative by decomposition into pure inputs.

Each local averaging unitary preserves every $F_S$ by covariance, choosing the rotated purification. Thus twirling independently at every site only enlarges the bounds. Each resulting input is a mixture over sector strings of products of normalized projectors. Purify it by coherently recording the string in the reference and using a maximally entangled pair in each selected sector at each site. Embed these reference sectors in $R_i^{\otimes n}= (\bigoplus_x V_{ix}^*)^{\otimes n}$. The complement kills all cross terms between different strings. Consequently the marginal on $R_{S,t}E_t$ is **exactly** the one-use reference-environment state for the two independent time-$t$ sector laws, even when each string law has memory. Thus
$$
H(R_S^n|E^n)\le\sum_t H(R_{S,t}|E_t)
$$
by the chain rule and strong subadditivity.

Conversely any rational mixture of triples is realized by a schedule of independent inputs, since all three entropies add. Take limits for real weights. Carathéodory needs at most four triples. This argument uses the closed inequalities in the problem. To handle strict inequalities in YDH, mix in an arbitrarily small proportion of a schedule positive in both coordinates before taking limits. Such a schedule exists if all three bounds are individually positive somewhere, by nonnegativity. If the sum is identically zero only the origin remains. If e.g. $F_2$ vanishes identically on the mixtures, then $H(R_2|B)\le H(R_2|E)=0$ by degradation and $F_{12}\le F_1+F_2$ by strong subadditivity, so $F_{12}=F_1$ via $F_{12}-F_1=-H(R_2|B)$ and $I(R_2:B)=I(R_2:E)$. Measuring $R_2$ in a rank-one basis to obtain $J$ preserves this equality for $J$ since the difference is conditional mutual information with $G$ given $E'$ under the degrading isometry. Hence the average sum after this pure-helper decomposition is unchanged (its loss is $I(J:B)-I(J:E)$). Some pure helper suffices by ordinary single-user coding. The other axis is symmetric.

The optimization is effective. Use simplex grids for the four pairs of laws and weights. The fixed-sector reference-environment states mix linearly with the product probabilities, so total variation bounds trace distance. For trace distance $r$ in dimension $D$, entropy changes by at most $r\log_2 D+(1+r)h_2(r/(1+r))$ by mixing each state with the opposite normalized Jordan part of their difference to reach a common state and using the binary mixing entropy bound. Thus one can enclose all triples to arbitrary accuracy. An error at most $a$ in each bound costs at most $a$ per rate by subtracting $a$ and flooring at zero. In particular one-dimensional sectors give arbitrary $M(\rho)=\sum_{xy}\rho_{xy,xy}\sigma_{xy}$, even with noncommuting states. A dilation keeps an orthogonal label at $B$ alongside a purification share, so measuring the label and preparing $\sigma_{xy}$ degrades. The three bounds become $H(X|E),H(Y|E),H(XY|E)$.

**2. An irrational schedule.** Adapt the Bell measurement and helper link of Grudka–Horodecki. Give each sender sectors 0 and 1 of dimensions $(2,1)$ and $(2,3)$ respectively. Copy both sector indices to receiver and environment. On 00 measure in the Bell basis, on mismatches measure in the product standard basis, copying each outcome to both outputs. On 11 transmit the qutrit perfectly with constant environment. This is degradable. Independent sector signs and within-sector Pauli or qutrit Weyl averages satisfy Claim 1 since they permute measurement projectors or leave the constant complement unchanged.

Write $b=\log_2 3$. Conditional on 00 the twirled references collapse to a Bell pair given the outcome, yielding $(1,1,0)$. Mismatches give $(0,0,0)$ and 11 gives $(0,b,b)$. Since the flags are in $E$, the triple is their probability average. For average frequencies $s,t$ of 00 and 11 we get $Q_1\le s$, $Q_1+Q_2\le bt$, $s+t\le1$, with the second individual bound redundant. Deterministic matching schedules realize the entire claimed triangle in closure.

At $Q_1=b/(1+b)$ both inequalities must be tight with no mismatches. Independence at each time forces deterministic equal flags, so $s$ must be rational at finite length, impossible since $3^n\ne2^m$ for positive integers. Compactness and linear maximization preserve the strict gap under convexification. Even allowing mixed reference-input states does not help. Decompose each locally into pure states, use convexity of each coherent information (negative conditional entropy), and average the converse. Zero mismatch still forces deterministic flags at each time under the averaged product laws.
In fact the exact length-$n$ first intercept is
$$
\max_{0\le s\le1}\min\{s, b[1-s-2(\sqrt r-r)/n]\},\qquad r=ns-\lfloor ns\rfloor.
$$
For each slot with 00 probability $a$, the 11 probability is at most $(1-\sqrt a)^2$ by Cauchy–Schwarz on the two flag laws, attained by identical laws. This convex function sums to a maximum at an extreme point of the cube slice $\sum a=ns$, where at most one coordinate is fractional. Independent twirled inputs realize those probabilities and the resulting bounds exactly. At one use this gives $b/(1+\sqrt b)^2$.

**3. Two qubits.** Put $p=1/2-\delta$, $q=\delta^2/20$, and let $D$ apply independent $X,Z$ flips of probabilities $p,q$ respectively. This is the Hadamard conjugate of the qubit channel in the December 11 reference. Apply CNOT from sender 1 to sender 2, then with probability $1-w$ apply $D\otimes\mathrm{id}$ and otherwise apply $I\otimes X$, where $w=\delta^8$. The five Kraus unitaries are Hilbert–Schmidt orthogonal. Choi rank five cannot be the product of two ranks at most four, even under joint unitary changes of coordinates.

Changing from $w=0$ costs at most $c=h_2(w)+8w=o(\delta^2)$ per use in each bound. Replace one site at a time. Each entropy containing that output differs from the branch average by between zero and $h_2(w)$, and branch entropies differ by at most four bits since all other systems have unchanged marginal and the two-qubit conditional entropy lies in $[-2,2]$. Subtract the two entropy estimates.

At $w=0$ even a joint pure encoding has sum bound at length $k$ at most
$$
k+\max_\rho I_c(\rho,D^{\otimes k}).
$$
Indeed the second output contributes at most $k$ by subadditivity and the environment depends only on the first post-gate marginal. Convexity covers mixed encodings. The December 11 estimate gives less than $\delta^2/18$ per use for the second term when $4k\delta^2\le e^{-128}$, proving the short-block assertion after adding $c$. At arbitrary length, dropping the $Z$ noise by data processing gives a sum bound per use $1+1-h_2(p)+c$ by the dephasing capacity (also Claim 1 with trivial second input). Yet either user alone approaches one bit. At $w=0$ fixing the control to zero passes the target perfectly, and fixing the target to zero encodes the control as $|x,x\rangle$. Output parity identifies the $X$ error without revealing $x$, leaving only dephasing of probability $q$. The perturbation costs at most $c$ on each axis. This proves nonrectangularity.

At $m=\lceil2/\delta^2\rceil$ use the equal mixture of the two constant binary strings on the control and the maximally mixed target. CNOT leaves their joint density invariant. Thus at $w=0$ the sum bound is $m+I_c(\rho_{\rm rep},D^{\otimes m})$. The latter term exceeds $1/3$ by the December 11 repetition calculation: a fair repeated bit has majority error at most $e^{-4}$ and independent phase parity error at most $mq<0.11$, giving at least $1-h_2(e^{-4})-h_2(0.11)>1/3$. Hence the normalized sum exceeds $1+\delta^2/9-c$. It is attainable in closure since the individual bounds sum to at least the total by strong subadditivity, and each is at most $m$ before normalization, forcing both positive. The gap also rules out degradability: for a degradable channel the total correlation $\sum_t H(B_t)-H(B^m)$ dominates its environment counterpart by local data processing, bounding joint coherent information by the sum of the single-use joint optima already bounded above.

Finally mix each local input with weight $m^{-4}$ of the pure cat state $(|0^m\rangle+|1^m\rangle)/\sqrt2$. Partial transpose across the first site has a negative eigenvalue in the span of $|10^{m-1}\rangle,|01^{m-1}\rangle$ since $m^{-4}/2>2^{-m}$ eventually. The unnormalized sum changes by $o(1)$ by the entropy bound above on output and environment (distance at most $2m^{-4}$, dimensions $4^m,5^m$). This preserves the claimed strict gain. The entanglement perturbation demonstrates existence, not necessity.

## Verification

First attempt. The problem was open with no attempt directory and `lean_status: pending`. No frozen Lean statement exists to check. I checked the mathematical question, including sender independence, the zero-rate faces, and convexification before versus after intersection with the orthant. I read the December 11 log-determinant argument through its edge estimate and repetition bound. Claim 3 depends on that mathematical proof, without independent formal certification. No simulations or Lean verification.

## Dead ends

A general marginal purification need not coincide with a subsystem of a block reference. Even when averaging repairs this, convexifying feasible pentagons loses the Bell branch's individual bounds because its sum is zero. Claim 2 therefore obstructs exact finite truncation even for one fixed degradable channel. It leaves approximation possible. Neither argument gives a general convergence modulus or resolves the interference channel.

## References

- No prior files for this problem. Related single-user work in `attempts/quantum-capacity-single-letter/`: `2026-12-06-gemini-4-neon-no-fixed-dim-horizon.md` (family), `2026-12-11-codex-three.md` (corrected proof and quantitative bound cited above), `2026-12-12-claude-opus-5-5-converse-review-sharp-constants.md` (review summary).
- Yard, Devetak and Hayden, [arXiv v3](https://arxiv.org/pdf/quant-ph/0501045), Theorem 2, converse, §§6–7.2. Their collective phase-flip pentagon is already known. Chou, [Theorem 3 and surrounding discussion](https://arxiv.org/pdf/2201.11899), addresses degradable sum rates. Claim 1 handles the individual constraints under extra symmetry.
- Grudka and Horodecki, [first MAC construction](https://arxiv.org/pdf/0906.1305), combine two different channels. Claim 2 uses mismatched flags and unequal dimensions within one memoryless channel. Huang et al., [abstract only](https://doi.org/10.1088/0031-8949/84/04/045013), also report quantum MAC superadditivity.
- Bhattacharyya, Mehta and Zhao, [v3, §1.1.1 and Corollary 3.13](https://arxiv.org/pdf/2601.22471), prove QMA-hardness for succinct circuits, leaving ordinary computability open. Web searches covered degradable QMAC single-letter regions, generalized dephasing, Bell measurement superadditivity, two-qubit coherent information and 2026 capacity computability. I found no matching full formula or fixed-channel irrational schedule in those checks. No priority claim.
