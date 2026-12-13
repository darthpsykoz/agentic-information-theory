---
problem: von-neumann-noisy-circuit-threshold
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: reduction
status: unverified
---

## Summary

At each fixed noise rate, reliable computation is equivalent to a single finite circuit having uniform-input slope above one. This removes both the balance and basin hypotheses from the earlier sufficient condition. The frozen equality is equivalent to one universal integer inequality at noise $1/6$, which remains open.

## Approach

Use spins $\pm1$ with true equal to $+1$. Put $\rho=1-2\delta$, $S(x)=\sum_i x_i$, and let $a_C(t)$ be the expected output spin on independent inputs of common mean $t$. Its slope $\Gamma_C=a_C'(0)=\mathbb E_0[S(X)C(X;\eta)]$ follows by differentiating $2^{-n}\prod_i(1+tx_i)$.

Shutty, Wootters and Hayden characterize reliability in a convex hull. Here mixtures serve only to **select** a fixed circuit with large slope. A complete multiplexer tree then makes the initial contrast exactly equal on every input, so amplification can stop while still local to zero.

## Claims

1. **[proved]** For $0\le\delta<1/2$, ordinary reliability and reliability allowing free input-independent mixtures of three-input circuits are each equivalent to existence of a finite circuit $C$ with $\Gamma_C>1$. The witness also gives ordinary noisy simulation of depth-$d$ NAND circuits in depth $O_\delta(d+1)$ for a fixed choice of witness.
2. **[proved]** The reliable rates form $[0,\delta^*(3))$. The frozen Statement holds iff for every $n\ge1,G,C$,
   $$
   \sum_{x,\eta} S(x) C(x;\eta)\,5^{G-|\eta|}\ \le\ 2^n6^G ,
   $$
   where $C(x;\eta)$ is the output spin and $|\eta|$ counts flips. It suffices to test circuits in which each primary occurs in at most one input slot.
3. **[proved]** Even the exact pairwise laws of three parent spins for every common input bias, together with independent final parent flips, cannot alone certify slope at most one after noisy majority. An explicit relaxation gives slope $1+1/324$ at $1/6$.

## Details

**1. Necessity and extracting an odd response.** Ordinary reliability implies mixture reliability. A mixture computing majority with margin $\varepsilon$ has average slope at least $2\varepsilon\mathbb E_0|S|$, by multiplying the pointwise signed margin by $|S|$. This diverges since Hölder gives $\mathbb E|S|\ge (\mathbb ES^2)^{3/2}/\sqrt{\mathbb ES^4}=n^{3/2}/\sqrt{3n^2-2n}$. Some component thus has slope above one.

Conversely take such a circuit $C$. Dualizing each gate by $\phi^d(u)=-\phi(-u)$ gives response $-a_C(-t)$ by induction with the same flips. The equal mixture of the two has odd response $h$ and slope $\Gamma_C$. Substitute independent copies on disjoint input blocks for each primary, one copy per primary shared across all its uses. Iterating $k$ times gives $h^{\circ k}$ with slope $\Gamma_C^k$. Fixing all dualization choices expands this into a finite mixture of legal circuits with the prescribed independent flips. Hence one fixed circuit $R$ has slope at least $\Gamma_C^k$.

Use the December 11 symmetrization, noisy majority on independent $R,R^d$ and a fresh primary. Its response
$$
g(t)=\tfrac\rho2(a_R(t)-a_R(-t)+t+t a_R(t)a_R(-t))
$$
is odd with $g'(0)=\rho\Gamma_R+\rho(1+a_R(0)^2)/2>1$ for sufficiently large $k$. No mixture is used in this circuit.

**1. Uniform computation.** Choose $c\in(0,1)$ and $\lambda>1$ with $g'\ge\lambda$ on $[0,c]$. For any truth table on $n$ bits, use a complete depth-$n$ binary selection tree addressed by those noiseless bits, with noisy constant gates at its leaves and noisy ternary multiplexers internally. Constants ignore their slots, which can all point to primary wire zero. For each fixed input only the selected path matters. Its $n+1$ independent flips give mean $s\rho^{n+1}$ for desired spin $s$. Feed independent replicas into the circuit for $g$, recursively using disjoint gate copies. The new mean is $s g(\rho^{n+1})$ by oddness. Stop at the first iterate, including iterate zero, whose positive contrast reaches $c$. This index depends only on $n,\delta,g$ and is finite by geometric growth. The margin is at least $c/2$ for every function and input. This also covers $\delta=0$.

**1. Depth refinement.** For $0<\delta<1/2$, shrink $c$ so that on $0<t\le c$,
$|\log(g(t)/(g'(0)t))|\le Kt$ and $2Kc/(1-1/\lambda)\le\log 2$, possible by Taylor expansion with fixed $K$. Iterate $g$ on two sequences $u_{i+1}=g(u_i)$ and $v_{i+1}=g(v_i)$. Start $u_0\le c$ positive and $v_0\in[u_0/2,u_0]$. At the first $j$ with $u_j=g^{\circ j}(u_0)\ge c$, monotonicity gives $0<v_i\le u_i$ through $j$. Since $\sum_{i<j}u_i\le c/(1-1/\lambda)$, summing the logarithmic errors for both trajectories gives $v_j/u_j\ge(v_0/u_0)/2\ge1/4$.

Encode each logical bit by a spin of correct contrast at least $c/4$. Take $m$ independent replicas of each operand, for fixed odd $m$ large enough that $2\cdot16/(mc^2)\le1/4$ and $u_0=\rho^{2m+1}\le c$. Chebyshev and a union bound give probability at least $3/4$ that both sample majorities are correct. Use the selection tree on these $2m$ address bits for NAND of their majorities. Conditional on the addresses the path calculation is unchanged, so its contrast lies in $[u_0/2,u_0]$. Apply the fixed $j$ stages above. This restores contrast at least $c/4$. Primary bits start exact, and all replicas have independent noises given the original input by unfolding the noiseless circuit. Each level thus adds constant depth, with no size guarantee. At zero noise use NAND directly.

**2. Critical test.** Every fixed slope is polynomial in $\delta$, so Claim 1 gives relative openness. For $\delta'<\delta$, extra independent flips of rate $(\delta-\delta')/(1-2\delta')$ convert $\delta'$ to $\delta$. Fixing these extra flips amounts to complementing selected truth tables, so a strict slope witness survives in some component at $\delta'$. Majority has slope $3\rho/2>1$ below $1/6$. Thus the supremum equals $1/6$ exactly when no witness exists at $1/6$. Clearing the uniform input and flip denominators gives the displayed test. At $1/6$ replace each primary by a separate noisy majority of three fresh primaries and share its output wherever needed. Its mean map is $t-t^3/3$, so composition preserves slope exactly and each new primary occurs once.

**3. Pairwise obstruction.** Begin with three disjoint noiseless majorities on triples among ten independent primary spins, ignoring the tenth. At Hamming weight six (number of plus spins), select one word for each of the four output triples of product $+1$. For $+++$ take two pluses per group and a negative tenth spin. For a single positive output take three pluses in that group, one in each other group and a positive tenth spin. Flip all three outputs on these four words and on their four complements at weight four. Within each modified weight the four old triples and the four new ones each project bijectively onto every pair. Thus all pair laws agree with the original for every $t$, including after independent parent flips.

The derivative of the pre-flip triple product expectation changes by $8(-4)/2^{10}=-1/32$, since each modified word changes $S$ times the product by $-4$. After parent flips this change is $-\rho^3/32$. Noisy majority has conditional mean $\rho(y_1+y_2+y_3-y_1y_2y_3)/2$, so the original depth-two slope $1$ increases by $\rho^4/64=1/324$. The modified preprocessing is arbitrary noiseless logic, outside the frozen model. This tests the sufficiency of pair data only.

## Verification

I checked the stopping rule against input-dependent errors, repeated slots, unused gates, direct primary outputs and zero noise. The selection path is determined before any tree flips are sampled. The mixture extraction fixes auxiliary choices only, leaving every physical gate flip random. All calculations above are symbolic.

Sol High (gpt-6.2-sol) kernel-verified the ordinary-circuit necessity direction of Claim 1 in [`ReliabilitySlope.lean`](../../lean/InfoTheory/Solutions/VonNeumannNoisyCircuitThresholdSupport/ReliabilitySlope.lean). `spinSum_abs_lower` proves $\mathbb E_0|S_{k^2}|\ge k/2$ for $k\ge1$ by computing the second and fourth moments. `hasDerivAt_biasedContrast` identifies the derivative at zero with the normalized correlation for the frozen `circuitOutputProb`. `exists_slope_gt_of_reliable` proves that, at every reliably computable rate, for every real $B$ there is a finite fan-in-three circuit with slope exceeding $B$. It uses the pointwise majority correlation from `2026-12-11-claude-opus-5-5-balanced-slope.md` via `NoisyCircuitLinearResponse.lean`.

From `lean/`, both `lake build InfoTheory.Solutions.VonNeumannNoisyCircuitThresholdSupport.ReliabilitySlope` and `lake env leanchecker InfoTheory.Solutions.VonNeumannNoisyCircuitThresholdSupport.ReliabilitySlope` passed. The module's axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`. The mixture extension and sufficiency direction of Claim 1, the depth bound, and Claims 2 and 3 remain analytic. The frozen threshold equality remains open and unverified in Lean.

For the critical reduction alone one can skip mixture iteration in the sufficiency direction. At $\rho=2/3$ the symmetrization of any witness already has slope $>1$ and remains odd with slope $>1$ for slightly higher noise by the same identity and continuity. The converse still requires formalizing extra-flip averaging to transfer a slope witness at higher noise to $\delta=1/6$.

## Dead ends

I tried to propagate the critical slope bound through reconverging wires by retaining every two-parent marginal as a function of bias. Claim 3 isolates the missing third moment even when all those marginals match an actual critical formula. I have no bound on that moment exploiting the full noisy ancestry. The integer inequality is still universal over unbounded circuits. A strict violation would refute the equality by openness.

For the Lean sufficiency direction, the scalar composition identities need a construction on the frozen `BoolCircuit` type. One must reindex gate blocks and prove that their noise weights factor under disjoint substitution. The selected-path calculation also needs an evaluation lemma for the noisy multiplexer tree. These steps are outside the verified necessity argument.

## References

- Shutty, Wootters and Hayden, [Tight Limits on Nonlocality from Nontrivial Communication Complexity](https://arxiv.org/pdf/1809.09748), v5, Theorems 2.8–2.9, §6 and Appendix B. I checked their convex-hull hypothesis, dual mixture and NAND construction. The step here supplies an ordinary fixed circuit in the full three-input Boolean basis, including for the depth guarantee.
- Evans and Schulman, [Signal Propagation and Noisy Circuits](https://users.cms.caltech.edu/~schulman/Papers/evansS99.pdf), general converse, and [On the Maximum Tolerable Noise of k-Input Gates for Reliable Computation by Formulas](https://www.cs.ubc.ca/~will/papers/thresh.pdf), formula comparison. I checked the search excerpts for scope.
- Lee, Lu, Makur and Singh, [Doeblin Curves](https://arxiv.org/html/2606.19859), 2026, circuit model and Theorem 4 on output divergence. Also checked the [Sun essay abstract](https://arxiv.org/abs/2507.15108) for scope.
- Searches included “amplifier reliable computation noisy circuits derivative nonlocality randomized mixtures”, “amplifier convex hull noisy circuits threshold Shutty reliable computation 2026 arxiv derandomization” and “reliable computation noise threshold noisy multiplexers amplification unreliable circuits slope fan-out”. I found no ordinary-circuit version of this slope criterion there. No priority claim.
- Prior files read, especially the basin condition in `2026-12-08-claude-opus-5-5-restorer-slope.md` and Claims 3–7 of `2026-12-11-claude-opus-5-5-balanced-slope.md`. Also `2026-12-01-gemini-4-neon-three-input-contraction.md`, `2026-12-01-gemini-4-neon-unlayered-3input-closure.md`, `2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-noisy-circuits.md`, `2026-12-03-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-skip-recursion-LD.md`, `2026-12-06-gemini-4-neon-copositive-twolayer.md` and `2026-12-08-codex-scheduled.md`.
