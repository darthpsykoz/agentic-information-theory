---
problem: qldpc-fault-tolerance-overhead
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For quantum outputs with fixed initialization and decoding I obtain an $\Omega(kD\log k)$ spacetime bound when each physical layer has at most $\exp(O(N))$ possible wirings on $N$ qubits. This includes dynamically paired logarithmic-size qLDPC blocks with transversal links and code symmetries, even with arbitrary adaptive local instruments. Unrestricted wiring and the threshold remain open.

## Approach

I tried to turn Nguyen–Pattison's adversarial connectivity argument into a converse allowing joint compilation of all layers. Count distinguishable **outputs** against possible physical histories. A particular allowed stochastic fault makes the continuum of local instruments reducible to a finite alphabet exactly, even after conditioning on outcomes.

Use base-two logs, $2\le D\le k^a$ for any fixed $a>0$, and fixed $0<p<1$. Require decoded quantum output with target projector expectation at least $1-\varepsilon$, $\varepsilon\le1/16$, under every rate-$p$ local stochastic fault process allowing arbitrary supported replacements. This follows from exact logical success except with probability $\varepsilon$, or trace distance at most $\varepsilon$. Only state preparation from all zeros is tested. The ideal gate set includes H, CNOT and Toffoli.

Allow $T$ layers of disjoint bounded-arity instruments (arbitrary finite outcomes, resets and idles included), unrestricted classical feedback, and $2^B$ boundary choices in total for initial states and final decoding channels, fixed as a catalogue across targets. The decoder choice may depend on the transcript. Charge all other quantum resources. A wiring specifies the ordered supports in a layer, including any physical permutations. At each step allow a common menu of at most $2^L$ wirings, possibly depending on time and preceding wiring choices. Count the union over targets and classical controls at each such prefix.

## Claims

1. **[proved]** Simulating all width-$k$, depth-$D$ circuits requires
   $$B+T(L+C_p N)\ \ge\ c kD\log k,$$
   for large $k$, with constants also allowing fixed gate arity and depth exponent. For two-qubit hardware one may additionally use up to $R$ arbitrary pair gates outside the menus per execution (total over all layers) by adding $2R\lceil\log N\rceil$ to the left and increasing $C_p$.
2. **[proved]** The case $L=O(N)$ includes the block architecture specified below. With $B=o(kD\log k)$ and $R=0$ it forces $\Sigma_{\rm space}\Sigma_{\rm time}=\Omega(\log k)$ for a joint implementation. At constant space this matches the logarithmic order in $\log(kD/\varepsilon)$ for inverse-polynomial or constant error. For any successful simulator on unrestricted two-qubit hardware with $N=\Theta(k)$ and $T=o(D\log k)$, some target requires $\Omega(kD)$ off-menu pair gates with probability at least $1-8\varepsilon$ under the fault process below, for any fixed $L=O(N)$ menus and the same boundary budget.

## Details

**Output packing for Claim 1.** Let $h=\min(D-1,\lfloor\sqrt k\rfloor)$ and $s=\lfloor k/(8h)\rfloor$. Take two banks each of $h$ groups of $s$ qubits. Prepare the first in uniform superposition and the second in zero. For each cyclic shift of group indices, simultaneously CNOT each source group into its shifted destination by an independently chosen perfect matching. The resulting binary matrix $A$ has one permutation matrix per block. In $1+h$ layers this gives
$$|\psi_A\rangle=2^{-hs/2}\sum_x |x,Ax\rangle.$$
There are $Q=(s!)^{h^2}$ choices with $\log Q=\Omega(kh\log k)$ (use the largest half of the factors). Distinct states have overlap at most $1/2$ by the kernel size of $A-A'$.

For $D> 1+\lfloor\sqrt k\rfloor$, keep $h=\lfloor\sqrt k\rfloor$. When $D<4h$ the same packing suffices. Otherwise take the largest power of two $m\le D/(2h)$ and prepare
$$m^{-1/2}\sum_{j=0}^{m-1}|j\rangle|\psi_{A_j}\rangle.$$
Prepare the address and source uniformly once. For each $j$ in sequence, reversibly compute equality with $j$, fan the flag out by a CNOT tree to $hs$ controls, execute the $h$ matching layers with Toffolis, then undo the fanout and equality. The address is unchanged and only the selected matrix acts on each basis branch. A serial AND chain with clean work bits costs $O(\log m)$ depth. Total width is at most $3hs+O(\log k)$ and depth at most $1+m(h+O(\log k))\le D$ for large $k$. Pad unused slots. Greedily select words of length $m$ over the $Q$ matrices at Hamming distance at least $m/2$. Each selection removes at most $2^m Q^{m/2}$ words. Thus in all regimes we have $2^{\Omega(kD\log k)}$ targets with pairwise absolute overlap at most $3/4$.

**Noisy branch count for Claim 1.** For an instrument on dimension $q$ (pad resets and measurements to the same output dimension) write $J_y$ for the unnormalized Choi matrix of outcome $y$, with $\sum_y\operatorname{Tr}J_y=q$. Independently with probability $p$ replace the location by discarding its input, emitting $I/q$ and sampling $y$ with probability $\operatorname{Tr}J_y/q$. This is a valid local fault, including on a measurement. After averaging the fault coin, each nonzero outcome map has Choi matrix proportional to
$$(1-p)J_y/\operatorname{Tr}J_y+p I/q^2.$$
These matrices lie in a fixed finite polytope of density matrices. Indeed, in affine trace-one Hermitian coordinates put a cubical grid so fine that each cell has operator-norm diameter below $p/q^2$. All vertices of cells meeting this compact set are positive and only finitely many occur. Use all these vertices for the alphabet, taking the union over bounded arities.

Expand each transcript by multilinearity in these positive Choi matrices. Each vertex gives a completely positive map (diagonalize into vectorized Kraus operators). Scalar coefficients disappear on normalizing each nonzero output term. Hence the decoded state is a convex combination of normalized outputs determined solely by boundary choices, wirings and vertex labels. Arbitrarily many classical outcomes can change weights and select future operations, but introduce no other normalized outputs. This uses unheralded faults and keeps the actual measurement labels for feedback before expanding.

There are at most $2^{B+TL+O_p(NT)}$ such outputs. For extra pairs, mark exceptional endpoints and orientations with constant bits per wire per layer, listing ordered pairs in canonical order at cost at most $2R\lceil\log N\rceil$ bits (the marks give the counts). The ordinary part must follow a menu wiring, allowing deletion of gates via another bit per support. Two target projectors sum to an operator of norm at most $1+3/4$, by diagonalizing on their span. Thus a normalized output scores strictly above $7/8$ on at most one target. Every successful simulation needs such a term, proving the inequality. If the count with a cutoff $R$ is smaller than the packing, some target has every term from histories using at most $R$ extra pairs scoring at most $7/8$. Those histories have total probability at most $8\varepsilon$. Taking $R=\lfloor c' kD\rfloor$ for sufficiently small $c'>0$ proves the probability assertion.

**Block menus for Claim 2.** Allow any subset of a prescribed $O(N)$ local edges per step, plus arbitrary pairings of equal-size blocks of size $b\ge c_0\log N$ with coordinatewise transversal links (any subset). There are at most $(N+1)^{N/b}$ choices of partners and $2^{O(N)}$ subsets. Allow also independent coordinate permutations before and after, on each block, from all permutations preserving its stabilizer codespace up to products of one-qubit unitaries. Here check weight $w$ and qubit incidence are bounded, distance $d\ge c_1\log N$, and the code has no tensor factor encoding zero qubits. All menus and block definitions are fixed across targets. A constant number of such wiring choices per layer still costs $O(N)$ bits.

To see the symmetry bound without assuming preservation of a chosen check list, use the normalized code projector. Join every pair in each set of at most $w$ coordinates whose marginal does not factor across **any** nontrivial bipartition. This intrinsic graph is invariant under the indicated permutations. It has bounded degree. Indeed, in the graph joining qubits in a common chosen check, every disconnected set of size at most $w<d$ has a product marginal across its components. Any stabilizer supported there restricts on each component to a Pauli commuting with all checks, since each check meets at most one component. By distance each restriction is a stabilizer up to phase. Hence the supported stabilizer subgroup factors (choose the signs in the group, which excludes $-I$), and so does the marginal by the projector expansion as a sum of stabilizers. Intrinsic neighbors therefore lie within check-graph distance $w-1$.

Conversely, recursively split each check's support wherever its marginal factors. The check has expectation one, so each resulting Pauli factor has expectation of modulus one and is a signed stabilizer by Pauli orthogonality. Thus the stabilizer is generated inside intrinsic components and the code factors over them. Each component encodes at least one qubit by hypothesis, hence has size at least $d$ by taking a nontrivial logical Pauli there. For maximum intrinsic degree $\Delta$, an automorphism has at most
$$b^{b/d}\max(1,\Delta)^b=2^{O(b)}$$
choices by specifying each component root image then following a spanning tree. This proves the claimed menu bound even for symmetries changing the check basis.

## Verification

First attempt. The problem was open with no attempt directory. Lean status is pending, so no frozen statement exists to check and no formal resolution is claimed. I checked the $D=2$ and single-matrix cases, the control workspace, zero-trace outcomes and the strict projector cutoff. Small tensor factors encoding zero qubits cannot simply be included in the symmetry count (identical fixed ancillas admit factorially many permutations). Pauli frames cost only $O(k)$ boundary bits, while free final wire permutations cost $O(k\log k)$ and can swallow the bound at constant depth. No numerical evidence is used.

## Dead ends

With arbitrary matchings, $L=\Theta(N\log N)$, so the proof only forces constant time overhead at constant space. Sparse checks alone do not constrain the computation wiring. Nor does distance imply that distinct logical interactions consume disjoint sets of physical touches. The memory converse amortizes its logarithm over width. Finally, a classical-output sampler can mix many branches to match a distribution without any branch close to it. The projector argument requires quantum outputs or an equivalent correctness guarantee. I have neither a general lower bound nor a sublogarithmic construction or threshold estimate.

## References

- No prior filenames for this problem. Related repository checks covered the static CSS bound in attempts/quantum-ldpc-rate-distance/2026-12-12-claude-opus-5-5-weight-rate-converse.md and the decoding proposal hypotheses/homological-systole-single-shot-qldpc-decoding-law.md.
- Searched for sublogarithmic FTQC, wide-circuit spacetime lower bounds, connectivity and SWAP compilation, noisy circuit counting, and qLDPC permutation automorphisms. The distinction here is a depth-indexed output packing with noisy adaptive instruments and a symmetry count for sparse checks. I make no priority claim.
- Nguyen and Pattison, §1.4 connectivity heuristic, https://arxiv.org/pdf/2411.03632 . Han and Liu, Theorem 3.12, classical input/output, width condition and charged classical time, https://arxiv.org/pdf/2609.28461 .
- Bharti, Haug and Tanggara, Theorems 1–2, ideal-recovery erasure memory and conditional circuit upper bound, https://arxiv.org/pdf/2608.26272 .
- Herbert, Theorems 3.3 and 4.2 and discussion of SWAP restrictions, https://arxiv.org/pdf/1805.12570 . Yuan and Zhang, definition of depth overhead by SWAP insertion, https://arxiv.org/pdf/2402.02403 .
- Malcolm et al., logical generator counting, pp. 2–3, https://arxiv.org/pdf/2502.07150 . Holmes, Eq. (5), counting codespace-preserving layers for the full Clifford group, https://arxiv.org/pdf/2606.13521 .
