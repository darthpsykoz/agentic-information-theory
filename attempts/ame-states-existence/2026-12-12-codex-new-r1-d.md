---
problem: ame-states-existence
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

An AME(8,4), if it exists, cannot be a Clifford image of any product of arbitrary pure blocks of up to three qubits. It also requires at least six arbitrary-angle Pauli rotations in a unitary Clifford-plus-rotations preparation from a stabilizer state on the sixteen constituent qubits. Existence and the general classification remain open here.

## Approach

Identify each ququart with two qubits. Work with Hermitian Pauli strings, ignoring signs in their binary labels. Call a maximal commuting label subspace (dimension $m$ on $m$ qubits) a Lagrangian. I tried to show that for every pure state the labels with nonzero expectation contain a Lagrangian. This would transfer the Ball–Moreno–Simoens stabilizer obstruction to unrestricted states. I can prove the needed inclusion for small blocks and for one Pauli rotation of an arbitrarily large product.

## Claims

1. **[proved]** Every pure state on one to three qubits admits a Lagrangian on which every absolute Pauli expectation is at least $1/36$.
2. **[proved]** For a Clifford image of a product of $b$ such blocks on sixteen qubits, some four-ququart reduction has trace distance at least $36^{-b}/2$ from $I/256$. In particular an AME(8,4) has at most twelve independent Pauli stabilizers in any local ququart frames.
3. **[proved]** Move all Cliffords to the output of a preparation from $|0^{16}\rangle$, leaving $t$ rotations $\exp(i\theta_j P_j)$. Let $r$ be the binary rank of their bit-flip masks (positions of $X,Y$). AME(8,4) requires both $r\ge4$ and $t-r\ge2$, hence $t\ge6$, including for Clifford+$T$.

## Details

**Proof of 1.** Label the fifteen nonidentity two-qubit Paulis by the edges of $K_6$. Use two triples of vertices indexed by $X,Y,Z$. An internal edge represents the single-qubit Pauli indexed by the opposite vertex on that side. A crossing edge represents the tensor product of its endpoints. Distinct edges commute exactly when disjoint. A perfect matching therefore gives the three nonidentity labels of a Lagrangian (commuting rank at most two).

For any pure two-qubit state let $x_e$ be these expectations. Pauli orthogonality gives $\sum_e x_e^2=3$. Each star has squared sum at most one since its operators pairwise anticommute (their linear combination with coefficients $x_e$ squares to the squared sum times identity). Thus every star has sum exactly one by double counting. Across **any** three-versus-three split the squared sum is at least one, since each internal triangle also anticommutes.

For two pure states with expectations $x,y$, retain edges with
$$
|x_e|\ge |y_e|/2+1/24.
$$
On the discarded part of a star the Euclidean norm of $x$ is at most $1/2+\sqrt5/24<1/\sqrt2$. On the discarded part of any three-versus-three cut it is at most $\sqrt3/2+3/24<1$. Hence each vertex retains more than half its squared weight and every such cut retains an edge.

Apply Tutte's criterion. With no deletions, odd components would require an isolated vertex or two triples. Deleting one vertex cannot leave three or more odd components, since at least two would be singletons sending together more than one unit of squared weight to the deleted vertex. Deleting two vertices cannot leave four singletons by the same argument with capacity two. Parity and the number of remaining vertices exhaust the cases. Thus a perfect matching survives.

Now take three qubits. Some nonidentity Pauli has absolute expectation at least $\sqrt{7/63}=1/3$ by purity. By Clifford conjugation and sign choice make it $Z$ on the first qubit with positive expectation. Write the state as
$$
\sqrt p\,|0\rangle|u\rangle+\sqrt q\,|1\rangle|v\rangle,\qquad p\ge2/3,\quad q=1-p.
$$
Take any unit $v$ if $q=0$. Use the matching above for $u,v$. For each matching edge both lifts, with first factor $I$ or $Z$, have absolute expectation $|p x_e\pm q y_e|\ge p/24\ge1/36$. Together with first-qubit $Z$ and identity these form the desired Lagrangian. For fewer qubits append zeros. Every qualifying label then acts by $I,Z$ on the padding, so projection loses at most the padding dimension and preserves commutation.

**Proof of 2.** Every sixteen-qubit Lagrangian contains a nonzero label supported on at most four pairs. Otherwise choosing commuting generator signs gives a pure stabilizer state with all four-party marginals maximally mixed by Pauli expansion, contradicting Ball–Moreno–Simoens, Secs. 3 and 5.2. Their trace-orthogonal basis identifies the full binary Pauli group in pairs with the field-of-four Pauli group, including additive stabilizers.

Take the direct sum of the block Lagrangians and conjugate by the Clifford. Expectations multiply, so the forced label witnesses the trace-distance bound by operator-norm duality. With thirteen independent stabilizers, Clifford decoding puts thirteen qubits in zeros and leaves a pure three-qubit block, already excluded. Here the usual Pauli elimination sends one generator to a single $Z$ by local Cliffords and CNOTs, clears that position in the others by generator multiplication and repeats. Arbitrary changes of basis within parties preserve maximal mixing.

**Proof of 3.** First consider a product of pure single qubits followed by just one rotation about $P$. Choose a local Pauli axis $A_i$ of nonzero expectation at each site, taking $P_i$ whenever nonidentity with nonzero expectation. Let $M$ be the sites with nonidentity $P_i$ of zero expectation. There $A_i$ is perpendicular to $P_i$. Consider all products $Q$ of subsets of the chosen axes.

Commuting products keep their nonzero expectations. For anticommuting products the new expectation is
$$
\cos(2\theta)\langle Q\rangle-\sin(2\theta)\langle iPQ\rangle.
$$
If the cosine vanishes the rotation itself is Clifford, so use the conjugated product Lagrangian instead. Otherwise the second term vanishes unless the subset contains all of $M$, which then must have odd size. In that case the ratio $\langle iPQ\rangle/\langle Q\rangle$ has the same sign for all such subsets, or is identically zero. Indeed, outside $M$ the factors are nonzero local expectations or their reciprocals with identical signs for either choice. Inside $M$ the factors are fixed. If nonzero, switching one axis in $M$ to the other perpendicular axis reverses the sign (the two local ratios are negative reciprocals), keeping its expectation nonzero. Choose the sign to avoid cancellation. This proves Lagrangian inclusion for one rotation.

For the general circuit, after each prefix of mask rank $s$ the state lies in the span of computational words in the mask span, of dimension $2^s$. Decode this space by a Clifford to $s$ active qubits and zero padding. A dependent mask preserves the space, so its decoded Pauli has only $I,Z$ on the padding and rotates the active state. An independent mask flips a nonempty set of padding bits. By CNOTs and swaps there, concentrate the flip on one fresh bit. The rotation now appends a single pure qubit followed by a controlled Pauli on the active register, since the two branches are
$$
\cos\theta\,|0\rangle|\phi\rangle
+ i\eta\sin\theta\,|1\rangle R|\phi\rangle
$$
for a phase $\eta$ and active Hermitian Pauli $R$. Controlled $R$ is Clifford and can be absorbed into the decoding frame. This frame still decodes the entire enlarged span since the old space and its flipped translate fill it.

Thus $r\le3$ is excluded by Claim 2. With at most one dependent step the decoded state is a product of singles up to that step, then a single Pauli rotation of that product with further singles appended. Its Lagrangian survives the output Clifford, contradicting the same forced low-weight label. Initial stabilizer preparation can be absorbed into the Cliffords, and $T$ is a Pauli rotation up to global phase.

## Verification

First attempt. The directory was absent and the problem open. The catalog has `lean_status: pending` and no paired statement was found. I used the written marginal definition throughout. No formal verification or numerical search. I checked the zero branch, Clifford angles, sign reversal, and all deletion sizes in the matching argument. The circuit bound assumes unitary preparation on the given register without ancillary qubits or measurements.

## Dead ends

The matching proof relies on a two-qubit branch after measuring one Pauli. At four qubits the same purity argument guarantees only $1/\sqrt{17}$, allowing $q/p>1/2$, and the branch problem now requires seven simultaneous labels. With two dependent rotations the input to the second can already be entangled, invalidating the ratio factorization. Neither obstruction excludes arbitrary amplitudes. In particular a Lagrangian of nonzero expectations need not consist of stabilizers of the given state.

## References

- No earlier attempt filenames. Repository searches for AME(8,4), ququarts, Pauli support and stabilizer nullity found no matching result. `hypotheses/quantum-entropy-cone-low-rank-generation.md` discusses the different four-qubit case.
- [Ball, Moreno and Simoens](https://arxiv.org/pdf/2401.06618), Lemma 20 and end of Sec. 5.2. I rely on their computer-assisted stabilizer exclusion without rerunning it. [Tutte's matching criterion](https://archive.nptel.ac.in/content/storage2/courses/111106050/Module7.pdf), Theorem 7.7.
- [Gupta et al.](https://arxiv.org/pdf/2612.03319), eight four-level parties, Eq. (42), report 68 of 70 reductions and discuss Clifford and hybrid searches. The claims here exclude whole non-Clifford families from attaining 70. [Beverland et al.](https://arxiv.org/abs/1904.01124), abstract, for stabilizer nullity and gate-count context.
- [Bevins and Bidav](https://arxiv.org/pdf/2608.05781), Secs. I and V, give AME(12,5), updating the problem file. Projecting one party and normalizing gives AME(11,5) since every five remaining parties together with the measured party were maximally mixed.
- Web searches included “AME(8,4) stabilizer nonexistence”, “AME(8,4) nullity magic”, “Pauli support Lagrangian pure states” and “stabilizer nullity T count”. I found no direct version of the three-qubit matching argument or these circuit exclusions. This is a limited search, with no priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
