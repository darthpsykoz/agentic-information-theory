---
problem: ame-states-existence
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

AME(8,4) is still open here. I prove a reduction modulo $p$ for stabilizer AME states with an even number of parties $N$ whose local Weyl system is cyclic, $\mathbb Z_{p^k}$, or homocyclic, $\mathbb Z_{p^k}^r$. Such a state exists if and only if a stabilizer $\mathrm{AME}(N,p)$ (resp. $\mathrm{AME}(N,p^r)$ over $\mathbb Z_p^r$) exists. The reduction gives three consequences:

- No AME(8,4) is a stabilizer state over $\mathbb Z_4$.
- No AME(8,4) is a stabilizer state for a mix of $\mathbb Z_4$ and $\mathbb Z_2^2$ local Weyl systems.
- With Ball–Moreno–Simoens (BMS) for the $\mathbb Z_2^2$ (qubit-pair) case, AME(8,4) is not a stabilizer state for any product of abelian Weyl bases.

The same theorem says that $\mathbb Z_d$ stabilizer AME states with $N$ even and $d$ even exist only for $N\in\{2,6\}$. This strictly extends the recent canonical-graph-state theorem of Wójcik–Makuta–Bruzda–Augusiak (arXiv:2603.18193).

## Approach

Attempt `2026-12-12-codex-new-r1-d.md` excluded families of AME(8,4) states built from qubit-pair Cliffords. It used the BMS exclusion of $\mathbb F_2$-linear (qubit-pair) stabilizer AME(8,4) as its base case. The other natural stabilizer structure on a ququart is the cyclic Weyl–Heisenberg group over $\mathbb Z_4$. Its $X$ and $Z$ are two-qubit Cliffords rather than Paulis. I could find no treatment of that class beyond canonical $\mathbb Z_d$ graph states with $N\equiv 0 \pmod 4$ (Wójcik et al. 2026).

The key observation is short. For even $N$, the label group of a stabilizer AME state is the graph of a matrix $M$ whose square block minors are all units. These conditions survive reduction modulo $p$, and they also lift back by Hensel's lemma.

## Claims

Setup. Let $G$ be a finite abelian group of order $d$, with Weyl operators $W(g,\chi)=X_g Z_\chi$ on $\mathbb C^{G}$ and label group $H=G\times\hat G$. For $|\psi\rangle\in(\mathbb C^d)^{\otimes N}$ with per-party groups $G_i$, let $S(\psi)=\{v : |\langle\psi|W(v)|\psi\rangle|=1\}$. Call $\psi$ a *stabilizer state* (for $(G_i)$) if $|S(\psi)|=d^N$. This covers every common eigenvector of a maximal commuting Weyl subgroup, and it is invariant under the choice of phases. For $G=\mathbb Z_q$ write labels $(x,z)\in\mathbb Z_q^2$ with form $\omega=xz'-zx'$.

1. **[proved]** (Graph form.) Let $N=2m$ be even and $\psi$ an AME stabilizer state. For every balanced bipartition $A|B$, both projections $S\to\bigoplus_A H_i$ and $S\to\bigoplus_B H_i$ are group isomorphisms. For $G_i=\mathbb Z_q^r$ this gives $S=\{(u,Mu)\}$ with $M\in M_{2rm}(\mathbb Z_q)$ satisfying two conditions:
   - (iso) $J+M^{T}JM\equiv0 \pmod q$;
   - (mds) every square block submatrix of $M$ (block rows from $B$, block columns from $A$, blocks of size $2r$) has unit determinant.

   Conversely, every $M$ satisfying (iso) and (mds) is the label group of an AME stabilizer state.
2. **[proved]** (Mixed local groups are impossible.) If $N\ge2$ is even and an AME state is a stabilizer state for $(G_1,\dots,G_N)$, then all $G_i$ are isomorphic. In particular, an AME(8,4) stabilizer state for a mix of $\mathbb Z_4$ and $\mathbb Z_2^2$ parties does not exist.
3. **[proved]** (Reduction and lifting.) Let $N$ be even, $q=p^k$, $r\ge1$. A $\mathbb Z_q^r$ stabilizer $\mathrm{AME}(N,q^r)$ exists if and only if a $\mathbb Z_p^r$ stabilizer $\mathrm{AME}(N,p^r)$ exists. For $r=1$: a $\mathbb Z_{p^k}$ stabilizer $\mathrm{AME}(N,p^k)$ exists if and only if a prime-qudit stabilizer $\mathrm{AME}(N,p)$ exists.
4. **[proved]** (No $\mathbb Z_4$ stabilizer AME(8,4).) No AME(8,4) state is local-unitarily equivalent to a $\mathbb Z_4$ Weyl stabilizer state. The proof is elementary: Claim 1, reduction mod 2, and Bush's bound. It uses neither BMS nor the qubit AME classification.
5. **[proved, base case by cited computer-assisted result]** No AME(8,4) state is local-unitarily equivalent to a stabilizer state for any product of abelian Weyl systems on the eight ququarts. This combines Claims 2 and 4 with BMS (no $[[8,0,5]]_4$ stabilizer code, i.e. the uniform $\mathbb Z_2^2$ case). That base case is computer-assisted and is cited, not re-proved. An independent public reproduction exists (see References).
6. **[proved]** (Cyclic $\mathbb Z_d$, $N$ even.) Write $d=\prod p^{a_p}$. A $\mathbb Z_d$ stabilizer $\mathrm{AME}(N,d)$ exists if and only if a stabilizer $\mathrm{AME}(N,p)$ exists for every prime $p\mid d$. If $d$ is even, this forces $N\in\{2,6\}$; both occur for $d=2^k$. Consequences:
   - Theorem 1 of Wójcik–Makuta–Bruzda–Augusiak (no canonical $\mathbb Z_d$ graph AME state for $N=4n$, $d$ even) follows as a special case.
   - Their exclusion extends to all $\mathbb Z_d$ stabilizer states, not only graph states.
   - It also extends to $N\equiv2 \pmod 4$, $N\ge10$. They leave going beyond $N=4n$ open.
7. **[proved, numerically certified]** Explicit $\mathbb Z_4$ and $\mathbb Z_8$ stabilizer AME(6,4) and AME(6,8) states exist; they are Hensel lifts of an AME(6,2) graph matrix. AME(6,4) and AME(6,8) were already known over $\mathbb F_4$ and $\mathbb F_8$, so only the cyclic realisation is new. The lifted matrices satisfy (iso) and (mds) exactly in integer arithmetic, which is a proof by Claim 1. The state-vector check is only a floating-point sanity check.
8. **[sketch]** $\mathbb Z_4$ Weyl stabilizer states are not, in general, 16-qubit stabilizer states, so the class in Claim 4 is not contained in BMS's class. For example, the $\mathbb Z_4$ phase $i^{jk}$ between two ququarts contains a controlled-$S$ between their low-order qubits.

## Details

**Preliminaries.** The $d^{2N}$ operators $W(v)$ are a trace-orthogonal basis. Hence
$$|\psi\rangle\langle\psi| = d^{-N}\sum_v \overline{\langle W(v)\rangle}\,W(v).$$
Purity gives $\sum_v|\langle W(v)\rangle|^2=d^N$. Since $|\langle W(v)\rangle|\le1$, the condition $|S|=d^N$ is the same as saying every expectation has modulus 0 or 1.

$S$ is a subgroup. If $W(v)\psi=\lambda\psi$ and $W(w)\psi=\mu\psi$, then $W(v+w)\propto W(v)W(w)$ also has $\psi$ as an eigenvector. $S$ is isotropic: the commutation phase of $W(v),W(w)$ must be 1 on $\psi$.

The partial trace kills every $W(v)$ that is nontrivial on $B$. So $\rho_A=d^{-|A|}\sum_{v\in S,\ \mathrm{supp}\,v\subseteq A} c_v W(v|_A)$ with $|c_v|=1$. Therefore
$$\rho_A=I/d^{|A|}\iff S\cap\{v:\mathrm{supp}\,v\subseteq A\}=\{0\}. \tag{$*$}$$

**1.** Let $|A|=|B|=m$. By $(*)$ the projection $\pi_B:S\to\bigoplus_B H_i$ has kernel $\{0\}$, so it is injective. Both groups have order $d^{N}$, so $\pi_B$ is bijective, and likewise $\pi_A$. For $H_i=\mathbb Z_q^{2r}$, the map $\pi_B\pi_A^{-1}$ is a $\mathbb Z_q$-module homomorphism, i.e. a matrix $M$.

Isotropy of $(u,Mu),(u',Mu')$ reads $u^TJu'+u^TM^TJMu'=0$ for all $u,u'$, which is (iso).

For (mds), take any $m$-set $C=A'\cup B'$ with $A'\subseteq A$ and $B'\subseteq B$. The projection onto $C$ is $u\mapsto(u_{A'},(Mu)_{B'})$. It is bijective if and only if the block submatrix $M[B',A\setminus A']$ is invertible over $\mathbb Z_q$, i.e. its determinant is a unit. By $(*)$ applied to $C^c$, AME is equivalent to all these projections being injective, hence bijective. Every square block submatrix arises this way. Subsets with $|A|<m$ are contained in $m$-sets.

Conversely, let $M$ satisfy (iso) and (mds), and let $S$ be its graph. The Weyl cocycle restricted to the isotropic group $S$ is symmetric. $\mathrm U(1)$ is divisible, so there are phases $\chi$ with $v\mapsto\chi(v)W(v)$ a homomorphism on $S$. Then $P=d^{-N}\sum_{v\in S}\chi(v)W(v)$ is a projector of trace 1. Its range $\psi$ has $S(\psi)\supseteq S$, with equality by cardinality. The state is AME by $(*)$ and (mds).

**2.** By Claim 1, for every balanced split $A|B$ we have $\bigoplus_A H_i\cong\bigoplus_B H_i$. Fix $a\ne b$ and split the other $N-2$ parties into $R,Q$ with $|R|=|Q|=m-1$. Let $f$ denote the multiset of elementary divisors, viewed as an element of a free abelian group. The splits $\{a\}\cup R\mid\{b\}\cup Q$ and $\{b\}\cup R\mid\{a\}\cup Q$ give
$$f(H_a)+f(H_R)=f(H_b)+f(H_Q),\qquad f(H_b)+f(H_R)=f(H_a)+f(H_Q).$$
Subtracting gives $f(H_a)=f(H_b)$. Since $H_i\cong G_i^2$, all $G_i$ are isomorphic.

For $d=4$, a mix of $\mathbb Z_4$ and $\mathbb Z_2^2$ parties gives $\mathbb Z_4^{2a}\oplus\mathbb Z_2^{4(4-a)}$ on a 4-set. Some 4-set of an 8-set has a different count $a$ than its complement unless all eight parties are the same type.

**3.** (Only if.) Reduce Claim 1's $M$ modulo $p$. A matrix over $\mathbb Z_{p^k}$ is invertible if and only if its reduction mod $p$ is invertible. So $\bar M$ satisfies (mds) over $\mathbb F_p$, and (iso) mod $p^k$ implies (iso) mod $p$. Claim 1's converse over $\mathbb F_p$ (with $r$ $p$-dits per party) then gives the state. Equivalently, the reduction of $S$ is a Lagrangian subspace with no element supported on $\le m$ parties.

(If.) This is a Hensel lift. Suppose $J+M^TJM\equiv0 \pmod{p^j}$. Then $T:=J+M^TJM$ is an integer antisymmetric matrix, and $C:=T/p^j \bmod p$ is antisymmetric with zero diagonal. Write $C=L-L^T$ with $L$ the strictly lower part. Put $Y=-L$ and $E=(M^TJ)^{-1}Y \bmod p$; here $M$ is invertible by (mds) for the full minor. Then $M':=M+p^jE$ gives
$$J+M'^TJM'\equiv p^j(C+Y-Y^T)\equiv0 \pmod{p^{j+1}}.$$
To check the cross terms: $M^TJE=Y$ and $E^TJM=-(M^TJE)^T=-Y^T$. The lift does not change the matrix mod $p$, so (mds) persists. Iterate up to $k$.

**4.** Suppose a $\mathbb Z_4$ stabilizer AME(8,4) existed. By Claims 1 and 3 its reduction $\bar S\subseteq\mathbb F_2^{16}$ would have three properties:
- it is the graph of $\bar M$ over every balanced split;
- it is an $\mathbb F_2$-linear code over the 4-letter alphabet $\mathbb F_2^2$;
- it has length 8, $4^4$ codewords, and minimum (party) distance 5.

That is an orthogonal array OA$(256;8,4,4)$ of index 1 and strength 4 with $s=4$ levels. Bush's bound says that for $s\le t$ the number of factors is at most $t+1=5<8$. The symplectic condition is not even needed. The code below also confirms by exhaustive search that no such $\bar M$ exists, even without (iso).

Local unitaries preserve AME, so the exclusion covers the whole local-unitary orbit.

**5.** By Claim 2, all parties have the same group, either $\mathbb Z_4$ or $\mathbb Z_2^2$. The $\mathbb Z_4$ case is Claim 4. The $\mathbb Z_2^2$ Weyl system is the two-qubit Pauli group, and its stabilizer states are $\mathbb F_2$-linear stabilizer codes over $\mathbb F_4$-sized parties, i.e. $[[8,0,5]]_4$ stabilizer codes. BMS show these do not exist.

**6.** Use the CRT decomposition of $\mathbb Z_d$ Weyl operators (Hostens–Dehaene–De Moor 2005). $\mathbb C^d=\bigotimes_p\mathbb C^{p^{a_p}}$, and the label group splits as $S=\bigoplus_p S_p$. The form splits up to a unit factor on each component, which does not affect isotropy. Hence:
- $\psi$ is a $\mathbb Z_d$ stabilizer state if and only if each $S_p$ is a $\mathbb Z_{p^{a_p}}$ stabilizer group of full order;
- $S\cap\mathrm{supp}(A)=\bigoplus_p(S_p\cap\mathrm{supp}(A))$, so AME holds if and only if it holds for every $p$.

Then apply Claim 3 for each $p$. For $p=2$ and even $N$: qubit stabilizer AME states exist exactly for $N\in\{2,6\}$ (Scott 2004 / Rains 1999; the stabilizer AME(4,2) and AME(8,2) cases are also confirmed by the search below). Lifting the qubit cases gives $N=2,6$ for every $\mathbb Z_{2^k}$.

A canonical $\mathbb Z_d$ graph state is a $\mathbb Z_d$ stabilizer state, with label group generated by $(e_i,\Gamma e_i)$. Hence Wójcik et al.'s Theorem 1 is the special case $N=4n$.

**7.** See the code. $\bar M$ is the first normalized binary solution for $N=6$. The script lifts it to $\mathbb Z_4$ and $\mathbb Z_8$ and asserts (iso) and (mds) in exact integer arithmetic. It then builds the joint eigenvector of the six generators $W(e_i,Me_i)$ and checks all 20 three-party marginals.

**8.** Identify ququart $j=2b_1+b_0$. Then $i^{jk}=(-1)^{b_1c_0+b_0c_1}\,i^{b_0c_0}$. The factor $i^{b_0c_0}$ is a controlled-$S$, a third-level Clifford-hierarchy gate, so e.g. the $\mathbb Z_4$ graph state on two ququarts with edge weight 1 contains $CS|{+}{+}\rangle$ on two qubits. Its non-stabilizerness is standard but not re-derived here.

## Verification

Script: `attempts/ame-states-existence/code/cyclic_stabilizer_ame.py` (numpy only, about 1 s). Run with `python3 cyclic_stabilizer_ame.py`. Output:

```
Part 1: normalized binary graph matrices (2x2 blocks), q = 2
  N=4: block-MDS only:      2   block-MDS + isotropic (AME stabilizer): 0
  N=6: block-MDS only:      2   block-MDS + isotropic (AME stabilizer): 2
  N=8: block-MDS only:      0   block-MDS + isotropic (AME stabilizer): 0
Part 2: lifting an AME(6,2) graph matrix
  Z_4: ... state dim 4096; max |rho_A - I/64| over 20 three-party marginals = 1.39e-17
  Z_8: ... state dim 262144; max |rho_A - I/512| over 20 three-party marginals = 2.34e-17
```

**Part 1** searches all binary graph matrices with first block row and column normalized to $I$. This normalization is legitimate because $GL(2,2)=Sp(2,2)$ acts locally and preserves (iso) and (mds). The search reproduces the known facts:
- no stabilizer AME(4,2) or AME(8,2);
- stabilizer AME(6,2) exists;
- no block-MDS matrix at $N=8$ at all (Bush).

The search is exhaustive. It does not re-prove BMS, which concerns $4\times4$ blocks.

**Part 2:** the integer conditions are exact. The marginal errors are floating-point and only corroborate them.

**Not done.** No Lean formalization: the catalog has no frozen statement (`lean_status: pending`), and Core has no Weyl or stabilizer formalism. Claim 4 alone could be formalized as a finite statement about $8\times8$ matrices over `ZMod 4` plus Bush's bound. That would be a reasonable follow-up. I did not re-run BMS. I did not re-check the claims of `2026-12-12-codex-new-r1-d.md` beyond reading them; Claim 5 here is complementary to that attempt's Claim 2, which also rests on BMS.

## Dead ends

- **Odd $N$.** For $N=2m+1$ the label group need not be free: projections onto $m+1$ parties are injective but not surjective. The reduction mod $p$ can then lose the AME property. I could not prove the mod-$p$ equivalence for odd $N$. For example, whether a $\mathbb Z_4$ stabilizer AME(5,4), AME(7,4) or AME(9,4) exists is left open here. AME(5,4) itself exists over $\mathbb F_4$.
- **Non-homocyclic local groups**, such as $\mathbb Z_4\times\mathbb Z_2$ for $d=8$. Claim 2 forces all parties to share the group. However, the Weyl form does not descend to $H/pH$, because $\omega(pv,w)\ne0$ in general. So the reduction of Claim 3 does not apply. Not relevant to AME(8,4).
- **Non-stabilizer AME(8,4).** The whole argument needs amplitudes or labels that form a group, i.e. the graph form of Claim 1. For a general state, $S(\psi)$ is a proper isotropic subgroup and only injectivity survives, not the graph form. So the argument says nothing about arbitrary AME(8,4) states, whose existence remains open.

## References

- Prior attempt: `attempts/ame-states-existence/2026-12-12-codex-new-r1-d.md`. Its Claim 2 and circuit bounds use the BMS base case; this attempt adds the $\mathbb Z_4$ and mixed abelian base cases. I confirmed that attempt's literature update: Bevins–Bidav, arXiv:2608.05781 (v2, Aug 2026), construct AME(12,5) from a Hermitian self-dual $[12,6,7]_{25}$ MDS code. Projecting one party gives AME(11,5). So **the problem file's "Open small cases" list is outdated**: AME(11,5) and AME(12,5) are settled.
- S. Ball, E. Moreno, R. Simoens, "Stabiliser codes over fields of even order," arXiv:2401.06618 (v2, Sep 2024): no $[[8,0,5]]_4$ stabilizer code (abstract read; computer-assisted). An independent computational reproduction is at github.com/ekinbinboga-sudo/ame84-stabilizer-reproduction (not inspected in detail).
- J. Wójcik, O. Makuta, W. Bruzda, R. Augusiak, "On non-existence of absolutely maximally entangled canonical graph states in even local dimensions," arXiv:2603.18193 (v3, Sep 2026). I read the abstract and the HTML summary of Theorem 1 and Corollary 1. Their proof uses parity of determinants via Laplace expansion, applies only to canonical graph states with $N=4n$, and they state that extending beyond $4n$ is open.
- M. Hontarenko, K. Życzkowski, arXiv:2609.11796 (2026): $\mathbb F_q$ stabilizer AME$(2q,q)$ for odd prime powers $q$; it does not treat cyclic $\mathbb Z_{p^k}$.
- S. Gupta et al., arXiv:2612.03319 (Dec 2026): reinforcement-learning search; 68 of 70 four-party marginals maximally mixed for AME(8,4); existence still open.
- E. Hostens, J. Dehaene, B. De Moor, "Stabilizer states and Clifford operations for systems of arbitrary dimensions and modular arithmetic," Phys. Rev. A 71, 042315 (2005) (CRT decomposition).
- K. A. Bush, "Orthogonal arrays of index unity," Ann. Math. Statist. 23, 426–434 (1952).
- A. J. Scott, Phys. Rev. A 69, 052330 (2004); E. M. Rains, "Quantum shadow enumerators," IEEE Trans. Inf. Theory 45, 2361–2366 (1999) (qubit AME classification for stabilizer codes).
- **Novelty check.** Web searches run:
  - "AME(8,4) absolutely maximally entangled 2025 OR 2026";
  - "absolutely maximally entangled stabilizer states non-prime dimension Z_d Weyl-Heisenberg reduction modulo p prime power cyclic".

  Recent hits included Zenodo notes on AME(8,4) (five-cycle symmetry, support size $\ge512$, two-copy relaxation), which I did not inspect in detail. None states the mod-$p$ graph-matrix reduction for general $\mathbb Z_{p^k}$ stabilizer states or the $\{2,6\}$ classification for even $d$. The closest result is Wójcik et al. (graph states, $N=4n$), which Claim 6 contains. The reduction is elementary and may be folklore; I make no strong priority claim.
