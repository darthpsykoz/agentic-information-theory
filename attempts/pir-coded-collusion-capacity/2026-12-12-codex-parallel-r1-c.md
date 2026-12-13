---
problem: pir-coded-collusion-capacity
date: 2026-12-12
attempter: codex-parallel-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I get \(4/9\le C(4,2,2,3)\le64/133\), improving the geometric lower benchmark \(16/37\). For two files and two colluders I obtain the exact storage-field-linear capacity for every \(N\ge K+2\), with a strict quantitative loss on non-GRS codes. The two arguments also give exact multi-file results.

## Approach

The frozen `PirCodedCollusionCapacity.Statement` concerns only the infimum over file counts, already proved in `Solutions/PirCodedCollusionCapacity.lean`. I tried to determine the finite-file capacity by comparing the ranks of projected answer spaces across demands. This works over the storage field. For arbitrary answers I instead extended the earlier binary scheme by extracting *one file's* local query information from each independent copy.

Use `HasMDSTPIRRate` conventions throughout, including fixed answer alphabets, the same scalar generator for all stripes and files, uniform finite randomness and zero error. In the extension to a request for \(P\) of \(M\) files, privacy hides the entire set and the rate numerator is \(P\) file sizes. Write \(C_P\) for this capacity and \(C_P^{\rm lin}\) for the subclass where local answers are linear over the storage field (allowing injective recoding). Both optimize over fields and codes unless specified. \(C_1=C\).

## Claims

1. **[proved]** For \(1\le P\le M\),
   \[
   C_P(4,2,2,M)\ge\frac{8P}{8P+5(M-P)},
   \]
   with equality for \(2P\ge M\). At \(P=1,M=3\) this gives \(4/9\), with the upper bound in the Summary from the November 30 attempt.
2. **[proved]** For \(K\ge2,\ N\ge K+2,\ T=2\), put
   \[
   \rho=\frac{NK+N-2K}{N(N-1)}.
   \]
   Then \(C_P^{\rm lin}(N,K,2,M)=(1+\rho(M-P)/P)^{-1}\) for \(2P\ge M\). In particular the two-file single-demand value is \(N(N-1)/(N^2+KN-2K)\). For arbitrary \(M\), \(C_1^{\rm lin}\le(\sum_{i=0}^{M-1}\rho^i)^{-1}\).
3. **[proved]** For a fixed scalar MDS generator not equivalent to a generalized Reed–Solomon (GRS) code, allowing the evaluation point at infinity, both upper bounds in Claim 2 hold with
   \[
   \rho'=\rho+\frac{N-K}{N(N-1)\max(K,N-K)}.
   \]
   Thus even unbounded striping cannot approach the optimal two-file linear rate on such a code.

## Details

**Proof of Claim 1.** Use the four-server \(\mathbb F_4\) generator and binary query spaces \(R_n\) of `2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md`. From a query extract, for file 1, its projection \(Y_n\) and its pure part \(Z_n=\{v:(v,0)\in R_n\}\). The pair \((Y_n,Z_n)\) is a function of that server's query. Its joint law at any two servers is identical whether file 1 is wanted or unwanted. Use the full four-server experiment with file 1 requested for each wanted file and the experiment requesting file 2 for each unwanted file, independently. Thus the joint observations of any two servers have the same product law for all requests.

Each \(Y_n\) has binary dimension two. The \(Z_n\) dimensions are \(1,1,1,2\). For a wanted file the eight projected bits determine the file, since one can set the other file to zero in the old decoder. For an unwanted file the five pure bits determine all eight projected bits. Indeed a change annihilating its pure bits changes at most the three mixed outputs in the old scheme. The map from the wanted file to its five pure and three mixed contributions is bijective by the preceding injectivity and dimension eight. A nonzero change in the mixed outputs could therefore be canceled by changing the wanted file, contradicting correctness.

Choose bases canonically from the observed subspaces, extending each pure basis. Take \(h\) parallel copies with the same queries on disjoint stripes, \(2^h\ge M\), and pack each bit position across copies into one \(\mathbb F_{2^h}\) symbol. This leaves storage over \(\mathbb F_4\) with \(2h\) stripes. Download every pure symbol. At each of the first three servers also download a fixed \(P\times M\) Vandermonde matrix times the vector of remaining symbols, one per file. Remove the now known unwanted contributions and invert the desired columns. This uses \(5M+3P\) symbols for \(8P\) desired symbols. The combining rule is demand-independent. For three files and one request take \(h=1\) and use XOR, since a single all-ones row suffices. This costs \(4,4,4,6\) bits.

For the converse let \(S\) be the requested set and \(B=S^c\). If \(0<|B|\le P\), a second demand can include all of \(B\). Condition on \(W_S\) and the seed, taking independent uniform files. Write \(b=H(W_B)\), \(A\) for first-demand answers and \(A'\) for second-demand answers. Average entropies over distinct server labels \(i,j,k,l\). Write \(x=H(A_j)\), \(z=H(A_k\mid A_j,S_i)\) in this conditional notation, with \(S_i\) server \(i\)'s storage of \(B\). Both quantities agree under the two demands by pair privacy, since for fixed seed the entropies depend only on the indicated queries. Then
\[
 H(A_{[4]})\ge 2x+z,\qquad b\le4x,\qquad b/2\le x+2z.
\]
The first uses independent shares at \(i,j\) and replaces \(A_i\) by \(S_i\) in the third term. The others use decoding \(B\) under the second demand, first directly and then given \(S_i\), which determines \(A'_i\) and leaves \(b/2\) bits unknown. Thus \(H(A_{[4]})\ge5b/8\). Restoring the decoded \(W_S\) adds its full entropy. For \(B=\varnothing\) correctness alone suffices.

**Proof of Claim 2.** Fix any subset of files to retain. For each seed project each server's answer rows to these files, giving subspaces \(Y_n\) of a common stripe-coordinate space \(E\). With generator columns \(g_n\), write
\[
 J=\sum_n Y_n\otimes g_n,\quad r=\dim J,\quad
 a_n=\dim Y_n,\quad A=\sum_n a_n,\quad
 p_{ij}=\dim(Y_i\cap Y_j),\quad p=\operatorname{avg}_{i<j}p_{ij}.
\]
Here \(r\) is the answer rank after the discarded files are given. Two demands \(U,V\) have equal expected \(A,p\) by privacy. I claim
\[
 \mathbb E r_U\ge\rho\,\mathbb E r_V. \tag{1}
\]

For any \(K+1\) servers \(B\), the rank on \(B\) is \(\sum_{i\in B}a_i-c_B\), where \(c_B=\dim\bigcap_{i\in B}Y_i\). Indeed the columns have one relation up to scale with all coefficients nonzero. Coordinate by coordinate every relation of lifted rows is that relation times a common vector in the intersection. Averaging and bounding \(c_B\) by the mean pair intersection inside \(B\) gives \(r\ge(K+1)A/N-p\).

Conversely the lift map from \(\bigoplus_jY_j\) has kernel dimension \(A-r\). Restricted to \(\bigoplus_j(Y_i\cap Y_j)\) its image lies in \(Y_i\otimes F^K\). Hence \(\sum_{j\ne i}p_{ij}\le (K-1)a_i+A-r\). Sum over \(i\) to get
\[
 p\le\frac{(K-1)A+N(A-r)}{N(N-1)}. \tag{2}
\]
Use the first bound on \(U\), (2) on \(V\), and transfer the means. The result is \(\mathbb E r_U\ge [K(N-2)\mathbb E A_V+N\mathbb E r_V]/[N(N-1)]\), proving (1) since \(A_V\ge r_V\).

For \(2P\ge M\) retain the complement of the first request and let the second request include it. Its rank is the full remaining file size. The first transcript rank before projection equals its projected rank plus the requested size, because correctness puts all requested coordinate functionals in the row span (they annihilate the answer kernel). This proves the upper bound since log alphabet sizes in field units dominate rank. For single-file demands in order \(1,\ldots,M\), let \(d_i\) be expected rank for demand \(i\) retaining files \(i,\ldots,M\), in file units. Project away \(i\) and apply (1) to demands \(i,i+1\). Thus \(d_i\ge1+\rho d_{i+1}\), with \(d_M=1\).

For completeness here is a fixed-alphabet implementation of Sun–Tao–Xu–Zhang's GRS construction (Theorems IV.4 and V.2). Use \(L=\binom NK\) stripes and Vandermonde storage at distinct \(\alpha_n\). Set \(\sigma=\binom{N-2}{K-2}\), \(\mu=\binom{N-2}{K-1}\), \(d=\sigma+\mu\). For each wanted file use at server \(n\) the coordinate rows indexed by \(K\)-sets containing \(n\). For each unwanted file use \(\sigma\) common coordinate rows and \(\mu\) rows \(e_j+\alpha_n f_j\), using distinct fresh coordinates for all \(e_j,f_j\). This fits since \(\sigma+2\mu\le L\). Independently per file apply a uniform invertible stripe transformation and independently permute the \(d\) rows locally. At two servers exactly \(\sigma\) rows coincide in a uniform partial matching and all distinct rows are independent in either experiment. This proves privacy by transitivity of the invertible group.

The \(Nd=KL\) wanted values recover the file by MDS. For unwanted values take all rows from the first \(K\) servers and the \(\mu\) noncommon rows at server \(K+1\). These suffice by interpolation in degrees \(K-1,K\), respectively. To handle the unknown permutation, fix an invertible mixing of the \(d\) rows at server \(K+1\) whose first \(\mu\) rows have every maximal minor nonzero (extend a Vandermonde matrix). After subtracting the predictable common rows these \(\mu\) outputs recover the needed rows. Use a sufficiently large field throughout. Download these designated positions for every file, and combine each remaining position across files by the \(P\times M\) rule above. The designated count per file is \(Kd+\mu=\rho KL\), as required.

**Proof of Claim 3.** Work seedwise on \(U\). Define
\[
 \delta_B=r-\sum_{n\in B}a_n+c_B,\quad
 D=\operatorname{avg}_B\delta_B,\qquad H=p-\operatorname{avg}_B c_B .
\]
Both are nonnegative and \(r=(K+1)A/N-p+D+H\). We show
\[
 A/N-p\le (N-K)D+KH. \tag{3}
\]

Choose a uniform ordered partition into a basis of \(K\) servers, one more server \(t\), a server \(f\), and the rest. Normalize the basis to the identity and column \(t\) to all ones by row operations and column scalings, preserving all lift ranks. Write \(B\) for basis plus \(t\), and \(\beta\) for column \(f\). Among the remaining \(N-K-2\) servers choose \(e\) with column \(\alpha\) such that the three vectors \(\mathbf1,1/\alpha,1/\beta\) are independent (entrywise reciprocals).

Indeed all entries outside the basis are nonzero and all two-row two-column minors there are nonzero by MDS. If no such \(e\) exists, writing \(x_i=1/\beta_i\), every extra column other than \(t\) is proportional to \((1/(x_i-y))_i\) for some \(y\), with all \(x_i,y\) distinct. Together with \(t\) this is GRS. The polynomials \(\prod_{j\ne i}(X-x_j)\) form a basis, evaluate diagonally at the \(x_i\), give the indicated columns up to scaling at the \(y\)'s, and give all ones at infinity. Thus the non-GRS hypothesis also entails \(K,N-K\ge3\).

Pick a uniform basis index \(i\), and put \(B'=(B\setminus\{i\})\cup\{e\}\). For \(v\in Y_f\) require \(v\otimes \beta\) to lie in the lifted spans of both \(B,B'\), costing codimension at most \(\delta_B+\delta_{B'}\) in \(Y_f\). In coordinate \(i\) the second membership gives \(v=x+y\) with \(x\in Y_e,\ y\in Y_t\), absorbing nonzero scalars. Choose this decomposition linearly. Require \(x\otimes \alpha\) to lie in the span of \(B\), costing at most another \(\delta_B\). By the two memberships in the span of \(B\) there are \(z,w\in Y_t\) with
\[
 \alpha_j x-z,\ \beta_j v-w\in Y_j,\qquad
 y+z/\alpha_j-w/\beta_j\in Y_j\cap Y_t
\]
for each basis index \(j\), the last inclusion by subtraction.

Extend row \(i\) to three independent rows of \((\mathbf1,1/\alpha,1/\beta)\). Inverting shows \(w\) belongs to the sum of the three corresponding intersections \(Y_j\cap Y_t\). Modulo \(Y_i\) this sum has dimension at most \(\sum_{j\in B\setminus\{t\}}(p_{jt}-c_B)\), since every intersection contains the common one. As \(\beta_i v-w\in Y_i\), we get
\[
 a_f-p_{if}\le 2\delta_B+\delta_{B'}+
 \sum_{j\in B\setminus\{t\}}(p_{jt}-c_B).
\]
Averaging gives (3). Indeed \(i,f\) are uniform distinct labels, the sum averages to \(KH\), and the chosen \(\delta_{B'}\) is bounded by the sum over all \(N-K-2\) candidates, each uniform in a random ordering before selection.

Thus the first rank bound gains \(c(A/N-p)\) for \(c=1/\max(K,N-K)\). Substitution of (2) now gives numerator \(K(N-2-c)\mathbb E A_V+N(1+c)\mathbb E r_V\) over \(N(N-1)\). The first coefficient is positive, so (1) holds with \(\rho'\). The same decoding arguments finish the proof.

## Verification

The first construction uses independent **file** seeds, preserving correlations across servers within a file. I checked the six base templates' (projected, pure) ranks, always \((8,5)\) for wanted and \((5,5)\) for unwanted. Reproduce in this directory with Python 3, using the earlier referee's exact binary routines. This checks ranks only.

```python
from pathlib import Path
exec(Path("code/referee_8_13_independent.py").read_text().split("def in_span")[0])
for k in (0, 1):
    for t in TEMPL:
        whole, pure = {}, {}
        for n, r in enumerate(t):
            for v in r:
                insert(whole, LIFTA[n][v[k]])
                if not v[1-k]:
                    insert(pure, LIFTA[n][v[k]])
        print(k, len(whole), len(pure))
```

At \(M=2,P=1,N=4,K=2\) the formulas recover \(8/13\) and \(3/5\). At \(N=5,K=3\) the linear value is \(10/17\), below the unrestricted upper bound \(3/5\). Claim 3 uses only nonnegative rank losses, including the cost of selecting a favorable column. No symmetry of the fixed code or answer lengths is assumed.

Sol High (gpt-6.2-sol), 2026-12-12, formalized the per-seed linear algebra in [LiftedRanks.lean](../../lean/InfoTheory/Solutions/PirCodedCollusionCapacitySupport/LiftedRanks.lean). This extends the \((N,K)=(4,2)\) rank lemmas from the December 6 Lean converse attempt. For any scalar generator satisfying the catalog's `IsMDSGenerator`, `liftedSum_mds_subset_rank` proves the exact rank on each \(K+1\)-server subset, and `liftedSum_mds_subset_lower_bound` gives \(r+c_B\ge\sum_{i\in B}a_i\). For arbitrary storage columns, `liftedSum_rank_add_ordered_intersections_le` proves \(Nr+\sum_{i,j}p_{ij}\le(N+K)A\), with the diagonal contributing \(A\). This is the summed form of (2). The circuit proof works stripe by stripe and identifies the entire relation space with the common intersection.

Both commands passed from `lean/` on Lean 4.36.0:

```sh
lake build InfoTheory.Solutions.PirCodedCollusionCapacitySupport.LiftedRanks
lake env leanchecker InfoTheory.Solutions.PirCodedCollusionCapacitySupport.LiftedRanks
```

The module's transitive axiom audit permits only `propext`, `Classical.choice` and `Quot.sound`. From the repository root, `python3 scripts/verify_proof.py --verify pir-coded-collusion-capacity` also passed for the existing asymptotic theorem.

The complete finite-file claims remain unverified in Lean. In Claim 2, the outstanding steps include averaging the subset bound and converting `HasMDSTPIRRate` with storage-field-linear answers into these subspaces. That conversion needs a rank identity after projecting away decoded files, a bound by the fixed download alphabets, and transfer of the seed-summed rank statistics by query privacy. The multi-file construction in Claim 1, the achievability in Claim 2 and the non-GRS improvement in Claim 3 remain hand proofs.

## Dead ends

The rank comparison fails for subfield-linear answers. Multiplication by a column coefficient need not preserve \(Y_i\), invalidating both the common-intersection formula and the restriction of the lift image to \(Y_i\otimes F^K\). The earlier \(8/13\) example already contradicts (1) as a universal converse via its rate. Also the independent-file construction pays five symbols per unwanted file. For \(M=4,P=1\) it gives only \(8/23<64/175\). The exact three-file single-demand value and general unrestricted finite-file capacity remain open.

## References

I searched for “MDS-TPIR” with “linear capacity”, “two files”, “multi-file”, “subfield”, “4/9”, “16/37” and 2026 converse terms, and for the systematic Cauchy characterization. I found no matching general-\(K\) linear converse, strict non-GRS penalty or three-file \(4/9\) construction in these checks. This is not a priority claim.

- [Sun–Jafar, §7.4.1](https://arxiv.org/pdf/1701.07807), Theorem 4 and (204)–(224), recursive unrestricted converse.
- [Sun–Tao–Xu–Zhang v1](https://arxiv.org/html/2603.10769v1), §§IV–V, VI and VIII, especially IV.4, V.1–2, VI.5–6. The GRS rates and multi-file combining trick are theirs. VI.5 gives the full-pair linear converse for \(K=2\), VI.6 concerns adjacent pairs. Claim 2 extends the converse to \(K>2\).
- [Sun–Zhang v1](https://arxiv.org/html/2610.37412v1), introduction, Definition II.1 and Theorem III.1 on full support-rank, and [ISIT 2026 abstract](https://cris.technion.ac.il/en/publications/refinement-for-multi-file-mds-tpir/) on refinement.
- [Roth–Seroussi abstract](https://cris.technion.ac.il/en/publications/on-generator-matrices-of-mds-codes/) and [Construction of non-generalized Reed-Solomon MDS codes, §2](https://arxiv.org/pdf/2507.20559) for the Cauchy criterion. The direction needed above is shown directly.
- Prior attempts read, including the source of the rank inequalities (linear-cap assembly and Lean converse) and the binary templates (subfield scheme and structure):
  - `2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md`
  - `2026-12-01-claude-audit.md`
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-03-codex-attack-pir.md`
  - `2026-12-03-codex-publication-r2-c-audit.md`
  - `2026-12-03-codex-wave-pir.md`
  - `2026-12-05-sol-lit-audit.md`
  - `2026-12-06-claude-opus-5-5-coset-rigidity.md`
  - `2026-12-06-claude-opus-5-5-full-paper-draft.md`
  - `2026-12-06-claude-opus-5-5-lean-assembly-8-13-and-fq-linear-cap.md`
  - `2026-12-06-claude-opus-5-5-lean-converse-8-13.md`
  - `2026-12-06-claude-opus-5-5-referee-8-13.md`
  - `2026-12-06-claude-opus-5-5-referee-full-paper.md`
  - `2026-12-06-claude-opus-5-5-subfield-scheme-8-13.md`
  - `2026-12-06-claude-opus-5-5-subfield-structure-and-n5-obstructions.md`
