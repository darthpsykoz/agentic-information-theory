---
problem: perfect-codes-non-prime-power
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A hypothetical radius-one perfect code on a squarefree composite alphabet admits **no nonconstant additive check**, even with arbitrary relabeling and merging of symbols separately in each coordinate. In particular its differences span the full integer lattice in the indicator encoding. For general non-prime-power $q$, the universal group for these checks has order dividing $q/\operatorname{rad}(q)$. A bound on uncovered words in mixed Hamming spaces also rules out approximate checks above explicit agreement thresholds.

In contrast, the signed ball equations have an integer solution at **every** length passing Lloyd and Heden–Roos. This proves the general denominator conjecture in Claim 7 of `2026-12-12-claude-opus-5-5-integral-relaxation.md`. Existence of an actual perfect code remains open.

## Approach

I tried to construct a tiling by first imposing a single check and then filling its fibers independently. Near each codeword the distance-three neighbors pair off single errors. For every nontrivial character of the universal group this forces the phases to sum to zero on each of exactly $x$ active coordinates. Fixing the labels of a prime-power quotient then produces mixed perfect codes, where Heden's prime obstruction applies. A modular identity for the ball operator gives a quantitative version even when some words are missed.

I also tried to force an additive check from integrality alone. A dual vector for the Bier basis of the subset lattice instead constructs signed solutions uniformly in the parameters.

## Claims

Write $V=1+n(q-1)$ and $x=V/q$. In Claims 1 and 3 let $q$ be a non-prime-power and $C$ a nontrivial radius-one perfect code. Put $t=n-x=(n-1)/q$, so $x=1+(q-1)t$.

1. **[proved]** Encode a letter by $e_a$ for $1\le a<q$ and $e_0=0$ in $\mathbb Z^{q-1}$, and concatenate to encode a word by $E(c)$. Then
$$U=\mathbb Z^{n(q-1)}/\langle E(c)-E(d):c,d\in C\rangle_{\mathbb Z}$$
has order dividing $q/\operatorname{rad}(q)$, where $\operatorname{rad}(q)$ is the product of the distinct primes in $q$. For squarefree $q$ every relation $\sum_i h_i(c_i)=\text{constant}$ on $C$ with values in any abelian group has all $h_i$ constant. This includes $(q,n)=(6,43),(10,11)$ and all Hamming lengths over such alphabets.
2. **[proved]** In a mixed Hamming space with some alphabet sizes divisible by a prime $p$ and others coprime to $p$, every packing by radius-one balls leaves a fraction at least $L/(MW+L)>0$ uncovered. Here $M$ is the ball volume and $L,W$ are explicit local counts below. This quantifies Heden's 1975 nonexistence result at radius one.
3. **[proved]** Choose any $x$ coordinates and partition each alphabet independently into $b$ classes of size $m=q/b\ge2$. Suppose some prime $p\mid q$ is absent from $m$. For **any** subset of the $b$-ary label words of minimum distance at least two, the fraction of $C$ whose labels lie outside that subset is at least the bound of Claim 2 for $x$ alphabets of size $m$ and $t$ of size $q$. In particular this applies to any prescribed sum of the labels modulo $b$.
4. **[proved]** For arbitrary $q\ge2$, $1\le j\le n$, the means of integer functions in the sum of the constant and level-$j$ Hamming eigenspaces form exactly
$$\frac{1}{D}\mathbb Z,\qquad D=\gcd(qj,q^{n-j+1}).$$
Consequently integer functions with every radius-one ball sum equal to one exist iff $x$ is integral and $V\mid q^{n-x+1}$.

## Details

### Spectral preliminaries

Let $T_i$ sum a function over the entire line in coordinate $i$, including the point itself. The closed ball operator is $B=(1-n)I+\sum_i T_i$. For equal alphabets, tensoring constants and mean-zero functions, with exactly $j$ mean-zero factors, gives level $j$ with eigenvalue $V-qj$ for $B$. These levels span the whole function space. Thus $B1_C=1$ forces the nonconstant part of $1_C$ into level $x$, so $x$ is integral. Summing over the coordinates outside any set of fewer than $x$ coordinates kills that part. A uniform codeword therefore has independent uniform letters on every such set. Here $t\ge1$ since $n>1$, so $x\ge q\ge6$. We only need three-wise independence for the local argument.

### Claim 1. Local constraints on every character

Every abelian check factors through $U$ after subtracting $h_i(0)$ from its labels. The group is finite. Otherwise the generating differences have deficient rational rank and a nonzero real linear functional annihilates them. The resulting constant sum on $C$ has variance equal to the sum of the individual variances by pairwise independence, forcing all its labels to be constant, a contradiction.

Take a nontrivial complex character of $U$. Write $z_i(a)$ for its value on the image of the $i$th coordinate generator for $a$, with $z_i(0)=1$. The product of these unit phases is constant on $C$. At least two coordinates are active (nonconstant), since every single letter occurs.

Fix $c\in C$ and an error changing $c_i$ to $a\ne c_i$. The errors $(j,b)$ with $j\ne i$, $b\ne c_j$, are paired by the distance-three neighbors of $c$ containing this fixed error. Indeed the word with both changes is covered uniquely, and minimum distance three forces its center to retain both changes and have exactly one more. Starting with the third change recovers the same triple. If $u=z_i(a)/z_i(c_i)$, the phase ratios of the two paired errors have product $u^{-1}$. Hence
$$S_i(c)=\sum_{j\ne i}\sum_{b\ne c_j}z_j(b)/z_j(c_j)
=u^{-1}\overline{S_i(c)}.$$

For active $i$, choose a base letter $d$ leaving two different phases available among the other letters. This is possible by choosing two letters of different phase and any third letter for $d$. The two identities force $S_i(c)=0$ whenever $c_i=d$. Conditionally on this event the other letters are still pairwise independent and uniform. Writing $Z_j=\sum_b z_j(b)$, the summands grouped by coordinate are $Z_j\overline{z_j(c_j)}-1$. Their complex variances add, so each is constant. Thus $Z_j=0$ for every active $j\ne i$. Using another active $i$ gives this for all active coordinates. If there are $r$ of them, the zero sum becomes
$$(n-r)(q-1)-(r-1)=0,$$
so $r=x$. This argument applies to every nontrivial character.

### Claim 1. From characters to the order of the group

Let $P$ be any nontrivial Sylow $p$-subgroup of $U$ and project the generators to $P$. Let $H_i\le P$ be the subgroup generated by the labels in coordinate $i$. These labels are uniform on $H_i$ under a uniform input letter. Indeed every character of $P$ has average one on the labels if trivial on $H_i$, and zero otherwise by the preceding argument. These are exactly the Fourier coefficients of the uniform law on $H_i$. Thus $|H_i|\mid q$.

Write $|P|=p^h$ and $\max_i |H_i|=p^k$. Averaging the support size over the characters of $P$, including the identity, gives
$$x(1-p^{-h})=\sum_i(1-|H_i|^{-1})\le n(1-p^{-k}).$$
Here exactly a fraction $1/|H_i|$ of characters are trivial on $H_i$, by duality for $P/H_i$. If $h>k$, then
$$t p^k\ge n-xp^{k-h}\ge n-x/p\ge n/2.$$
But $p^k\mid q$ and $q$ has another prime factor, so $t p^k\le tq/2=(n-1)/2$. Hence $h=k$.

Now fix any codeword and restrict each coordinate to the letters having the same projected label as that codeword. This box has alphabet sizes $q/|H_i|\ge2$. Its internal centers form a mixed perfect code. Indeed the sum of the labels is constant throughout the box and on the code, so correcting at most one letter cannot change that letter's label. Some $H_i=P$, while some $H_j\ne P$ since a nonidentity character has only $x<n$ active coordinates. If $p^h$ absorbed the entire $p$-part of $q$, the two corresponding alphabet sizes would disagree on divisibility by $p$, impossible by Claim 2 (also Heden 1975). Thus $p^{h+1}\mid q$. Multiplying over the Sylow subgroups proves Claim 1.

### Claim 2. Counting uncovered words modulo a prime

Let the mixed alphabet sizes be $r_i\ge2$ and $M=1+\sum_i(r_i-1)$. Put $I_p=\{i:p\mid r_i\}$, assumed nonempty and proper, and $T=\sum_{i\in I_p} T_i$. Define $a=1-M^{p-1}\pmod p$. Let $L$ count entries different from $a$ modulo $p$ in the following list of length $M$.

- one copy of $|I_p|$,
- $r_i-1$ copies of $1$ for each $i\in I_p$,
- $r_i-1$ copies of $0$ for each $i\notin I_p$.

In particular $L>0$. Let $W$ count the nonzero off-diagonal entries modulo $p$ in one column of $B^{p-1}$. All columns have the same count by transitivity. One can upper bound $W$ by the size of a radius-$(p-1)$ ball minus one.

The line operators commute and $T_i^2=r_iT_i$. Thus over $\mathbb F_p$ the binomial theorem and Fermat's identity give $B^p=B-T$. For a packing with indicator $f$, let $u=1-Bf$ be the indicator of uncovered words. Then
$$Tf=Bf-B^{p-1}Bf=a\mathbf1+(B^{p-1}-I)u\pmod p.$$
On a packed ball, $Tf$ has exactly the displayed list of values, since the only center visible along any line is the ball's center. At each of the $L$ exceptional words a hole must contribute a nonzero off-diagonal entry. Each hole can do this at most $W$ times. With $K$ centers and $N$ words, $LK\le W(N-MK)$, proving the bound. No division by $W$ is needed.

### Claim 3. Approximate checks

Each fixed label word gives a box of size $m^xq^t$, with internal ball volume
$$M=1+x(m-1)+t(q-1)=mx.$$
The centers inside pack the box irrespective of centers outside. By Claim 2 there are at most $(1-\epsilon)m^xq^t/M$ such centers for $\epsilon=L/(MW+L)$. A distance-two label set has size at most $b^{x-1}$ by puncturing. Multiplication gives at most $(1-\epsilon)q^n/V$ codewords, as required.

For the two open examples take $b=p$. The last column gives a lower bound on the fraction violating the proposed check.

| $q$ | $n$ | $x$ | $b$ | $M$ | $L$ | $W$ | $\epsilon$ |
|---|---|---|---|---|---|---|---|
| 6 | 43 | 36 | 2 | 108 | 72 | 107 | $2/323$ |
| 6 | 43 | 36 | 3 | 72 | 36 | 2451 | $1/4903$ |
| 10 | 11 | 10 | 2 | 50 | 40 | 49 | $4/249$ |
| 10 | 11 | 10 | 5 | 20 | 10 | 1555 | $1/3111$ |

For example $p=2$ gives $W=M-1$. For larger primes the script starts with the point mass at the all-zero word and iterates $B$ modulo $p$ exactly $p-1$ times. A word at weight $i$ in a block of length $s$ and alphabet size $r$ has $i,i(r-2),(s-i)(r-1)$ neighbors at weights $i-1,i,i+1$. This gives the exact column by two block weights. Each weight pair is counted with its product of shell sizes.

### Claim 4. The exact lattice of means

For an integer function $F=\alpha\mathbf1+G$ with $G$ at level $j$, applying $B-(V-qj)I$ shows $qj\alpha\in\mathbb Z$. Fixing any $j-1$ letters and summing over the rest shows $q^{n-j+1}\alpha\in\mathbb Z$. This proves necessity. We construct the mean $1/D$.

Call $S=\{s_1<\cdots<s_l\}\subseteq[n]$ standard if $s_i\ge2i$. On the $k$-subsets $A$ of $[n]$, the Bier basis consists of the functions $1_{S\subseteq A}$ for standard $S$ of size at most $\min(k,n-k)$. This is an **integer** basis. For completeness, induct on $n$, treating $k=0$ directly. For $k\le n/2$, split rows and columns by containing $n$, putting those without it first. The top right block is zero and the diagonal blocks are the corresponding matrices for $(n-1,k)$ and $(n-1,k-1)$. At $n=2k$ no standard $k$-set avoids $n$, as required. For $k>n/2$, complement the row sets and expand $1_{S\cap A^c=\varnothing}$ by inclusion-exclusion on subsets of $S$. They are all standard and the change is triangular with diagonal $\pm1$, reducing to the smaller layer $n-k$ at the same $n$.

Take integer weights $w_A$ on $j$-sets dual to the empty-set basis vector. Thus $\sum_A w_A=1$ and the sums over supersets of each nonempty standard $S$ of size at most $\min(j,n-j)$ vanish. For **every** $h$-set $H$ with $h\le\min(j,n-j)$ we have
$$\binom jh\ \bigg|\ \sum_{A\supseteq H}w_A.$$
Indeed expand the point mass of $H$ on the $h$-layer in its integer basis. Sum that expansion over all $h$-subsets of $A$. Each basis function becomes $\binom{j-|S|}{h-|S|}1_{S\subseteq A}$. Pairing with $w$ leaves only the empty-set term.

Set
$$G(z)=\sum_{|A|=j}w_A\prod_{i\in A}(1-q\,1_{z_i=0}).$$
Each product lies at level $j$. The constant term in the expansion in zero indicators is one, and the coefficient for a nonempty $H$ is $(-q)^h\sum_{A\supseteq H}w_A$. For $h>n-j$ this is divisible by $D$ immediately. For $1\le h\le\min(j,n-j)$ it suffices that $D\mid q^h\binom jh$. For each prime $p\mid D$ we have $p\mid q$ and
$$v_p\left(q^h\binom jh\right)\ge h v_p(q)+v_p(j)-v_p(h)\ge v_p(qj),$$
using $h\binom jh=j\binom{j-1}{h-1}$ and $v_p(h)\le h-1$. Thus $F=(1-G)/D$ is integral with the desired mean. Multiples give the whole lattice.

For $Bf=1$ the required mean is $1/V$, and a constant integer solution is impossible. Taking $j=x$ gives the stated equivalence. For $q=p^e$, localization at $p$ gives precisely $k_p(n,j;p^e)=\min(e+v_p(j),e(n-j+1))$ in the previous attempt's notation, since the two necessary integrality tests work over $\mathbb Z_{(p)}$ as well.

## Verification

Run `python3 -B attempts/perfect-codes-non-prime-power/code/check_signed_and_mixed.py` from the repository root. The [standard-library script](code/check_signed_and_mixed.py) checks the 216 local error pairs in a ternary Hamming code, solves the dual systems by exact rational elimination for $1\le j\le n\le8$, and checks integrality and the adjacency equation on every zero pattern for $2\le q\le12$ (396 witnesses). It checks the modular operator identity on a point mass for all multisets of 2–5 alphabet sizes from 2 through 6 and $p=2,3,5$ (738 checks). Transitivity gives the remaining columns. It also computes the four exact fractions above. These are finite cross-checks of the proofs. They do not search for a perfect code. The catalog has `lean_status: pending` and no paired Lean statement. No formal verification or independent review is claimed.

## Dead ends

- A construction by a single abelian check followed by arbitrary choices within the fibers is impossible for squarefree $q$. For nonsquarefree alphabets, smaller checks can leave every prime present in each fiber. The argument does not rule those out. The order estimate uses a maximum subgroup size, since one coordinate's labels can span several dimensions.
- Passing from signed solutions to codes would require nonnegativity. For $q=6,n=7$, the signed criterion holds despite the classical Latin-square obstruction. Nothing in the basis expansion controls the signs. Conversely, the local pairing proof uses unique coverage and supplies no reason why a general perfect code must have any check.
- The quantitative bound applies to a proposed check on $x$ balanced coordinates. It gives no global contradiction for codes that spread their labels widely. Radius two is also untouched.

## References

- `2026-12-12-codex-new-r1-h.md` gives the radius-two root-gap obstruction and discusses additive codes at radius one. Claim 1 excludes even containment in a single nontrivial abelian check for squarefree alphabets.
- `2026-12-12-claude-opus-5-5-integral-relaxation.md`, Claims 3–7. Claim 4 above replaces the finite scan and block certificates with a uniform construction.
- O. Heden, [A generalised Lloyd theorem and mixed perfect codes](https://journals.msp.org/mscand/article/download/2085/2084/2116), Math. Scand. 37 (1975), 13–26, p. 13, condition (ii). This already excludes exact mixed perfect codes with different prime supports at radius one.
- O. Heden and C. Roos, [The non-existence of some perfect codes over non-prime power alphabets](https://doi.org/10.1016/j.disc.2011.03.024), Discrete Math. 311 (2011), 1344–1348, Theorem 1 and example. Their necessary condition becomes sufficient for signed solutions.
- O. Heden and D. S. Krotov, [On the structure of non-full-rank perfect codes](https://arxiv.org/pdf/1001.0001), Sections 2–3, for the finite-field decomposition and combining constructions.
- G. J. M. van Wee, [thesis](https://pure.tue.nl/ws/files/1995874/353803.pdf), chapters 3, 5 and 6, especially the counting of uncovered neighbors for packings and the binary/ternary bounds. The $p=2$ argument is related to this parity method. The operator power above works also when the sizes have the same parity, for example 2 and 6.
- J. E. Ducey et al., [Integer diagonal forms for subset intersection relations](https://arxiv.org/pdf/2310.09227), v2, Definition 1.2 and Theorem 1.3 for the Bier matrix.

I searched for perfect codes over non-prime-power alphabets with rank, kernel, mixed divisibility and parity checks, mixed packing bounds with uncovered words, and signed Hamming tilings with Heden–Roos, Smith forms and Bier bases. I found no version of the universal group bound, the general prime hole count or the signed sufficiency statement in the sources checked. This is a limited novelty check.
