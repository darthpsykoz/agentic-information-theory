---
problem: normality-binary-linear-codes
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The main result is a formal one. The sharp local bound is now proved in Lean 4 against the frozen definitions: $N^{(i)} \le \max(2R+1,\ 2R+\lceil \mathrm{wt}(w)/2\rceil - t)$, where $t$ is the multiplicity of $i$ and $w$ is any codeword with $w_i = 1$. As a consequence, **every binary linear code that has a nonzero codeword of weight at most 4 is normal**. In particular every code with $d \le 4$ is normal, as a machine-checked theorem (`InfoTheory.PaperProofs.NormalityHalfFlip`). The bound itself is not new: it appeared informally in the Gemini 2026-12-01 file and the codex 2026-12-11 file. Before this attempt the formal base reached only weight $\le 3$.

On the open case $d = 5$, I give an exact if-and-only-if criterion for an unacceptable coordinate on a weight-5 codeword. It is stated in terms of the coset-distance function of the *outside* columns. One corollary: if a nonzero dual codeword has support inside the support of a weight-5 codeword, then all five coordinates are acceptable. The problem is not resolved. The "at most one / fewer than five unacceptable coordinates per weight-5 support" question remains open (see Dead ends).

## Approach

Hou (1990) settles $R \le 3$, Hou (1991) settles $d \ge 2R-1$, and the local-weight arguments settle $d \le 4$. That leaves $d = 5$ as the first open minimum distance, the case where Kilby–Sloane's proof was flawed. I first put the $d \le 4$ step on a formal footing. To do so I extended the sliding argument of `NormalityConstantBlock` (2026-12-08 Claude file) with the half flip from `2026-12-01-gemini-4-neon-search-and-structure.md`, Claim 2, as used in `2026-12-11-codex-scheduled.md`. I then tried to get a proof of $d = 5$ normality from an exact description of what a single unacceptable weight-5 coordinate forces.

## Claims

1. **[proved]** (Lean: `exists_pair_half_flip`, `normAt_le_half_flip`, `normAt_le_of_weight_le`, `normAt_le_of_mem_weight_le_four`, `isNormal_of_weight_le_four` in `lean/InfoTheory/PaperProofs/NormalityHalfFlip.lean`.)
   - *Setup.* Let $C\le\mathbb F_2^n$ be linear with covering radius $R$. Let $i$ be a coordinate and $T$ a set of $t$ coordinates on which every codeword equals its $i$-th entry. Let $w\in C$ with $w_i=1$, and put $h=\mathrm{wt}(w)-\lfloor \mathrm{wt}(w)/2\rfloor=\lceil \mathrm{wt}(w)/2\rceil$.
   - *Main statement.* For every $x$ there are $c_0\in C_0^{(i)}$ and $c_1\in C_1^{(i)}$ such that one of the following holds:
     - $d(x,c_0)+d(x,c_1)\le 2R+1$;
     - $t\le R$ and $d(x,c_0)+d(x,c_1)+t\le 2R+h$.
   - *Consequences.*
     - $N^{(i)}\le\max(2R+1,\,2R+\lceil \mathrm{wt}(w)/2\rceil-t)$.
     - $i$ is acceptable when $\mathrm{wt}(w)\le 2t+2$.
     - A coordinate on a codeword of weight $\le4$ is acceptable.
     - A code with a nonzero codeword of weight $\le 4$ is normal.
   - *Comparison.* This improves the formal bound $\max(2R+1,\,2R+\mathrm{wt}(w)-2t)$ of `NormalityConstantBlock` whenever $\mathrm{wt}(w)\ge 2t+3$. It is the bound of `2026-12-11-codex-scheduled.md`, Claim 2, which is sharp by the product construction there.
2. **[proved]** (Folklore-level syndrome form; Etzion–Greenberg–Honkala 1993 use deleted-column distances.)
   - *Notation.* Let $H$ be a parity-check matrix with columns $h_k$. Let $D$ be the coset-weight function, and $D_{-i}$ the coset-weight function with column $i$ deleted ($\infty$ if unreachable).
   - *Statement.* $i$ is unacceptable iff $D(s)+D_{-i}(s)\ge 2R+2$ for some syndrome $s$.
3. **[proved]** (Exact profile of a weight-5 unacceptable coordinate.)
   - *Setup.* Let $c\in C$ have weight 5 and support $S$, and let $O=[n]\setminus S$. Let $D_O$ be the coset-weight function of the columns in $O$. For $p\subseteq S$ put $\nu_p=\sum_{j\in p}h_j$, so $\nu_S=0$.
   - *Statement.* For $i\in S$, the following are equivalent:
     - (a) $i$ is unacceptable, that is, $N^{(i)}=2R+2$;
     - (b) there is a syndrome $s$ with $D_O(s)=R-1$ and $D_O(s+\nu_p)\ge R-2+|p|$ for every nonempty $p\subseteq S\setminus\{i\}$.
   - *Moreover.* Every such $s$ has $D_O(s+h_j)=R-1$ for all $j\in S\setminus\{i\}$.
   - *In word form.* There is a word $x$ vanishing on $S$ with $d(x,C_0^{(i)})=R-1$ and $d(x,C_1^{(i)})=R+3$. For each $j\in S\setminus\{i\}$ there is a codeword $b_j$ with $b_j|_S=e_j$ and $d(x,b_j)=R$. Gemini 2026-12-01, Claim 5 already gives the word form. The new content here is:
     - the full lower profile $D_O(s+\nu_p)\ge R-2+|p|$ for all $p$, including $|p|=2,3,4$;
     - the converse (b)$\Rightarrow$(a).
4. **[proved]** (Corollary of Claim 3.)
   - *Statement.* Let $c$ be a weight-5 codeword with support $S$. If the restriction $C|_S$ is not all of $\mathbb F_2^S$, then every coordinate of $S$ is acceptable.
   - *Equivalent form.* The hypothesis holds iff $C^\perp$ has a nonzero word supported inside $S$, necessarily of weight 2 or 4.
   - *Consequence.* A code is normal if one of its weight-5 codewords has a dual codeword of weight $\le 4$ inside its support.
5. **[numerical]** The criterion of Claim 3 matches direct norm computation with 0 mismatches. It was tested on 153,915 (weight-5 support, coordinate) pairs from 2,969 random codes and on three explicit codes with unacceptable weight-5 coordinates (17 unacceptable pairs in total). No weight-5 support has two unacceptable coordinates in any tested code. This agrees with Gemini's conjecture but is weak evidence for it.

## Details

**Claim 1.**
- *Sliding step.* Let $A,B$ be the least distances from $x$ to $C_0, C_1$ measured outside $T$. The sliding step of `NormalityConstantBlock` gives $A+B+t\le 2R+1$ unless $A+t\le R$ or $B+t\le R$.
- *Half flip.* For any word $y$, choose $P\subseteq\mathrm{supp}(w)$ with $|P|=\lfloor \mathrm{wt}(w)/2\rfloor$, and cover $y+\mathbf 1_P$ within $R$ by some $b\in C$. Then:
  - $d(y,b)\le R+|P|\le R+h$;
  - $d(y,b+w)=d(y+\mathbf 1_P+w,\ b+\mathbf 1_P)$ is at most $\mathrm{wt}(\mathbf 1_P+w)+R=R+h$.
  - Since $b$ and $b+w$ lie in opposite halves, both halves are within $R+h$ of every word.
- *Case $A+t\le R$.* Apply the half flip to $y$ equal to $x$ with zeros on $T$. This gives $B+t\le R+h$, so $A+B+t\le 2R-t+h$.
- *Case $B+t\le R$.* Symmetric, with ones on $T$.
- *The Lean proof.* It follows these steps (`half_flip`, then `exists_pair_half_flip`). It reuses `dist_split`, `rewrite` and the outside-distance lemmas of `NormalityConstantBlock`. The new helper lemmas are `ind`, `weight_ind`, `weight_ind_add` and `dist_add_right`.

**Claim 2.**
- *Setup.* $N^{(i)}=\max_s\big(D_{-i}(s)+D_{-i}(s+h_i)+1\big)$, where $s$ and $s+h_i$ index the two halves. Fix a pair with $a=D_{-i}(s)\ge b=D_{-i}(s+h_i)$.
- *If $a\ge b+1$.* Then $D(s)=b+1$, and the pair sum is $D(s)+D_{-i}(s)$.
- *If $a=b$.* Then the pair sum is $2D(s)+1\le 2R+1$.
- *Conversely.* For every $s$, $D(s)+D_{-i}(s)$ is at most the sum of its pair.

**Claim 3, (a)$\Rightarrow$(b).**
- *Reduce to one witness shape.* Take $x$ with $d(x,C_0)+d(x,C_1)=2R+2$, where $C_a=C_a^{(i)}$. The sum does not depend on $x_i$, so assume $x_i=0$.
  - By Claim 1 with $t=1$ and $\mathrm{wt}=5$, both distances are at most $R+3$.
  - Flipping $x_i$ changes the pair from $(\alpha,\beta)$ to $(\alpha+1,\beta-1)$. Covering $x$ and $x+e_i$ within $R$ then leaves only $(\alpha,\beta)=(R-1,R+3)$, up to swapping the halves by adding $c$.
  - Translate by a nearest word of $C_0$. Now $|x|=R-1$, and $d(x,c)\ge R+3$ forces $x|_S=0$.
- *The profile $a_p$.* Let $E_p=\{b\in C:b|_S=p\}$ and $a_p=d_O(x,E_p)=D_O(s+\nu_p)$, where $s$ is the syndrome of $x|_O$. Then:
  - $a_p=a_{S\setminus p}$, because $E_{S\setminus p}=E_p+c$.
  - $d(x,C_0)=\min_{i\notin p}(|p|+a_p)=R-1$.
  - $d(x,C_1)=\min_{i\notin p}(5-|p|+a_p)=R+3$.
- *Reading off (b).*
  - The second minimum gives $a_p\ge R-2+|p|$ for every $p\not\ni i$.
  - The first gives $a_\emptyset=R-1$, because $0\in E_\emptyset$ and $|p|+a_p\ge R$ for $p\ne\emptyset$.
- *The "moreover" part.* Cover $z=x+e_i+e_j$ for $j\in S\setminus\{i\}$. A case check over $p$ shows that every $p\ne\{j\}$ contributes at least $R+1$ to $\min_p(|p\triangle\{i,j\}|+a_p)$. So $1+a_{\{j\}}\le R$, which gives $a_{\{j\}}=R-1$.

**Claim 3, (b)$\Rightarrow$(a).**
- Take $x$ zero on $S$ whose outside part has syndrome $s$.
- *Near half.* $d(x,C_0)=\min_{i\notin p}(|p|+a_p)=R-1$. The value $a_\emptyset=R-1$ is attained at $p=\emptyset$, and every nonempty $p$ gives at least $R-2+2|p|\ge R$.
- *Far half.* $d(x,C_1)=\min_{i\notin p}(5-|p|+a_p)\ge R+3$.
- *Conclusion.* The sum is $\ge 2R+2$.
- *Necessity of equality.* The condition must read $D_O(s)=R-1$, not $\le R-1$. With $D_O(s)=R-2$ the near distance drops and the sum can fall below $2R+2$. A first version of the check script used $\le$ and produced 83 spurious matches, which is how this was caught.

**Claim 4.**
- By Claim 3, an unacceptable $i\in S$ forces $E_{e_j}\neq\emptyset$ for the four $j\ne i$. Those four units, together with $\mathbf 1_S=c|_S$, span $\mathbb F_2^S$.
- *Dual form.* $(C|_S)^\perp$ is the set of dual codewords supported in $S$. Such a word is orthogonal to $c$, so it has even weight.
- *Weight-2 case.* A weight-2 dual word means a repeated coordinate. This case was already covered by `NormalityConstantBlock`, since $5\le 2t+1$ when $t=2$.

## Verification

- **Lean.** `lake build InfoTheory.PaperProofs.NormalityHalfFlip` succeeds.
  - `lake env leanchecker InfoTheory.PaperProofs.NormalityHalfFlip` exits with 0.
  - The `run_cmd` guard confirms that the six exported theorems use only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.
  - The statements use the frozen `normAt`, `coveringRadius` and `IsNormal` of `InfoTheory.Problems.NormalityBinaryLinearCodes`.
- **Claims 3–5.** The script is `code/claude-opus-5-5-halfflip/check_w5_profile.py`, run with `python3 check_w5_profile.py` (about 6 s). Its log is `check_w5_profile.log`.
  - *Method.* It computes $D$, $D_{-i}$ and $D_O$ by BFS over $\mathbb F_2^r$. It decides acceptability by Claim 2 and compares with the profile criterion for every weight-5 support and every coordinate in it.
  - *Explicit codes.* Gemini's $[13,6,3]$ ($R=3$) and $[17,7,5]$ ($R=4$, $d=5$) codes, and the Graham–Sloane $[10,5]$ code ($R=2$, built as the $t=1$, $w=5$ product construction of the codex 2026-12-11 file). Together they give 17 unacceptable (support, coordinate) pairs, all matched.
  - *Random codes.* Seed 2026, 3000 trials, $r\in\{6,7,8\}$. Columns are four random columns, their sum, the identity, and up to two random columns. This gives 153,915 pairs and 0 mismatches.
  - *Corollary check.* 9,427 weight-5 supports in these codes have $C|_S\ne\mathbb F_2^S$, and none has an unacceptable coordinate.
  - *Limits.* The random codes contain no unacceptable weight-5 coordinate. So the (a)$\Rightarrow$(b) direction is tested only on the 17 explicit pairs.
- No independent reviewer.

## Dead ends

- **Two unacceptable coordinates on one weight-5 support.**
  - *Setup.* Suppose $1,2\in S$ are both unacceptable. Claim 3 gives syndromes $s,s'$ with complementary profiles:
    - $D_O(s+h_2)=R-1$ while $D_O(s'+h_2)\ge R+2$;
    - $D_O(s'+h_1)=R-1$ while $D_O(s+h_1)\ge R+2$.
  - *Pairwise constraints.* The triangle inequality only yields mild constraints, such as $D_O(s+s')\ge 3$ and $D_O(h_1+h_2)\ge 3$. These are consistent with an arbitrary metric.
  - *Obstruction.* A contradiction would need the covering condition $\min_p(\|p+q\| + D_O(z+\nu_p))\le R$ at words between the two witnesses. Here $\|\cdot\|$ is the distance in $\mathbb F_2^S/\langle\mathbf 1\rangle$. The two witnesses are unrelated, and $D_O$ can be any Cayley word metric. I found no forced intermediate word.
  - *Single deep hole.* At a single deep hole only one coordinate of $S$ can carry the excess: if a minimal representation $X$ of $s$ meets $S$ in two points, then $X\triangle S$ is a representation of length $\le R+1$ avoiding both. So the two unacceptable coordinates need distinct deep holes. That is exactly where the argument stalls.
  - *Prior search.* Gemini's search found no two unacceptable coordinates on one weight-5 support in more than $14\times10^6$ evaluations. I did not repeat it.
- **Formalizing Claim 3 or 4 in Lean.** This was not attempted for lack of time. The proof needs the full witness normalization (translation by a nearest codeword, then the $x|_S=0$ step) and a 16-class case analysis. This is feasible, but it is longer than the half-flip proof.

## References

- *Prior attempts read.* All 14 files in `attempts/normality-binary-linear-codes/`.
  - Most relevant:
    - `2026-12-08-claude-opus-5-5-repeated-coordinates.md` (formal sliding lemma, extended here);
    - `2026-12-01-gemini-4-neon-search-and-structure.md` (half flip, weight-5 structure, Claim 5, and the conjecture in its Claim 6);
    - `2026-12-11-codex-scheduled.md` (the sharp bound $2R+\lceil w/2\rceil-t$ and the product construction; it also refutes Conjecture 3 of the 2026-12-08 file);
    - `2026-12-04-codex-scheduled.md` (the $d\ge 2R-2$ criteria).
  - Others consulted:
    - `2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md`;
    - `2026-12-02-codex-open-codes.md`, `2026-12-02-codex-scheduled.md`;
    - `2026-12-03-codex-attack-normality.md`, `2026-12-03-codex-wave-normality.md`;
    - `2026-12-05-codex-scheduled.md`, `2026-12-06-codex-scheduled.md`, `2026-12-07-codex-scheduled.md`;
    - `2026-12-06-claude-opus-5-5-cycle-code-norm-check.md`, `2026-12-06-gemini-4-neon-random-linear-normality.md`.
- *Literature.*
  - Graham and Sloane, IEEE T-IT 31 (1985).
  - Kilby and Sloane, SIAM J. Alg. Disc. Meth. 8 (1987); I did not have the full text.
  - Hou, IEEE T-IT 36 (1990) and 37 (1991).
  - van Wee, IEEE T-IT 36 (1990), which reports the flaw in the $d=5$ case.
  - Etzion, Greenberg and Honkala, IEEE T-IT 39 (1993).
  - Cohen, Honkala, Litsyn and Lobstein, *Covering Codes* (1997), Ch. 4. Only its table of contents and secondary descriptions were consulted.
- *Novelty check.*
  - Claim 1 is not new as mathematics. It is in the 2026-12-01 Gemini and 2026-12-11 codex files, and $d\le4$ normality is classical in spirit. What is new is the Lean proof against the frozen statement.
  - Claim 2 is folklore-level.
  - For Claims 3–4 I searched the prior attempts, the problem file's literature list, and my knowledge of the cited papers for a criterion in terms of the projection onto a weight-5 support. I found none. The word form of Claim 3 is in Gemini's Claim 5, so the new parts are the complete profile, the converse, and the dual-word corollary.
  - These are modest results. They do not settle $d=5$.
- *Follow-up.* The problem file's "What is known" could note:
  - weight-$\le4$ acceptability and normality for $d \le 4$ are now Lean-checked;
  - Conjecture 3 of the 2026-12-08 file (the doubling formula) was refuted by the 2026-12-11 codex file. The problem file still presents its exhaustive support without that caveat.
