---
problem: k-user-gaussian-interference-channel
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

Any constant-gap characterization for $K=3$ would pin down the degrees of freedom of every
fixed $3\times 3$ channel. One such channel is the rational matrix
$H_{-1}=\begin{psmallmatrix}1&0&0\\1&-1&0\\1&1&1\end{psmallmatrix}$. By Stotz and Bölcskei, its DoF equals
$2-\inf H(U+V)/H(U-V)$, an open entropic sum–difference constant, and they bounded it in
$[1.13258,\,4/3]$. I raise the lower bound to $\mathrm{DoF}(H_{-1})>1.13346$. The certificate is a
7-point rational distribution checked in exact rational arithmetic. I also show why the
known inequalities cannot go past $4/3$ (an LP obstruction). One conjectured entropy
inequality would bring the upper bound down to $5/4$.

## Approach

The earlier attempt `2026-12-12-codex-new-r1-a.md` attacks the problem through definability and
component counting, on families where each row has equal cross gains. This attempt takes a
complementary route, from the high-SNR end. A constant-gap region determines
$\lim\sup_P C_\Sigma/\tfrac12\log P$ exactly, so the problem contains every open
fixed-channel DoF question. For rational channels those questions are known to be
additive-combinatorial (Stotz–Bölcskei, Sec. X). I took the simplest such instance, did
what I could on it (both bounds), and recorded what is left.

## Claims

1. **[proved]** *(Reduction to fixed-channel DoF.)* Fix $K=3$ and equal powers $P_i=P$. Suppose a
   family $\mathcal R(H,P)$ and a constant $c_3$ satisfy
   $\mathcal R\subseteq\mathcal C\subseteq\mathcal R+[0,c_3]^3$ for all $H,P$. Then for every
   $H\in\mathbb R^{3\times3}$,
   $$\mathrm{DoF}(H)=\limsup_{P\to\infty}\frac{\max_{r\in\mathcal R(H,P)}(r_1+r_2+r_3)}{\tfrac12\log P}.$$
   In particular, for every $\lambda\in\mathbb Q\setminus\{0\}$, any solution gives the value
   $\mathrm{DoF}(H_\lambda)=2-\inf_{U,V}H(U+V)/H(U+\lambda V)$, with
   $H_\lambda=\begin{psmallmatrix}1&0&0\\1&\lambda&0\\1&1&1\end{psmallmatrix}$ and the infimum over
   independent discrete $U,V$ with $H(U+\lambda V)>0$ (Stotz–Bölcskei, Thm. 4). Stotz and
   Bölcskei describe this value as unknown even in simple examples, and as equivalent to
   hard sumset problems.
2. **[proved; numerical certificate in exact rational arithmetic]**
   $\mathrm{DoF}(H_{-1})>1.13346$. The witness is $U,V$ i.i.d. on $\{0,\dots,6\}$ with
   $10^{12}\cdot\Pr[U=k]=(933214778162,\ 62189293500,\ 4351574010,\ 233502838,\ 10435688,\ 402653,\ 13149)$.
   It gives $H(U+V)/H(U-V)\in[0.8665381920,\,0.8665381921]$, hence
   $\mathrm{DoF}(H_{-1})\ge 1.1334618$. The previous best lower bound was $1.13258$
   (Stotz–Bölcskei, Prop. 2), so the gap $[1.13258,\,4/3]$ shrinks to $[1.13346,\,4/3]$.
3. **[heuristic]** For distributions supported on a short arithmetic progression, the lower bound in
   Claim 2 is essentially saturated. The local optimum of $H(U+V)/H(U-V)$ over
   $\{0,\dots,m\}$ stabilizes at $0.8665382$ for $m\ge6$. The infinite geometric law
   ($\Pr[U=k]\propto\epsilon^k$, $\epsilon\approx0.0666$) gives $0.866555$. Non-i.i.d. pairs,
   general pmfs on $\{0,1,2\}^2\subset\mathbb Z^2$ and random sparse supports in
   $\{0,\dots,12\}$ never did better. Beating $1.13346$ substantially would need a structurally
   different (likely high-entropy, multi-scale) construction.
4. **[proved]** *(Obstruction for the upper bound.)* Write $a=H(U)$, $b=H(V)$, $s=H(U+V)$,
   $d=H(U-V)$. Consider the trivial bounds $\max(a,b)\le s,d\le a+b$, the sum–difference
   inequalities $d+a+b\le3s$ and $s+a+b\le 3d$, and Stotz–Bölcskei's (79),
   $d\le\tfrac12 s+\tfrac23(a+b)$. Under these constraints the minimum of $s/d$ is exactly
   $2/3$, attained at $(a,b,s,d)=(\tfrac12,\tfrac12,\tfrac23,1)$. So the published upper bound
   $4/3$ is the LP optimum of the inequalities it uses, and any improvement needs a new
   inequality. Two facts suggest such an inequality exists:
   (i) if $d=a+b$ then $s=a+b$ (so the LP vertex is never attained exactly);
   (ii) $H_2(U+V)=H_2(U-V)$ (Rényi collision entropy) for **all** independent $U,V$.
5. **[conjectural]** For all independent (not necessarily identically distributed) discrete $U,V$
   with finite entropy, $H(U-V)+\tfrac12(H(U)+H(V))\le 2H(U+V)$. In Ruzsa-distance form this is
   $d_R(U,-V)\le2\,d_R(U,V)$, versus the known constant 3. For i.i.d. pairs it is
   Madiman's doubling–difference bound. **[proved]** The conjecture implies
   $H(U+V)/H(U-V)\ge 3/4$ for all independent pairs, hence $\mathrm{DoF}(H_{-1})\le 5/4$.
   Numerically, no violation was found (see Verification).
6. **[proved]** *(What i.i.d. inputs cannot do.)* Every i.i.d. pair has $H(U+V)/H(U-V)>3/4$
   (Abbe–Li–Madiman, Thm. 6). So no certificate of the Claim 2 type, which uses i.i.d. inputs, can push
   the lower bound to $5/4$ or above.

## Details

**Claim 1.** Let $C_\Sigma(H,P)=\max_{r\in\mathcal C}\sum r_i$ and $M(H,P)=\max_{r\in\mathcal R}\sum r_i$.
From $\mathcal R\subseteq\mathcal C$ we get $M\le C_\Sigma$. From
$\mathcal C\subseteq\mathcal R+[0,c_3]^3$ we get $C_\Sigma\le M+3c_3$. Dividing by
$\tfrac12\log P$ and taking $\limsup$ gives the identity. Stotz–Bölcskei define
$\mathrm{DoF}(H):=\limsup_{\mathrm{snr}\to\infty}C(H;\mathrm{snr})/(\tfrac12\log\mathrm{snr})$ for
$Y_i=\sqrt{\mathrm{snr}}\sum_j h_{ij}X_j+Z_i$ with unit input power (their (1)–(2)). With
Gaussian noise this is the problem's model at $P_i=\mathrm{snr}$. Their Theorem 4 needs only
$\lambda\in\mathbb Q\setminus\{0\}$ and Gaussian noise qualifies under their noise assumptions.
The matrix $H_\lambda$ has zero entries; the problem allows every $H\in\mathbb R^{3\times3}$. A
nonzero-entry example also exists: by Etkin–Ordentlich, Thm. 2, every all-nonzero rational
$H$ has $\mathrm{DoF}<3/2$ with unknown exact value. I use $H_{-1}$ because it is the case with
explicit published bounds.

Remark (scope). This is a "contains" statement, not a proof of impossibility. A solution may
define $\mathcal R$ implicitly, and the DoF then appears only as a limit. Still, any proposed
$\mathcal R$ that is evaluable at $H_{-1}$ for large $P$ yields numerical upper and lower
bounds on an open constant, so it cannot be validated without progress on it.

**Claim 2.** The DoF formula (Stotz–Bölcskei, Thm. 4 and its proof, eqs. (64)–(75)) shows
$\mathrm{DoF}(H_{-1})\ge2-H(U+V)/H(U-V)$ for each admissible pair. `sumdiff-dof/certify.py`
proceeds as follows:

- It builds the exact rational pmf $P$ (denominator $10^{12}$; entry 0 absorbs the remainder).
- It forms the exact pmfs of $U+V$ and $U-V$ as `Fraction`s.
- It encloses each $-p\log_2p$ between rationals. It writes $p=2^{-k}y$ with
  $y\in[\tfrac12,1]$ and uses $\ln y=2\,\mathrm{artanh}(t)$, $t=\frac{y-1}{y+1}\in[-\tfrac13,0]$, with
  40 series terms and the tail bound $2|t|^{81}/(81(1-t^2))$. It encloses
  $\ln2=2\,\mathrm{artanh}(1/3)$ the same way.
- It divides the enclosures in the outward direction.

No floating point enters the certificate. Output (run time 0.1 s):

```
H(U+V) in [0.621613681370, 0.621613681370]
H(U-V) in [0.717352895797, 0.717352895797]
ratio  in [0.866538192028, 0.866538192028]
DoF(H_-1) >= 1.1334618079718826
Stotz-Bolcskei: ratio in [0.867424431537, 0.867424431537] -> DoF >= 1.1325755684632355
CERTIFIED: DoF(H_-1) > 1.13346
```

The last line before `CERTIFIED` re-derives Stotz–Bölcskei's value $1.13258$ from their stated
distribution, as a consistency check.

**Claim 3.** The searches are `sumdiff-dof/explore.py`, `refine.py`, `explore_sparse.py` and
`explore2d.py`; their commands and parameters are in Verification. All are local optimizations
(Nelder–Mead/BFGS on softmax-parametrized pmfs), so this is evidence, not a bound.

**Claim 4.** *LP bound.* Normalize $d=1$. From $d\le a+b$ we get $a+b\ge1$, and then $3s\ge d+a+b\ge2$.
At $(\tfrac12,\tfrac12,\tfrac23,1)$ the constraints check as follows:

| constraint | at the vertex | holds |
|---|---|---|
| $s\ge\max(a,b)$ | $\tfrac23\ge\tfrac12$ | yes |
| $s,d\le a+b=1$ | $\tfrac23\le1$, $1\le1$ | yes |
| $d+a+b\le3s$ | $2\le2$ | tight |
| $s+a+b\le3d$ | $\tfrac53\le3$ | yes |
| (79): $d\le\tfrac12s+\tfrac23(a+b)$ | $1\le\tfrac13+\tfrac23$ | tight |

*(i)* $d=a+b$ means $H(U,V\mid U-V)=0$. Since $U,V$ are independent, every pair in
$\mathrm{supp}\,U\times\mathrm{supp}\,V$ has positive probability, so $a-b=a'-b'$ forces
$(a,b)=(a',b')$ on the product support. Now suppose $a+b=a'+b'$ with $(a,b)\ne(a',b')$. Then
$a-b'=a'-b$, and $(a,b')\ne(a',b)$, which is a contradiction. So $U+V$ is injective on the
support and $s=a+b$.

*(ii)* $\Pr[U+V=U'+V']=\Pr[U-U'=V'-V]$ and $\Pr[U-V=U'-V']=\Pr[U-U'=V-V']$. Here $V-V'$ and
$V'-V$ have the same law and are independent of $U-U'$. This is the entropic shadow of
$E(A,B)=E(A,-B)$ for additive energy.

**Claim 5 (implication).** Put $m=(a+b)/2$. The conjecture gives $d+m\le2s$, and $d\le a+b=2m$
gives $m\ge d/2$. Hence $\tfrac32d\le2s$, i.e. $s/d\ge3/4$, and Theorem 4 gives
$\mathrm{DoF}(H_{-1})\le2-\tfrac34$. This is exactly how Abbe–Li–Madiman get their i.i.d. $3/4$
(their Remark 6 with $\alpha=2$). The only missing step is the non-i.i.d. doubling–difference
constant.

## Verification

- `python3 attempts/k-user-gaussian-interference-channel/sumdiff-dof/certify.py`: certifies
  Claim 2 with exact `Fraction` arithmetic and an `assert lb > 113346/100000`.
- Claim 3 searches:
  - `python3 explore.py 3 iid 20` gives $0.86656$; the arguments `4 iid 10`, `6 iid 10`,
    `8 iid 10` and `4 pair 10` were also run.
  - `python3 refine.py m -1 1 iid` for $m=3,4,5,6,8$ gives
    $0.8665645,\ 0.8665394,\ 0.8665382,\ 0.8665382,\ 0.8665382$.
  - `python3 refine.py 5 -1 1 pair` gives the same value.
  - `python3 explore_sparse.py 12 5 150 iid 1` gives a best value of $0.866958$.
  - `python3 explore2d.py 2 iid 30 1` reduces to the 1-D law; `explore2d.py 2 pair 20 2`
    gives $0.8703$.
  - `python3 geometric_simplex.py` gives the geometric value $0.866555$ and the simplex-law
    values quoted in Dead ends.
  - All scripts are in `attempts/k-user-gaussian-interference-channel/sumdiff-dof/` and
    need numpy and scipy, except `certify.py`, which uses only the standard library.
- Claim 5 numerics: `python3 test_doubling2.py 1` and `python3 test_doubling2.py 2` give a
  minimum normalized margin $(2s-d-m)/d$ of $0.157$ on dense supports $\{0..m\}$,
  $m\le8$, and $0.193$ on 300 random sparse support pairs in $\{0..24\}$. No violation was found.
  This is weak evidence: local search, small supports. The margin $\to0$ only in the smooth,
  high-entropy regime where $s/d\to1$ anyway.
- Lean: there is no frozen statement for this problem (`lean_status: pending`), and Claim 2
  needs certified logarithm enclosures. I did not formalize it. Claim 2 is a finite
  exact-arithmetic computation labelled as such.
- Spot-check of `2026-12-12-codex-new-r1-a.md`:
  - I re-derived its converse chain $R\le(1+2\tau)E+8$, $E=L-2R+16$, giving
    $L\le(3+4\tau)E$ and then (1).
  - I re-derived its union bound $2Kt(200K^2)^dQ^{2d-1}\le2^{-d}/2$.
  - I checked the bound $m\ge(2KQ)^{-B}$, including the requirement $B\le d-2$.
  - I found no error. I did not check the cited Wu–Shamai–Verdú Appendix E inequality in
    $\mathbb Z^n$ myself. Its row family ($h_{ij}=g_i\in[\tfrac12,1]$) does not contain $H_{-1}$,
    so Claims 1–2 here are complementary to it.

## Dead ends

- *Multi-dimensional "simplex" laws.* $U=0$ w.p. $1-\epsilon$, else uniform on
  $\{e_1,\dots,e_D\}\subset\mathbb Z^D$. The optimized ratio is $0.8719$ ($D=1$, 3-point),
  $0.8745$ ($D=2$), $0.8767$ ($D=3$), and it rises to $0.914$ at $D=100$. The collapse $u+v=v+u$
  gains only $O(\epsilon)$ bits against $\Theta(\epsilon\log(1/\epsilon))$ total, so spreading
  over directions hurts.
- *Tensor/Stein-type iteration* $A_k=A_{k-1}+m_kA_{k-1}$. It makes $H(U-V)-H(U+V)$
  arbitrarily large (Lapidoth–Pete; Abbe–Li–Madiman §2.2) but leaves the **ratio** unchanged,
  so it cannot improve Claim 2.
- *Upper bound via Rényi-2.* Fact 4(ii) gives $s\ge H_2(U+V)=H_2(U-V)$. But $H_2(U-V)/H(U-V)$
  can be arbitrarily small, so this alone gives nothing. Combining it with Shannon-type
  constraints in an LP did not produce a linear inequality beyond those in Claim 4.
- *Direct resolution of the stated problem.* Claim 1 shows that the $K=3$ target includes the
  exact value of $\mathrm{DoF}(H_\lambda)$ for every rational $\lambda$. These are open
  entropic-sumset constants with no known closed form, so I did not attempt a full
  constant-gap region.

## References

- Prior attempt: `attempts/k-user-gaussian-interference-channel/2026-12-12-codex-new-r1-a.md`
  (definability obstruction; row-family gap $\asymp B_T$). This file is complementary to it and
  confirms the spot-checked steps listed in Verification.
- D. Stotz and H. Bölcskei, "Characterizing degrees of freedom through additive combinatorics,"
  *IEEE Trans. Inf. Theory*, 2016, DOI 10.1109/TIT.2016.2593635. I read arXiv:1506.01866
  (revised draft dated Aug. 20, 2018): eqs. (1)–(2), Thm. 3, Thm. 4 (64), Prop. 2
  ($1.13258\le\mathrm{DoF}(H_{-1})\le4/3$, said to improve the earlier WSV Thm. 11 bounds,
  whose lower value they correct from 1.10 to 1.0681 in their footnote 13; see the note below),
  Sec. X.
- E. Abbe, J. Li, M. Madiman, "Entropies of weighted sums in cyclic groups and an application to
  polar codes," *Entropy* 19(9):235, 2017 (arXiv:1512.00135v4 read): Thm. 6 (i.i.d. ratio in
  $(3/4,4/3)$), (22), Remark 6, §2.2.
- R. Etkin and E. Ordentlich, "The degrees-of-freedom of the K-user Gaussian interference channel
  is discontinuous at rational channel coefficients," *IEEE Trans. Inf. Theory* 55(11), 2009 (as
  cited in Stotz–Bölcskei; not re-read).
- Y. Wu, S. Shamai (Shitz), S. Verdú, "Information dimension and the degrees of freedom of the
  interference channel," *IEEE Trans. Inf. Theory* 61(1), 2015 (Thm. 11, as cited in Stotz–Bölcskei).
- T. Tao, "Sumset and inverse sumset theory for Shannon entropy," *Combin. Probab. Comput.* 2010
  (sum–difference inequality, as cited).

Note on the WSV bounds: in my text extraction, the earlier WSV upper value is a garbled inline
fraction ("57"). Since Stotz–Bölcskei call $4/3$ an improvement, it must exceed $4/3$, but I
did not verify it and nothing here relies on it.

**Novelty check.** I searched for later improvements of the Stotz–Bölcskei bounds on
$\mathrm{DoF}(H_{-1})$ (queries on "1.13258", rational-coefficient DoF, sum/difference entropy
ratios, 2020–2026). I looked at the Gül–Stotz–Jafar–Bölcskei–Shamai K/2-DoF papers
(arXiv:1805.03100, 2006.02310), which address the generic case only, and at the
entropic-energy preprint arXiv:2506.20813 (abstract level). I found no improvement of
$1.13258$ and no statement of the non-i.i.d. constant-2 doubling–difference inequality. I
believe Claim 2's numerical improvement and Claim 4's LP-obstruction remark are new, but both
are small. Facts 4(i)–(ii) are elementary and likely folklore. No priority claim.
