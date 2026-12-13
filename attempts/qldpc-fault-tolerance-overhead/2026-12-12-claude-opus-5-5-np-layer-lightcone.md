---
problem: qldpc-fault-tolerance-overhead
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The only published argument that logarithmic time overhead is necessary at constant space with
arbitrary connectivity is the pigeonhole heuristic of Nguyen and Pattison (arXiv:2411.03632v2,
§1.4). It says that an adversarial layer, in which every logical qubit of a block $B_0$ interacts
with a different block, needs physical depth $\Omega(d)=\Omega(\log W)$. I prove that the noise-free
content of that argument is only $\Theta(\log d)$. Any measurement-free implementation of such a
layer needs depth at least $\log_a(k d/n)$; this follows from a light-cone argument plus
Knill–Laflamme. Quantum Reed–Muller blocks attain depth $2\log_2 n+1\le(4+o(1))\log_2 d$ exactly.
With $d=\Theta(\log(W/\varepsilon))$ this is $\Theta(\log\log(W/\varepsilon))$, not
$\Theta(\log W)$. The pigeonhole step fails because touch sets may overlap. A proof of the
conjectured $\Omega(\log)$ lower bound must therefore use fault tolerance (robustness to faults)
essentially. Distance plus locality cannot give it, and nor can wiring entropy, which is the
mechanism of the earlier attempt. The central problem stays open.

## Approach

I read the problem file, the earlier attempt `2026-12-12-codex-new-r1-c.md`, and the primary
sources: Nguyen–Pattison v2 (§1.1–1.4, read in full from the arXiv PDF), the abstract and main
theorems of Bharti–Haug–Tanggara (arXiv:2608.26272v1), Theorem 3.12 of Han–Liu
(arXiv:2609.28461v2), and Krishna–Zémor (arXiv:2510.03057v1). The earlier attempt proves an
$\Omega(\log k)$ time bound when each layer has only $2^{O(N)}$ wirings. It records that this
gives nothing when wiring is unrestricted. The source of the conjecture in the all-to-all model is
the NP §1.4 heuristic, quoted here: "The implementation of each gate has to touch $\ge d$ physical
qubits in $B_0$, thus implementing all $k=\Theta(n)$ of them needs $\Omega(d)=\Omega(\log W)$
depth by pigeonhole principle." Han–Liu's construction pays $\Theta(n)=\Theta(\log(WD/\varepsilon))$
per logical layer, which matches the heuristic. I therefore tested whether the heuristic survives
as a theorem in the noiseless setting. It survives only exponentially weakened.

## Claims

1. **[proved]** *(Light-cone/Knill–Laflamme depth bound.)* Let $B_0$ be a block of $n$ physical
   qubits carrying a code of distance $d$. Let $B_1,\dots,B_m$ be pairwise disjoint sets of
   physical qubits, disjoint from $B_0$; at the output they may be relocated. Let $U$ be a unitary
   circuit of depth $t$ with gates of arity at most $a$, acting on the blocks and on ancillas
   initialized in a fixed state $|\alpha\rangle$. Suppose that on the code space
   $U(|\bar\psi\rangle|\alpha\rangle)=(\bar U_L|\bar\psi\rangle)|\beta\rangle$ for a fixed
   $|\beta\rangle$ and a logical unitary $\bar U_L$. Suppose also that for each $j\le m$ some
   logical Pauli $P_j$ of the output block $B_j$ has a Heisenberg image
   $\bar U_L^\dagger P_j \bar U_L$ that acts nontrivially on the logical space of $B_0$. Then
   $$a^t\ \ge\ \frac{m\,d}{n},\qquad\text{i.e.}\qquad t\ \ge\ \log_a\frac{m d}{n}.$$
   The NP adversarial layer, with logical qubit $j$ of an $[[n,k,d]]$ block $B_0$ CNOT/CZ-coupled
   to a logical qubit of block $B_j$ for $j=1,\dots,k$, has $m=k$. It therefore needs
   $t\ge\log_2(Rd)$ with $R=k/n$. The ancilla count and the wiring are arbitrary.
2. **[proved]** *(Tightness up to a factor $4+o(1)$.)* Take $m_0$ even, $s=\lceil\sqrt{m_0}\rceil$
   and $Q=\mathrm{CSS}(\mathrm{RM}(m_0/2+s,m_0),\,\mathrm{RM}(m_0/2-s-1,m_0))$. This quantum
   Reed–Muller code has $n=2^{m_0}$, rate $k/n\ge 1-2e^{-2}>0.72$ and
   $d=2^{m_0/2-s}=n^{1/2}2^{-\lceil\sqrt{\log_2 n}\rceil}$. The NP layer on $k+1$ such blocks has
   an exact, ancilla-free CNOT implementation of depth $2\log_2 n+1$. Together with Claim 1, the
   measurement-free depth of the NP layer on this family lies between $\log_2 d-1$ and
   $(4+o(1))\log_2 d$. At the block size the problem requires, $d=\Theta(\log(W/\varepsilon))$
   and $n=d^{2+o(1)}$, the depth is $\Theta(\log\log(W/\varepsilon))$. Hence the $\Omega(d)$
   pigeonhole conclusion of NP §1.4 is false as a statement about implementing the layer, even
   with zero noise.
3. **[sketch]** If Pauli measurements with Pauli feedforward are allowed in the middle of the
   circuit, the same layer has quantum depth $O(1)$ using $O(N\log n)$ ancillas. Claim 1 is
   therefore specific to unitary circuits. In the noise-free setting the NP layer costs
   (space factor, time) $=(O(1),O(\log d))$ or $(O(\log d),O(1))$, both far below $d$.
4. **[proved]** *(Consequence for lower-bound strategies.)* Consider any argument that applies
   verbatim to noiseless circuits, that uses only code distance and light cones (Claims 1–2), or
   that uses only wiring entropy (Claim 1 of the earlier attempt). In the all-to-all model with
   constant space overhead, such an argument cannot force time overhead beyond $O(\log\log(W/\varepsilon))$
   per adversarial NP layer, or beyond $O(1)$ for wiring entropy. The noiseless identity
   simulation satisfies all of their hypotheses. Any $\Omega(\log(W/\varepsilon))$ lower bound
   must use fault-robustness of the physical circuit.
5. **[heuristic]** The natural fault-tolerant sharpening is robustness in the sense of
   Krishna–Zémor: a depth-$t$ gadget spreads each fault to at most $a^t$ qubits. Claim 1 then says
   that a measurement-free NP-layer gadget has fault spread $\ge Rd$. So it cannot be certified
   robust to more than $O(1/R)$ faults by a spread argument. I conjecture, without proof, that
   robust measurement-free NP-layer gadgets with logical error $e^{-\Omega(d)}$ need depth
   $\Omega(d^{c})$ for some $c>0$. This is the precise remaining gap for measurement-free
   schemes. Measurement-based schemes (Claim 3) evade it.

## Details

**Claim 1.** Fix $j$ and a representative of $P_j$ with support $R_j\subseteq B_j$ (output
qubits). Set $O_j=U^\dagger(P_j\otimes I)U$. Its support lies in the backward light cone
$\Lambda_j$ of $R_j$. Let $\Pi=\Pi_0\otimes\Pi_{\rm rest}\otimes|\alpha\rangle\langle\alpha|$,
where $\Pi_0$ is the code projector of $B_0$ and $\Pi_{\rm rest}$ the projector of the other input
blocks. For code states,
$\langle\bar\psi,\alpha|O_j|\bar\varphi,\alpha\rangle=\langle\bar\psi|\bar U_L^\dagger P_j\bar U_L|\bar\varphi\rangle\langle\beta|\beta\rangle$,
so $\Pi O_j\Pi=(\bar U_L^\dagger P_j\bar U_L)\otimes|\alpha\rangle\langle\alpha|$ on the code
space. Suppose $A:=\Lambda_j\cap B_0$ had $|A|<d$. Expand $O_j=\sum_a E_a\otimes F_a$ with $E_a$
on $A$ and $F_a$ outside $B_0$. Knill–Laflamme for $B_0$ gives
$\Pi_0E_a\Pi_0=c(E_a)\Pi_0$, so $\Pi O_j\Pi=\Pi_0\otimes M$ for some operator $M$. Then the
logical operator $\bar U_L^\dagger P_j\bar U_L$ acts trivially on $B_0$'s logical space,
contradicting the hypothesis. (Concretely, for the CNOT layer the image is
$\bar Z^{(0)}_j\bar Z^{(j)}$. Evaluating on $|\bar0_j\rangle$ and $|\bar1_j\rangle$ forces
$M=\bar Z^{(j)}$ and $M=-\bar Z^{(j)}$ at once.) Hence $|\Lambda_j\cap B_0|\ge d$ for all $j$.
Now double count. A qubit $q\in B_0$ lies in $\Lambda_j$ iff its forward light cone, of size at
most $a^t$, meets $R_j$. The $R_j$ are pairwise disjoint, so $q$ lies in at most $a^t$ of the
$\Lambda_j$. Therefore $md\le\sum_j|\Lambda_j\cap B_0|\le n\,a^t$. Only $B_0$'s distance is
used. The other blocks may carry any codes, and the logical images may be any nontrivial
entangling action. An approximate version also holds: if the compressed Heisenberg images are
within operator-norm distance $<1$ of the ideal ones, the same contradiction follows. This is a
[sketch]-level extension.

**Claim 2.** $G=F^{\otimes m_0}$ with $F=\begin{psmallmatrix}1&0\\1&1\end{psmallmatrix}$ satisfies
$G^2=I$ over $\mathbb F_2$. Row $u$ has weight $2^{|u|}$, and $\mathrm{RM}(r,m_0)$ is spanned by
the rows with $|u|\ge m_0-r$. The in-place CNOT network $E$ realizes $x\mapsto xG$ in $m_0$ layers
of $n/2$ disjoint CNOTs: at level $l$, control $p\,|\,2^l\to$ target $p$. Feed $|+\rangle$ into
rows of $C_2=\mathrm{RM}(r',m_0)$, data into rows of $C_1\setminus C_2$, and $|0\rangle$ into the
rest. Then $E$ is an encoder for $\mathrm{CSS}(C_1,C_2)$, with $k=\sum_{r'<i\le r}\binom{m_0}{i}$,
$d_X=2^{m_0-r}$ and $d_Z=2^{r'+1}$ (standard RM minimum weights). The circuit
$E^{\otimes(k+1)}\cdot\prod_j\mathrm{CNOT}(\text{data}_j\text{ of }B_0\to\text{data}_1\text{ of }B_j)\cdot E^{\otimes(k+1)}$
has depth $2m_0+1$. It is exact on the code space: unencoding maps a code state to
data $\otimes|0\rangle\otimes|+\rangle$, the bare CNOTs act only on data, and $E^{-1}=E$. Rate:
$k/n=\Pr[|\mathrm{Bin}(m_0,\tfrac12)-m_0/2|\le s]\ge1-2e^{-2s^2/m_0}\ge1-2e^{-2}$ by Hoeffding.
Then $\log_2(Rd)\ge m_0/2-s-1$ and $(2m_0+1)/\log_2 d\to4$.

**Claim 3 (sketch).** The circuit of Claim 2 is a CNOT circuit of depth $O(\log n)$ on $N$
qubits. In measurement-based form it becomes a bounded-degree graph state on $O(N\log n)$ qubits.
That graph state can be prepared in $O(1)$ CZ layers by edge colouring. Measuring all
non-output vertices in Pauli bases in a single round, followed by Pauli-frame corrections, then
implements the Clifford (Raussendorf–Browne–Briegel: the Clifford part of MBQC needs one
measurement round). This is routine but not written out here.

**Claim 4.** The noiseless identity simulation is the physical circuit equal to the ideal circuit
with $N=k$ and $T=D$. It satisfies every hypothesis that does not involve noise, so arguments of
those types cannot exceed what Claims 1–2 and the earlier attempt's counting give. Under
arbitrary matchings, $L=\log_2 N!\approx N\log N$ per layer, and the counting inequality of the
earlier attempt holds with $T=O(D)$, as that attempt's Dead ends section records.

**Independent check of the earlier attempt** (`2026-12-12-codex-new-r1-c.md`, Claim 1). I re-derived
the key steps: the overlap packing, with $\langle\psi_A|\psi_{A'}\rangle=2^{-\mathrm{rank}(A-A')}$,
and the bound $3/4$ for the word code; the fault-averaged Choi matrices
$(1-p)J_y/\mathrm{Tr}J_y+pI/q^2$, which have minimum eigenvalue $\ge p/q^2$ and so lie inside
grid cells with positive vertices; and the projector cutoff ($\|P+P'\|\le7/4$). I found no error.
The bound is a fault-tolerant extension of Herbert-type SWAP-counting depth bounds. The noise
serves only to make the instrument alphabet finite, giving $C_p=O(q^4\log(q/p))$ bits per
location.

## Verification

`attempts/qldpc-fault-tolerance-overhead/qrm_lightcone/qrm_np_layer.py` (numpy, deterministic,
about 2 minutes) builds the Claim 2 circuit and checks the following.
(a) Exactness on all $k+1$ blocks, by GF(2) symplectic propagation: stabilizers map into the
stabilizer group; $\bar X$ of each control maps to $\bar X_c\bar X_t$ and $\bar Z$ of each target
maps to $\bar Z_c\bar Z_t$; all other logicals are fixed.
(b) The inequalities of Claim 1 on the explicit circuit.
(c) The distances, by brute force for $m_0=4$.
Output:

```
m=4 r=2 r'=1: [[n=16, k=6, d=4]]   depth 9   log2(kd/n)=0.585  min_j|Λ_j∩B0|=16  exactness OK
m=4 r=3 r'=0: [[n=16, k=14, d=2]]  depth 9   log2(kd/n)=0.807  min_j|Λ_j∩B0|=16  exactness OK
m=5 r=3 r'=1: [[n=32, k=20, d=4]]  depth 11  log2(kd/n)=1.322  min_j|Λ_j∩B0|=32  exactness OK
m=6 r=3 r'=2: [[n=64, k=20, d=8]]  depth 13  log2(kd/n)=1.322  min_j|Λ_j∩B0|=64  exactness OK
asymptotic family (closed form): m=32 rate .980 log2 d=10 ratio upper/lower 6.52;
  m=64 rate .967 log2 d=24 ratio 5.39; m=128 rate .973 log2 d=52 ratio 4.95 (-> 4)
```

There is no Lean formalization. The problem has `lean_status: pending`, so no frozen statement
exists. The operator-algebra step (Knill–Laflamme compression of Heisenberg images) is not
available in `InfoTheory.Core`. The only combinatorial step, the double count, is elementary.

## Dead ends

- **Turning the NP pigeonhole into a proof.** It needs the "touch sets" of distinct logical gates
  in $B_0$ to be disjoint. In constant-rate codes, logical supports must overlap heavily, since
  disjoint supports force $n\ge kd$. A depth-$t$ circuit lets one physical qubit serve $2^t$ of
  them. Claim 2 shows the overlap is really exploited. This confirms and quantifies the remark in
  the earlier attempt that distance alone does not force disjoint touches.
- **A fault-tolerant version via spread counting.** A single fault on $q\in B_0$ spreads into up
  to $Rd$ different partner blocks, but one error per block is correctable. So spread across
  blocks is harmless, and a contradiction requires spread *within* a block. I could not bound the
  within-block spread of the unencode/re-encode structure for general gadgets.
- **Partial unencoding of QRM blocks (Plotkin levels) as an FT interpolation.** Unencoding $\ell$
  levels exposes $2^\ell$ sub-codewords of distance $d/2^\ell$. I did not find a robust schedule,
  so this is an open direction, not a result.

## Literature check and novelty

- Nguyen–Pattison v2 (read in full, §1.1–1.4): Theorem 1.2 gives quantum depth
  $D\cdot O(\log^{1+o(1)}(|C|/\varepsilon))$ at $O(W)$ qubits, with arbitrary connectivity and
  $O(1)$ classical time per step. §1.2.6 can be tuned to $\tilde O(\log)$ space with constant time.
  §1.4 states the pigeonhole heuristic and the conjecture of optimality.
- Han–Liu (arXiv:2609.28461v2, Thm 3.12): blocks of length $n=\Theta(\log(WD/\varepsilon))$, depth
  $\le C_TD\log(WD/\varepsilon)$ under a width condition, arbitrary connectivity, classical time
  charged. Their per-layer cost is $\Theta(n)$.
- Bharti–Haug–Tanggara (arXiv:2608.26272v1): Thm 1 is about an erasure memory with ideal recovery,
  $C_{\min}=\Theta(S(K+\log(S/\varepsilon)))$, so the log term is **additive and amortized over
  width**. Their abstract says wide computations may achieve constant relative overhead. Thm 2 is
  conditional on $O(1)$-time gadgets for arbitrary logical layers, and Claim 1 shows such gadgets
  must be measurement-based or have depth $\ge\log_2(Rd)$.
- Krishna–Zémor (arXiv:2510.03057v1): classical codes. Constant-depth robust gadgets for a
  *single* targeted CNOT force $k=O(n/d^{1/q})$, $q\le4\cdot2^\ell$. Their result is about one
  in-block gate and robustness. Claim 1 is about a parallel cross-block layer and is
  noise-free.
- Holmes (arXiv:2606.13521) gives counting bounds for generating the full logical Clifford group
  with local transversal layers. Guyot et al. (arXiv:2502.13889) give no-go results for 1-local
  addressable gates.
- Searches covered addressable logical gates and depth lower bounds, light cones and code
  distance, and FT overhead lower bounds. I did not find the parallel-layer bound
  $t\ge\log_a(md/n)$, its QRM tightness, or the observation that NP's §1.4 step fails
  noiselessly. The light-cone ingredient is folklore (cf. Bravyi–Hastings–Verstraete-type
  arguments), so I claim novelty only for the statement and its application, not the technique.

**Problem-file text that is now outdated or imprecise.** (i) "logarithmic time overhead (Nguyen
and Pattison 2024)": NP achieve $\log^{1+o(1)}$, and the purely logarithmic bound is Han–Liu 2026.
(ii) "establishing an unavoidable logarithmic overhead factor" for Bharti–Haug–Tanggara: their
bound is an additive $\log(S/\varepsilon)$ per time step in cumulative spacetime, amortizable over
width. It does not give a log factor for wide circuits. (iii) The opposite corner of the
tradeoff, constant time with $\tilde O(\log)$ space (NP §1.2.6), is not mentioned.

## References

- Prior attempt: `attempts/qldpc-fault-tolerance-overhead/2026-12-12-codex-new-r1-c.md` (checked;
  Claim 1 independently re-derived).
- Q. T. Nguyen, C. A. Pattison, arXiv:2411.03632v2 (2025), Thm 1.2, §1.2.3, §1.2.6, §1.4.
- Z. Han, Z.-W. Liu, arXiv:2609.28461v2 (2026), Thm 3.12.
- K. Bharti, T. Haug, A. Tanggara, arXiv:2608.26272v1 (2026), Thms 1–2.
- A. Krishna, G. Zémor, "Tradeoffs on the volume of fault-tolerant circuits," arXiv:2510.03057v1.
- R. Raussendorf, D. Browne, H. Briegel, "Measurement-based quantum computation on cluster
  states," Phys. Rev. A 68, 022312 (2003).
- E. Knill, R. Laflamme, "Theory of quantum error-correcting codes," Phys. Rev. A 55, 900 (1997).
