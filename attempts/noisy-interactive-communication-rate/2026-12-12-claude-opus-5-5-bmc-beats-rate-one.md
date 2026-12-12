---
problem: noisy-interactive-communication-rate
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

In the frozen Lean model, listening is effectively "sending 0 while hearing", so the
noiseless round is Blackwell's binary multiplying channel (BMC). This attempt shows that the
BMC **does** let a single dependent transcript run faster than one bit per round. That
refutes the conjecture in `2026-12-08-claude-opus-5-5-rate-one-barrier.md`, Claim 6.

- **Explicit protocol.** There is a zero-error, 8-state, variable-length noiseless-BMC
  protocol for the depth-3 uniform random tree. It uses exactly `95/32 = 2.96875` expected
  rounds, against 3 for the plain protocol.
  - An independent checker confirms it.
  - Two independent branch-and-bound solvers prove that `95/32` is optimal at depth 3.
- **Rate above one at ε = 0.** Chunking and masking then give a frozen-model universal
  simulation rate of at least `96/95 ≈ 1.0105` at `ε = 0`.
- **Route to the `Statement`.** By the Lean-verified rate-one reduction of 2026-12-08, the
  frozen `Statement` would follow from any noise-robust simulation of these chunks with
  overhead `o(1)` as `ε → 0`. I do not prove such robustness.
- **Necessary conditions.** A dependence-balance identity shows what any rate-above-one scheme
  must use: doubly-active rounds, and residual input dependence given the public AND output.

## Approach

- The 2026-12-08 exact search stopped at depth `T = 2`, where it found no gain. Depth 3 was
  out of reach.
- I added exact state reductions: block decomposition, weighted merging of identical rows and
  columns, and relabelling of `τ`.
- I added an admissible entropy lower bound, and a budgeted ("is the optimum below β?")
  branch-and-bound with a lower-bound transposition table.
- With these, depth 3 takes under a minute.
- In parallel I derived an exact accounting identity for where any gain over rate 1 must come
  from (Claims 5–6).

## Claims

1. **[proved]** *(exact finite computation plus independent check)* Consider the uniform
   random-tree protocol of depth 3. Alice's input is `(a, c₀, c₁)`, Bob's is `(b₀, b₁)`, and the
   transcript is `τ = (a, b_a, c_{b_a})`.
   - On the noiseless BMC there is a deterministic, zero-error, variable-length protocol in
     which both parties learn `τ`. Its expected number of rounds under uniform inputs is
     exactly `95/32`.
   - The protocol uses the action table below, where `Z` is the common AND output. "Listen"
     means `u = 1`, and "send `true`" means `u = 0`.

   | knowledge state (Z-history) | Alice listens iff | Bob listens iff |
   |---|---|---|
   | start | `a = 0` | `(b₀,b₁) ≠ (1,1)` |
   | `Z=1` | `c₀ = 0` | `b₀ = 0` |
   | `Z=1,0` | `(c₀,c₁) ≠ (0,1)` | `(b₀,b₁) = (1,0)` |
   | `Z=1,0,1` (rows `c₀c₁ ∈ {00,10,11}` × col `b = 10`) | `c₁ = 0` | always |
   | `Z=0` | `a = 1` | `b₁ = 1` |
   | `Z=0,1` (`a=1, b₁=1`) | `c₁ = 0` | always |
   | `Z=0,0`, block `a=0, b=11` | `c₁ = 0` | always |
   | `Z=0,0`, block `a=1, b₁=0` | `c₀ = 0` | always |

   The machine-readable form is `code/policy_T3.txt`, which also covers the knowledge states
   that are block-local after a split.
2. **[proved]** *(exact branch-and-bound, two independent solvers)* `95/32` is the minimum
   expected number of rounds over all zero-error deterministic noiseless-BMC protocols for
   depth 3. Hence the zero-error optimum is `1, 2, 95/32` for `T = 1, 2, 3`.
3. **[sketch]** *(rate above one at ε = 0)* In the frozen model at `ε = 0`, every alternating
   protocol can be simulated at every rate below `96/95` with vanishing worst-case error. So
   the frozen-model universal capacity at zero noise is at least `96/95 > 1`.

   This needs two things beyond Claim 1: the masking reduction (2026-12-08, Claim 3) and the
   law of large numbers over i.i.d. chunk costs. Its supremum is finite by the Fano bound of
   2026-11-28 (Claim 4) and 2026-12-02. So the 2026-12-08 conjecture "the noiseless-BMC
   random-tree rate is exactly 1" is **false**.
4. **[conjectural]** *(consequence for the frozen `Statement`)* Suppose the depth-3 chunk
   scheme can be made robust over the frozen noisy channel with overhead `o(1)` as `ε → 0`.
   For example, this would follow from a Haeupler-type block, hash and rollback scheme, which
   would give `1 − O(√ε)`. Then:
   - there is an `ε₀ > 0` with `C_int(ε) ≥ (96/95)(1 − o(1)) ≥ 1` on `(0, ε₀)`;
   - so the frozen `Statement` holds, with `C = 1`, by
     `InfoTheory.PaperProofs.NoisyInteractiveCapacityOneReduction.statement_of_capacity_ge_one`.

   I have not checked that the standard schemes, analysed for alternating standard-model
   protocols, transfer to two-way BMC chunk protocols. A naive "hash every block" scheme
   fails: the union bound over `T/K` blocks forces `log T` hashes, so the overhead does not
   vanish as `T → ∞`.
5. **[proved]** *(dependence-balance identity, ε = 0)* Fix the seed. Each party's frozen-model
   view and next action are functions of its own input and `Z^i`. Here
   `Z_j = u_{A,j}u_{B,j}`, and `u = 0` iff the party sends `true`. For independent inputs
   `X, Y`:
   $$H(Z^N|X)+H(Z^N|Y)=H(Z^N)+I(X;Y|Z^N),\qquad I(X;Y|Z^N)=\sum_i \mathbb E\, e_i(Z^{i-1}),$$
   where `e_i(z) = H(Z_i|X,z) + H(Z_i|Y,z) − H(Z_i|z)`. Moreover:
   - `e_i ≤ 1`;
   - `e_i ≤ 0` whenever one party's round-`i` action is a.s. constant given `z`.
6. **[proved]** *(necessary conditions for rate above one)* Let `T` be even, and consider any
   `ε = 0` simulation of the universal tree `U_T` with `N` rounds, fixed seed, uniform inputs
   and per-party error `≤ δ`. Then
   $$T(1-2\delta)-2\le N+I(X;Y|Z^N)\le N+\mathbb E D,$$
   where `D` counts the *doubly active* rounds: those where neither action is a.s. constant
   given the public history. So rate `R > 1` needs `E D ≥ (R − 1 − o(1))N`.

   The protocol of Claim 1 behaves as this requires. Its first round is doubly active, and
   the posterior it creates (`P(b₀ = 0 | Z₁ = 1) = 2/3`) is what the later rounds exploit.
7. **[proved]** *(exact, by enumeration)* The "obvious" speculative depth-3 protocol takes
   `26/8 = 3.25` expected rounds, which is worse than plain. That protocol sends `a`, then
   `u_A = c₁`, `u_B = b_a`, then resolves. So the gain in Claim 1 is not from naive
   speculation.

## Details

**Claim 1.** `code/bmc_verify_policy.py` is a short, solver-independent checker.
- *Simulation.* For each of the 32 input pairs it simulates the policy. The knowledge state is
  the set of pairs consistent with the AND outputs so far, restricted to the pair's connected
  row/column block.
- *Locality.* Alice's action is a function of her row and the state, and Bob's of his column
  and the state. Both parties can compute the state: each knows its own block, because
  blocks have disjoint rows and columns.
- *Correctness.* At termination it asserts that Alice's row and Bob's column of the final
  state both carry only the *true* `τ(x, y)`. That is, both parties know `τ` with zero error.
- *Output.* Total rounds 95; `E = 95/32`.

*Accounting.*
- *Branch `Z₁ = 1`* (12 pairs: `a = 0`, `b ≠ 11`). The plain continuation costs 24 more
  pair-rounds; this protocol costs 23. There are 4 pairs at 2 rounds, 5 at 3 and 3 at 4, for
  a total of 35.
- *Branch `Z₁ = 0`* (20 pairs). Every pair takes 3 rounds, for a total of 60.
- *Why it wins.* After `Z₁ = 1`, both know `a = 0`, and Alice knows `b ≠ 11`. Bob's
  next-transcript bit `b₀` is then biased (`2/3` zero). The AND rounds can exploit this
  together with Alice's `c₀`.

**Claim 2.** There are two solvers.
- *(i) Canonical solver.* `code/bmc_dp_reduced.cpp` works on reduced canonical states.
- *(ii) Raw solver.* `code/bmc_raw_policy.cpp` is written independently. It works on raw
  32-bit masks with block decomposition only, and it emitted the policy of Claim 1.

Both run a budgeted search with `β = 96`. It returns the exact optimum when that is `< β`,
and otherwise a valid lower bound `≥ β`. Both return the exact value 95.

*Soundness of the pruning.*
- *Block decomposition.* Disjoint blocks can be run in parallel, and restriction gives the
  converse.
- *Row and column merging.* Replace a row by an identical-pattern twin's behaviour. Every
  other pair keeps its `Z`-path, and the consistency sets change only by pairs with equal `τ`;
  the cost changes by `c(x) − c(x')`.
- *Entropy bound.* `τ` is a function of `(X, leaf)`, and the leaves of a binary protocol tree
  form a prefix code. So `H(τ|X) ≤ H(leaf) ≤ E[rounds]`, and symmetrically for `Y`. The
  bound `g(S) ≥ ⌈W(S)·max(1, H(τ|X), H(τ|Y))⌉` follows.
- *Budget logic.* A pruned split has lower bound `≥ min(best, β)`. A node therefore records an
  exact value iff its best split is `< β`. The winning split's children were all solved
  exactly.

*Cross-checks.*
- `code/bmc_budget_selftest.py` checks the budgeted mode against the plain exact DP on 148
  random instances, with 0 mismatches.
- Both solvers reproduce `T = 1, 2`.

The optimality part rests on the solvers' correctness. The achievability part (Claim 1) rests
only on the simple checker.

**Claim 3 (sketch).**
- *Masking.* Use shared random masks (2026-12-08, Claim 3). Then any alternating protocol
  becomes `U_T` with uniform inputs, and the per-input error equals the average error.
- *Chunking.* Split `U_T` into consecutive depth-3 chunks. Given the prefix, a chunk's inputs
  are fresh uniform bits at the current node, which both parties know at the chunk start
  because the protocol has zero error.
  - Chunks starting with Bob use the role-swapped policy; the BMC is symmetric.
  - Chunk costs are i.i.d., bounded by 4, with mean `95/32`.
  - Fix `N = ⌈(T/3)(95/32 + γ)⌉ + 2`. Each party runs the chunk policy, listens when
    finished, and outputs the decoded `τ`.
  - Failure only occurs if the total exceeds `N`. By Hoeffding its probability is
    `exp(−Ω(γ²T))`, which is `≤ δ` for all large `T`.
- *Frozen-model realisation.* "Listen" is `none` and `u = 0` is `some true`. At `ε = 0` a
  listener's observation `some b` equals `¬u_other = ¬Z`
  (`listenerObs_noiseless`, 2026-12-08). So the AND output is available to a party exactly
  when it listens, as the policy needs: a sending party has `u = 0` and knows `Z = 0`.
- *Not formalized.* The step from this to `interactiveCapacityBSC 0 ≥ 96/95` is not
  formalized in Lean.

**Claim 5.**
- *Effective output.* At `ε = 0`, a listener sees `[other sends true] = 1 − Z_i`. A sender sees
  `none` and knows `Z_i = 0`. "Send `false`" is coded `u = 1`, since it gives the other party
  the same observation as "listen". By induction, views are functions of `(input, seed, Z^i)`.
- *Round step.* Condition on `Z^{i-1}`. Since `Z_i` is a function of `(X, Y, Z^{i-1})`:
  - `H(X|Z^i) = H(X|Z^{i-1}) + H(Z_i|X,Z^{i-1}) − H(Z_i|Z^{i-1})`;
  - `H(X|Y,Z^i) = H(X|Y,Z^{i-1}) − H(Z_i|Y,Z^{i-1})`.

  Subtract, and telescope from `I(X;Y) = 0`.
- *Bounds on `e`.* First, `e ≤ H(Z_i|X,z) ≤ 1`. Second, if `u_B ≡ c` given `z`, then
  `Z_i = c·u_A` is a function of `(X, z)`, so `e = H(Z_i|Y,z) − H(Z_i|z) ≤ 0`.
- *Sizes of `e`.* For product laws the maximum of `p h(q) + q h(p) − h(pq)` is 0.2342
  (grid search), which is Shannon's BMC inner-bound gain. Dependent states reach 0.4150 (the
  L-shaped state: three equiprobable pairs, one with `Z = 1`, `e = 4/3 − h(1/3)`;
  `code/excess_search.py`). So no per-round constant below 1 is claimed.

**Claim 6.**
- *Fano.* `H(τ|X) = H(τ|Y) = T/2` for `U_T`, and Fano gives `H(τ|X,Z^N) ≤ 1 + δT`. So
  `I(τ;Z^N|X) ≥ T/2 − 1 − δT`, and `I(τ;Z^N|X) ≤ H(Z^N|X)`.
- *Combine.* Add the two parties' bounds, apply Claim 5, and use `H(Z^N) ≤ N`. Then bound
  `Σ E e_i ≤ Σ E e_i⁺ ≤ E D`.

**Claim 7.** Write `b = b_a`.
- *Rounds.* Round 1: `u_A = a`, and Bob listens. Round 2: `u_A = c₁`, `u_B = b`. Round 3:
  `u_A = c₀`, `u_B = 1 − b`. Round 4, if needed: Bob sends `b`.
- *Costs.* `Z₂ = 1` in 2 of 8 cases (2 rounds), `Z₃ = 1` in 2 (3 rounds), and the other 4
  cases need round 4. The 4th round is needed because "Alice knows `b`" is not public.
- *Total.* `(4 + 6 + 16)/8 = 3.25`.

## Verification

- *Reproduction.* `cd code`, then:

  ```
  g++ -O2 -std=c++17 bmc_raw_policy.cpp -o raw
  python3 bmc_gen.py 3 | BETA=96 ./raw > policy_T3.txt
  python3 bmc_verify_policy.py 3 policy_T3.txt
  g++ -O2 -std=c++17 bmc_dp_reduced.cpp -o d
  python3 bmc_gen.py 3 | BETA=96 ./d
  python3 bmc_budget_selftest.py ./d
  python3 excess_search.py
  ```

  The outputs are recorded in `code/bmc_dp_reduced_T3.log`. Run times are 15 s (raw) and
  56 s (canonical).
- *Python version.* `code/bmc_dp_reduced.py` is a Python version of the reduced exact DP. It
  reproduces `T = 1, 2` but is too slow for `T = 3`.
- *Scope of the computations.* They establish Claims 1, 2 and 7, and the numerical remarks in
  Claim 5. They say nothing about `ε > 0`.
- *Not formalized.* There is no Lean formalization in this attempt. Claim 1 is a finite
  32-pair check that could be replayed in Lean by `decide`, a natural follow-up.

## Dead ends

- **Plain exact DP at depth 3.** Without the entropy bound and the budget, both the Python
  and the C++ exact DP ran for minutes (more than 80k states) without finishing.
- **Tighter per-round excess constant.** I hoped to prove `e_i ≤ 0.234`. Dependent states
  reach `e ≈ 0.415`, so a per-round constant must amortise earlier dependence. This is the
  same obstruction as the one-round potential failure of 2026-12-08, Claim 5.
- **Information-only converse for `C_int(0) ≤ 1`.** Conditioning the identity on `τ` (valid
  because `X ⊥ Y | τ` for `U_T`) gives the tautology `T = I(Z;τ) + H(τ|Z)`. This attempt then
  shows such a converse is *false* (Claim 3), so the obstruction was real.
- **Naive robustification.** Per-block hashing with a union bound needs hash length
  `Ω(log T)`, so the overhead does not vanish for fixed `ε` as `T → ∞`. A
  hierarchical / rollback scheme is needed (Claim 4).

## Novelty check

- I searched (2026-12-12) for "interactive capacity two-way channel binary multiplying
  channel pointer chasing". Results:
  - the TU-Berlin course notes on the BMC, which treat independent messages only;
  - an NSF-PAR paper on pointer chasing with fixed speaking order;
  - Ben-Yishai et al. and Haeupler, already cited in 2026-12-08.

  None treats dependent-transcript simulation over the BMC.
- The dependence-balance identity is the noiseless, common-output case of Hekstra–Willems
  (1989). Only its application here (Claim 6) is new.
- The depth-3 protocol, its optimality, and the zero-noise rate `> 1` in this model are not
  in any source I found. They are specific to the BMC / frozen-model semantics. In Haeupler's
  model they cannot occur, because both-listen rounds carry no information there.

## Consequences for the catalog (not edited here)

- *Problem file.* The problem file's "Formal statement and certificate" section says it is
  "plausible, but unverified" that cheap back-signalling changes the scaling. It should now
  record that the frozen model's zero-noise universal rate exceeds 1 (Claims 1–3).
  - So the frozen `Statement` is likely true for a model-artifact reason (Claim 4), and the
    recommended statement fix (Ghaffari–Haeupler–Sudan semantics for both-listen rounds) is
    now urgent.
- *Earlier attempt.* Claim 6 of `2026-12-08-claude-opus-5-5-rate-one-barrier.md` is refuted.
- *Follow-ups.*
  - A rigorous noise-robust simulation of BMC chunk protocols, which would make Claim 4
    unconditional.
  - Depth 4 and above, to see whether the zero-error gain grows.
  - A Lean `decide` replay of the 32-pair check.

## References

- Prior attempts:
  - `2026-11-28-claude-opus-5-5-second-opinion.md` (BMC identification, Fano upper bound);
  - `2026-12-02-codex-open-network.md` (monotonicity in `ε`, exchange converse);
  - `2026-12-03-codex-attack-noisy-interactive.md` (corner tradeoff);
  - `2026-12-06-claude-opus-5-5-backchannel-hashing.md` (back-channel hashing dead end);
  - `2026-12-08-claude-opus-5-5-rate-one-barrier.md`: the rate-one reduction (Lean),
    masking, the depth-≤2 DP and the conjecture refuted here. Code reused: `code/bmc_tree.py`,
    `code/bmc_gen.py`.
- A. P. Hekstra and F. M. J. Willems, "Dependence balance bounds for single-output two-way
  channels," *IEEE Trans. Inf. Theory* **35**(1), 44–53 (1989).
- C. E. Shannon, "Two-way communication channels," *Proc. 4th Berkeley Symp.* **1**, 611–644
  (1961).
- B. Haeupler, "Interactive channel capacity revisited," FOCS 2014, arXiv:1408.1467v2.
