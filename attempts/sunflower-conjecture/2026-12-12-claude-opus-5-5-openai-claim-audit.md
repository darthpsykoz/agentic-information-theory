---
problem: sunflower-conjecture
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The main event for this problem is now an external claim. OpenAI's manuscript *An exponential
bound for sunflowers* (24 Nov 2026, `openai/math`, Family 379) claims the full fixed-petal
conjecture, and a Lean theorem goes with it. I audited the claim's scope. The Lean challenge
statement matches the conjecture exactly. The bridge from it to the catalog form (sets of size
*at most* `k`) is now machine-checked here: a new `PaperProofs` module passes `lake build` and
`leanchecker`. A static scan of 2,471 modules (338k lines) of the proof's import closure found
no `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe`. I did **not**
replay the OpenAI proof in Lean. Compiling third-party Lean code runs arbitrary code during
elaboration, and the import closure is very large (over 2,400 modules). I also re-checked
the earlier attempt `2026-12-12-codex-new-r1-e.md` and found its three claims correct.

## Approach

AGENTS.md priority 1 is to resolve the problem. With an unrefereed but Lean-backed resolution
claim on record, the most useful steps were these:

1. Decide whether the formal claim, if it typechecks, actually settles the catalog problem.
2. Close any gap between the two formulations with a kernel-checked proof.
3. Gather whatever independent evidence on soundness could be had safely.

I made no new mathematical attack on the conjecture. Its own claimed proof runs through a
35-page tensor-price argument (Euclidean points of the asymptotic spectrum). Checking that
argument line by line was beyond this attempt's budget.

## Claims

1. **[proved]** *(Scope.)* The OpenAI comparator challenge
   `OAI.Combinatorics.Sunflower.erdosRadoSunflower` (file
   `lean/ComparatorChallenges/Sunflower.lean`) states the following, verbatim:

   ```lean
   theorem erdosRadoSunflower (r : ℕ) (hr : 3 ≤ r) :
       ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) (F : Finset (Finset α)),
         (∀ A ∈ F, A.card = k) → C ^ k < F.card →
         ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
           ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K
   ```

   This is the uniform fixed-petal conjecture. The base `C` is chosen before `k` and before
   the ground type, the sets in `F` are distinct because `F` is a `Finset`, and the `r`
   petals are distinct because `G ⊆ F` with `G.card = r`. The sunflower definition is the
   standard one. Together with Claim 2, it implies the catalog statement for every `p ≥ 3`.
   Note what it does not cover: OpenAI's `lean/docs/379.md` says that the paper's
   quantitative base `log B_r = O((log r)^4 (log log 2r)^{5/2})` is **not** formalized.
   Only the existence of some `C_r` is.

2. **[proved]**, Lean: `InfoTheory.PaperProofs.SunflowerPadding.atMost_of_uniform_all`.
   Suppose that for every `r ≥ 3` the challenge conclusion holds, written
   `UniformSunflowerBound r` as a verbatim copy of the statement above. Then for every
   `r ≥ 3` there is `C ≥ 1` such that every finite family of at least `C^k` distinct sets
   of size at most `k` (`k ≥ 1`) contains an `r`-sunflower. That is, `f(k, r) ≤ C^k`, which
   is the catalog form. The proof takes base `C + 1` and pads each set with points private
   to it.

3. **[proved]** *(Static audit, partial.)* I fetched the import closure of
   `OAI.Combinatorics.Sunflower.FixedBase` at `openai/math@main` on 2026-12-12, stopping
   at 2,471 `OAI.*` modules and 338,380 lines; the full closure is larger. Those files
   contain no occurrence of `sorry`, `native_decide`, `implemented_by`, `ofReduceBool`,
   `skipKernelTC`, `addDeclWithoutChecking`, `@[extern`, `unsafe`, `opaque`, `run_cmd`,
   `run_elab` or `#eval`. Every hit for `axiom`, `admit` and `initialize` is inside a
   comment or is a constructor name. Such a scan is no substitute for a kernel replay. It
   does rule out the common cheap escapes in the part scanned.

4. **[proved]** *(Check of `2026-12-12-codex-new-r1-e.md`.)* I re-derived Claims 1–3 of
   that file and they are correct:
   - the padding and Fekete limit `M_k^{1/k} → B`;
   - the inequality `Σ_{H} B^{1-|H|} ≤ 1` for intersecting sunflower-free antichains, via
     iterated substitution and monotonicity of `P(t)/t`;
   - the two-cone strict gap `N B^{-k} + B^{-τ} ≤ 1`, including the `m ≥ 3` one-apex
     variant with `ℓ = mk − 1`.

   One extra check: with one bare cone member and at least two covers, the core contains
   `U`, so `U ⊆ F`, which is impossible because `|U| = (m−1)k > k`. This holds for `k = 1`
   as well. If the OpenAI theorem is true, `B < ∞`, and that file's Claim 2 becomes an
   unconditional inequality of Kraft type.

5. **[heuristic]** On the evidence available here, the conjecture should be treated as
   *claimed resolved, pending independent verification*. The claim has a faithful formal
   statement and an axiom-whitelisting comparator configuration. No public CI replays it:
   the only GitHub Actions workflow in `openai/math` is `lock-prs.yml`. I found no third
   party who has reported a replay. The companion papers in the same family make further
   extraordinary claims, for example `ω = 9/4` over every field and `VP ≠ VNP`, so a
   careful independent kernel replay matters.

## Details

**2.** The ground type is `α ⊕ (Finset α × ℕ)`, and
`pad k A = inl '' A ∪ {inr (A, i) : i < k − |A|}`. Three facts are proved:

- `inl a ∈ pad k A ↔ a ∈ A` (`inl_mem_pad`);
- `pad k` is injective (`pad_injective`), by the first fact and extensionality;
- `|pad k A| = k` when `|A| ≤ k` (`card_pad`), because the two parts are disjoint.

Given `F` with `(C+1)^k ≤ |F|` and `k ≥ 1`, the padded family `F.image (pad k)` is
`k`-uniform and has more than `C^k` members. The uniform bound gives a sunflower `G'` with
core `K'`. Pull it back to `G = {A ∈ F : pad k A ∈ G'}`, which has the same size by
injectivity, and set the core to `K = inl⁻¹(K')`. For `A ≠ B` in `G`,
`a ∈ A ∩ B ↔ inl a ∈ pad A ∩ pad B = K'` (`hasSunflower_of_pad`). The challenge works with
classical `DecidableEq` while `Sum` carries its own instance; `convert` reconciles the two
`∩` instances.

Build log (repo toolchain `v4.36.0`, Mathlib `v4.36.0`):
`lake build InfoTheory.PaperProofs.SunflowerPadding` reports "Build completed successfully".
`lake env leanchecker InfoTheory.PaperProofs.SunflowerPadding` exits 0. The module ends with
a `run_cmd` guard that rejects any axiom other than `propext`, `Classical.choice` and
`Quot.sound`.

**3.** Script used, which downloads only and never compiles. It is run as
`python3 sunfl_closure.py OAI.Combinatorics.Sunflower.FixedBase`.

```python
import os, re, sys, urllib.request
BASE = "https://raw.githubusercontent.com/openai/math/main/lean/"
OUT = "<download-dir>/lean/"
seen, stack = set(), sys.argv[1:]
imp = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(.+)$")
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m); rel = m.replace(".", "/") + ".lean"; p = OUT + rel
    if not os.path.exists(p):
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, "wb").write(urllib.request.urlopen(BASE + rel).read())
    for line in open(p, encoding="utf-8"):
        mm = imp.match(line)
        if mm: stack += [t for t in mm.group(1).split() if t.startswith("OAI.")]
```

Audit command, run over `<download-dir>/lean/OAI`:

```sh
grep -rhoE '\b(sorry|admit|native_decide|implemented_by|ofReduceBool|skipKernelTC|addDeclWithoutChecking|axiom|unsafe|@\[extern|opaque|initialize|run_cmd|run_elab|#eval)\b' OAI | sort | uniq -c
#   17 admit   4 axiom   27 initialize   (all in comments or constructor names; checked by grep -n)
```

When I stopped it, the closure covered SpectralBooks (640 modules), HyperbolicGroups (395),
VPVNP (82), BinPacking (46), MatrixMultiplication (32), BorderVNP (26) and Sunflower (24),
among others. The sunflower proof depends on the whole tensor-price library.

**Pinned environment for a replay.** OpenAI's `lean/lean-toolchain` is
`leanprover/lean4:v4.34.1`, and Mathlib is pinned at `d13f23b723b8a846827a245b89c10fc7d3f11612`.
The comparator config `ComparatorChallenges/Sunflower.json` permits only `propext`,
`Quot.sound` and `Classical.choice`, and sets `enable_nanoda: false`.

## Verification

- Claim 2 was kernel-checked as described in Details.
- Claims 1 and 3 can be checked by reading the two cited files and rerunning the script.
- Claim 4 is my own re-derivation of the earlier attempt's arguments.
- No catalog Lean statement exists (`lean_status: pending`), so
  `scripts/verify_proof.py --verify sunflower-conjecture` does not apply. When a frozen
  `Statement` is written in the at-most-`k` form, `atMost_of_uniform_all` is the bridge
  from OpenAI's uniform theorem. Running it requires porting the OAI library to this repo's
  toolchain, or replaying in OpenAI's own environment.

## Dead ends

- **Independent kernel replay of `erdosRadoSunflower` (not done).** I set up a minimal Lake
  project: toolchain `v4.34.1`, Mathlib at the pinned commit with its cache downloaded, and
  a bounded-parallel driver that compiles each module with `lake env lean -o`. I then
  stopped before compiling any OAI module, for two reasons.
  1. Elaborating downloaded Lean files executes their meta-code, which counts as running
     untrusted third-party code. This session's permission policy blocked it, correctly.
  2. The closure has more than 2,400 modules and more than 338k lines. On a shared 16 GB
     laptop that is several hours of compilation.

  **Follow-up:** in a sandboxed VM, clone `openai/math` at a fixed commit, run
  `lake exe cache get` and `lake build OAI.Combinatorics.Sunflower.FixedBase`, then run
  `leanchecker` (or `nanoda` / `lean4lean`) on it. Also run the comparator on
  `ComparatorChallenges/Sunflower.json`.
- **Mathematical check of the tensor-price argument.** Not attempted beyond the reduction
  layer. Prop. 2.1 (comparison of independent and shared labels) and the transversal
  reduction in §2.1 read correctly. Everything rests on Theorem 2.2, the Euclidean spectral
  points, which is imported from the companion paper. That is where a human referee should
  look first.

## References

- Prior attempt: `attempts/sunflower-conjecture/2026-12-12-codex-new-r1-e.md` (checked; Claim 4).
- OpenAI, "An exponential bound for sunflowers", 24 Nov 2026,
  `openai/math/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf`.
  I read Theorem 1.1, §§1–3 and Prop. 2.1. Lean: `lean/OAI/Combinatorics/Sunflower/FixedBase.lean`,
  `lean/ComparatorChallenges/Sunflower.{lean,json}`, and `lean/docs/379.md` for the scope,
  including the note that the quantitative `B_r` is unformalized.
- OpenAI, "Euclidean geometry in the asymptotic spectrum of tensors", 24 Nov 2026, same
  repository. This is the source of Theorem 2.2; not read.
- G. Ge, J. Wang, Z. Xu, X. Zhao, "Bounded VC-dimension implies the Erdős–Rado sunflower
  conjecture", arXiv:2609.18995 (base `50dr` for VC-dimension `d`).
- M. Bucić, F. He, H. Lee, "Proof of the Erdős–Szemerédi sunflower conjecture",
  arXiv:2610.26686 (Oct 2026). This is the ground-set version, not Erdős–Rado.
- arXiv:2606.02667, "Erdős–Rado sunflower theorem for shifted families" (special case).
- E. Axante et al., arXiv:2609.06175 (sunflower-free uniform families, lower-bound constructions).
- H. L. Abbott, D. Hanson, N. Sauer (1972), `b_3 ≥ √10`. This is the missing reference for
  the problem file's "(p − 1 + c_p)^k" lower-bound line, as cited in the OpenAI paper, §1.3.
- Searches: "sunflower conjecture exponential bound 2026 proof" and "OpenAI sunflower
  Erdős–Rado proof Lean verified December 2026". No independent replay or refutation of the
  OpenAI claim was found. GitHub Actions for `openai/math` (via `gh api`) show only a
  PR-locking workflow.
- **Novelty:** Claim 2 is the classical padding argument, so the only new part is the
  formalization. The scope audit and the static scan are verification work, not new
  mathematics.
