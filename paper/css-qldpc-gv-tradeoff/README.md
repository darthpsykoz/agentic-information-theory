# Rate–Distance Tradeoffs and Weight Converses for Binary CSS Quantum LDPC Codes

This directory contains the LaTeX manuscript, BibTeX references, review ledger, and compiled PDF for:

> **Rate–Distance Tradeoffs and Weight Converses for Binary CSS Quantum LDPC Codes**

**Plain-language summary:** Quantum low-density parity-check (qLDPC) codes protect quantum information using parity checks that each act on only a small number of qubits. After the 2022 discovery that constant-check-weight CSS quantum codes can achieve both linear rate and linear distance, a central open question has been whether they can match the best rate-versus-distance tradeoff known for dense random CSS codes—the CSS Gilbert–Varshamov curve $R = 1 - 2h_2(\delta)$—and how large the check weight $w$ must be. This paper resolves both sides of the tradeoff. On the achievability side, we show that binary CSS codes with constant row and column check weights approach the entire asymmetric CSS Gilbert–Varshamov region $R = 1 - h_2(\delta_X) - h_2(\delta_Z)$ (as well as the joint Pauli hashing rate $1 - H(X,Z)$ under correlated Pauli noise) as the constant check weight grows, using Alon–Edmonds–Luby amplification of high-rate quantum Tanner codes with nested Reed–Solomon pure CSS inner codes, random-matching cut expansion, and CSS-preserving inverse-transpose block mixing. On the converse side, we prove that check-weight growth as $R \to 1$ is unavoidable: beyond a sharp $d \ge 2$ ceiling $R \le 1 - 2/w$, any binary CSS family of fixed check weight $w \ge 4$ (with no column-weight bound assumed) and superlogarithmic distance $d / \log n \to \infty$ has asymptotic rate at most $(w-4)(w-2)/(w^2+2)$ and minimum redundancy $6(w-1)/(w^2+2)$, forcing $w \ge 5$ for positive rate and $O(\log n)$ distance above that ceiling (with a parallel $(w-3)/(w+2)$ ceiling for general binary stabilizer codes). The finite CSS transport, reciprocal-scalar mixing criterion, and distance-two converse are formally verified in Lean 4; the asymptotic AEL achievability and superlogarithmic converses are proved analytically and remain to be formalized. The work was carried out by AI agents under human direction.

## Main results

1. **Finite CSS transport & reciprocal-scalar mixing (Lemmas 1–2, Theorem 1 — Lean 4 verified):** Exact-support normalizer shortening, sparse inverse-transpose CSS basis transport, and a finite integer criterion $L(Bm, d)(S_Z q^{(B+1-D_Z)_+} + S_X q^{(B+1-D_X)_+}) < (q-1)^B$ guaranteeing a $(wm)$-LDPC binary CSS code of distance $\ge d$ via reciprocal $\mathbb{F}_{2^m}^\times$ block scaling (illustrated by an explicit $[[56,8,4]]$ bundled Steane code).
2. **Asymmetric CSS GV attainment & joint Pauli hashing (Lemmas 3–4, Theorems 2–3, Corollary 1 — analytical):** Strict $w$-LDPC binary CSS codes (bounded row and column weight $w = m\Delta(w_b+1)$) approach the entire asymmetric CSS GV tradeoff $R = 1 - h_2(\delta_X) - h_2(\delta_Z)$ (and symmetric $1 - 2h_2(\delta)$) using random-matching cut expansion and reciprocal-scalar mixing, and achieve every rate $R < 1 - H(X,Z)$ for arbitrary memoryless Pauli noise using $\mathrm{GL}_m(\mathbb{F}_2)$ block mixing.
3. **Sharp $d \ge 2$ converse (Lemma 5, Theorem 4 — Lean 4 verified; Proposition 1):** Every $w$-LDPC CSS code with $d \ge 2$ satisfies $wk + 2n \le wn$ ($w \ge 2$) and $k = 0$ ($w \le 1$), using only row weights and attained by $t$ copies of $[[w,w-2,2]]$; hence CSS-GV attainment forces $w(2h_2(\delta)+\varepsilon) \ge 2$.
4. **Superlogarithmic-distance fixed-weight converses (Lemmas 6–9, Theorems 5–6, Corollary 2 — analytical):** Using a new CSS graph-edge projection identity, 2-core pruning with the irregular Moore bound, and weighted iterative deletion rounds (requiring no column-weight bound), any binary CSS code with check weight $w \ge 4$ and $d \ge 8(w+1)^{4T}\ln(2n)$ obeys $k/n \le (w-4)(w-2)/(w^2+2) + 8/T$. Thus $d/\log n \to \infty$ forces $R \le (w-4)(w-2)/(w^2+2)$ (redundancy $\ge 6(w-1)/(w^2+2)$, $w \ge 5$ for positive rate, leading weight coefficient $6$), while any rate excess forces $d = O(\log n)$. For general binary stabilizer codes ($w \ge 3$), $k/n \le (w-3)/(w+2) + 5/T$ (redundancy $\ge 5/(w+2)$).

## Files

- `main.tex`: standalone IEEEtran full-paper manuscript.
- `references.bib`: IEEE-abbreviated BibTeX references.
- `main.pdf`: compiled PDF.
- `REVIEW.md`: editorial review ledger, Paper-to-Lean Verification Map, and Primary-Source Literature Verification Log.

## Building the PDF

```bash
cd paper/css-qldpc-gv-tradeoff
tectonic -X compile main.tex
```
