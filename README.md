# Disproof and Exact Algebraic Characterization of Aprile's `xd(P, k)` Conjecture

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified in **Lean 4.36.0 + Mathlib4** (`11,509` total lines across `7` modular proof files plus barrel entry, `212` `theorem`/`lemma` declarations, `0` `sorry` placeholders, `31` audited principal theorems depending strictly on `[propext, Classical.choice, Quot.sound]`), accompanied by an exact rational and symbolic Python verification suite (`numpy`, `scipy`, `sympy`, `fractions.Fraction`, `8/8` `pytest` passing, `max_abs_error = 0`) and a self-contained full-proof manuscript (`paper/Main.tex`).

> **Disproof and Exact Algebraic Characterization of Aprile's Extended Formulation Dimension Conjecture**
> Yoon-Jong Lee (2026)
> Resolving Manuel Aprile's Cargèse 2022 Open Problem on Extended Formulation Dimension `xd(P, k)` (*11th Cargèse Workshop on Combinatorial Optimization*, Sept 20, 2022, p. 1, [`open-problems.pdf`](https://www.cargese.org/2022/open-problems.pdf)).

- **Repository:** [`kpcpark/aprile-xd-disproof`](https://github.com/kpcpark/aprile-xd-disproof)
- **Concept DOI (all versions):** [`10.5281/zenodo.24710807`](https://doi.org/10.5281/zenodo.24710807)
- **Version DOI (`v1.0.0`):** [`10.5281/zenodo.24710808`](https://doi.org/10.5281/zenodo.24710808)

---

## 1. Main Theorems Formalized

1. **$k \le m$ Padding Equivalence (`gammaAprile_padding_eq`):**
   - For any nonnegative slack matrix $S \in \mathbb{R}_{\ge 0}^{m \times n}$ and $k \le m$, the bounded-size Aprile functional $`\gamma_{\mathrm{Aprile}}(S, k) := \min\{r - \mathrm{rank}(T) : S = TU,\; T, U \ge 0,\; r \le k\}`$ coincides literally with the exact-size formulation $`\min\{k - \mathrm{rank}(T) : S = TU,\; T, U \ge 0,\; r = k\}`$ via standard-basis column padding.

2. **Exact Algebraic Characterization and Universal Sylvester Bound (`Theorem 1` — `theorem1_xd_total_eq`, `theorem1_xd_extra_eq`, `theorem1_xd_extra_le_gammaAprile`):**
   - For every full-dimensional bounded polytope $P \subset \mathbb{R}^d$ ($d \ge 1$, with no $0 \in \mathrm{int}(P)$ or $b = \mathbf{1}$ normalization assumption) and every $k \ge \mathrm{xc}(P)$, $`\mathrm{xd}_{\mathrm{total}}(P, k) = \min_{S=TU\ge 0,\; r \le k} (\mathrm{rank}(U) - 1)`$ and $`\mathrm{xd}_{\mathrm{extra}}(P, k) = \min_{S=TU\ge 0,\; r \le k} \dim(\ker(T) \cap \mathrm{col}(U)) \le \gamma_{\mathrm{Aprile}}(S(P), k)`$.
   - The gap missed by Aprile's conjecture is precisely the difference between the full nullspace dimension $r - \mathrm{rank}(T) = \dim(\ker(T))$ and the intersection dimension $\dim(\ker(T) \cap \mathrm{col}(U))$.

3. **Positive Equality Criteria (`Theorem 2` — `theorem2_codim1_bipartite_ker_dim`, `theorem2_simplicial_general_position`):**
   - **Codimension-1 ($e = d + 1$):** For any canonical minimal-face factorization with zero-column-free $T$, $\dim(\ker(T)) = c(G(Q^\circ))$, the number of connected components of the crossing $1$-face bipartite graph $G(Q^\circ)$ on $V(Q^\circ) \setminus L$.
   - **General $e > d$ Simplicial General Position:** If $Q^\circ$ is simplicial, every face $F$ of $Q^\circ$ meeting $L = \mathbb{R}^d \times \{0\}^{e-d}$ satisfies $\dim(F \cap L) = \dim(F) + d - e$, $P^\circ$ has a connected $1$-skeleton, and $T$ is zero-column-free, then walk induction forces $\dim(\ker(T)) = e - d = \dim(\ker(T) \cap \mathrm{col}(U))$.

4. **Explicit 3-Dimensional Counterexample (`Theorem 3` — `theorem3_aprile_disproof`):**
   - Instantiating the `3-Dir Locked Split-4D(N)` polytope construction at $`N_0 = 10^6`$ with slack margin $s = 500$ produces an explicit 3-polytope $`P_0 = P_{10^6} \subset \mathbb{R}^3`$ ($`m = 2N_0^2 + 8 = 2{,}000{,}000{,}000{,}008`$ facets) admitting a 4-dimensional extension $`Q_0`$ of size $`4N_0 + 8 = 4{,}000{,}008`$, so $`\mathrm{xd}_{\mathrm{extra}}(P_0, 4{,}000{,}008) = 1`$.
   - Yet **every** nonnegative factorization $S(P_0) = T' U'$ of size $r' \le 4{,}000{,}508$ (with no lower bound on $r'$ assumed) obeys $r' - \mathrm{rank}(T') \ge 2$, via Euler-free Vandermonde $`K_{3,3}`$ curve locking, two-sided interior lens disjointness, zero-`rpow` KST/AM-GM maximal curves, bootstrap $m = 0$, free-`z` projective rigidity, continuous $`D_4`$ $\frac{2}{55}$ octagon exclusion, and exact $-a$ kernel pullback.
   - Hence $`\mathrm{xd}_{\mathrm{extra}}(P_0, k) = 1 < 2 \le \gamma_{\mathrm{Aprile}}(S(P_0), k)`$ for every $k \in [4{,}000{,}008,\, 4{,}000{,}508]$ (strictly inside $`k \le m(P_0)`$).

5. **Global 3-Regime Affine Minorant and Unbounded Linear Gap (`Theorem 4` — `theorem4_global_affine_minorant`, `theorem4_linear_gap`):**
   - For every $r \in \mathbb{N}$ and every size-`r` nonnegative factorization $S(P_0) = TU$, $2 - r / 4{,}000{,}508 \le r - \mathrm{rank}(T)$.
   - For every integer $t \ge 1$, the $t$-fold free join $`P_t := P_0^{*t} \subset \mathbb{R}^{4t - 1}`$ with $`k_t := 4{,}000{,}008\, t \le t(2N_0^2 + 8)`$ satisfies $`\mathrm{xd}_{\mathrm{extra}}(P_t, k_t) \le t`$ and $`\gamma_{\mathrm{Aprile}}(S(P_t), k_t) - \mathrm{xd}_{\mathrm{extra}}(P_t, k_t) \ge \frac{500}{4{,}000{,}508}\, t > 10^{-4}\, t \to \infty`$.

6. **Explicit Open Boundaries Retained:**
   - Manuel Aprile's companion Cargèse 2022 p. 1 question on whether the spanning tree polytope $`P_{\mathrm{ST}}(K_n)`$ admits an extended formulation with $O(n^3)$ inequalities and $o(n^3)$ variables remains open.
   - Smaller 3D counterexamples ($`N < 10^6`$) and all 2-dimensional polygons ($d = 2$) remain open.
   - Whether a superlinear or $\Theta(k)$ gap occurs in fixed dimension $d = 3$ remains open.
   - Necessary and sufficient geometric conditions for non-simplicial lifts with $e - d \ge 2$ (as well as PSD / approximate extensions) remain open.

---

## 2. Repository Layout

| Path | Lines | Thms/Lems | Scope |
| :--- | ---: | ---: | :--- |
| `AprileXd.lean` | 102 | 1 | Barrel entry & `main_aprile_xd_summary` |
| `AprileXd/Char.lean` | 1,778 | 23 | `NonnegFact`, Sylvester identity, $k \le m$ padding, Farkas, Theorem 1 |
| `AprileXd/Thm2Join.lean` | 1,296 | 30 | Theorem 2 (codimension-1 & simplicial general position), block-diag, free join |
| `AprileXd/Polytope.lean` | 1,778 | 64 | `3-Dir Locked Split-4D(N)`, $\varepsilon$-clustered Sidon sets, lens & strict hyperplanes |
| `AprileXd/PolytopeLift.lean` | 1,971 | 23 | `aprilePolytope`, canonical 4D lift, normalized $`Q'^\circ \subset \mathbb{R}^4`$, graphs $`G_1, G_2`$ |
| `AprileXd/Rigidity.lean` | 1,408 | 23 | Euler-free Vandermonde $`K_{3,3}`$ curve locking |
| `AprileXd/Bootstrap.lean` | 2,071 | 38 | Two-sided lens disjointness, KST/AM-GM, maximal curves, bootstrap $m = 0$ |
| `AprileXd/Disproof.lean` | 1,105 | 10 | Free-`z` rigidity, $`D_4`$ $2/55$ $`B_8`$-exclusion, $-a$ pullback, Theorems 3 & 4 |
| `scripts/check_axioms.lean` | 41 | — | `#print axioms` audit over 31 principal theorems |
| `verify/aprile_xd_verify.py` | 1,250 | — | Exact `Fraction` / `sympy` + `numpy` / `scipy` (HiGHS) verification suite |
| `verify/run_verify.py` & `verify/test_aprile_xd_verify.py` | 226 | — | Standalone CLI runner & 8 deterministic `pytest` checks (`max_abs_error = 0`) |
| `paper/Main.tex` | — | — | Self-contained full-proof manuscript with AI disclosure & open boundaries |

*(Total standalone Lean codebase: `11,407` lines across the 7 implementation modules plus the `102`-line barrel `AprileXd.lean`, totaling `11,509` lines and `212` `theorem`/`lemma` declarations in independent namespace `AprileXd`.)*

---

## 3. Quick Reproduction

### Lean 4.36.0 Kernel and Axiom Verification
Requires [elan / Lean 4.36.0](https://github.com/leanprover/elan) matching `lean-toolchain` and pinned Mathlib4 (`lake-manifest.json`):
```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
```
All `31` audited principal theorems depend strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry` placeholders and zero custom or `native_decide` axioms.

### Python Exact Rational and Symbolic Verification
Requires Python 3.10+ with `numpy`, `scipy`, `sympy`, and `pytest` (`verify/requirements.txt`). Floating-point `scipy.optimize.linprog` (HiGHS) and `scipy.spatial.ConvexHull` are used for finite-instance facet/deformation scans; all matrix factorizations, rank/nullity identities, Sidon determinants, projective rigidity solutions, $2/55$ continuous separation witnesses, $-a$ kernel pullbacks, bootstrap inequalities, and free-join slack identities are certified in exact `fractions.Fraction` / `sympy` arithmetic (`max_abs_error == "0"`):
```bash
pip install -r verify/requirements.txt
python verify/run_verify.py
pytest verify/test_aprile_xd_verify.py -v
```

### Manuscript Compilation
```bash
pdflatex paper/Main.tex
pdflatex paper/Main.tex
```

---

## 4. AI-Assistance and Methodology Disclosure

In the interest of complete scholarly transparency regarding attribution: exploratory proof design, numerical and exact-rational verification probes in Python, the Lean 4.36.0 + Mathlib4 formalization, and the drafting of the manuscript text (`paper/Main.tex`) were predominantly AI-assisted under the direction of the author. The human author selected Manuel Aprile's Cargèse 2022 `xd(P, k)` open problem, defined mathematical correctness standards and verification constraints, audited every exported theorem statement and hypothesis against the primary literature (including correcting the Gillis–Glineur 2012 journal venue citation), and enforced scope boundaries and publication review throughout. **All mathematical claims and theorems presented in `paper/Main.tex` are independently and deterministically verified** by the Lean 4.36.0 kernel (typechecking against `mathlib4 v4.36.0` using only `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s) and the standalone exact `fractions.Fraction` / `sympy` verification suite (`max_abs_error = 0`).

---

## 5. Citation

- **Repository:** `https://github.com/kpcpark/aprile-xd-disproof`
- **Concept DOI (all versions):** `https://doi.org/10.5281/zenodo.24710807`
- **Version DOI (`v1.0.0`):** `https://doi.org/10.5281/zenodo.24710808`
- **Primary Open-Problem Source:** Manuel Aprile, *11th Cargèse Workshop on Combinatorial Optimization: Open Problem Session* (Sept 20, 2022, p. 1, `https://www.cargese.org/2022/open-problems.pdf`).

```bibtex
@misc{Lee2026AprileXd,
  author       = {Lee, Yoon-Jong},
  title        = {Disproof and Exact Algebraic Characterization of Aprile's Extended Formulation Dimension Conjecture},
  year         = {2026},
  howpublished = {Zenodo preprint and Lean 4 formalization},
  doi          = {10.5281/zenodo.24710808},
  url          = {https://doi.org/10.5281/zenodo.24710808}
}
```
