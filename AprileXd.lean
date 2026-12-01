import AprileXd.Char
import AprileXd.Thm2Join
import AprileXd.Polytope
import AprileXd.PolytopeLift
import AprileXd.Rigidity
import AprileXd.Bootstrap
import AprileXd.Disproof

/-!
# AprileXd

Barrel entry module exporting the standalone Lean 4.36.0 + Mathlib4 formalization
resolving Manuel Aprile's Cargèse 2022 Open Problem on extended formulation dimension
`xd(P, k)` (`https://www.cargese.org/2022/open-problems.pdf`, Sept 20, 2022, p. 1):

1. **`k ≤ m` Padding Lemma (`gammaAprile_padding_eq`):** exact equivalence between
   the bounded-size (`r ≤ k`) and fixed-size (`r = k`) formulations of `γ_Aprile(S, k)`
   whenever `k ≤ m`.
2. **Theorem 1 (`theorem1_xd_total_eq`, `theorem1_xd_extra_eq`, `theorem1_xd_extra_le_gammaAprile`):**
   exact algebraic characterization of `xd_total(P, k)` and `xd_extra(P, k)` via
   `dim(ker(T) ∩ col(U))` and the universal Sylvester upper bound `xd_extra(P, k) ≤ γ_Aprile(S(P), k)`.
3. **Theorem 2 (`theorem2_codim1_bipartite_ker_dim`, `theorem2_simplicial_general_position`):**
   exact codimension-1 kernel dimension `dim(ker(T)) = c(G)` and general `e > d` simplicial
   general-position equality (`dim(F ∩ L) = dim(F) + d - e`).
4. **Theorem 3 (`theorem3_aprile_disproof`):** explicit 3-polytope `P₀ = P_{10⁶}` refuting
   Aprile's conjecture (`xd_extra(P₀, 4_000_008) = 1 < 2 ≤ γ_Aprile(S(P₀), k)` for all
   `4_000_008 ≤ k ≤ 4_000_508`).
5. **Theorem 4 (`theorem4_global_affine_minorant`, `theorem4_linear_gap`):** global 3-regime
   affine minorant `2 - r / 4_000_508 ≤ r - rank(T)` and linear asymptotic gap
   `γ_Aprile(S(P_t), k_t) - xd_extra(P_t, k_t) ≥ (500 / 4_000_508) t > 10⁻⁴ t` for all `t ≥ 1`
   on the `t`-fold free join `P_t = P₀^{*t}` (dimension `4t - 1`).

Zero `sorry`, zero custom `axiom`, zero `native_decide`; standard Lean 4 axioms only.
-/

namespace AprileXd

/-- Top-level conjunction uniting all principal theorems (Padding Lemma and Theorems 1–4)
    in standalone `AprileXd`. -/
theorem main_aprile_xd_summary :
    -- (1) k ≤ m Padding Lemma
    (∀ {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (k : ℕ),
      k ≤ m →
      gammaAprile S k = sInf {d : ℕ | ∃ F : NonnegFact S k, d = k - F.T.rank}) ∧
    -- (2) Theorem 1: Total dimension = min (rank U - 1)
    (∀ {d m n : ℕ} (P : PolytopeRep d m n) (k : ℕ),
      HasStrictInterior P → 1 ≤ d →
      xdTotal P k =
        sInf {dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix P) r),
          r ≤ k ∧ dim = F.U.rank - 1}) ∧
    -- (3) Theorem 1: Extra dimension = min dim(ker T ∩ col U)
    (∀ {d m n : ℕ} (P : PolytopeRep d m n) (k : ℕ),
      HasStrictInterior P → 1 ≤ d →
      xdExtra P k =
        sInf {dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix P) r),
          r ≤ k ∧ dim = kerInterColDim F.T F.U}) ∧
    -- (4) Theorem 1: Universal Sylvester upper bound xd_extra(P, k) ≤ γ_Aprile(S(P), k)
    (∀ {d m n : ℕ} (P : PolytopeRep d m n) (k : ℕ),
      HasStrictInterior P → 1 ≤ d →
      xdExtra P k ≤ gammaAprile (slackMatrix P) k) ∧
    -- (5) Theorem 2 Part 1: Codimension-1 bipartite kernel dimension = c(G)
    (∀ {m r : ℕ} (C : Codim1MinimalFaceFact m r) [Fintype C.crossGraph.ConnectedComponent],
      Module.finrank ℝ (LinearMap.ker C.T.mulVecLin) =
        Fintype.card C.crossGraph.ConnectedComponent) ∧
    -- (6) Theorem 2 Part 2: General e > d simplicial general position (dim(F ∩ L) = dim(F) + d - e)
    (∀ {d e m n r : ℕ} (G : SimplicialGeneralPosFact d e m n r),
      Module.finrank ℝ (LinearMap.ker G.F.T.mulVecLin) = e - d ∧
        e - d = kerInterColDim G.F.T G.F.U) ∧
    -- (7) Theorem 3: Explicit 3D counterexample P₀ = P_{10⁶} refuting Aprile's conjecture
    ((∀ (r' : ℕ) (F : NonnegFact (slackMatrix aprileCounterexampleP0) r'),
        r' ≤ 4_000_508 → 2 ≤ r' - F.T.rank) ∧
      xdExtra aprileCounterexampleP0 4_000_008 = 1 ∧
      (∀ k : ℕ, 4_000_008 ≤ k → k ≤ 4_000_508 →
        xdExtra aprileCounterexampleP0 k <
          gammaAprile (slackMatrix aprileCounterexampleP0) k)) ∧
    -- (8) Theorem 4A: Global 3-regime affine minorant for all r : ℕ
    (∀ (r : ℕ) (F : NonnegFact (slackMatrix aprileCounterexampleP0) r),
      (2 : ℝ) - (r : ℝ) / (4_000_508 : ℝ) ≤ ((r - F.T.rank : ℕ) : ℝ)) ∧
    -- (9) Theorem 4B: Linear gap > 10⁻⁴ t for ALL t ≥ 1 on P_t = P₀^{*t}
    (∀ (t : ℕ) (ht : 1 ≤ t),
      let P_t := freeJoinPolytope t ht aprileCounterexampleP0
        (aprilePolytope_b_eq_one aprileN0 aprileN0_ge_two)
        (aprilePolytope_zero_int aprileN0 aprileN0_ge_two)
        (aprilePolytope_zero_pos_comb aprileN0 aprileN0_ge_two)
      let k_t := t * 4_000_008
      xdExtra P_t k_t ≤ t ∧
      (500 / 4_000_508 : ℝ) * (t : ℝ) ≤
        (gammaAprile (slackMatrix P_t) k_t : ℝ) - (xdExtra P_t k_t : ℝ) ∧
      (1 / 10_000 : ℝ) * (t : ℝ) <
        (gammaAprile (slackMatrix P_t) k_t : ℝ) - (xdExtra P_t k_t : ℝ) ∧
      k_t ≤ t * (2 * aprileN0 ^ 2 + 8)) :=
  ⟨gammaAprile_padding_eq,
   theorem1_xd_total_eq,
   theorem1_xd_extra_eq,
   theorem1_xd_extra_le_gammaAprile,
   theorem2_codim1_bipartite_ker_dim,
   theorem2_simplicial_general_position,
   theorem3_aprile_disproof,
   theorem4_global_affine_minorant,
   theorem4_linear_gap⟩

end AprileXd
