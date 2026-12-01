import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-!
# AprileXd.Char: Exact Characterization of `xd(P, k)`, Sylvester Gap, Farkas Lemmas, and Theorem 1

Primary problem reference: Manuel Aprile, *Cargèse 2022 Open Problem Session*
(`https://www.cargese.org/2022/open-problems.pdf`, Sept 20, 2022, p. 1).

## Module Scope (`AprileXd`)
1. Nonnegative factorizations `NonnegFact S r`, `kerInterColDim`, `gammaAprile`, the Sylvester /
   rank-nullity identity (`rank_U_eq_rank_S_add_kerInterCol`, `kerInterCol_le_nullity`), zero-row
   elimination (`NonnegFact.eliminateZeroRows`), and the `k ≤ m` padding lemma
   (`gammaAprile_padding_eq`).
2. Self-contained elementary Farkas lemmas over `ℝ` (`fourier_motzkin_farkas`,
   `affine_farkas_system`, `affine_farkas_const_one`).
3. Full-dimensional bounded polytopes `PolytopeRep`, general polyhedral extended formulations
   `PolyhedralEF` (allowing unboundedness and nontrivial lineality), `xdTotal`, `xdExtra`, and
   **Theorem 1** (`theorem1_xd_total_eq`, `theorem1_xd_extra_eq`, `theorem1_xd_extra_le_gammaAprile`).

Theorem 2 and the block-diagonal / free-join decomposition live in `AprileXd/Thm2Join.lean`.
-/

namespace AprileXd

open Finset Matrix

/-! ## Section 1: Nonnegative Factorizations, Sylvester Identity & `k ≤ m` Padding Lemma -/

section NonnegFactorization

/-- A size-`r` nonnegative matrix factorization `S = T * U` with `T ≥ 0`, `U ≥ 0`. -/
structure NonnegFact {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) where
  T : Matrix (Fin m) (Fin r) ℝ
  U : Matrix (Fin r) (Fin n) ℝ
  T_nonneg : ∀ i l, 0 ≤ T i l
  U_nonneg : ∀ l j, 0 ≤ U l j
  mul_eq : T * U = S

/-- Dimension of `ker(T) ∩ col(U)` for a factorization pair `(T, U)`. -/
noncomputable def kerInterColDim {m n r : ℕ}
    (T : Matrix (Fin m) (Fin r) ℝ) (U : Matrix (Fin r) (Fin n) ℝ) : ℕ :=
  Module.finrank ℝ (↥((LinearMap.ker T.mulVecLin) ⊓ (LinearMap.range U.mulVecLin)))

/-- Charitable Aprile functional: `min { r - rank(T) : S = T * U, T, U ≥ 0, r ≤ k }`. -/
noncomputable def gammaAprile {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ (r : ℕ) (F : NonnegFact S r), r ≤ k ∧ d = r - F.T.rank}

/-- Nullity identity: `r - T.rank = finrank (ker T.mulVecLin)`. -/
theorem sub_rank_eq_finrank_ker :
    ∀ {m r : ℕ} (T : Matrix (Fin m) (Fin r) ℝ),
      r - T.rank = Module.finrank ℝ (LinearMap.ker T.mulVecLin) := by
  intro m r T
  have h := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
  rw [Module.finrank_fin_fun] at h
  change T.rank + Module.finrank ℝ (LinearMap.ker T.mulVecLin) = r at h
  omega

/-- Sylvester / Rank-Nullity Identity for `S = T * U`:
    `U.rank = S.rank + dim(ker(T) ∩ col(U))`. -/
theorem rank_U_eq_rank_S_add_kerInterCol :
    ∀ {m n r : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (F : NonnegFact S r),
      F.U.rank = S.rank + kerInterColDim F.T F.U := by
  intro m n r S F
  let W : Submodule ℝ (Fin r → ℝ) := LinearMap.range F.U.mulVecLin
  let f : W →ₗ[ℝ] (Fin m → ℝ) := F.T.mulVecLin.domRestrict W
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = LinearMap.range S.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, f, W, LinearMap.domRestrict_apply]
    constructor
    · rintro ⟨⟨v, ⟨x, rfl⟩⟩, rfl⟩
      refine ⟨x, ?_⟩
      have h := LinearMap.congr_fun (congr_arg Matrix.mulVecLin F.mul_eq) x
      simpa [Matrix.mulVecLin_mul] using h.symm
    · rintro ⟨x, rfl⟩
      refine ⟨⟨F.U.mulVecLin x, ⟨x, rfl⟩⟩, ?_⟩
      have h := LinearMap.congr_fun (congr_arg Matrix.mulVecLin F.mul_eq) x
      simpa [Matrix.mulVecLin_mul] using h
  have hker_equiv : LinearMap.ker f ≃ₗ[ℝ] ↥((LinearMap.ker F.T.mulVecLin) ⊓ W) :=
    { toFun := fun ⟨⟨v, hv⟩, hfv⟩ => ⟨v, hfv, hv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ⟨v, hTv, hWv⟩ => ⟨⟨v, hWv⟩, hTv⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have h1 : Module.finrank ℝ (LinearMap.range f) = S.rank := by
    rw [hrange]; rfl
  have h2 : Module.finrank ℝ (LinearMap.ker f) = kerInterColDim F.T F.U :=
    LinearEquiv.finrank_eq hker_equiv
  rw [h1, h2] at hrn
  exact hrn.symm

/-- Upper bound `dim(ker(T) ∩ col(U)) ≤ r - rank(T)`. -/
theorem kerInterCol_le_nullity :
    ∀ {m n r : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (F : NonnegFact S r),
      kerInterColDim F.T F.U ≤ r - F.T.rank := by
  intro m n r S F
  rw [sub_rank_eq_finrank_ker F.T]
  exact Submodule.finrank_mono inf_le_left

/-- Restricting a nonnegative factorization `S = T * U` to a subset of columns/rows `I : Finset (Fin r)`
    whose complement has all-zero rows in `U`. -/
noncomputable def NonnegFact.restrictRows {m n r : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (F : NonnegFact S r) (I : Finset (Fin r))
    (hzero : ∀ l : Fin r, l ∉ I → ∀ j : Fin n, F.U l j = 0) :
    NonnegFact S I.card where
  T i k := F.T i (I.equivFin.symm k).1
  U k j := F.U (I.equivFin.symm k).1 j
  T_nonneg i k := F.T_nonneg i _
  U_nonneg k j := F.U_nonneg _ j
  mul_eq := by
    ext i j
    have hmul := congr_fun (congr_fun F.mul_eq i) j
    rw [← hmul]
    simp only [Matrix.mul_apply]
    let e := I.equivFin
    have h1 : (∑ k : Fin I.card, F.T i (e.symm k).1 * F.U (e.symm k).1 j) =
        ∑ l ∈ I, F.T i l * F.U l j := by
      refine Finset.sum_bij (fun k _ => (e.symm k).1)
        (fun k _ => (e.symm k).2)
        (fun k₁ _ k₂ _ h => e.symm.injective (Subtype.ext h))
        (fun l hl => ⟨e ⟨l, hl⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    change (∑ k : Fin I.card, F.T i (e.symm k).1 * F.U (e.symm k).1 j) =
      ∑ l : Fin r, F.T i l * F.U l j
    rw [h1]
    refine Finset.sum_subset (Finset.subset_univ I) ?_
    intro l _ hl
    rw [hzero l hl j, mul_zero]

/-- Zero-row elimination: removing all zero rows of `U` (and corresponding columns of `T`)
    produces a smaller factorization with strictly positive row supports in `U₁`,
    non-increasing nullity `r₁ - rank(T₁) ≤ r - rank(T)`, and non-increasing `kerInterColDim`. -/
theorem NonnegFact.eliminateZeroRows :
    ∀ {m n r : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (F : NonnegFact S r),
      ∃ (r₁ : ℕ) (F₁ : NonnegFact S r₁),
        r₁ ≤ r ∧
        r₁ - F₁.T.rank ≤ r - F.T.rank ∧
        kerInterColDim F₁.T F₁.U ≤ kerInterColDim F.T F.U ∧
        (∀ k : Fin r₁, ∃ j : Fin n, 0 < F₁.U k j) := by
  intro m n r S F
  classical
  let I : Finset (Fin r) := Finset.univ.filter (fun l : Fin r => ∃ j : Fin n, 0 < F.U l j)
  have hzero : ∀ l : Fin r, l ∉ I → ∀ j : Fin n, F.U l j = 0 := by
    intro l hl j
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_lt] at hl
    exact le_antisymm (hl j) (F.U_nonneg l j)
  let F₁ : NonnegFact S I.card := F.restrictRows I hzero
  let e := I.equivFin
  let ιFun : (Fin I.card → ℝ) → (Fin r → ℝ) := fun v l => if h : l ∈ I then v (e ⟨l, h⟩) else 0
  let ι : (Fin I.card → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := ιFun
      map_add' := fun v w => by ext l; by_cases h : l ∈ I <;> simp [ιFun, h]
      map_smul' := fun c v => by ext l; by_cases h : l ∈ I <;> simp [ιFun, h] }
  have hι_apply : ∀ v l, ι v l = if h : l ∈ I then v (e ⟨l, h⟩) else 0 := fun _ _ => rfl
  have hι_inj : Function.Injective ι := by
    intro v w hvw
    ext k
    have hk := congr_fun hvw (e.symm k).1
    have hmem : (e.symm k).1 ∈ I := (e.symm k).2
    simpa [hι_apply, hmem] using hk
  have hT_comp : ∀ v : Fin I.card → ℝ, F.T.mulVecLin (ι v) = F₁.T.mulVecLin v := by
    intro v
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hι_apply]
    have hsub : (∑ l : Fin r, F.T i l * (if h : l ∈ I then v (e ⟨l, h⟩) else 0)) =
        ∑ l ∈ I, F.T i l * (if h : l ∈ I then v (e ⟨l, h⟩) else 0) := by
      refine (Finset.sum_subset (Finset.subset_univ I) ?_).symm
      intro l _ hl
      simp [hl]
    rw [hsub]
    symm
    refine Finset.sum_bij (fun k _ => (e.symm k).1)
      (fun k _ => (e.symm k).2)
      (fun k₁ _ k₂ _ h => e.symm.injective (Subtype.ext h))
      (fun l hl => ⟨e ⟨l, hl⟩, Finset.mem_univ _, by simp⟩)
      (fun k _ => by
        have hmem : (e.symm k).1 ∈ I := (e.symm k).2
        simp [F₁, NonnegFact.restrictRows, e, hmem])
  have hU_comp : ∀ w : Fin n → ℝ, ι (F₁.U.mulVecLin w) = F.U.mulVecLin w := by
    intro w
    ext l
    rw [hι_apply]
    by_cases h : l ∈ I
    · simp only [h, ↓reduceDIte]
      change ∑ j : Fin n, F.U (e.symm (e ⟨l, h⟩)).1 j * w j = ∑ j : Fin n, F.U l j * w j
      simp [e]
    · simp only [h, ↓reduceDIte]
      change (0 : ℝ) = ∑ j : Fin n, F.U l j * w j
      symm
      exact Finset.sum_eq_zero fun j _ => by rw [hzero l h j, zero_mul]
  refine ⟨I.card, F₁, ?_, ?_, ?_, ?_⟩
  · simpa using Finset.card_le_univ I
  · rw [sub_rank_eq_finrank_ker F₁.T, sub_rank_eq_finrank_ker F.T]
    let f_ker : LinearMap.ker F₁.T.mulVecLin →ₗ[ℝ] LinearMap.ker F.T.mulVecLin :=
      { toFun := fun ⟨v, hv⟩ => ⟨ι v, by
          rw [LinearMap.mem_ker, hT_comp v]
          exact hv⟩
        map_add' := fun _ _ => Subtype.ext (ι.map_add _ _)
        map_smul' := fun _ _ => Subtype.ext (ι.map_smul _ _) }
    have hf_inj : Function.Injective f_ker := fun ⟨v, _⟩ ⟨w, _⟩ h =>
      Subtype.ext (hι_inj (congr_arg Subtype.val h))
    exact LinearMap.finrank_le_finrank_of_injective hf_inj
  · let f_inter : ↥((LinearMap.ker F₁.T.mulVecLin) ⊓ (LinearMap.range F₁.U.mulVecLin)) →ₗ[ℝ]
        ↥((LinearMap.ker F.T.mulVecLin) ⊓ (LinearMap.range F.U.mulVecLin)) :=
      { toFun := fun ⟨v, hvT, hvU⟩ => ⟨ι v,
          by change F.T.mulVecLin (ι v) = 0; rw [hT_comp v]; exact hvT,
          by rcases hvU with ⟨w, rfl⟩; exact ⟨w, (hU_comp w).symm⟩⟩
        map_add' := fun _ _ => Subtype.ext (ι.map_add _ _)
        map_smul' := fun _ _ => Subtype.ext (ι.map_smul _ _) }
    have hf_inj : Function.Injective f_inter := fun ⟨v, _⟩ ⟨w, _⟩ h =>
      Subtype.ext (hι_inj (congr_arg Subtype.val h))
    exact LinearMap.finrank_le_finrank_of_injective hf_inj
  · intro k
    have hmem := (e.symm k).2
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem

/-- One-step padding: if `r < m`, any `F : NonnegFact S r` extends to `F' : NonnegFact S (r + 1)`
    preserving nullity `(r + 1) - F'.T.rank = r - F.T.rank`. -/
theorem NonnegFact.padOne :
    ∀ {m n r : ℕ} {S : Matrix (Fin m) (Fin n) ℝ},
      r < m → (F : NonnegFact S r) →
      ∃ F' : NonnegFact S (r + 1), (r + 1) - F'.T.rank = r - F.T.rank := by
  intro m n r S hrm F
  have hrank_lt : F.T.rank < m := by
    have hle : F.T.rank ≤ r := by
      have h := LinearMap.finrank_range_add_finrank_ker F.T.mulVecLin
      rw [Module.finrank_fin_fun] at h
      change F.T.rank + Module.finrank ℝ (LinearMap.ker F.T.mulVecLin) = r at h
      omega
    omega
  have hne_top : LinearMap.range F.T.mulVecLin ≠ ⊤ := by
    intro htop
    have h1 : F.T.rank = m := by
      change Module.finrank ℝ (LinearMap.range F.T.mulVecLin) = m
      rw [htop, finrank_top, Module.finrank_fin_fun]
    omega
  have hex : ∃ i₀ : Fin m, Pi.single i₀ (1 : ℝ) ∉ LinearMap.range F.T.mulVecLin := by
    by_contra hall
    push Not at hall
    apply hne_top
    rw [eq_top_iff]
    intro y _
    have hy : y = ∑ i : Fin m, y i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  let T' : Matrix (Fin m) (Fin (r + 1)) ℝ := fun i =>
    Fin.snoc (fun l : Fin r => F.T i l) (if i = i₀ then 1 else 0)
  let U' : Matrix (Fin (r + 1)) (Fin n) ℝ := fun l j =>
    Fin.snoc (α := fun _ => ℝ) (fun k : Fin r => F.U k j) 0 l
  have hT'_nonneg : ∀ i l, 0 ≤ T' i l := by
    intro i l
    refine Fin.lastCases ?_ ?_ l
    · simp only [T', Fin.snoc_last]; split_ifs <;> norm_num
    · intro k; simp only [T', Fin.snoc_castSucc]; exact F.T_nonneg i k
  have hU'_nonneg : ∀ l j, 0 ≤ U' l j := by
    intro l j
    refine Fin.lastCases ?_ ?_ l
    · simp [U']
    · intro k; simp only [U', Fin.snoc_castSucc]; exact F.U_nonneg k j
  have hmul : T' * U' = S := by
    ext i j
    have hF := congr_fun (congr_fun F.mul_eq i) j
    rw [← hF]
    change (∑ l : Fin (r + 1), T' i l * U' l j) = ∑ l : Fin r, F.T i l * F.U l j
    rw [Fin.sum_univ_castSucc]
    simp [T', U']
  let F' : NonnegFact S (r + 1) := ⟨T', U', hT'_nonneg, hU'_nonneg, hmul⟩
  have hker_last : ∀ v : Fin (r + 1) → ℝ, v ∈ LinearMap.ker T'.mulVecLin →
      v (Fin.last r) = 0 := by
    intro v hv
    by_contra hne
    apply hi₀
    refine ⟨fun l => -(v (Fin.last r))⁻¹ * v l.castSucc, ?_⟩
    ext i
    have hvi : ∑ l : Fin (r + 1), T' i l * v l = 0 := by
      have h0 := congr_fun hv i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0
    rw [Fin.sum_univ_castSucc] at hvi
    simp only [T', Fin.snoc_castSucc, Fin.snoc_last] at hvi
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hsum : (∑ l : Fin r, F.T i l * (-(v (Fin.last r))⁻¹ * v l.castSucc)) =
        -(v (Fin.last r))⁻¹ * (∑ l : Fin r, F.T i l * v l.castSucc) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsum]
    have h1 : ∑ l : Fin r, F.T i l * v l.castSucc = -(if i = i₀ then 1 else 0) * v (Fin.last r) := by
      linarith
    rw [h1]
    split_ifs <;> field_simp [hne]
  have hker_equiv : LinearMap.ker T'.mulVecLin ≃ₗ[ℝ] LinearMap.ker F.T.mulVecLin :=
    { toFun := fun ⟨v, hv⟩ => ⟨fun l => v l.castSucc, by
        rw [LinearMap.mem_ker]
        ext i
        have hvi : ∑ l : Fin (r + 1), T' i l * v l = 0 := by
          have h0 := congr_fun hv i
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0
        rw [Fin.sum_univ_castSucc] at hvi
        simp only [T', Fin.snoc_castSucc, Fin.snoc_last, hker_last v hv, mul_zero, add_zero] at hvi
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hvi⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ⟨v, hv⟩ => ⟨Fin.snoc v 0, by
        rw [LinearMap.mem_ker]
        ext i
        have hvi : ∑ l : Fin r, F.T i l * v l = 0 := by
          have h0 := congr_fun hv i
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0
        change (∑ l : Fin (r + 1), T' i l * Fin.snoc (α := fun _ => ℝ) v 0 l) = 0
        rw [Fin.sum_univ_castSucc]
        simp [T', hvi]⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext
        ext l
        refine Fin.lastCases ?_ ?_ l
        · simp [hker_last v hv]
        · intro k; simp
      right_inv := fun ⟨v, _⟩ => by
        apply Subtype.ext; ext k; simp }
  refine ⟨F', ?_⟩
  rw [sub_rank_eq_finrank_ker F'.T, sub_rank_eq_finrank_ker F.T]
  exact LinearEquiv.finrank_eq hker_equiv

/-- Multi-step padding: for `r ≤ k ≤ m`, any `F : NonnegFact S r` extends to
    `F' : NonnegFact S k` with `k - F'.T.rank = r - F.T.rank`. -/
theorem NonnegFact.padTo :
    ∀ {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} {r k : ℕ},
      r ≤ k → k ≤ m → (F : NonnegFact S r) →
      ∃ F' : NonnegFact S k, k - F'.T.rank = r - F.T.rank := by
  intro m n S r k hrk hkm F
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrk
  induction t with
  | zero => exact ⟨F, rfl⟩
  | succ t ih =>
    have h1 : r + t ≤ m := by omega
    obtain ⟨Ft, hFt⟩ := ih (by omega) h1
    have hlt : r + t < m := by omega
    obtain ⟨Ft1, hFt1⟩ := Ft.padOne hlt
    exact ⟨Ft1, by omega⟩

/-- `$k \le m$ Padding Lemma`: when `k ≤ m`, the charitable Aprile functional `gammaAprile S k`
    equals the exact-size-`k` minimum `sInf {d | ∃ F : NonnegFact S k, d = k - F.T.rank}`. -/
theorem gammaAprile_padding_eq :
    ∀ {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (k : ℕ),
      k ≤ m →
      gammaAprile S k = sInf {d : ℕ | ∃ F : NonnegFact S k, d = k - F.T.rank} := by
  intro m n S k hkm
  unfold gammaAprile
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, F, hrk, rfl⟩
    obtain ⟨F', hF'⟩ := F.padTo hrk hkm
    exact ⟨F', hF'.symm⟩
  · rintro ⟨F, rfl⟩
    exact ⟨k, F, le_refl k, rfl⟩

end NonnegFactorization

/-! ## Section 2: Self-Contained Farkas Lemmas over `ℝ` -/

section Farkas

/-- Elementary homogeneous Farkas lemma over `ℝ` proved by induction on row count `m`. -/
theorem fourier_motzkin_farkas :
    ∀ {m n : ℕ} (M : Fin m → Fin n → ℝ) (c : Fin n → ℝ),
      (∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i * M i j = c j)) ∨
      (∃ x : Fin n → ℝ, (∀ i, 0 ≤ ∑ j, M i j * x j) ∧ ∑ j, c j * x j < 0) := by
  intro m
  induction m with
  | zero =>
    intro n M c
    by_cases hc : c = 0
    · left
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun j => by simp [hc]⟩
    · right
      refine ⟨fun j => -c j, fun i => Fin.elim0 i, ?_⟩
      have hne : ∃ j₀ : Fin n, c j₀ ≠ 0 := by
        by_contra h0; push Not at h0; exact hc (funext h0)
      obtain ⟨j₀, hj₀⟩ := hne
      have hpos : 0 < ∑ j : Fin n, c j * c j := by
        have hle : c j₀ * c j₀ ≤ ∑ j : Fin n, c j * c j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (c j)) (Finset.mem_univ j₀)
        exact lt_of_lt_of_le (mul_self_pos.mpr hj₀) hle
      have hsum : (∑ j : Fin n, c j * (-c j)) = -∑ j : Fin n, c j * c j := by
        simp_rw [mul_neg, Finset.sum_neg_distrib]
      linarith
  | succ m ih =>
    intro n M c
    let a : Fin n → ℝ := M 0
    let M' : Fin m → Fin n → ℝ := fun i => M i.succ
    rcases ih M' c with ⟨y', hy', hsum'⟩ | ⟨x₀, hx₀, hcx₀⟩
    · left
      refine ⟨Fin.cons 0 y', Fin.cases (le_refl 0) hy', fun j => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ]
      exact hsum' j
    · by_cases ha : 0 ≤ ∑ j, a j * x₀ j
      · right
        exact ⟨x₀, Fin.cases ha hx₀, hcx₀⟩
      · have hd_neg : ∑ j, a j * x₀ j < 0 := lt_of_not_ge ha
        let d : ℝ := ∑ j, a j * x₀ j
        have hd_ne : d ≠ 0 := ne_of_lt hd_neg
        let β : Fin m → ℝ := fun i => -(∑ j, M' i j * x₀ j) / d
        let α : ℝ := (∑ j, c j * x₀ j) / d
        have hβ_nonneg : ∀ i, 0 ≤ β i := fun i =>
          div_nonneg_of_nonpos (neg_nonpos.mpr (hx₀ i)) (le_of_lt hd_neg)
        have hα_pos : 0 < α := div_pos_of_neg_of_neg hcx₀ hd_neg
        let N : Fin m → Fin n → ℝ := fun i j => M' i j + β i * a j
        let c' : Fin n → ℝ := fun j => c j - α * a j
        have hNx₀ : ∀ i, ∑ j, N i j * x₀ j = 0 := fun i => by
          simp only [N, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          change (∑ j, M' i j * x₀ j) + β i * d = 0
          dsimp only [β]
          field_simp [hd_ne]
          ring
        have hc'x₀ : ∑ j, c' j * x₀ j = 0 := by
          simp only [c', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          change (∑ j, c j * x₀ j) - α * d = 0
          dsimp only [α]
          field_simp [hd_ne]
          ring
        rcases ih N c' with ⟨y', hy', hsum'⟩ | ⟨z, hz, hcz⟩
        · left
          refine ⟨Fin.cons (α + ∑ i, y' i * β i) y', ?_, fun j => ?_⟩
          · refine Fin.cases ?_ hy'
            exact add_nonneg (le_of_lt hα_pos)
              (Finset.sum_nonneg fun i _ => mul_nonneg (hy' i) (hβ_nonneg i))
          · rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have h1 := hsum' j
            simp only [N, mul_add, Finset.sum_add_distrib, c'] at h1
            have h2 : ∑ i : Fin m, y' i * (β i * a j) = (∑ i : Fin m, y' i * β i) * a j := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
            change (α + ∑ i : Fin m, y' i * β i) * a j + ∑ i : Fin m, y' i * M' i j = c j
            linarith
        · right
          let t : ℝ := -(∑ j, a j * z j) / d
          let x : Fin n → ℝ := fun j => z j + t * x₀ j
          have hax : ∑ j, a j * x j = 0 := by
            calc
              ∑ j, a j * x j
                = (∑ j, a j * z j) + t * (∑ j, a j * x₀ j) := by
                    simp only [x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                    congr 1
                    refine Finset.sum_congr rfl fun j _ => by ring
              _ = (∑ j, a j * z j) + t * d := rfl
              _ = 0 := by dsimp only [t]; field_simp [hd_ne]; ring
          refine ⟨x, fun i => ?_, ?_⟩
          · cases i using Fin.cases with
            | zero => exact le_of_eq hax.symm
            | succ i =>
              have hM'x : ∑ j, M' i j * x j = ∑ j, N i j * z j := by
                calc
                  ∑ j, M' i j * x j
                    = ∑ j, (N i j * z j + t * (N i j * x₀ j) - β i * (a j * x j)) := by
                        refine Finset.sum_congr rfl fun j _ => ?_
                        dsimp only [N, x]; ring
                  _ = (∑ j, N i j * z j) + t * (∑ j, N i j * x₀ j) - β i * (∑ j, a j * x j) := by
                        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                          ← Finset.mul_sum]
                  _ = ∑ j, N i j * z j := by rw [hNx₀ i, hax]; ring
              change 0 ≤ ∑ j, M' i j * x j
              rw [hM'x]
              exact hz i
          · have hcx : ∑ j, c j * x j = ∑ j, c' j * z j := by
              calc
                ∑ j, c j * x j
                  = ∑ j, (c' j * z j + t * (c' j * x₀ j) + α * (a j * x j)) := by
                      refine Finset.sum_congr rfl fun j _ => ?_
                      dsimp only [c', x]; ring
                _ = (∑ j, c' j * z j) + t * (∑ j, c' j * x₀ j) + α * (∑ j, a j * x j) := by
                      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                        ← Finset.mul_sum]
                _ = ∑ j, c' j * z j := by rw [hc'x₀, hax]; ring
            rw [hcx]
            exact hcz

/-- Affine Farkas lemma via `(t, y)` homogenization: any valid linear inequality on a nonempty
    polyhedron `{y | E y = f, G y ≤ h}` is a nonnegative combination of the inequalities plus
    linear combination of equalities and nonnegative constant slack `δ`. -/
theorem affine_farkas_system :
    ∀ {p m k : ℕ} (E : Fin p → Fin k → ℝ) (f : Fin p → ℝ)
      (G : Fin m → Fin k → ℝ) (h : Fin m → ℝ) (a : Fin k → ℝ) (β : ℝ),
      (∃ y₀ : Fin k → ℝ, (∀ j, ∑ l, E j l * y₀ l = f j) ∧ (∀ r, ∑ l, G r l * y₀ l ≤ h r)) →
      (∀ y : Fin k → ℝ, (∀ j, ∑ l, E j l * y l = f j) → (∀ r, ∑ l, G r l * y l ≤ h r) →
        ∑ l, a l * y l ≤ β) →
      ∃ (μ : Fin p → ℝ) (lam : Fin m → ℝ) (δ : ℝ),
        (∀ r, 0 ≤ lam r) ∧ 0 ≤ δ ∧
        (∀ l, a l = ∑ j, μ j * E j l + ∑ r, lam r * G r l) ∧
        β = ∑ j, μ j * f j + ∑ r, lam r * h r + δ := by
  intro p m k E f G h a β ⟨y₀, hy₀E, hy₀G⟩ himp
  let e : Fin ((p + p) + (m + 1)) ≃ (Fin p ⊕ Fin p) ⊕ (Fin m ⊕ Fin 1) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)
  let M : Fin ((p + p) + (m + 1)) → Fin (k + 1) → ℝ := fun row =>
    (e row).elim
      (Sum.elim (fun j => Fin.cons (-f j) (E j)) (fun j => Fin.cons (f j) (fun l => -E j l)))
      (Sum.elim (fun r => Fin.cons (h r) (fun l => -G r l)) (fun _ => Fin.cons 1 0))
  let c : Fin (k + 1) → ℝ := Fin.cons β (fun l => -a l)
  rcases fourier_motzkin_farkas M c with ⟨u, hu0, hu_sum⟩ | ⟨xt, hxt_M, hxt_c⟩
  · let αp : Fin p → ℝ := fun j => u (e.symm (Sum.inl (Sum.inl j)))
    let αn : Fin p → ℝ := fun j => u (e.symm (Sum.inl (Sum.inr j)))
    let lam : Fin m → ℝ := fun r => u (e.symm (Sum.inr (Sum.inl r)))
    let δ : ℝ := u (e.symm (Sum.inr (Sum.inr 0)))
    refine ⟨fun j => αn j - αp j, lam, δ, fun r => hu0 _, hu0 _, ?_, ?_⟩
    · intro l
      have h1 := hu_sum l.succ
      have hs : (∑ s : (Fin p ⊕ Fin p) ⊕ (Fin m ⊕ Fin 1), u (e.symm s) * M (e.symm s) l.succ) =
          ∑ i : Fin ((p + p) + (m + 1)), u i * M i l.succ :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [← hs, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Fin.cons_succ,
        Fin.sum_univ_one, Pi.zero_apply, mul_zero, add_zero, c] at h1
      have hcoord : (∑ j : Fin p, (αn j - αp j) * E j l) + ∑ r : Fin m, lam r * G r l =
          -(∑ j : Fin p, αp j * E j l + ∑ j : Fin p, αn j * (-E j l) +
            ∑ r : Fin m, lam r * (-G r l)) := by
        simp only [sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
        ring
      dsimp only [αp, αn, lam] at hcoord
      rw [hcoord, h1]
      ring
    · have h0 := hu_sum 0
      have hs : (∑ s : (Fin p ⊕ Fin p) ⊕ (Fin m ⊕ Fin 1), u (e.symm s) * M (e.symm s) 0) =
          ∑ i : Fin ((p + p) + (m + 1)), u i * M i 0 :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [← hs, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero,
        Fin.sum_univ_one, mul_one, c] at h0
      have hsum_eq : (∑ j : Fin p, (αn j - αp j) * f j) + (∑ r : Fin m, lam r * h r) + δ =
          (∑ j : Fin p, αp j * (-f j) + ∑ j : Fin p, αn j * f j) +
            ((∑ r : Fin m, lam r * h r) + δ) := by
        simp only [sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
        ring
      dsimp only [αp, αn, lam, δ] at hsum_eq
      rw [hsum_eq, h0]
  · exfalso
    let t : ℝ := xt 0
    let y : Fin k → ℝ := fun l => xt l.succ
    have hE1 : ∀ j, 0 ≤ (-f j) * t + ∑ l, E j l * y l := fun j => by
      have h := hxt_M (e.symm (Sum.inl (Sum.inl j)))
      rw [Fin.sum_univ_succ] at h
      simpa [M, t, y] using h
    have hE2 : ∀ j, 0 ≤ f j * t + ∑ l, (-E j l) * y l := fun j => by
      have h := hxt_M (e.symm (Sum.inl (Sum.inr j)))
      rw [Fin.sum_univ_succ] at h
      simpa [M, t, y] using h
    have hE : ∀ j, ∑ l, E j l * y l = f j * t := fun j => by
      have h1 := hE1 j; have h2 := hE2 j
      simp only [neg_mul, Finset.sum_neg_distrib] at h2
      linarith
    have hG : ∀ r, ∑ l, G r l * y l ≤ h r * t := fun r => by
      have h := hxt_M (e.symm (Sum.inr (Sum.inl r)))
      rw [Fin.sum_univ_succ] at h
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inr, Sum.elim_inl, Fin.cons_succ,
        Fin.cons_zero, neg_mul, Finset.sum_neg_distrib] at h
      linarith
    have ht0 : 0 ≤ t := by
      have h := hxt_M (e.symm (Sum.inr (Sum.inr 0)))
      rw [Fin.sum_univ_succ] at h
      simpa [M, t] using h
    have hc_lt : β * t < ∑ l, a l * y l := by
      rw [Fin.sum_univ_succ] at hxt_c
      simp only [c, Fin.cons_zero, Fin.cons_succ, neg_mul, Finset.sum_neg_distrib] at hxt_c
      linarith
    rcases lt_or_eq_of_le ht0 with ht_pos | ht_zero
    · let y' : Fin k → ℝ := fun l => y l / t
      have hEy' : ∀ j, ∑ l, E j l * y' l = f j := fun j => by
        simp only [y', ← mul_div_assoc, ← Finset.sum_div, hE j]
        field_simp [ne_of_gt ht_pos]
      have hGy' : ∀ r, ∑ l, G r l * y' l ≤ h r := fun r => by
        simp only [y', ← mul_div_assoc, ← Finset.sum_div]
        exact (div_le_iff₀ ht_pos).mpr (hG r)
      have hay' : ∑ l, a l * y' l ≤ β := himp y' hEy' hGy'
      have hmul : ∑ l, a l * y l ≤ β * t := by
        calc
          ∑ l, a l * y l = (∑ l, a l * y' l) * t := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            dsimp only [y']; field_simp [ne_of_gt ht_pos]
          _ ≤ β * t := mul_le_mul_of_nonneg_right hay' ht0
      linarith
    · simp only [← ht_zero, mul_zero] at hE hG hc_lt
      have hay_pos : 0 < ∑ l, a l * y l := hc_lt
      let s : ℝ := max 0 ((β - (∑ l, a l * y₀ l) + 1) / (∑ l, a l * y l))
      have hs0 : 0 ≤ s := le_max_left _ _
      let y' : Fin k → ℝ := fun l => y₀ l + s * y l
      have hEy' : ∀ j, ∑ l, E j l * y' l = f j := fun j => by
        calc
          ∑ l, E j l * y' l = (∑ l, E j l * y₀ l) + s * (∑ l, E j l * y l) := by
            simp only [y', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun l _ => by ring
          _ = f j := by rw [hy₀E j, hE j, mul_zero, add_zero]
      have hGy' : ∀ r, ∑ l, G r l * y' l ≤ h r := fun r => by
        calc
          ∑ l, G r l * y' l
            = (∑ l, G r l * y₀ l) + s * (∑ l, G r l * y l) := by
                simp only [y', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun l _ => by ring
          _ ≤ h r + s * 0 := add_le_add (hy₀G r) (mul_le_mul_of_nonneg_left (hG r) hs0)
          _ = h r := by ring
      have hay' : ∑ l, a l * y' l ≤ β := himp y' hEy' hGy'
      have hbig : β + 1 ≤ ∑ l, a l * y' l := by
        have hs_ge : (β - (∑ l, a l * y₀ l) + 1) / (∑ l, a l * y l) ≤ s := le_max_right _ _
        have hmul := (div_le_iff₀ hay_pos).mp hs_ge
        calc
          β + 1 = (∑ l, a l * y₀ l) + (β - (∑ l, a l * y₀ l) + 1) := by ring
          _ ≤ (∑ l, a l * y₀ l) + s * (∑ l, a l * y l) := by linarith
          _ = ∑ l, a l * y' l := by
            simp only [y', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun l _ => by ring
      linarith

/-- Conic-`1` Farkas lemma for bounded projected polyhedra with at least two distinct points. -/
theorem affine_farkas_const_one :
    ∀ {p m k d : ℕ} (E : Fin p → Fin k → ℝ) (f : Fin p → ℝ)
      (G : Fin m → Fin k → ℝ) (h : Fin m → ℝ)
      (C : Fin d → Fin k → ℝ) (c₀ : Fin d → ℝ) (B : ℝ),
      (∀ y : Fin k → ℝ, (∀ j, ∑ l, E j l * y l = f j) → (∀ r, ∑ l, G r l * y l ≤ h r) →
        ∀ q, |c₀ q + ∑ l, C q l * y l| ≤ B) →
      (∃ y₁ y₂ : Fin k → ℝ,
        (∀ j, ∑ l, E j l * y₁ l = f j) ∧ (∀ r, ∑ l, G r l * y₁ l ≤ h r) ∧
        (∀ j, ∑ l, E j l * y₂ l = f j) ∧ (∀ r, ∑ l, G r l * y₂ l ≤ h r) ∧
        (fun q => c₀ q + ∑ l, C q l * y₁ l) ≠ (fun q => c₀ q + ∑ l, C q l * y₂ l)) →
      ∃ (μ : Fin p → ℝ) (lam : Fin m → ℝ),
        (∀ r, 0 ≤ lam r) ∧
        (∀ l, ∑ j, μ j * E j l + ∑ r, lam r * G r l = 0) ∧
        (∑ j, μ j * f j + ∑ r, lam r * h r = 1) := by
  intro p m k d E f G h C c₀ B hbdd ⟨y₁, y₂, hE1, hG1, hE2, hG2, hne⟩
  let e : Fin ((p + p) + m) ≃ (Fin p ⊕ Fin p) ⊕ Fin m :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin m)))
  let M : Fin ((p + p) + m) → Fin (k + 1) → ℝ := fun row =>
    (e row).elim
      (Sum.elim (fun j => Fin.cons (-f j) (E j)) (fun j => Fin.cons (f j) (fun l => -E j l)))
      (fun r => Fin.cons (h r) (fun l => -G r l))
  let c : Fin (k + 1) → ℝ := Fin.cons 1 0
  rcases fourier_motzkin_farkas M c with ⟨u, hu0, hu_sum⟩ | ⟨xt, hxt_M, hxt_c⟩
  · let αp : Fin p → ℝ := fun j => u (e.symm (Sum.inl (Sum.inl j)))
    let αn : Fin p → ℝ := fun j => u (e.symm (Sum.inl (Sum.inr j)))
    let lam : Fin m → ℝ := fun r => u (e.symm (Sum.inr r))
    refine ⟨fun j => αn j - αp j, lam, fun r => hu0 _, ?_, ?_⟩
    · intro l
      have h1 := hu_sum l.succ
      have hs : (∑ s : (Fin p ⊕ Fin p) ⊕ Fin m, u (e.symm s) * M (e.symm s) l.succ) =
          ∑ i : Fin ((p + p) + m), u i * M i l.succ :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [← hs, Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Fin.cons_succ,
        Pi.zero_apply, c] at h1
      have hcoord : (∑ j : Fin p, (αn j - αp j) * E j l) + ∑ r : Fin m, lam r * G r l =
          -(∑ j : Fin p, αp j * E j l + ∑ j : Fin p, αn j * (-E j l) +
            ∑ r : Fin m, lam r * (-G r l)) := by
        simp only [sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
        ring
      dsimp only [αp, αn, lam] at hcoord
      rw [hcoord, h1, neg_zero]
    · have h0 := hu_sum 0
      have hs : (∑ s : (Fin p ⊕ Fin p) ⊕ Fin m, u (e.symm s) * M (e.symm s) 0) =
          ∑ i : Fin ((p + p) + m), u i * M i 0 :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [← hs, Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, c] at h0
      have hsum_eq : (∑ j : Fin p, (αn j - αp j) * f j) + ∑ r : Fin m, lam r * h r =
          (∑ j : Fin p, αp j * (-f j) + ∑ j : Fin p, αn j * f j) + ∑ r : Fin m, lam r * h r := by
        simp only [sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
        ring
      dsimp only [αp, αn, lam] at hsum_eq
      rw [hsum_eq, h0]
  · exfalso
    let t : ℝ := xt 0
    let y : Fin k → ℝ := fun l => xt l.succ
    have ht_neg : t < 0 := by
      rw [Fin.sum_univ_succ] at hxt_c
      simpa [c, t] using hxt_c
    have htE1 : ∀ j, 0 ≤ (-f j) * t + ∑ l, E j l * y l := fun j => by
      have h := hxt_M (e.symm (Sum.inl (Sum.inl j)))
      rw [Fin.sum_univ_succ] at h
      simpa [M, t, y] using h
    have htE2 : ∀ j, 0 ≤ f j * t + ∑ l, (-E j l) * y l := fun j => by
      have h := hxt_M (e.symm (Sum.inl (Sum.inr j)))
      rw [Fin.sum_univ_succ] at h
      simpa [M, t, y] using h
    have hE : ∀ j, ∑ l, E j l * y l = f j * t := fun j => by
      have h1 := htE1 j; have h2 := htE2 j
      simp only [neg_mul, Finset.sum_neg_distrib] at h2
      linarith
    have hG : ∀ r, ∑ l, G r l * y l ≤ h r * t := fun r => by
      have h := hxt_M (e.symm (Sum.inr r))
      rw [Fin.sum_univ_succ] at h
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inr, Fin.cons_succ, Fin.cons_zero, neg_mul,
        Finset.sum_neg_distrib] at h
      linarith
    let w : Fin k → ℝ := fun l => y l / t
    have hEw : ∀ j, ∑ l, E j l * w l = f j := fun j => by
      simp only [w, ← mul_div_assoc, ← Finset.sum_div, hE j]
      field_simp [ne_of_lt ht_neg]
    have hGw : ∀ r, h r ≤ ∑ l, G r l * w l := fun r => by
      simp only [w, ← mul_div_assoc, ← Finset.sum_div]
      exact (le_div_iff_of_neg ht_neg).mpr (hG r)
    have hproj_eq : ∀ (y0 : Fin k → ℝ),
        (∀ j, ∑ l, E j l * y0 l = f j) → (∀ r, ∑ l, G r l * y0 l ≤ h r) →
        ∀ q, c₀ q + ∑ l, C q l * y0 l = c₀ q + ∑ l, C q l * w l := by
      intro y0 hy0E hy0G q
      by_contra hdiff
      let diff : ℝ := (c₀ q + ∑ l, C q l * y0 l) - (c₀ q + ∑ l, C q l * w l)
      have hdiff_ne : diff ≠ 0 := sub_ne_zero.mpr hdiff
      let s : ℝ := (2 * |B| + |c₀ q + ∑ l, C q l * y0 l| + 1) / |diff|
      have hs0 : 0 ≤ s := div_nonneg (by positivity) (abs_nonneg _)
      let ys : Fin k → ℝ := fun l => y0 l + s * (y0 l - w l)
      have hlin : ∀ (g : Fin k → ℝ), ∑ l, g l * ys l =
          (∑ l, g l * y0 l) + s * ((∑ l, g l * y0 l) - (∑ l, g l * w l)) := fun g => by
        calc
          ∑ l, g l * ys l
            = ∑ l, (g l * y0 l + s * (g l * y0 l - g l * w l)) :=
                Finset.sum_congr rfl fun l _ => by dsimp only [ys]; ring
          _ = (∑ l, g l * y0 l) + s * ((∑ l, g l * y0 l) - (∑ l, g l * w l)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hEys : ∀ j, ∑ l, E j l * ys l = f j := fun j => by
        rw [hlin (E j), hy0E j, hEw j]; ring
      have hGys : ∀ r, ∑ l, G r l * ys l ≤ h r := fun r => by
        rw [hlin (G r)]
        calc
          (∑ l, G r l * y0 l) + s * ((∑ l, G r l * y0 l) - (∑ l, G r l * w l))
            ≤ h r + s * 0 :=
              add_le_add (hy0G r) (mul_le_mul_of_nonneg_left (sub_nonpos.mpr ((hy0G r).trans (hGw r))) hs0)
          _ = h r := by ring
      have hb := hbdd ys hEys hGys q
      have hval : c₀ q + ∑ l, C q l * ys l = (c₀ q + ∑ l, C q l * y0 l) + s * diff := by
        rw [hlin (C q)]; dsimp only [diff]; ring
      have hmul : s * |diff| = 2 * |B| + |c₀ q + ∑ l, C q l * y0 l| + 1 := by
        dsimp only [s]; field_simp [abs_ne_zero.mpr hdiff_ne]
      have htri : 2 * |B| + 1 ≤ |c₀ q + ∑ l, C q l * ys l| := by
        rw [hval]
        have h1 : s * |diff| - |c₀ q + ∑ l, C q l * y0 l| ≤
            |(c₀ q + ∑ l, C q l * y0 l) + s * diff| := by
          have hsub := abs_sub_abs_le_abs_sub (s * diff) (-(c₀ q + ∑ l, C q l * y0 l))
          rw [abs_neg, abs_mul, abs_of_nonneg hs0, sub_neg_eq_add, add_comm (s * diff)] at hsub
          exact hsub
        linarith
      linarith [le_abs_self B, abs_nonneg B]
    apply hne
    ext q
    rw [hproj_eq y₁ hE1 hG1 q, hproj_eq y₂ hE2 hG2 q]

end Farkas

/-! ## Section 3: Polytopes, General Polyhedral Extended Formulations & Theorem 1 -/

section Theorem1

/-- Representation of a bounded polytope `P = {x ∈ ℝ^d : A x ≤ b} = conv(vert)`. -/
structure PolytopeRep (d m n : ℕ) where
  A : Fin m → Fin d → ℝ
  b : Fin m → ℝ
  vert : Fin n → Fin d → ℝ
  nonempty_V : 0 < n
  hset : {x : Fin d → ℝ | ∀ i, ∑ j, A i j * x j ≤ b i} = convexHull ℝ (Set.range vert)

/-- The point set of `P : PolytopeRep d m n`. -/
def PolytopeRep.polySet {d m n : ℕ} (P : PolytopeRep d m n) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ i, ∑ j, P.A i j * x j ≤ P.b i}

/-- Full-dimensionality via strict interior point `A x₁ < b`. -/
def HasStrictInterior {d m n : ℕ} (P : PolytopeRep d m n) : Prop :=
  ∃ x₁ : Fin d → ℝ, ∀ i, ∑ j, P.A i j * x₁ j < P.b i

/-- Facet-vertex slack matrix `S_{i, j} = b_i - (A v_j)_i` of `P`. -/
def slackMatrix {d m n : ℕ} (P : PolytopeRep d m n) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => P.b i - ∑ k, P.A i k * P.vert j k

lemma slackMatrix_nonneg {d m n : ℕ} (P : PolytopeRep d m n) (i : Fin m) (j : Fin n) :
    0 ≤ slackMatrix P i j := by
  have hv : P.vert j ∈ P.polySet := by
    change P.vert j ∈ {x : Fin d → ℝ | ∀ i, ∑ k, P.A i k * x k ≤ P.b i}
    rw [P.hset]
    exact subset_convexHull ℝ _ ⟨j, rfl⟩
  have hi := hv i
  unfold slackMatrix
  linarith

/-- Every point of `P.polySet` is a convex combination of `P.vert`. -/
lemma mem_polySet_iff_convexComb {d m n : ℕ} (P : PolytopeRep d m n) (x : Fin d → ℝ) :
    x ∈ P.polySet ↔
      ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        (∀ a, x a = ∑ j, w j * P.vert j a) := by
  change x ∈ {x : Fin d → ℝ | ∀ i, ∑ j, P.A i j * x j ≤ P.b i} ↔ _
  rw [P.hset, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw0, hw1, rfl⟩
    refine ⟨fun j => if j ∈ s then w j else 0,
      fun j => by dsimp only; split_ifs with h; exact hw0 j h; exact le_refl 0, ?_, ?_⟩
    · rw [← hw1]
      exact (Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [hj])).symm.trans
        (Finset.sum_congr rfl fun j hj => by simp [hj])
    · intro a
      rw [Finset.affineCombination_eq_linear_combination s P.vert w hw1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact (Finset.sum_congr rfl fun j hj => by simp [hj]).trans
        (Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [hj]))
  · rintro ⟨w, hw0, hw1, hx⟩
    refine ⟨Finset.univ, w, fun j _ => hw0 j, hw1, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination Finset.univ P.vert w hw1]
    ext a
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hx a).symm

/-- Every `PolytopeRep` is coordinatewise bounded. -/
lemma polytope_bounded {d m n : ℕ} (P : PolytopeRep d m n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ P.polySet, ∀ a, |x a| ≤ B := by
  let B : ℝ := ∑ j : Fin n, ∑ a : Fin d, |P.vert j a|
  refine ⟨B, Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => abs_nonneg _, ?_⟩
  intro x hx a
  obtain ⟨w, hw0, hw1, hxa⟩ := (mem_polySet_iff_convexComb P x).mp hx
  rw [hxa a]
  calc
    |∑ j : Fin n, w j * P.vert j a|
      ≤ ∑ j : Fin n, |w j * P.vert j a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, w j * |P.vert j a| := by
        refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hw0 j)]
    _ ≤ ∑ j : Fin n, 1 * |P.vert j a| := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hwle : w j ≤ 1 := by
          rw [← hw1]
          exact Finset.single_le_sum (fun k _ => hw0 k) (Finset.mem_univ j)
        exact mul_le_mul_of_nonneg_right hwle (abs_nonneg _)
    _ = ∑ j : Fin n, |P.vert j a| := by simp
    _ ≤ B := Finset.sum_le_sum fun j _ =>
        Finset.single_le_sum (fun q _ => abs_nonneg (P.vert j q)) (Finset.mem_univ a)

/-- If `P` has a strict interior point and `1 ≤ d`, then `0 < m` (it has at least one facet). -/
lemma polytope_facets_pos {d m n : ℕ} (P : PolytopeRep d m n) (hd : 1 ≤ d) :
    0 < m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  obtain ⟨B, _, hB⟩ := polytope_bounded P
  let x : Fin d → ℝ := fun _ => B + 1
  have hx : x ∈ P.polySet := fun i => Fin.elim0 i
  have h0 := hB x hx ⟨0, hd⟩
  have h1 : |B + 1| ≤ B := h0
  linarith [le_abs_self (B + 1)]

/-- Full-dimensionality implies `ker(A) = {0}`. -/
theorem polytope_ker_A_eq_zero :
    ∀ {d m n : ℕ} (P : PolytopeRep d m n), HasStrictInterior P →
      ∀ v : Fin d → ℝ, (∀ i, ∑ j, P.A i j * v j = 0) → v = 0 := by
  intro d m n P ⟨x₁, hx₁⟩ v hv
  obtain ⟨B, hB0, hB⟩ := polytope_bounded P
  by_contra hv0
  have hex : ∃ a : Fin d, v a ≠ 0 := by
    by_contra hall; push Not at hall; exact hv0 (funext hall)
  obtain ⟨a, ha⟩ := hex
  let t : ℝ := (B + |x₁ a| + 1) / |v a|
  let x : Fin d → ℝ := fun j => x₁ j + t * v j
  have hx : x ∈ P.polySet := by
    intro i
    have hlin : ∑ j, P.A i j * x j = (∑ j, P.A i j * x₁ j) + t * (∑ j, P.A i j * v j) := by
      simp only [x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlin, hv i, mul_zero, add_zero]
    exact le_of_lt (hx₁ i)
  have hxb := hB x hx a
  have hmul : |t * v a| = B + |x₁ a| + 1 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (by positivity) (abs_nonneg _))]
    dsimp only [t]; field_simp [abs_ne_zero.mpr ha]
  have htri : |t * v a| - |x₁ a| ≤ |x₁ a + t * v a| := by
    have hsub := abs_sub_abs_le_abs_sub (t * v a) (-x₁ a)
    rw [abs_neg, sub_neg_eq_add, add_comm (t * v a)] at hsub
    exact hsub
  change |x₁ a + t * v a| ≤ B at hxb
  linarith

/-- Full-dimensionality implies `b ∉ range(A)`. -/
theorem polytope_b_not_mem_range_A :
    ∀ {d m n : ℕ} (P : PolytopeRep d m n), HasStrictInterior P → 1 ≤ d →
      ¬ ∃ x₀ : Fin d → ℝ, ∀ i, ∑ j, P.A i j * x₀ j = P.b i := by
  intro d m n P ⟨x₁, hx₁⟩ hd ⟨x₀, hx₀⟩
  obtain ⟨B, hB0, hB⟩ := polytope_bounded P
  have hm : 0 < m := polytope_facets_pos P hd
  have hne : x₀ ≠ x₁ := by
    intro heq
    have h0 := hx₁ ⟨0, hm⟩
    have h1 := hx₀ ⟨0, hm⟩
    rw [heq] at h1
    linarith
  have hex : ∃ a : Fin d, x₀ a - x₁ a ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (funext fun a => sub_eq_zero.mp (hall a))
  obtain ⟨a, ha⟩ := hex
  let t : ℝ := (B + |x₁ a| + 1) / |x₀ a - x₁ a|
  have ht0 : 0 ≤ t := div_nonneg (by positivity) (abs_nonneg _)
  let x : Fin d → ℝ := fun j => x₁ j - t * (x₀ j - x₁ j)
  have hx : x ∈ P.polySet := by
    intro i
    have hlin : ∑ j, P.A i j * x j =
        (∑ j, P.A i j * x₁ j) - t * ((∑ j, P.A i j * x₀ j) - (∑ j, P.A i j * x₁ j)) := by
      calc
        ∑ j, P.A i j * x j
          = ∑ j, (P.A i j * x₁ j - t * (P.A i j * x₀ j - P.A i j * x₁ j)) :=
              Finset.sum_congr rfl fun j _ => by dsimp only [x]; ring
        _ = (∑ j, P.A i j * x₁ j) - t * ((∑ j, P.A i j * x₀ j) - (∑ j, P.A i j * x₁ j)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hlin, hx₀ i]
    have hpos : 0 < P.b i - ∑ j, P.A i j * x₁ j := sub_pos.mpr (hx₁ i)
    nlinarith
  have hxb := hB x hx a
  have hmul : |t * (x₀ a - x₁ a)| = B + |x₁ a| + 1 := by
    rw [abs_mul, abs_of_nonneg ht0]
    dsimp only [t]; field_simp [abs_ne_zero.mpr ha]
  have htri : |t * (x₀ a - x₁ a)| - |x₁ a| ≤ |x₁ a - t * (x₀ a - x₁ a)| := by
    have hsub := abs_sub_abs_le_abs_sub (t * (x₀ a - x₁ a)) (x₁ a)
    rw [abs_sub_comm] at hsub
    exact hsub
  change |x₁ a - t * (x₀ a - x₁ a)| ≤ B at hxb
  linarith

/-- Full-dimensionality yields `φ : Fin m → ℝ` with `φᵀ A = 0` and `φᵀ b = 1`
    (hence `φᵀ S = 1ᵀ`, with no `0 ∈ int(P)` or `b = 1` normalization). -/
theorem polytope_exists_phi :
    ∀ {d m n : ℕ} (P : PolytopeRep d m n), HasStrictInterior P → 1 ≤ d →
      ∃ φ : Fin m → ℝ, (∀ j, ∑ i, φ i * P.A i j = 0) ∧ ∑ i, φ i * P.b i = 1 := by
  intro d m n P hInt hd
  let e : Fin (d + d) ≃ Fin d ⊕ Fin d := finSumFinEquiv.symm
  let M : Fin (d + d) → Fin m → ℝ := fun r i =>
    (e r).elim (fun j => P.A i j) (fun j => -P.A i j)
  let c : Fin m → ℝ := fun i => -P.b i
  rcases fourier_motzkin_farkas M c with ⟨y, _, hy⟩ | ⟨φ, hφM, hφc⟩
  · exfalso
    apply polytope_b_not_mem_range_A P hInt hd
    refine ⟨fun j => y (e.symm (Sum.inr j)) - y (e.symm (Sum.inl j)), fun i => ?_⟩
    have hi := hy i
    have hs : (∑ s : Fin d ⊕ Fin d, y (e.symm s) * M (e.symm s) i) =
        ∑ r : Fin (d + d), y r * M r i := Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [← hs, Fintype.sum_sum_type] at hi
    simp only [M, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, c] at hi
    have hcalc : ∑ j : Fin d, P.A i j * (y (e.symm (Sum.inr j)) - y (e.symm (Sum.inl j))) =
        -(∑ j : Fin d, y (e.symm (Sum.inl j)) * P.A i j +
          ∑ j : Fin d, y (e.symm (Sum.inr j)) * (-P.A i j)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
      have h1 : ∑ j : Fin d, P.A i j * y (e.symm (Sum.inr j)) =
          ∑ j : Fin d, y (e.symm (Sum.inr j)) * P.A i j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      have h2 : ∑ j : Fin d, P.A i j * y (e.symm (Sum.inl j)) =
          ∑ j : Fin d, y (e.symm (Sum.inl j)) * P.A i j :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      linarith
    rw [hcalc, hi, neg_neg]
  · have hA0 : ∀ j, ∑ i, φ i * P.A i j = 0 := fun j => by
      have h1 := hφM (e.symm (Sum.inl j))
      have h2 := hφM (e.symm (Sum.inr j))
      simp only [M, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib] at h1 h2
      have hcomm : ∑ i, φ i * P.A i j = ∑ i, P.A i j * φ i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      linarith
    have hb_pos : 0 < ∑ i, φ i * P.b i := by
      have hcomm : ∑ i, c i * φ i = -(∑ i, φ i * P.b i) := by
        simp only [c, neg_mul, Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      linarith
    let s : ℝ := ∑ i, φ i * P.b i
    refine ⟨fun i => φ i / s, fun j => ?_, ?_⟩
    · simp only [div_mul_eq_mul_div, ← Finset.sum_div, hA0 j, zero_div]
    · simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      exact div_self (ne_of_gt hb_pos)

/-- Every full-dimensional polytope in `ℝ^d` (`1 ≤ d`) has `rank(slackMatrix P) = d + 1`. -/
theorem slackMatrix_rank :
    ∀ {d m n : ℕ} (P : PolytopeRep d m n), HasStrictInterior P → 1 ≤ d →
      (slackMatrix P).rank = d + 1 := by
  intro d m n P hInt hd
  obtain ⟨x₁, hx₁⟩ := hInt
  let A_mat : Matrix (Fin m) (Fin d) ℝ := Matrix.of P.A
  let W_A : Submodule ℝ (Fin m → ℝ) := LinearMap.range A_mat.mulVecLin
  let W_b : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ {P.b}
  have hS_eq : LinearMap.range (slackMatrix P).mulVecLin = W_A ⊔ W_b := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have hdecomp : (slackMatrix P).mulVecLin w =
          (∑ j, w j) • P.b - A_mat.mulVecLin (fun k => ∑ j, P.vert j k * w j) := by
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, slackMatrix, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, A_mat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
        rw [← Finset.mul_sum, mul_comm (P.b i)]
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hdecomp, sub_eq_add_neg]
      exact Submodule.add_mem _
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (Submodule.mem_sup_left (Submodule.neg_mem _ ⟨_, rfl⟩))
    · have hmem_of_poly : ∀ x ∈ P.polySet, P.b - A_mat.mulVecLin x ∈
          LinearMap.range (slackMatrix P).mulVecLin := by
        intro x hx
        obtain ⟨w, _, hw1, hxw⟩ := (mem_polySet_iff_convexComb P x).mp hx
        refine ⟨w, ?_⟩
        ext i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, slackMatrix, Pi.sub_apply,
          A_mat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
        rw [← Finset.mul_sum, hw1, mul_one]
        congr 1
        simp_rw [hxw, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have hx₁_mem : x₁ ∈ P.polySet := fun i => le_of_lt (hx₁ i)
      have hbx₁ : P.b - A_mat.mulVecLin x₁ ∈ LinearMap.range (slackMatrix P).mulVecLin :=
        hmem_of_poly x₁ hx₁_mem
      have hWA_le : W_A ≤ LinearMap.range (slackMatrix P).mulVecLin := by
        rintro _ ⟨v, rfl⟩
        have hv : A_mat.mulVecLin v = ∑ k : Fin d, v k • A_mat.mulVecLin (Pi.single k 1) := by
          have hv' : v = ∑ k : Fin d, v k • Pi.single k (1 : ℝ) := by
            ext q; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hv']
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => map_smul _ _ _
        rw [hv]
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
        let M_k : ℝ := 1 + ∑ i : Fin m, |P.A i k|
        have hMk_pos : 0 < M_k := by
          have : 0 ≤ ∑ i : Fin m, |P.A i k| := Finset.sum_nonneg fun i _ => abs_nonneg _
          linarith
        have hm_pos : 0 < m := polytope_facets_pos P hd
        have hne_m : (Finset.univ : Finset (Fin m)).Nonempty :=
          ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
        let δ : ℝ := (Finset.univ : Finset (Fin m)).inf' hne_m
          (fun i => P.b i - ∑ j, P.A i j * x₁ j)
        have hδ_pos : 0 < δ := by
          dsimp only [δ]
          rw [Finset.lt_inf'_iff hne_m]
          intro i _; exact sub_pos.mpr (hx₁ i)
        let ε : ℝ := δ / M_k
        have hε_pos : 0 < ε := div_pos hδ_pos hMk_pos
        let ek : Fin d → ℝ := Pi.single k (1 : ℝ)
        let x' : Fin d → ℝ := fun j => x₁ j + ε * ek j
        have hx'_mem : x' ∈ P.polySet := by
          intro i
          have hlin : ∑ j, P.A i j * x' j = (∑ j, P.A i j * x₁ j) + ε * P.A i k := by
            simp only [x', mul_add, Finset.sum_add_distrib]
            congr 1
            rw [show (∑ j : Fin d, P.A i j * (ε * ek j)) =
                ∑ j : Fin d, if j = k then ε * P.A i k else 0 from
              Finset.sum_congr rfl fun j _ => by
                by_cases hj : j = k
                · subst hj; simp [ek, mul_comm]
                · simp [ek, hj]]
            simp
          rw [hlin]
          have hδ_le : δ ≤ P.b i - ∑ j, P.A i j * x₁ j :=
            Finset.inf'_le _ (Finset.mem_univ i)
          have hAk_le : |P.A i k| ≤ M_k := by
            have h1 : |P.A i k| ≤ ∑ i' : Fin m, |P.A i' k| :=
              Finset.single_le_sum (f := fun i' : Fin m => |P.A i' k|)
                (fun i' _ => abs_nonneg _) (Finset.mem_univ i)
            linarith
          have hprod : ε * P.A i k ≤ δ := by
            calc
              ε * P.A i k ≤ ε * |P.A i k| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε_pos)
              _ ≤ ε * M_k := mul_le_mul_of_nonneg_left hAk_le (le_of_lt hε_pos)
              _ = δ := div_mul_cancel₀ δ (ne_of_gt hMk_pos)
          linarith
        have hbx' := hmem_of_poly x' hx'_mem
        have hdiff : A_mat.mulVecLin ek =
            ε⁻¹ • ((P.b - A_mat.mulVecLin x₁) - (P.b - A_mat.mulVecLin x')) := by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.mulVecLin_apply,
            Matrix.mulVec, dotProduct, A_mat, Matrix.of_apply]
          have hlin : ∑ j, P.A i j * x' j = (∑ j, P.A i j * x₁ j) + ε * P.A i k := by
            simp only [x', mul_add, Finset.sum_add_distrib]
            congr 1
            rw [show (∑ j : Fin d, P.A i j * (ε * ek j)) =
                ∑ j : Fin d, if j = k then ε * P.A i k else 0 from
              Finset.sum_congr rfl fun j _ => by
                by_cases hj : j = k
                · subst hj; simp [ek, mul_comm]
                · simp [ek, hj]]
            simp
          have hAk : ∑ j : Fin d, P.A i j * ek j = P.A i k := by
            rw [show (∑ j : Fin d, P.A i j * ek j) =
                ∑ j : Fin d, if j = k then P.A i k else 0 from
              Finset.sum_congr rfl fun j _ => by
                by_cases hj : j = k
                · subst hj; simp [ek]
                · simp [ek, hj]]
            simp
          rw [hlin, hAk]
          field_simp [ne_of_gt hε_pos]
          ring
        rw [hdiff]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hbx₁ hbx')
      refine sup_le hWA_le ?_
      rw [Submodule.span_singleton_le_iff_mem]
      have hb_eq : P.b = (P.b - A_mat.mulVecLin x₁) + A_mat.mulVecLin x₁ := by abel
      rw [hb_eq]
      exact Submodule.add_mem _ hbx₁ (hWA_le ⟨x₁, rfl⟩)
  change Module.finrank ℝ (LinearMap.range (slackMatrix P).mulVecLin) = d + 1
  rw [hS_eq]
  have hkerA : LinearMap.ker A_mat.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact polytope_ker_A_eq_zero P ⟨x₁, hx₁⟩ v fun i => by
      have h0 := congr_fun hv i
      simpa [A_mat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0
  have hrankA : Module.finrank ℝ W_A = d := by
    have h := LinearMap.finrank_range_add_finrank_ker A_mat.mulVecLin
    rw [hkerA, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    exact h
  have hb_nmem : P.b ∉ W_A := by
    rintro ⟨x₀, hx₀⟩
    exact polytope_b_not_mem_range_A P ⟨x₁, hx₁⟩ hd ⟨x₀, fun i => by
      have h0 := congr_fun hx₀ i
      simpa [A_mat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0⟩
  have hb_ne : P.b ≠ 0 := fun h0 => hb_nmem (h0 ▸ Submodule.zero_mem W_A)
  have hrankB : Module.finrank ℝ W_b = 1 := finrank_span_singleton hb_ne
  have hinf : W_A ⊓ W_b = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v ⟨hvA, hvB⟩
    change v ∈ ℝ ∙ P.b at hvB
    rw [Submodule.mem_span_singleton] at hvB
    rcases hvB with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; apply hb_nmem
      have : P.b = c⁻¹ • (c • P.b) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [this]; exact Submodule.smul_mem _ _ hvA
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W_A W_b
  rw [hrankA, hrankB, hinf, finrank_bot, add_zero] at hsup
  exact hsup

/-- General polyhedral extended formulation of `P` of size `r ≤ k`
    (allowing unboundedness and nontrivial lineality). -/
structure PolyhedralEF {d m n : ℕ} (P : PolytopeRep d m n) (k : ℕ) where
  e : ℕ
  p : ℕ
  r : ℕ
  hr : r ≤ k
  C : Fin r → Fin e → ℝ
  h : Fin r → ℝ
  E : Fin p → Fin e → ℝ
  g : Fin p → ℝ
  proj : Fin d → Fin e → ℝ
  proj₀ : Fin d → ℝ
  proj_mem : ∀ z : Fin e → ℝ,
    (∀ q, ∑ l, E q l * z l = g q) → (∀ s, ∑ l, C s l * z l ≤ h s) →
    (fun a => proj₀ a + ∑ l, proj a l * z l) ∈ P.polySet
  surj : ∀ x ∈ P.polySet, ∃ z : Fin e → ℝ,
    (∀ q, ∑ l, E q l * z l = g q) ∧ (∀ s, ∑ l, C s l * z l ≤ h s) ∧
    (fun a => proj₀ a + ∑ l, proj a l * z l) = x

/-- Feasible polyhedron `Q = {z ∈ ℝ^e : Ez = g, Cz ≤ h}` of an extended formulation. -/
def PolyhedralEF.polySet {d m n k : ℕ} {P : PolytopeRep d m n} (EF : PolyhedralEF P k) :
    Set (Fin EF.e → ℝ) :=
  {z | (∀ q, ∑ l, EF.E q l * z l = EF.g q) ∧ (∀ s, ∑ l, EF.C s l * z l ≤ EF.h s)}

/-- Affine dimension `dim(Q) = finrank (vectorSpan ℝ Q)` of an extended formulation. -/
noncomputable def efDim {d m n k : ℕ} {P : PolytopeRep d m n} (EF : PolyhedralEF P k) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ EF.polySet)

/-- Minimum total dimension `xd_total(P, k)` over all polyhedral extended formulations of size `≤ k`. -/
noncomputable def xdTotal {d m n : ℕ} (P : PolytopeRep d m n) (k : ℕ) : ℕ :=
  sInf {dim : ℕ | ∃ EF : PolyhedralEF P k, efDim EF = dim}

/-- Minimum extra dimension `xd_extra(P, k) = xd_total(P, k) - d`. -/
noncomputable def xdExtra {d m n : ℕ} (P : PolytopeRep d m n) (k : ℕ) : ℕ :=
  xdTotal P k - d

/-- Direction `(≥)` of Theorem 1: every polyhedral EF of size `r ≤ k` induces a nonnegative
    factorization `S = T * U` of size `r` with `U.rank - 1 ≤ efDim EF`. -/
theorem polyhedralEF_to_nonnegFact :
    ∀ {d m n k : ℕ} {P : PolytopeRep d m n}, HasStrictInterior P → 1 ≤ d →
      (EF : PolyhedralEF P k) →
      ∃ F : NonnegFact (slackMatrix P) EF.r, F.U.rank - 1 ≤ efDim EF := by
  intro d m n k P hInt hd EF
  have hv_mem : ∀ j : Fin n, P.vert j ∈ P.polySet := fun j => by
    change P.vert j ∈ {x : Fin d → ℝ | ∀ i, ∑ a, P.A i a * x a ≤ P.b i}
    rw [P.hset]; exact subset_convexHull ℝ _ ⟨j, rfl⟩
  choose w hwE hwC hwproj using fun j : Fin n => EF.surj (P.vert j) (hv_mem j)
  let U : Matrix (Fin EF.r) (Fin n) ℝ := fun s j => EF.h s - ∑ l, EF.C s l * w j l
  have hU_nonneg : ∀ s j, 0 ≤ U s j := fun s j => sub_nonneg.mpr (hwC j s)
  obtain ⟨B, _, hB⟩ := polytope_bounded P
  obtain ⟨x₁, hx₁⟩ := hInt
  have hx₁_mem : x₁ ∈ P.polySet := fun i => le_of_lt (hx₁ i)
  have h2pts : ∃ x₂ ∈ P.polySet, x₁ ≠ x₂ := by
    let k0 : Fin d := ⟨0, hd⟩
    let M0 : ℝ := 1 + ∑ i : Fin m, |P.A i k0|
    have hM0 : 0 < M0 := by
      have : 0 ≤ ∑ i : Fin m, |P.A i k0| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    have hm_pos : 0 < m := polytope_facets_pos P hd
    have hne_m : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let δ : ℝ := (Finset.univ : Finset (Fin m)).inf' hne_m
      (fun i => P.b i - ∑ j, P.A i j * x₁ j)
    have hδ : 0 < δ := by
      dsimp only [δ]
      rw [Finset.lt_inf'_iff hne_m]; intro i _; exact sub_pos.mpr (hx₁ i)
    let ε : ℝ := δ / M0
    have hε : 0 < ε := div_pos hδ hM0
    let ek0 : Fin d → ℝ := Pi.single k0 (1 : ℝ)
    let x₂ : Fin d → ℝ := fun j => x₁ j + ε * ek0 j
    refine ⟨x₂, ?_, ?_⟩
    · intro i
      have hlin : ∑ j, P.A i j * x₂ j = (∑ j, P.A i j * x₁ j) + ε * P.A i k0 := by
        simp only [x₂, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [show (∑ j : Fin d, P.A i j * (ε * ek0 j)) =
            ∑ j : Fin d, if j = k0 then ε * P.A i k0 else 0 from
          Finset.sum_congr rfl fun j _ => by
            by_cases hj : j = k0
            · subst hj; simp [ek0, mul_comm]
            · simp [ek0, hj]]
        simp
      rw [hlin]
      have hδ_le : δ ≤ P.b i - ∑ j, P.A i j * x₁ j := Finset.inf'_le _ (Finset.mem_univ i)
      have hAk : |P.A i k0| ≤ M0 := by
        have h1 : |P.A i k0| ≤ ∑ i' : Fin m, |P.A i' k0| :=
          Finset.single_le_sum (f := fun i' : Fin m => |P.A i' k0|)
            (fun i' _ => abs_nonneg _) (Finset.mem_univ i)
        linarith
      have hprod : ε * P.A i k0 ≤ δ :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)).trans
          ((mul_le_mul_of_nonneg_left hAk (le_of_lt hε)).trans
            (le_of_eq (div_mul_cancel₀ δ (ne_of_gt hM0))))
      linarith
    · intro heq
      have h0 := congr_fun heq k0
      simp only [x₂, ek0, Pi.single_eq_same, mul_one] at h0
      linarith
  obtain ⟨x₂, hx₂_mem, hx12⟩ := h2pts
  obtain ⟨z₁, hz₁E, hz₁C, hz₁p⟩ := EF.surj x₁ hx₁_mem
  obtain ⟨z₂, hz₂E, hz₂C, hz₂p⟩ := EF.surj x₂ hx₂_mem
  obtain ⟨μ₀, lam₀, hlam₀, h0_eq, h0_val⟩ :=
    affine_farkas_const_one EF.E EF.g EF.C EF.h EF.proj EF.proj₀ B
      (fun z hE hC a => hB _ (EF.proj_mem z hE hC) a)
      ⟨z₁, z₂, hz₁E, hz₁C, hz₂E, hz₂C, by rw [hz₁p, hz₂p]; exact hx12⟩
  have h1_eval : ∀ z : Fin EF.e → ℝ, (∀ q, ∑ l, EF.E q l * z l = EF.g q) →
      ∑ s, lam₀ s * (EF.h s - ∑ l, EF.C s l * z l) = 1 := by
    intro z hzE
    calc
      ∑ s, lam₀ s * (EF.h s - ∑ l, EF.C s l * z l)
        = (∑ q, μ₀ q * EF.g q + ∑ s, lam₀ s * EF.h s) -
          ∑ l, (∑ q, μ₀ q * EF.E q l + ∑ s, lam₀ s * EF.C s l) * z l := by
            simp only [mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l q => μ₀ q * EF.E q l * z l),
              Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l s => lam₀ s * EF.C s l * z l)]
            have hEsum : ∑ q, ∑ l, μ₀ q * EF.E q l * z l = ∑ q, μ₀ q * EF.g q := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← hzE q, Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by ring
            have hCsum : ∑ s, ∑ l, lam₀ s * EF.C s l * z l = ∑ s, ∑ l, lam₀ s * (EF.C s l * z l) :=
              Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring
            rw [hEsum, hCsum]; ring
      _ = 1 - ∑ l : Fin EF.e, 0 * z l := by
            rw [h0_val]
            congr 1; exact Finset.sum_congr rfl fun l _ => by rw [h0_eq l]
      _ = 1 := by simp
  have hfacet : ∀ i : Fin m, ∃ t : Fin EF.r → ℝ, (∀ s, 0 ≤ t s) ∧
      ∀ j : Fin n, ∑ s, t s * U s j = slackMatrix P i j := by
    intro i
    let a_i : Fin EF.e → ℝ := fun l => ∑ a, P.A i a * EF.proj a l
    let β_i : ℝ := P.b i - ∑ a, P.A i a * EF.proj₀ a
    obtain ⟨μ, lam, δ, hlam, hδ, ha_eq, hβ_eq⟩ :=
      affine_farkas_system EF.E EF.g EF.C EF.h a_i β_i
        ⟨z₁, hz₁E, hz₁C⟩
        (fun z hE hC => by
          have hmem := EF.proj_mem z hE hC i
          have hsum : ∑ a, P.A i a * (EF.proj₀ a + ∑ l, EF.proj a l * z l) =
              (∑ a, P.A i a * EF.proj₀ a) + ∑ l, a_i l * z l := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, a_i, Finset.sum_mul]
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
          dsimp only [β_i]; linarith)
    refine ⟨fun s => lam s + δ * lam₀ s, fun s => add_nonneg (hlam s) (mul_nonneg hδ (hlam₀ s)), fun j => ?_⟩
    have h1 := h1_eval (w j) (hwE j)
    have hslack : slackMatrix P i j = β_i - ∑ l, a_i l * w j l := by
      unfold slackMatrix
      have hp := hwproj j
      have hsum : ∑ a, P.A i a * P.vert j a =
          (∑ a, P.A i a * EF.proj₀ a) + ∑ l, a_i l * w j l := by
        rw [← hp]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, a_i, Finset.sum_mul]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
      dsimp only [β_i]; linarith
    rw [hslack, hβ_eq]
    have hmain : ∑ s, lam s * U s j =
        (∑ q, μ q * EF.g q + ∑ s, lam s * EF.h s) - ∑ l, a_i l * w j l := by
      simp only [U, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have hsub : ∑ l, a_i l * w j l =
          (∑ q, μ q * EF.g q) + ∑ s, ∑ l, lam s * (EF.C s l * w j l) := by
        calc
          ∑ l, a_i l * w j l
            = ∑ l, (∑ q, μ q * EF.E q l + ∑ s, lam s * EF.C s l) * w j l :=
                Finset.sum_congr rfl fun l _ => by rw [ha_eq l]
          _ = (∑ l, ∑ q, μ q * EF.E q l * w j l) + ∑ l, ∑ s, lam s * EF.C s l * w j l := by
                simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
          _ = (∑ q, ∑ l, μ q * EF.E q l * w j l) + ∑ s, ∑ l, lam s * EF.C s l * w j l := by
                rw [Finset.sum_comm, Finset.sum_comm (f := fun l s => lam s * EF.C s l * w j l)]
          _ = (∑ q, μ q * EF.g q) + ∑ s, ∑ l, lam s * (EF.C s l * w j l) := by
                congr 1
                · refine Finset.sum_congr rfl fun q _ => ?_
                  rw [← hwE j q, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun l _ => by ring
                · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring
      linarith
    have hsplit : ∑ s, (lam s + δ * lam₀ s) * U s j =
        (∑ s, lam s * U s j) + δ * (∑ s, lam₀ s * U s j) := by
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hsplit, hmain]
    have h1' : ∑ s, lam₀ s * U s j = 1 := h1
    rw [h1']; ring
  choose T hT_nonneg hT_mul using hfacet
  let F : NonnegFact (slackMatrix P) EF.r :=
    ⟨T, U, hT_nonneg, hU_nonneg, by ext i j; exact hT_mul i j⟩
  refine ⟨F, ?_⟩
  let j0 : Fin n := ⟨0, P.nonempty_V⟩
  let u0 : Fin EF.r → ℝ := fun s => U s j0
  let C_mat : Matrix (Fin EF.r) (Fin EF.e) ℝ := Matrix.of EF.C
  let V : Submodule ℝ (Fin EF.e → ℝ) := vectorSpan ℝ EF.polySet
  have hrange_le : LinearMap.range U.mulVecLin ≤
      Submodule.map (-C_mat.mulVecLin) V ⊔ Submodule.span ℝ {u0} := by
    rintro _ ⟨x, rfl⟩
    have hcol : U.mulVecLin x = ∑ j : Fin n, x j • (fun s => U s j) := by
      ext s; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hcol]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have hdiff : (fun s => U s j) = (-C_mat.mulVecLin) (w j - w j0) + u0 := by
      ext s
      simp only [Pi.add_apply, LinearMap.neg_apply, Pi.neg_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, C_mat, Matrix.of_apply, Pi.sub_apply, U, u0,
        mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨w j - w j0, ?_, rfl⟩)
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
    exact vsub_mem_vectorSpan ℝ (show w j ∈ EF.polySet from ⟨hwE j, hwC j⟩)
      (show w j0 ∈ EF.polySet from ⟨hwE j0, hwC j0⟩)
  have h1 : F.U.rank ≤ Module.finrank ℝ (↥(Submodule.map (-C_mat.mulVecLin) V ⊔ Submodule.span ℝ {u0})) :=
    Submodule.finrank_mono hrange_le
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.map (-C_mat.mulVecLin) V) (Submodule.span ℝ {u0})
  have h3 : Module.finrank ℝ (↥(Submodule.map (-C_mat.mulVecLin) V)) ≤ efDim EF :=
    Submodule.finrank_map_le _ _
  have h4 : Module.finrank ℝ (↥(Submodule.span ℝ {u0})) ≤ 1 := by
    by_cases hu0 : u0 = 0
    · rw [Submodule.span_singleton_eq_bot.mpr hu0, finrank_bot]; omega
    · exact le_of_eq (finrank_span_singleton hu0)
  omega

/-- Direction `(≤)` of Theorem 1: every nonnegative factorization `S = T * U` of size `r ≤ k`
    induces a polyhedral EF of size `r ≤ k` with `efDim EF = F.U.rank - 1`. -/
theorem nonnegFact_to_polyhedralEF :
    ∀ {d m n k r : ℕ} {P : PolytopeRep d m n}, HasStrictInterior P → 1 ≤ d →
      r ≤ k → (F : NonnegFact (slackMatrix P) r) →
      ∃ EF : PolyhedralEF P k, efDim EF = F.U.rank - 1 := by
  intro d m n k r P hInt hd hrk F
  obtain ⟨φ, hφA, hφb⟩ := polytope_exists_phi P hInt hd
  let W : Submodule ℝ (Fin r → ℝ) := LinearMap.range F.U.mulVecLin
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let projW' : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    W'.subtype.comp (W'.projectionOnto W hcompl.symm)
  have hker_projW' : ∀ y : Fin r → ℝ, projW' y = 0 ↔ y ∈ W := by
    intro y
    constructor
    · intro h0
      have h1 : W'.projectionOnto W hcompl.symm y = 0 :=
        Subtype.ext h0
      exact (LinearMap.mem_ker.mpr h1 |> fun hk => by
        rwa [Submodule.ker_projectionOnto hcompl.symm] at hk)
    · intro hy
      have h1 : W'.projectionOnto W hcompl.symm y = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto hcompl.symm]
        exact hy
      simp [projW', h1]
  let E_W : Matrix (Fin r) (Fin r) ℝ := LinearMap.toMatrix' projW'
  have hEW_mul : ∀ y : Fin r → ℝ, E_W.mulVecLin y = projW' y := by
    intro y; exact LinearMap.toMatrix'_mulVec projW' y
  let e_idx : Fin (d + r) ≃ Fin d ⊕ Fin r := finSumFinEquiv.symm
  let p_idx : Fin (m + r) ≃ Fin m ⊕ Fin r := finSumFinEquiv.symm
  let C_ef : Fin r → Fin (d + r) → ℝ := fun s l =>
    (e_idx l).elim (fun _ => 0) (fun t => if s = t then -1 else 0)
  let h_ef : Fin r → ℝ := fun _ => 0
  let E_ef : Fin (m + r) → Fin (d + r) → ℝ := fun q l =>
    (p_idx q).elim
      (fun i => (e_idx l).elim (fun a => P.A i a) (fun t => F.T i t))
      (fun s => (e_idx l).elim (fun _ => 0) (fun t => E_W s t))
  let g_ef : Fin (m + r) → ℝ := fun q =>
    (p_idx q).elim (fun i => P.b i) (fun _ => 0)
  let proj_ef : Fin d → Fin (d + r) → ℝ := fun a l =>
    (e_idx l).elim (fun a' => if a = a' then 1 else 0) (fun _ => 0)
  let proj0_ef : Fin d → ℝ := fun _ => 0
  let xPart : (Fin (d + r) → ℝ) → (Fin d → ℝ) := fun z a => z (e_idx.symm (Sum.inl a))
  let yPart : (Fin (d + r) → ℝ) → (Fin r → ℝ) := fun z t => z (e_idx.symm (Sum.inr t))
  have hsum_split : ∀ (f₁ : Fin d → ℝ) (f₂ : Fin r → ℝ) (z : Fin (d + r) → ℝ),
      ∑ l : Fin (d + r), (e_idx l).elim f₁ f₂ * z l =
        (∑ a : Fin d, f₁ a * xPart z a) + ∑ t : Fin r, f₂ t * yPart z t := by
    intro f₁ f₂ z
    rw [← Fintype.sum_equiv e_idx.symm
      (fun u => (e_idx (e_idx.symm u)).elim f₁ f₂ * z (e_idx.symm u))
      (fun l => (e_idx l).elim f₁ f₂ * z l) (fun _ => rfl), Fintype.sum_sum_type]
    simp [xPart, yPart]
  have hC_iff : ∀ z, (∀ s, ∑ l, C_ef s l * z l ≤ h_ef s) ↔ (∀ s, 0 ≤ yPart z s) := by
    intro z; constructor <;> intro h s
    · have hs := h s
      rw [hsum_split] at hs
      simp only [zero_mul, Finset.sum_const_zero, zero_add, h_ef] at hs
      have h1 : (∑ t : Fin r, (if s = t then (-1 : ℝ) else 0) * yPart z t) = -yPart z s := by
        rw [show (∑ t : Fin r, (if s = t then (-1 : ℝ) else 0) * yPart z t) =
            ∑ t : Fin r, if t = s then -yPart z s else 0 from
          Finset.sum_congr rfl fun t _ => by
            by_cases hst : t = s
            · subst hst; simp
            · have hne : s ≠ t := Ne.symm hst; simp [hst, hne]]
        simp
      linarith
    · rw [hsum_split]
      simp only [zero_mul, Finset.sum_const_zero, zero_add, h_ef]
      have h1 : (∑ t : Fin r, (if s = t then (-1 : ℝ) else 0) * yPart z t) = -yPart z s := by
        rw [show (∑ t : Fin r, (if s = t then (-1 : ℝ) else 0) * yPart z t) =
            ∑ t : Fin r, if t = s then -yPart z s else 0 from
          Finset.sum_congr rfl fun t _ => by
            by_cases hst : t = s
            · subst hst; simp
            · have hne : s ≠ t := Ne.symm hst; simp [hst, hne]]
        simp
      linarith [h s]
  have hE_iff : ∀ z, (∀ q, ∑ l, E_ef q l * z l = g_ef q) ↔
      ((∀ i, (∑ a, P.A i a * xPart z a) + ∑ t, F.T i t * yPart z t = P.b i) ∧ yPart z ∈ W) := by
    intro z; constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · have hi := h (p_idx.symm (Sum.inl i))
        simp only [E_ef, g_ef, Equiv.apply_symm_apply, Sum.elim_inl] at hi
        rwa [hsum_split] at hi
      · rw [← hker_projW', ← hEW_mul]
        ext s
        have hs := h (p_idx.symm (Sum.inr s))
        simp only [E_ef, g_ef, Equiv.apply_symm_apply, Sum.elim_inr] at hs
        rw [hsum_split] at hs
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hs
    · rintro ⟨hAT, hyW⟩ q
      rcases hq : p_idx q with i | s
      · simp only [E_ef, g_ef, hq, Sum.elim_inl]
        rw [hsum_split]; exact hAT i
      · simp only [E_ef, g_ef, hq, Sum.elim_inr]
        rw [hsum_split]
        have h0 : E_W.mulVecLin (yPart z) = 0 := by rw [hEW_mul, (hker_projW' _).mpr hyW]
        have hs := congr_fun h0 s
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hs
  have hproj_eq : ∀ z, (fun a => proj0_ef a + ∑ l, proj_ef a l * z l) = xPart z := by
    intro z; ext a
    simp only [proj0_ef, zero_add, proj_ef]
    rw [hsum_split]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [show (∑ a' : Fin d, (if a = a' then (1 : ℝ) else 0) * xPart z a') =
        ∑ a' : Fin d, if a' = a then xPart z a else 0 from
      Finset.sum_congr rfl fun a' _ => by
        by_cases h : a' = a
        · subst h; simp
        · have hne : a ≠ a' := Ne.symm h; simp [h, hne]]
    simp
  let EF : PolyhedralEF P k :=
    { e := d + r, p := m + r, r := r, hr := hrk,
      C := C_ef, h := h_ef, E := E_ef, g := g_ef,
      proj := proj_ef, proj₀ := proj0_ef,
      proj_mem := fun z hE hC => by
        rw [hproj_eq]
        obtain ⟨hAT, _⟩ := (hE_iff z).mp hE
        have hy0 := (hC_iff z).mp hC
        intro i
        have hTy : 0 ≤ ∑ t, F.T i t * yPart z t :=
          Finset.sum_nonneg fun t _ => mul_nonneg (F.T_nonneg i t) (hy0 t)
        linarith [hAT i]
      surj := fun x hx => by
        obtain ⟨w, hw0, hw1, hxw⟩ := (mem_polySet_iff_convexComb P x).mp hx
        let y : Fin r → ℝ := F.U.mulVecLin w
        let z : Fin (d + r) → ℝ := fun l => (e_idx l).elim x y
        have hxz : xPart z = x := by ext a; simp [xPart, z]
        have hyz : yPart z = y := by ext t; simp [yPart, z]
        refine ⟨z, (hE_iff z).mpr ⟨fun i => ?_, ?_⟩, (hC_iff z).mpr fun s => ?_, by rw [hproj_eq, hxz]⟩
        · rw [hxz, hyz]
          have hTU : ∑ t, F.T i t * y t = ∑ j, slackMatrix P i j * w j := by
            have h := congr_fun (LinearMap.congr_fun (congr_arg Matrix.mulVecLin F.mul_eq) w) i
            simpa [y, Matrix.mulVecLin_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h
          rw [hTU]
          simp only [slackMatrix, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, mul_one]
          have hAx : ∑ a, P.A i a * x a = ∑ j, (∑ a, P.A i a * P.vert j a) * w j := by
            simp_rw [hxw, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
          linarith
        · rw [hyz]; exact ⟨w, rfl⟩
        · rw [hyz]
          change 0 ≤ ∑ j, F.U s j * w j
          exact Finset.sum_nonneg fun j _ => mul_nonneg (F.U_nonneg s j) (hw0 j) }
  refine ⟨EF, ?_⟩
  have hle_left : F.U.rank - 1 ≤ efDim EF := by
    let j0 : Fin n := ⟨0, P.nonempty_V⟩
    let u0 : Fin r → ℝ := fun s => F.U s j0
    let yLin : (Fin (d + r) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
      { toFun := yPart, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hmem_v : ∀ j : Fin n, (fun l => (e_idx l).elim (P.vert j) (fun s => F.U s j)) ∈ EF.polySet := by
      intro j
      let zj : Fin (d + r) → ℝ := fun l => (e_idx l).elim (P.vert j) (fun s => F.U s j)
      have hxz : xPart zj = P.vert j := by ext a; simp [xPart, zj]
      have hyz : yPart zj = fun s => F.U s j := by ext s; simp [yPart, zj]
      refine ⟨(hE_iff zj).mpr ⟨fun i => ?_, ?_⟩, (hC_iff zj).mpr fun s => ?_⟩
      · rw [hxz, hyz]
        have hmul := congr_fun (congr_fun F.mul_eq i) j
        simp only [Matrix.mul_apply, slackMatrix] at hmul
        linarith
      · rw [hyz]; refine ⟨Pi.single j 1, ?_⟩
        ext s; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      · rw [hyz]; exact F.U_nonneg s j
    have hW_le : W ≤ Submodule.map yLin (vectorSpan ℝ EF.polySet) ⊔ Submodule.span ℝ {u0} := by
      rintro _ ⟨x, rfl⟩
      have hcol : F.U.mulVecLin x = ∑ j : Fin n, x j • (fun s => F.U s j) := by
        ext s; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hcol]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      let zj : Fin (d + r) → ℝ := fun l => (e_idx l).elim (P.vert j) (fun s => F.U s j)
      let z0 : Fin (d + r) → ℝ := fun l => (e_idx l).elim (P.vert j0) (fun s => F.U s j0)
      have hdiff : (fun s => F.U s j) = yLin (zj - z0) + u0 := by
        ext s; simp [yLin, yPart, zj, z0, u0]
      rw [hdiff]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left ⟨zj - z0, vsub_mem_vectorSpan ℝ (hmem_v j) (hmem_v j0), rfl⟩)
        (Submodule.mem_sup_right (Submodule.subset_span rfl))
    have h1 := Submodule.finrank_mono hW_le
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.map yLin (vectorSpan ℝ EF.polySet)) (Submodule.span ℝ {u0})
    have h3 : Module.finrank ℝ (↥(Submodule.map yLin (vectorSpan ℝ EF.polySet))) ≤ efDim EF :=
      Submodule.finrank_map_le _ _
    have h4 : Module.finrank ℝ (↥(Submodule.span ℝ {u0})) ≤ 1 := by
      by_cases hu0 : u0 = 0
      · rw [Submodule.span_singleton_eq_bot.mpr hu0, finrank_bot]; omega
      · exact le_of_eq (finrank_span_singleton hu0)
    change Module.finrank ℝ W - 1 ≤ efDim EF
    omega
  have hle_right : efDim EF ≤ F.U.rank - 1 := by
    let ψ : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => ∑ t, (∑ i, φ i * F.T i t) * y t
        map_add' := fun y₁ y₂ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c y => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring }
    have hψ_eq_one : ∀ z ∈ EF.polySet, ψ (yPart z) = 1 := by
      intro z ⟨hE, _⟩
      obtain ⟨hAT, _⟩ := (hE_iff z).mp hE
      have hcalc : ψ (yPart z) = ∑ i, φ i * (∑ t, F.T i t * yPart z t) := by
        simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      rw [hcalc]
      have hsub : ∑ i, φ i * (∑ t, F.T i t * yPart z t) =
          (∑ i, φ i * P.b i) - ∑ a, (∑ i, φ i * P.A i a) * xPart z a := by
        have h1 : ∀ i, ∑ t, F.T i t * yPart z t = P.b i - ∑ a, P.A i a * xPart z a :=
          fun i => by linarith [hAT i]
        simp_rw [h1, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hsub, hφb]
      simp [hφA]
    let yLin : (Fin (d + r) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
      { toFun := yPart, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hVS_le : vectorSpan ℝ EF.polySet ≤
        { v : Fin (d + r) → ℝ |
          (∀ i, (∑ a, P.A i a * xPart v a) + ∑ t, F.T i t * yPart v t = 0) ∧
          yPart v ∈ W ⊓ LinearMap.ker ψ } := by
      let S_sub : Submodule ℝ (Fin (d + r) → ℝ) :=
        { carrier := { v |
            (∀ i, (∑ a, P.A i a * xPart v a) + ∑ t, F.T i t * yPart v t = 0) ∧
            yPart v ∈ W ⊓ LinearMap.ker ψ }
          zero_mem' := ⟨fun i => by simp [xPart, yPart], Submodule.zero_mem _⟩
          add_mem' := fun {u v} ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ =>
            ⟨fun i => by
              have h1 := hu1 i; have h2 := hv1 i
              simp only [xPart, yPart, Pi.add_apply, mul_add, Finset.sum_add_distrib]
              linarith,
            Submodule.add_mem _ hu2 hv2⟩
          smul_mem' := fun c {v} ⟨hv1, hv2⟩ =>
            ⟨fun i => by
              have h1 := hv1 i
              simp only [xPart, yPart, Pi.smul_apply, smul_eq_mul]
              have ha : ∑ a, P.A i a * (c * v (e_idx.symm (Sum.inl a))) =
                  c * ∑ a, P.A i a * xPart v a := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
              have ht : ∑ t, F.T i t * (c * v (e_idx.symm (Sum.inr t))) =
                  c * ∑ t, F.T i t * yPart v t := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
              rw [ha, ht, ← mul_add, h1, mul_zero],
            Submodule.smul_mem _ c hv2⟩ }
      change vectorSpan ℝ EF.polySet ≤ S_sub
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      obtain ⟨hAT1, hyW1⟩ := (hE_iff z₁).mp hz₁.1
      obtain ⟨hAT2, hyW2⟩ := (hE_iff z₂).mp hz₂.1
      refine ⟨fun i => ?_, Submodule.sub_mem W hyW1 hyW2, ?_⟩
      · simp only [vsub_eq_sub, xPart, yPart, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith [hAT1 i, hAT2 i]
      · change ψ (yPart (z₁ - z₂)) = 0
        change ψ (yPart z₁ - yPart z₂) = 0
        rw [map_sub, hψ_eq_one z₁ hz₁, hψ_eq_one z₂ hz₂, sub_self]
    let f_inj : vectorSpan ℝ EF.polySet →ₗ[ℝ] ↥(W ⊓ LinearMap.ker ψ) :=
      { toFun := fun ⟨v, hv⟩ => ⟨yPart v, (hVS_le hv).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf_inj : Function.Injective f_inj := by
      rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
      apply Subtype.ext
      have hy : yPart (v₁ - v₂) = 0 := sub_eq_zero.mpr (congr_arg Subtype.val heq)
      have hsub := (hVS_le (Submodule.sub_mem _ hv₁ hv₂)).1
      have hx : xPart (v₁ - v₂) = 0 := polytope_ker_A_eq_zero P hInt (xPart (v₁ - v₂)) fun i => by
        have hi := hsub i
        have hy0 : ∑ t, F.T i t * yPart (v₁ - v₂) t = 0 := by
          refine Finset.sum_eq_zero fun t _ => by rw [congr_fun hy t, Pi.zero_apply, mul_zero]
        linarith
      have hdiff0 : v₁ - v₂ = 0 := by
        ext l
        rcases hl : e_idx l with a | t
        · have hl' : l = e_idx.symm (Sum.inl a) := by rw [← hl, Equiv.symm_apply_apply]
          rw [hl']; exact congr_fun hx a
        · have hl' : l = e_idx.symm (Sum.inr t) := by rw [← hl, Equiv.symm_apply_apply]
          rw [hl']; exact congr_fun hy t
      exact sub_eq_zero.mp hdiff0
    have hdim_le : efDim EF ≤ Module.finrank ℝ (↥(W ⊓ LinearMap.ker ψ)) :=
      LinearMap.finrank_le_finrank_of_injective hf_inj
    have hψ_rn := LinearMap.finrank_range_add_finrank_ker (ψ.domRestrict W)
    have hψ_surj : LinearMap.range (ψ.domRestrict W) = ⊤ := by
      rw [eq_top_iff]
      intro c _
      let j0 : Fin n := ⟨0, P.nonempty_V⟩
      let u0 : Fin r → ℝ := fun s => F.U s j0
      have hu0W : u0 ∈ W := ⟨Pi.single j0 1, by
        ext s; simp [Matrix.mulVec, dotProduct, Pi.single_apply, u0]⟩
      have hψu0 : ψ u0 = 1 := by
        have hcalc : ψ u0 = ∑ i, φ i * slackMatrix P i j0 := by
          simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, u0]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmul := congr_fun (congr_fun F.mul_eq i) j0
          rw [← hmul, Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [hcalc]
        simp only [slackMatrix, mul_sub, Finset.sum_sub_distrib, hφb, Finset.mul_sum]
        have h0 : ∑ i, ∑ a, φ i * (P.A i a * P.vert j0 a) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [show (∑ i, φ i * (P.A i a * P.vert j0 a)) = (∑ i, φ i * P.A i a) * P.vert j0 a from by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring]
          rw [hφA a, zero_mul]
        linarith
      refine ⟨⟨c • u0, Submodule.smul_mem W c hu0W⟩, ?_⟩
      simp [map_smul, hψu0]
    have hker_eq : Module.finrank ℝ (LinearMap.ker (ψ.domRestrict W)) =
        Module.finrank ℝ (↥(W ⊓ LinearMap.ker ψ)) := by
      refine LinearEquiv.finrank_eq
        { toFun := fun ⟨⟨y, hyW⟩, hyK⟩ => ⟨y, hyW, hyK⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun ⟨y, hyW, hyK⟩ => ⟨⟨y, hyW⟩, hyK⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [hψ_surj, finrank_top, Module.finrank_self, hker_eq] at hψ_rn
    change efDim EF ≤ Module.finrank ℝ W - 1
    omega
  omega

/-- **Theorem 1 (Total Dimension):**
    `xdTotal P k = sInf {dim | ∃ r ≤ k, ∃ F : NonnegFact (slackMatrix P) r, dim = F.U.rank - 1}`. -/
theorem theorem1_xd_total_eq :
    ∀ {d m n : ℕ} (P : PolytopeRep d m n) (k : ℕ), HasStrictInterior P → 1 ≤ d →
      xdTotal P k =
        sInf {dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix P) r), r ≤ k ∧ dim = F.U.rank - 1} := by
  intro d m n P k hInt hd
  unfold xdTotal
  set S_ef := {dim : ℕ | ∃ EF : PolyhedralEF P k, efDim EF = dim}
  set S_nf := {dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix P) r), r ≤ k ∧ dim = F.U.rank - 1}
  by_cases hne : S_nf.Nonempty
  · have hne_ef : S_ef.Nonempty := by
      rcases hne with ⟨dim, r, F, hrk, rfl⟩
      obtain ⟨EF, hEF⟩ := nonnegFact_to_polyhedralEF hInt hd hrk F
      exact ⟨F.U.rank - 1, EF, hEF⟩
    apply le_antisymm
    · obtain ⟨r, F, hrk, hdim⟩ := Nat.sInf_mem hne
      obtain ⟨EF, hEF⟩ := nonnegFact_to_polyhedralEF hInt hd hrk F
      rw [hdim]
      exact Nat.sInf_le ⟨EF, hEF⟩
    · obtain ⟨EF, hEF⟩ := Nat.sInf_mem hne_ef
      obtain ⟨F, hF⟩ := polyhedralEF_to_nonnegFact hInt hd EF
      exact le_trans (Nat.sInf_le ⟨EF.r, F, EF.hr, rfl⟩) (hEF ▸ hF)
  · have hne_ef : ¬ S_ef.Nonempty := by
      rintro ⟨_, EF, _⟩
      obtain ⟨F, _⟩ := polyhedralEF_to_nonnegFact hInt hd EF
      exact hne ⟨F.U.rank - 1, EF.r, F, EF.hr, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hne_ef]

/-- **Theorem 1 (Extra Dimension):**
    `xdExtra P k = sInf {dim | ∃ r ≤ k, ∃ F : NonnegFact (slackMatrix P) r, dim = kerInterColDim F.T F.U}`. -/
theorem theorem1_xd_extra_eq :
    ∀ {d m n : ℕ} (P : PolytopeRep d m n) (k : ℕ), HasStrictInterior P → 1 ≤ d →
      xdExtra P k =
        sInf {dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix P) r), r ≤ k ∧
          dim = kerInterColDim F.T F.U} := by
  intro d m n P k hInt hd
  unfold xdExtra
  rw [theorem1_xd_total_eq P k hInt hd]
  have hrkS := slackMatrix_rank P hInt hd
  set S_tot := {dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix P) r), r ≤ k ∧ dim = F.U.rank - 1}
  set S_ext := {dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix P) r), r ≤ k ∧ dim = kerInterColDim F.T F.U}
  have hshift : ∀ r (F : NonnegFact (slackMatrix P) r), F.U.rank - 1 = d + kerInterColDim F.T F.U := by
    intro r F
    have h := rank_U_eq_rank_S_add_kerInterCol F
    rw [hrkS] at h
    omega
  by_cases hne : S_ext.Nonempty
  · have hne_tot : S_tot.Nonempty := by
      rcases hne with ⟨_, r, F, hrk, _⟩
      exact ⟨F.U.rank - 1, r, F, hrk, rfl⟩
    have h1 : sInf S_tot = d + sInf S_ext := by
      apply le_antisymm
      · obtain ⟨r, F, hrk, hdim⟩ := Nat.sInf_mem hne
        rw [hdim, ← hshift r F]
        exact Nat.sInf_le ⟨r, F, hrk, rfl⟩
      · obtain ⟨r, F, hrk, hdim⟩ := Nat.sInf_mem hne_tot
        rw [hshift r F] at hdim
        have hle : sInf S_ext ≤ kerInterColDim F.T F.U := Nat.sInf_le ⟨r, F, hrk, rfl⟩
        omega
    omega
  · have hne_tot : ¬ S_tot.Nonempty := by
      rintro ⟨_, r, F, hrk, _⟩
      exact hne ⟨kerInterColDim F.T F.U, r, F, hrk, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hne_tot]
    simp

/-- **Theorem 1 (Sylvester Upper Bound):** `xdExtra P k ≤ gammaAprile (slackMatrix P) k`. -/
theorem theorem1_xd_extra_le_gammaAprile :
    ∀ {d m n : ℕ} (P : PolytopeRep d m n) (k : ℕ), HasStrictInterior P → 1 ≤ d →
      xdExtra P k ≤ gammaAprile (slackMatrix P) k := by
  intro d m n P k hInt hd
  rw [theorem1_xd_extra_eq P k hInt hd]
  unfold gammaAprile
  set S_g := {dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix P) r), r ≤ k ∧ dim = r - F.T.rank}
  by_cases hne : S_g.Nonempty
  · obtain ⟨r, F, hrk, hdim⟩ := Nat.sInf_mem hne
    rw [hdim]
    exact le_trans (Nat.sInf_le ⟨r, F, hrk, rfl⟩) (kerInterCol_le_nullity F)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    have hne_ext : ¬ {dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix P) r), r ≤ k ∧
        dim = kerInterColDim F.T F.U}.Nonempty := by
      rintro ⟨_, r, F, hrk, _⟩
      exact hne ⟨r - F.T.rank, r, F, hrk, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne_ext]

end Theorem1

end AprileXd
