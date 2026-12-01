import AprileXd.Char

/-!
# AprileXd.Thm2Join: Theorem 2 (Codimension-1 Bipartite & Simplicial General Position),
  Block-Diagonal Decomposition, and Exact `t`-Fold Free Join `P₀^{*t}`

## Module Scope (`AprileXd`)
1. **Theorem 2 Part 1 (`theorem2_codim1_bipartite_ker_dim`):**
   Codimension-1 (`e = d + 1`) canonical minimal-face factorization with vertex set `V = Fin r`
   partitioned into `V_L` (`h v = 0`) and `V_cross = V \ V_L` (`h v ≠ 0`), exhibiting an explicit
   `LinearEquiv` `ker(T) ≃ₗ[ℝ] (G.ConnectedComponent → ℝ)`.
2. **Theorem 2 Part 2 (`theorem2_simplicial_general_position`):**
   General `e > d` simplicial general-position criterion
   `dim(F ∩ L) = dim(F) + d - e`, proving via walk induction along the connected 1-skeleton of
   `P°` that `dim(ker(T)) = e - d = kerInterColDim T U`.
3. **Block-Diagonal Decomposition & Exact `t`-Fold Free Join `P₀^{*t}`:**
   Defines `blockDiag`, proves `blockDiag_factorization_decompose`, constructs `freeJoinPolytope`,
   and proves `freeJoin_hasStrictInterior`, `slackMatrix_freeJoin_eq_blockDiag`, and
   `xdExtra_freeJoin_le`.
-/

namespace AprileXd

open Finset Matrix

/-! ## Section 1: Theorem 2 Part 1 — Codimension-1 Bipartite Kernel Dimension -/

section Theorem2Codim1

/-- Codimension-1 (`e = d + 1`) canonical minimal-face factorization structure on `V = Fin r`.
    Here `h v` is the signed `x_d` coordinate of vertex `v ∈ V(Q°)`:
    - `V_L = {v | h v = 0}` consists of vertices lying on `L = {x_d = 0}`,
    - `V_cross = {v | h v ≠ 0}` splits into `V⁺ = {h > 0}` and `V⁻ = {h < 0}`.
    `T` is nonnegative and zero-column-free, and each row `i` is either a singleton row on
    some `v ∈ V_L` or a crossing row strictly supported on a pair `{a, b}` with `h a > 0`,
    `h b < 0`, and `T i a * h a + T i b * h b = 0`. -/
structure Codim1MinimalFaceFact (m r : ℕ) where
  T : Matrix (Fin m) (Fin r) ℝ
  T_nonneg : ∀ i v, 0 ≤ T i v
  h : Fin r → ℝ
  zero_col_free : ∀ v : Fin r, ∃ i : Fin m, 0 < T i v
  row_structure : ∀ i : Fin m,
    (∃ v : Fin r, h v = 0 ∧ 0 < T i v ∧ ∀ w, w ≠ v → T i w = 0) ∨
    (∃ a b : Fin r, 0 < h a ∧ h b < 0 ∧ 0 < T i a ∧ 0 < T i b ∧
      T i a * h a + T i b * h b = 0 ∧ ∀ w, w ≠ a → w ≠ b → T i w = 0)

/-- The crossing vertex set `V_cross = V(Q°) \ L = {v : Fin r // h v ≠ 0}`. -/
abbrev Codim1MinimalFaceFact.VCross {m r : ℕ} (C : Codim1MinimalFaceFact m r) : Type :=
  {v : Fin r // C.h v ≠ 0}

/-- The bipartite crossing graph `G(Q°)` on `V_cross = V(Q°) \ L`:
    two vertices `u, w ∈ V_cross` are adjacent iff some crossing row `i` of `T`
    is strictly positive on both `u` and `w` with opposite signs of `h`. -/
def Codim1MinimalFaceFact.crossGraph {m r : ℕ} (C : Codim1MinimalFaceFact m r) :
    SimpleGraph C.VCross where
  Adj u w :=
    ∃ i : Fin m, 0 < C.T i u.1 ∧ 0 < C.T i w.1 ∧
      ((0 < C.h u.1 ∧ C.h w.1 < 0) ∨ (C.h u.1 < 0 ∧ 0 < C.h w.1))
  symm := ⟨fun _ _ ⟨i, hu, hw, hsign⟩ =>
    ⟨i, hw, hu, hsign.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, hsign⟩ => by
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith⟩

/-- `G(Q°)` is bipartite with bipartition `V⁺ = {h > 0}` and `V⁻ = {h < 0}`. -/
lemma Codim1MinimalFaceFact.crossGraph_bipartite {m r : ℕ} (C : Codim1MinimalFaceFact m r)
    (u w : C.VCross) (hadj : C.crossGraph.Adj u w) :
    0 < C.h u.1 ↔ C.h w.1 < 0 := by
  rcases hadj with ⟨_, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Zero-column-freeness of `T` guarantees `G(Q°)` has no isolated vertices. -/
lemma Codim1MinimalFaceFact.crossGraph_no_isolated {m r : ℕ} (C : Codim1MinimalFaceFact m r)
    (u : C.VCross) : ∃ w : C.VCross, C.crossGraph.Adj u w := by
  obtain ⟨i, hi⟩ := C.zero_col_free u.1
  rcases C.row_structure i with ⟨v, hv0, _, hother⟩ | ⟨a, b, ha, hb, hTa, hTb, _, hother⟩
  · exfalso
    by_cases huv : u.1 = v
    · exact u.2 (huv ▸ hv0)
    · linarith [hother u.1 huv]
  · by_cases hua : u.1 = a
    · refine ⟨⟨b, ne_of_lt hb⟩, i, hi, hTb, Or.inl ⟨hua ▸ ha, hb⟩⟩
    · by_cases hub : u.1 = b
      · refine ⟨⟨a, ne_of_gt ha⟩, i, hi, hTa, Or.inr ⟨hub ▸ hb, ha⟩⟩
      · exfalso; linarith [hother u.1 hua hub]

/-- Every `z ∈ ker(T)` vanishes on `V_L = {v | h v = 0}`. -/
lemma Codim1MinimalFaceFact.ker_eq_zero_on_VL {m r : ℕ} (C : Codim1MinimalFaceFact m r)
    {z : Fin r → ℝ} (hz : z ∈ LinearMap.ker C.T.mulVecLin) {v : Fin r} (hv : C.h v = 0) :
    z v = 0 := by
  obtain ⟨i, hi⟩ := C.zero_col_free v
  rcases C.row_structure i with ⟨v₀, _, hTv₀, hother⟩ | ⟨a, b, ha, hb, _, _, _, hother⟩
  · have hvv₀ : v = v₀ := by
      by_contra hne
      linarith [hother v hne]
    subst hvv₀
    have hrow : ∑ w : Fin r, C.T i w * z w = 0 := by
      have h0 := congr_fun hz i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0
    have hsum : ∑ w : Fin r, C.T i w * z w = C.T i v * z v := by
      rw [Finset.sum_eq_single v]
      · intro w _ hne; rw [hother w hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [hsum] at hrow
    rcases mul_eq_zero.mp hrow with hT0 | hz0
    · linarith
    · exact hz0
  · exfalso
    have hva : v ≠ a := fun h => by linarith [h ▸ hv]
    have hvb : v ≠ b := fun h => by linarith [h ▸ hv]
    linarith [hother v hva hvb]

/-- Along any edge `u ~ w` of `G(Q°)`, every `z ∈ ker(T)` satisfies `z u / h u = z w / h w`. -/
lemma Codim1MinimalFaceFact.ker_ratio_eq_of_adj {m r : ℕ} (C : Codim1MinimalFaceFact m r)
    {z : Fin r → ℝ} (hz : z ∈ LinearMap.ker C.T.mulVecLin)
    {u w : C.VCross} (hadj : C.crossGraph.Adj u w) :
    z u.1 / C.h u.1 = z w.1 / C.h w.1 := by
  rcases hadj with ⟨i, hTu, hTw, _⟩
  rcases C.row_structure i with ⟨v₀, hv₀, _, hother⟩ | ⟨a, b, ha, hb, hTa, hTb, hbal, hother⟩
  · exfalso
    by_cases huv : u.1 = v₀
    · exact u.2 (huv ▸ hv₀)
    · linarith [hother u.1 huv]
  · have hab : a ≠ b := fun h => by linarith [h ▸ ha]
    have hrow : ∑ v : Fin r, C.T i v * z v = 0 := by
      have h0 := congr_fun hz i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0
    have hsum : ∑ v : Fin r, C.T i v * z v = C.T i a * z a + C.T i b * z b := by
      have hsub : (∑ v : Fin r, C.T i v * z v) = ∑ v ∈ ({a, b} : Finset (Fin r)), C.T i v * z v := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro v _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        rw [hother v hv.1 hv.2, zero_mul]
      rw [hsub, Finset.sum_pair hab]
    rw [hsum] at hrow
    have hratio_ab : z a / C.h a = z b / C.h b := by
      have ha_ne : C.h a ≠ 0 := ne_of_gt ha
      have hb_ne : C.h b ≠ 0 := ne_of_lt hb
      have hTb_ne : C.T i b ≠ 0 := ne_of_gt hTb
      have hcross : C.T i b * (z b * C.h a - z a * C.h b) = 0 := by
        calc
          C.T i b * (z b * C.h a - z a * C.h b)
              = (C.T i a * z a + C.T i b * z b) * C.h a - (C.T i a * C.h a + C.T i b * C.h b) * z a := by ring
          _ = 0 * C.h a - 0 * z a := by rw [hrow, hbal]
          _ = 0 := by ring
      have hdiff : z b * C.h a - z a * C.h b = 0 :=
        (mul_eq_zero.mp hcross).resolve_left hTb_ne
      rw [div_eq_div_iff ha_ne hb_ne]
      linarith
    have hu_mem : u.1 = a ∨ u.1 = b := by
      by_contra h
      push Not at h
      linarith [hother u.1 h.1 h.2]
    have hw_mem : w.1 = a ∨ w.1 = b := by
      by_contra h
      push Not at h
      linarith [hother w.1 h.1 h.2]
    rcases hu_mem with hu | hu <;> rcases hw_mem with hw | hw
    · rw [hu, hw]
    · rw [hu, hw]; exact hratio_ab
    · rw [hu, hw]; exact hratio_ab.symm
    · rw [hu, hw]

/-- Along any walk in `G(Q°)`, `z u / h u` is constant. -/
lemma Codim1MinimalFaceFact.ker_ratio_eq_of_reachable {m r : ℕ} (C : Codim1MinimalFaceFact m r)
    {z : Fin r → ℝ} (hz : z ∈ LinearMap.ker C.T.mulVecLin)
    {u w : C.VCross} (hreach : C.crossGraph.Reachable u w) :
    z u.1 / C.h u.1 = z w.1 / C.h w.1 := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons x y t hadj _ ih =>
    exact (C.ker_ratio_eq_of_adj hz hadj).trans ih

/-- Explicit `LinearEquiv` between `LinearMap.ker C.T.mulVecLin` and
    `C.crossGraph.ConnectedComponent → ℝ`: each connected component `comp` of `G(Q°)`
    receives an independent scaling parameter `c comp`, with `z v = c [v] * h v` on `V_cross`
    and `z v = 0` on `V_L`. -/
noncomputable def Codim1MinimalFaceFact.kerEquivComponents {m r : ℕ}
    (C : Codim1MinimalFaceFact m r) :
    LinearMap.ker C.T.mulVecLin ≃ₗ[ℝ] (C.crossGraph.ConnectedComponent → ℝ) where
  toFun := fun ⟨z, hz⟩ =>
    Quot.lift (fun u : C.VCross => z u.1 / C.h u.1)
      (fun _ _ hreach => C.ker_ratio_eq_of_reachable hz hreach)
  map_add' := fun ⟨z₁, _⟩ ⟨z₂, _⟩ => by
    ext comp
    refine Quot.inductionOn comp fun u => ?_
    change (z₁ u.1 + z₂ u.1) / C.h u.1 = z₁ u.1 / C.h u.1 + z₂ u.1 / C.h u.1
    rw [add_div]
  map_smul' := fun c ⟨z, _⟩ => by
    ext comp
    refine Quot.inductionOn comp fun u => ?_
    change (c * z u.1) / C.h u.1 = c * (z u.1 / C.h u.1)
    rw [mul_div_assoc]
  invFun := fun c =>
    ⟨fun v => if hv : C.h v ≠ 0 then c (C.crossGraph.connectedComponentMk ⟨v, hv⟩) * C.h v else 0, by
      rw [LinearMap.mem_ker]
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
      rcases C.row_structure i with ⟨v, hv0, _, hother⟩ | ⟨a, b, ha, hb, hTa, hTb, hbal, hother⟩
      · refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hwv : w = v
        · subst hwv; simp [hv0]
        · rw [hother w hwv, zero_mul]
      · have hab : a ≠ b := fun h => by linarith [h ▸ ha]
        have ha_ne : C.h a ≠ 0 := ne_of_gt ha
        have hb_ne : C.h b ≠ 0 := ne_of_lt hb
        have hsub : (∑ w : Fin r, C.T i w *
            (if hw : C.h w ≠ 0 then c (C.crossGraph.connectedComponentMk ⟨w, hw⟩) * C.h w else 0)) =
            ∑ w ∈ ({a, b} : Finset (Fin r)), C.T i w *
              (if hw : C.h w ≠ 0 then c (C.crossGraph.connectedComponentMk ⟨w, hw⟩) * C.h w else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          intro w _ hw
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          rw [hother w hw.1 hw.2, zero_mul]
        rw [hsub, Finset.sum_pair hab]
        split_ifs
        have hadj : C.crossGraph.Adj ⟨a, ha_ne⟩ ⟨b, hb_ne⟩ :=
          ⟨i, hTa, hTb, Or.inl ⟨ha, hb⟩⟩
        have hcomp : C.crossGraph.connectedComponentMk ⟨a, ha_ne⟩ =
            C.crossGraph.connectedComponentMk ⟨b, hb_ne⟩ :=
          SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
        rw [← hcomp]
        calc
          C.T i a * (c (C.crossGraph.connectedComponentMk ⟨a, ha_ne⟩) * C.h a) +
              C.T i b * (c (C.crossGraph.connectedComponentMk ⟨a, ha_ne⟩) * C.h b)
              = c (C.crossGraph.connectedComponentMk ⟨a, ha_ne⟩) * (C.T i a * C.h a + C.T i b * C.h b) := by ring
          _ = 0 := by rw [hbal, mul_zero]⟩
  left_inv := fun ⟨z, hz⟩ => by
    apply Subtype.ext
    ext v
    dsimp only
    split_ifs with hv
    · exact div_mul_cancel₀ (z v) hv
    · push Not at hv
      exact (C.ker_eq_zero_on_VL hz hv).symm
  right_inv := fun c => by
    ext comp
    refine Quot.inductionOn comp fun u => ?_
    change (if hv : C.h u.1 ≠ 0 then c (C.crossGraph.connectedComponentMk ⟨u.1, hv⟩) * C.h u.1 else 0) /
        C.h u.1 = c (C.crossGraph.connectedComponentMk u)
    split_ifs with hv
    · exact mul_div_cancel_right₀ _ u.2
    · exact absurd u.2 hv

/-- **Theorem 2 Part 1 (Codimension-1 Bipartite Kernel Dimension):**
    For any codimension-1 canonical minimal-face factorization `C`,
    `Module.finrank ℝ (LinearMap.ker C.T.mulVecLin) = Fintype.card C.crossGraph.ConnectedComponent`. -/
theorem theorem2_codim1_bipartite_ker_dim :
    ∀ {m r : ℕ} (C : Codim1MinimalFaceFact m r) [Fintype C.crossGraph.ConnectedComponent],
      Module.finrank ℝ (LinearMap.ker C.T.mulVecLin) =
        Fintype.card C.crossGraph.ConnectedComponent := by
  intro m r C _
  rw [LinearEquiv.finrank_eq C.kerEquivComponents, Module.finrank_fintype_fun_eq_card]

end Theorem2Codim1

/-! ## Section 2: Theorem 2 Part 2 — General `e > d` Simplicial General Position -/

section Theorem2SimplicialGP

/-- The coordinate subspace `L = ℝ^d × {0}^{e - d} ⊆ ℝ^e`. -/
def subspaceL (d e : ℕ) (hde : d < e) : Set (Fin e → ℝ) :=
  {x : Fin e → ℝ | ∀ k : Fin (e - d), x ⟨d + k.1, by omega⟩ = 0}

/-- General-position condition (exact dimension formula) for a face `F ⊆ ℝ^e` of `Q°` meeting `L`:
    `dim(F ∩ L) = dim(F) + d - e`. -/
def FaceGeneralPosition {d e : ℕ} (hde : d < e) (F : Set (Fin e → ℝ)) : Prop :=
  (F ∩ subspaceL d e hde).Nonempty →
    (Module.finrank ℝ (vectorSpan ℝ (F ∩ subspaceL d e hde)) : ℤ) =
      (Module.finrank ℝ (vectorSpan ℝ F) : ℤ) + (d : ℤ) - (e : ℤ)

/-- Under general position with `d < e`, no vertex of `Q°` lies in `L`: `V(Q°) ∩ L = ∅`. -/
theorem general_position_no_vertex_in_L :
    ∀ {d e : ℕ} (hde : d < e) (v : Fin e → ℝ),
      FaceGeneralPosition hde ({v} : Set (Fin e → ℝ)) →
      v ∉ subspaceL d e hde := by
  intro d e hde v hgp hvL
  have hne : (({v} : Set (Fin e → ℝ)) ∩ subspaceL d e hde).Nonempty := ⟨v, rfl, hvL⟩
  have heq := hgp hne
  have h0 : Module.finrank ℝ (vectorSpan ℝ ({v} : Set (Fin e → ℝ))) = 0 := by
    rw [vectorSpan_singleton, finrank_bot]
  rw [h0] at heq
  omega

/-- Under general position + simpliciality, every vertex minimal face `F_{p_i}`
    (`dim(F_{p_i} ∩ L) = 0`) has `|V(F_{p_i})| = e - d + 1`. -/
theorem general_position_vertex_face_card :
    ∀ {d e r : ℕ} (hde : d < e) (F : Set (Fin e → ℝ)) (V_F : Finset (Fin r)),
      (F ∩ subspaceL d e hde).Nonempty →
      FaceGeneralPosition hde F →
      Module.finrank ℝ (vectorSpan ℝ (F ∩ subspaceL d e hde)) = 0 →
      V_F.card = Module.finrank ℝ (vectorSpan ℝ F) + 1 →
      V_F.card = e - d + 1 := by
  intro d e r hde F V_F hne hgp hdim0 hsimp
  have heq := hgp hne
  rw [hdim0] at heq
  omega

/-- Under general position + simpliciality, every edge minimal face `τ_{ij}`
    (`dim(τ_{ij} ∩ L) = 1`) has `|V(τ_{ij})| = e - d + 2`, and any two distinct vertex faces
    `F_{p_i}, F_{p_j}` contained in `τ_{ij}` differ by a single vertex: `|V(F_{p_j}) \ V(F_{p_i})| = 1`. -/
theorem general_position_edge_face_step :
    ∀ {d e r : ℕ} (hde : d < e) (τ : Set (Fin e → ℝ)) (V_τ V_i V_j : Finset (Fin r)),
      (τ ∩ subspaceL d e hde).Nonempty →
      FaceGeneralPosition hde τ →
      Module.finrank ℝ (vectorSpan ℝ (τ ∩ subspaceL d e hde)) = 1 →
      V_τ.card = Module.finrank ℝ (vectorSpan ℝ τ) + 1 →
      V_i ⊆ V_τ → V_j ⊆ V_τ → V_i ≠ V_j →
      V_i.card = e - d + 1 → V_j.card = e - d + 1 →
      V_τ.card = e - d + 2 ∧ (V_j \ V_i).card = 1 := by
  intro d e r hde τ V_τ V_i V_j hne hgp hdim1 hsimp hVi hVj hne_ij hci hcj
  have heq := hgp hne
  rw [hdim1] at heq
  have hcτ : V_τ.card = e - d + 2 := by omega
  refine ⟨hcτ, ?_⟩
  have hτ_sdiff : (V_τ \ V_i).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hVi
    omega
  have hle : (V_j \ V_i).card ≤ 1 := by
    rw [← hτ_sdiff]
    exact Finset.card_le_card (Finset.sdiff_subset_sdiff hVj (Finset.Subset.refl V_i))
  have hpos : 0 < (V_j \ V_i).card := by
    by_contra h0
    have hcard0 : (V_j \ V_i).card = 0 := by omega
    have hempty : V_j \ V_i = ∅ := Finset.card_eq_zero.mp hcard0
    have hsub : V_j ⊆ V_i := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have heq_ij : V_j = V_i := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hne_ij heq_ij.symm
  omega

/-- Simplicial general-position minimal-face factorization structure for `e > d`,
    with connected 1-skeleton `skeleton` on `V(P°) = Fin m` and zero-column-free `T`. -/
structure SimplicialGeneralPosFact (d e m n r : ℕ) where
  hde : d < e
  hm : 0 < m
  S : Matrix (Fin m) (Fin n) ℝ
  F : NonnegFact S r
  rank_S : S.rank = d + 1
  rank_U : F.U.rank = e + 1
  zero_col_free : ∀ v : Fin r, ∃ i : Fin m, 0 < F.T i v
  faceSet : Fin m → Set (Fin e → ℝ)
  supp : Fin m → Finset (Fin r)
  supp_iff : ∀ i v, v ∈ supp i ↔ 0 < F.T i v
  face_meets_L : ∀ i, (faceSet i ∩ subspaceL d e hde).Nonempty
  face_gp : ∀ i, FaceGeneralPosition hde (faceSet i)
  face_dim_L : ∀ i, Module.finrank ℝ (vectorSpan ℝ (faceSet i ∩ subspaceL d e hde)) = 0
  face_simplicial : ∀ i, (supp i).card = Module.finrank ℝ (vectorSpan ℝ (faceSet i)) + 1
  skeleton : SimpleGraph (Fin m)
  skeleton_conn : skeleton.Connected
  edge_face : ∀ i j, skeleton.Adj i j →
    ∃ (τ : Set (Fin e → ℝ)) (V_τ : Finset (Fin r)),
      (τ ∩ subspaceL d e hde).Nonempty ∧
      FaceGeneralPosition hde τ ∧
      Module.finrank ℝ (vectorSpan ℝ (τ ∩ subspaceL d e hde)) = 1 ∧
      V_τ.card = Module.finrank ℝ (vectorSpan ℝ τ) + 1 ∧
      supp i ⊆ V_τ ∧ supp j ⊆ V_τ ∧ supp i ≠ supp j

/-- Every vertex minimal face in `G` has support cardinality `e - d + 1`. -/
lemma SimplicialGeneralPosFact.supp_card {d e m n r : ℕ}
    (G : SimplicialGeneralPosFact d e m n r) (i : Fin m) :
    (G.supp i).card = e - d + 1 :=
  general_position_vertex_face_card G.hde (G.faceSet i) (G.supp i)
    (G.face_meets_L i) (G.face_gp i) (G.face_dim_L i) (G.face_simplicial i)

/-- Along every edge `i ~ j` of the 1-skeleton of `P°`, `|(supp j) \ (supp i)| = 1`. -/
lemma SimplicialGeneralPosFact.edge_sdiff_card {d e m n r : ℕ}
    (G : SimplicialGeneralPosFact d e m n r) {i j : Fin m} (hadj : G.skeleton.Adj i j) :
    (G.supp j \ G.supp i).card = 1 := by
  obtain ⟨τ, V_τ, hne, hgp, hdim1, hsimp, hVi, hVj, hne_ij⟩ := G.edge_face i j hadj
  exact (general_position_edge_face_step G.hde τ V_τ (G.supp i) (G.supp j)
    hne hgp hdim1 hsimp hVi hVj hne_ij (G.supp_card i) (G.supp_card j)).2

/-- If `z ∈ ker(T)` vanishes on all but at most one vertex of `supp i`, it vanishes on all of `supp i`. -/
lemma SimplicialGeneralPosFact.ker_zero_on_supp_of_except_one {d e m n r : ℕ}
    (G : SimplicialGeneralPosFact d e m n r) {z : Fin r → ℝ}
    (hz : z ∈ LinearMap.ker G.F.T.mulVecLin) (i : Fin m) (u : Fin r)
    (hrest : ∀ v ∈ G.supp i, v ≠ u → z v = 0) :
    ∀ v ∈ G.supp i, z v = 0 := by
  intro v hv
  by_cases hvu : v = u
  · subst hvu
    have hrow : ∑ w : Fin r, G.F.T i w * z w = 0 := by
      have h0 := congr_fun hz i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h0
    have hsum : ∑ w : Fin r, G.F.T i w * z w = G.F.T i v * z v := by
      rw [Finset.sum_eq_single v]
      · intro w _ hwv
        by_cases hws : w ∈ G.supp i
        · rw [hrest w hws hwv, mul_zero]
        · have hT0 : G.F.T i w = 0 := by
            have hle : ¬ (0 < G.F.T i w) := fun h => hws ((G.supp_iff i w).mpr h)
            exact le_antisymm (not_lt.mp hle) (G.F.T_nonneg i w)
          rw [hT0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [hsum] at hrow
    have hpos : 0 < G.F.T i v := (G.supp_iff i v).mp hv
    rcases mul_eq_zero.mp hrow with hT0 | hz0
    · linarith
    · exact hz0
  · exact hrest v hv hvu

/-- Edge propagation: if `z ∈ ker(T)` vanishes on `supp i` and `i ~ j` in `skeleton`,
    then `z` vanishes on `supp j`. -/
lemma SimplicialGeneralPosFact.ker_zero_step {d e m n r : ℕ}
    (G : SimplicialGeneralPosFact d e m n r) {z : Fin r → ℝ}
    (hz : z ∈ LinearMap.ker G.F.T.mulVecLin) {i j : Fin m}
    (hadj : G.skeleton.Adj i j) (hi : ∀ v ∈ G.supp i, z v = 0) :
    ∀ v ∈ G.supp j, z v = 0 := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (G.edge_sdiff_card hadj)
  refine G.ker_zero_on_supp_of_except_one hz j u fun v hv hvu => ?_
  have hvi : v ∈ G.supp i := by
    by_contra hni
    have hmem : v ∈ G.supp j \ G.supp i := Finset.mem_sdiff.mpr ⟨hv, hni⟩
    rw [hu, Finset.mem_singleton] at hmem
    exact hvu hmem
  exact hi v hvi

/-- Walk propagation: if `z ∈ ker(T)` vanishes on `supp i₀`, it vanishes on `supp i` for all `i`. -/
lemma SimplicialGeneralPosFact.ker_zero_of_walk {d e m n r : ℕ}
    (G : SimplicialGeneralPosFact d e m n r) {z : Fin r → ℝ}
    (hz : z ∈ LinearMap.ker G.F.T.mulVecLin) {i₀ i : Fin m}
    (p : G.skeleton.Walk i₀ i) (hi₀ : ∀ v ∈ G.supp i₀, z v = 0) :
    ∀ v ∈ G.supp i, z v = 0 := by
  induction p with
  | nil => exact hi₀
  | @cons a b c hadj _ ih =>
    exact ih (G.ker_zero_step hz hadj hi₀)

/-- Coordinate projection onto any `e - d` vertices of a base face `F_{p₀}` is injective on `ker(T)`,
    yielding `dim(ker(T)) ≤ e - d`. -/
theorem SimplicialGeneralPosFact.finrank_ker_le {d e m n r : ℕ}
    (G : SimplicialGeneralPosFact d e m n r) :
    Module.finrank ℝ (LinearMap.ker G.F.T.mulVecLin) ≤ e - d := by
  let i₀ : Fin m := ⟨0, G.hm⟩
  have hcard : (G.supp i₀).card = e - d + 1 := G.supp_card i₀
  have hne : (G.supp i₀).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hne
  let B₀ : Finset (Fin r) := (G.supp i₀).erase u₀
  have hB₀_card : B₀.card = e - d := by
    rw [Finset.card_erase_of_mem hu₀, hcard]
    omega
  let eB : B₀ ≃ Fin (e - d) := B₀.equivFin.trans (finCongr hB₀_card)
  let proj : LinearMap.ker G.F.T.mulVecLin →ₗ[ℝ] (Fin (e - d) → ℝ) :=
    { toFun := fun z k => z.1 (eB.symm k).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective proj := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨z, hz⟩ hproj
    apply Subtype.ext
    have hB₀_zero : ∀ v ∈ B₀, z v = 0 := fun v hv => by
      have hk := congr_fun hproj (eB ⟨v, hv⟩)
      simpa [proj, eB] using hk
    have hi₀_zero : ∀ v ∈ G.supp i₀, z v = 0 :=
      G.ker_zero_on_supp_of_except_one hz i₀ u₀ fun v hv hvu =>
        hB₀_zero v (Finset.mem_erase.mpr ⟨hvu, hv⟩)
    ext v
    obtain ⟨i, hi⟩ := G.zero_col_free v
    obtain ⟨p⟩ := G.skeleton_conn i₀ i
    exact G.ker_zero_of_walk hz p hi₀_zero v ((G.supp_iff i v).mpr hi)
  calc
    Module.finrank ℝ (LinearMap.ker G.F.T.mulVecLin)
        ≤ Module.finrank ℝ (Fin (e - d) → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = e - d := Module.finrank_fin_fun ℝ

/-- **Theorem 2 Part 2 (General `e > d` Simplicial General Position):**
    Under simpliciality, general position `dim(F ∩ L) = dim(F) + d - e`, connected 1-skeleton
    of `P°`, zero-column-freeness of `T`, `rank(S) = d + 1`, and `rank(U) = e + 1`:
    `dim(ker(T)) = e - d = dim(ker(T) ∩ col(U))`. -/
theorem theorem2_simplicial_general_position :
    ∀ {d e m n r : ℕ} (G : SimplicialGeneralPosFact d e m n r),
      Module.finrank ℝ (LinearMap.ker G.F.T.mulVecLin) = e - d ∧
        e - d = kerInterColDim G.F.T G.F.U := by
  intro d e m n r G
  have hle : Module.finrank ℝ (LinearMap.ker G.F.T.mulVecLin) ≤ e - d := G.finrank_ker_le
  have hkd : kerInterColDim G.F.T G.F.U = e - d := by
    have h := rank_U_eq_rank_S_add_kerInterCol G.F
    rw [G.rank_U, G.rank_S] at h
    have hde := G.hde
    omega
  have hge : kerInterColDim G.F.T G.F.U ≤ Module.finrank ℝ (LinearMap.ker G.F.T.mulVecLin) := by
    rw [← sub_rank_eq_finrank_ker G.F.T]
    exact kerInterCol_le_nullity G.F
  omega

end Theorem2SimplicialGP

/-! ## Section 3: Block-Diagonal Factorization Lemma & Exact `t`-Fold Free Join `P₀^{*t}` -/

section BlockDiagFreeJoin

/-- Block-diagonal repetition of `t` copies of `S₀ : Matrix (Fin m) (Fin n) ℝ`,
    indexed via `finProdFinEquiv.symm`. -/
def blockDiag (t : ℕ) {m n : ℕ} (S₀ : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (t * m)) (Fin (t * n)) ℝ :=
  fun I J =>
    let p := finProdFinEquiv.symm I
    let q := finProdFinEquiv.symm J
    if p.1 = q.1 then S₀ p.2 q.2 else 0

lemma blockDiag_apply (t : ℕ) {m n : ℕ} (S₀ : Matrix (Fin m) (Fin n) ℝ)
    (a b : Fin t) (i : Fin m) (j : Fin n) :
    blockDiag t S₀ (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      if a = b then S₀ i j else 0 := by
  simp [blockDiag]

lemma blockDiag_nonneg (t : ℕ) {m n : ℕ} {S₀ : Matrix (Fin m) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S₀ i j) (I : Fin (t * m)) (J : Fin (t * n)) :
    0 ≤ blockDiag t S₀ I J := by
  dsimp only [blockDiag]
  split_ifs
  · exact hS _ _
  · exact le_refl 0

lemma blockDiag_mul (t : ℕ) {m r n : ℕ}
    (T₀ : Matrix (Fin m) (Fin r) ℝ) (U₀ : Matrix (Fin r) (Fin n) ℝ) :
    blockDiag t T₀ * blockDiag t U₀ = blockDiag t (T₀ * U₀) := by
  ext I J
  rw [← Equiv.apply_symm_apply finProdFinEquiv I, ← Equiv.apply_symm_apply finProdFinEquiv J]
  generalize finProdFinEquiv.symm I = p
  generalize finProdFinEquiv.symm J = q
  rw [Matrix.mul_apply, blockDiag_apply]
  have hs : (∑ K : Fin (t * r),
      blockDiag t T₀ (finProdFinEquiv p) K * blockDiag t U₀ K (finProdFinEquiv q)) =
      ∑ c : Fin t, ∑ l : Fin r,
        blockDiag t T₀ (finProdFinEquiv p) (finProdFinEquiv (c, l)) *
        blockDiag t U₀ (finProdFinEquiv (c, l)) (finProdFinEquiv q) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm
  rw [hs]
  have hcollapse : (∑ c : Fin t, ∑ l : Fin r,
      blockDiag t T₀ (finProdFinEquiv p) (finProdFinEquiv (c, l)) *
      blockDiag t U₀ (finProdFinEquiv (c, l)) (finProdFinEquiv q)) =
      ∑ l : Fin r,
        blockDiag t T₀ (finProdFinEquiv p) (finProdFinEquiv (p.1, l)) *
        blockDiag t U₀ (finProdFinEquiv (p.1, l)) (finProdFinEquiv q) := by
    rw [Finset.sum_eq_single p.1]
    · intro c _ hcp
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [blockDiag_apply, ite_eq_right_iff.mpr (fun h => absurd h.symm hcp), zero_mul]
    · intro h; exact absurd (Finset.mem_univ p.1) h
  rw [hcollapse]
  by_cases hpq : p.1 = q.1
  · rw [ite_eq_left_iff.mpr (fun h => absurd hpq h), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [blockDiag_apply, blockDiag_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h),
      ite_eq_left_iff.mpr (fun h => absurd hpq h)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hpq)]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [blockDiag_apply, blockDiag_apply, ite_eq_left_iff.mpr (fun h => absurd rfl h),
      ite_eq_right_iff.mpr (fun h => absurd h hpq), mul_zero]

/-- Block-diagonal nonnegative factorization of `blockDiag t S₀` from `F₀ : NonnegFact S₀ r₀`. -/
def NonnegFact.blockDiagFact (t : ℕ) {m n r₀ : ℕ} {S₀ : Matrix (Fin m) (Fin n) ℝ}
    (F₀ : NonnegFact S₀ r₀) : NonnegFact (blockDiag t S₀) (t * r₀) where
  T := blockDiag t F₀.T
  U := blockDiag t F₀.U
  T_nonneg := blockDiag_nonneg t F₀.T_nonneg
  U_nonneg := blockDiag_nonneg t F₀.U_nonneg
  mul_eq := by rw [blockDiag_mul, F₀.mul_eq]

/-- `blockDiag t M` acts blockwise on vectors. -/
lemma blockDiag_mulVec (t : ℕ) {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    (v : Fin (t * r) → ℝ) (a : Fin t) (i : Fin m) :
    (blockDiag t M *ᵥ v) (finProdFinEquiv (a, i)) =
      (M *ᵥ (fun l => v (finProdFinEquiv (a, l)))) i := by
  simp only [Matrix.mulVec, dotProduct]
  have hs : (∑ K : Fin (t * r), blockDiag t M (finProdFinEquiv (a, i)) K * v K) =
      ∑ c : Fin t, ∑ l : Fin r,
        blockDiag t M (finProdFinEquiv (a, i)) (finProdFinEquiv (c, l)) * v (finProdFinEquiv (c, l)) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl).symm
  rw [hs, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [blockDiag_apply]; simp
  · intro c _ hca
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [blockDiag_apply]; simp [Ne.symm hca]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Exact `kerInterColDim` of a block-diagonal factorization:
    `kerInterColDim (blockDiag t T₀) (blockDiag t U₀) = t * kerInterColDim T₀ U₀`. -/
theorem kerInterColDim_blockDiag :
    ∀ (t : ℕ) {m n r₀ : ℕ} (T₀ : Matrix (Fin m) (Fin r₀) ℝ) (U₀ : Matrix (Fin r₀) (Fin n) ℝ),
      kerInterColDim (blockDiag t T₀) (blockDiag t U₀) = t * kerInterColDim T₀ U₀ := by
  intro t m n r₀ T₀ U₀
  unfold kerInterColDim
  let e : ↥((LinearMap.ker (blockDiag t T₀).mulVecLin) ⊓ (LinearMap.range (blockDiag t U₀).mulVecLin)) ≃ₗ[ℝ]
      (Fin t → ↥((LinearMap.ker T₀.mulVecLin) ⊓ (LinearMap.range U₀.mulVecLin))) :=
    { toFun := fun ⟨v, hvK, hvR⟩ a =>
        ⟨fun l => v (finProdFinEquiv (a, l)),
          by
            change T₀.mulVecLin (fun l => v (finProdFinEquiv (a, l))) = 0
            ext i
            have h0 := congr_fun hvK (finProdFinEquiv (a, i))
            simpa [Matrix.mulVecLin_apply, blockDiag_mulVec] using h0,
          by
            rcases hvR with ⟨w, hw⟩
            refine ⟨fun j => w (finProdFinEquiv (a, j)), ?_⟩
            ext l
            have h0 := congr_fun hw (finProdFinEquiv (a, l))
            simpa [Matrix.mulVecLin_apply, blockDiag_mulVec] using h0⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f =>
        ⟨fun K => let p := finProdFinEquiv.symm K; (f p.1).1 p.2,
          by
            change (blockDiag t T₀).mulVecLin
              (fun K => let p := finProdFinEquiv.symm K; (f p.1).1 p.2) = 0
            ext I
            set p := finProdFinEquiv.symm I
            have hI : I = finProdFinEquiv p := (Equiv.apply_symm_apply _ _).symm
            rw [hI]
            change (blockDiag t T₀ *ᵥ (fun K => let q := finProdFinEquiv.symm K; (f q.1).1 q.2))
              (finProdFinEquiv (p.1, p.2)) = 0
            rw [blockDiag_mulVec]
            have hblock : (fun l : Fin r₀ => (f (finProdFinEquiv.symm (finProdFinEquiv (p.1, l))).1).1
                (finProdFinEquiv.symm (finProdFinEquiv (p.1, l))).2) = (f p.1).1 := by
              ext l; simp
            rw [hblock]
            exact congr_fun (f p.1).2.1 p.2,
          by
            have hex : ∀ a : Fin t, ∃ w : Fin n → ℝ, U₀.mulVecLin w = (f a).1 := fun a => (f a).2.2
            choose w hw using hex
            refine ⟨fun J => let q := finProdFinEquiv.symm J; w q.1 q.2, ?_⟩
            ext K
            set p := finProdFinEquiv.symm K
            have hK : K = finProdFinEquiv p := (Equiv.apply_symm_apply _ _).symm
            rw [hK]
            change (blockDiag t U₀ *ᵥ (fun J => let q := finProdFinEquiv.symm J; w q.1 q.2))
              (finProdFinEquiv (p.1, p.2)) = (f p.1).1 p.2
            rw [blockDiag_mulVec]
            have hblock : (fun j : Fin n => w (finProdFinEquiv.symm (finProdFinEquiv (p.1, j))).1
                (finProdFinEquiv.symm (finProdFinEquiv (p.1, j))).2) = w p.1 := by
              ext j; simp
            rw [hblock]
            simpa using congr_fun (hw p.1) p.2⟩
      left_inv := fun ⟨v, _, _⟩ => by
        apply Subtype.ext; ext K
        change v (finProdFinEquiv (finProdFinEquiv.symm K)) = v K
        rw [Equiv.apply_symm_apply]
      right_inv := fun f => by
        ext a l; simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **Block-Diagonal Factorization Decomposition Lemma:**
    Every size-`r` nonnegative factorization `F` of `blockDiag t S₀` decomposes (after
    eliminating zero rows of `U`) into `t` independent nonnegative factorizations `F_a` of `S₀`
    of sizes `r_a` with `∑ a, r_a a ≤ r` and `∑ a, (r_a a - (F_a a).T.rank) ≤ r - F.T.rank`. -/
theorem blockDiag_factorization_decompose :
    ∀ {t m n r : ℕ} (_ht : 1 ≤ t) (S₀ : Matrix (Fin m) (Fin n) ℝ)
      (F : NonnegFact (blockDiag t S₀) r),
      ∃ (r_a : Fin t → ℕ) (F_a : ∀ a : Fin t, NonnegFact S₀ (r_a a)),
        (∑ a : Fin t, r_a a) ≤ r ∧
        (∑ a : Fin t, (r_a a - (F_a a).T.rank)) ≤ r - F.T.rank := by
  intro t m n r _ht S₀ F
  classical
  obtain ⟨r₁, F₁, hr₁, hnull₁, _, hposU⟩ := F.eliminateZeroRows
  let J_wit : Fin r₁ → Fin (t * n) := fun l => Classical.choose (hposU l)
  have hJ_pos : ∀ l : Fin r₁, 0 < F₁.U l (J_wit l) := fun l => Classical.choose_spec (hposU l)
  let blk : Fin r₁ → Fin t := fun l => (finProdFinEquiv.symm (J_wit l)).1
  have hT_off : ∀ (l : Fin r₁) (b : Fin t) (i : Fin m), b ≠ blk l →
      F₁.T (finProdFinEquiv (b, i)) l = 0 := by
    intro l b i hne
    have hmul := congr_fun (congr_fun F₁.mul_eq (finProdFinEquiv (b, i))) (J_wit l)
    have h0 : blockDiag t S₀ (finProdFinEquiv (b, i)) (J_wit l) = 0 := by
      dsimp only [blockDiag]
      simp only [Equiv.symm_apply_apply]
      exact ite_eq_right_iff.mpr fun h => absurd h hne
    rw [h0, Matrix.mul_apply] at hmul
    have hterm_le : F₁.T (finProdFinEquiv (b, i)) l * F₁.U l (J_wit l) ≤
        ∑ k : Fin r₁, F₁.T (finProdFinEquiv (b, i)) k * F₁.U k (J_wit l) :=
      Finset.single_le_sum (fun k _ => mul_nonneg (F₁.T_nonneg _ k) (F₁.U_nonneg k _))
        (Finset.mem_univ l)
    have hterm_ge : 0 ≤ F₁.T (finProdFinEquiv (b, i)) l * F₁.U l (J_wit l) :=
      mul_nonneg (F₁.T_nonneg _ l) (F₁.U_nonneg l _)
    have hprod0 : F₁.T (finProdFinEquiv (b, i)) l * F₁.U l (J_wit l) = 0 := by linarith
    exact (mul_eq_zero.mp hprod0).resolve_right (ne_of_gt (hJ_pos l))
  let I : Fin t → Finset (Fin r₁) := fun a => Finset.univ.filter (fun l : Fin r₁ => blk l = a)
  let r_a : Fin t → ℕ := fun a => (I a).card
  let F_a : ∀ a : Fin t, NonnegFact S₀ (r_a a) := fun a =>
    { T := fun i k => F₁.T (finProdFinEquiv (a, i)) ((I a).equivFin.symm k).1
      U := fun k j => F₁.U ((I a).equivFin.symm k).1 (finProdFinEquiv (a, j))
      T_nonneg := fun i k => F₁.T_nonneg _ _
      U_nonneg := fun k j => F₁.U_nonneg _ _
      mul_eq := by
        ext i j
        have hmul := congr_fun (congr_fun F₁.mul_eq (finProdFinEquiv (a, i))) (finProdFinEquiv (a, j))
        rw [blockDiag_apply] at hmul
        simp only [↓reduceIte] at hmul
        rw [← hmul]
        change (∑ k : Fin (r_a a),
            F₁.T (finProdFinEquiv (a, i)) ((I a).equivFin.symm k).1 *
            F₁.U ((I a).equivFin.symm k).1 (finProdFinEquiv (a, j))) =
            ∑ l : Fin r₁, F₁.T (finProdFinEquiv (a, i)) l * F₁.U l (finProdFinEquiv (a, j))
        let e := (I a).equivFin
        have h1 : (∑ k : Fin (r_a a),
            F₁.T (finProdFinEquiv (a, i)) (e.symm k).1 *
            F₁.U (e.symm k).1 (finProdFinEquiv (a, j))) =
            ∑ l ∈ I a, F₁.T (finProdFinEquiv (a, i)) l * F₁.U l (finProdFinEquiv (a, j)) := by
          refine Finset.sum_bij (fun k _ => (e.symm k).1)
            (fun k _ => (e.symm k).2)
            (fun k₁ _ k₂ _ h => e.symm.injective (Subtype.ext h))
            (fun l hl => ⟨e ⟨l, hl⟩, Finset.mem_univ _, by simp⟩)
            (fun _ _ => rfl)
        rw [h1]
        refine Finset.sum_subset (Finset.subset_univ (I a)) ?_
        intro l _ hl
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        rw [hT_off l a i (Ne.symm hl), zero_mul] }
  refine ⟨r_a, F_a, ?_, ?_⟩
  · have hsum : ∑ a : Fin t, r_a a = r₁ := by
      have h := Finset.card_eq_sum_card_fiberwise (f := blk) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa [r_a, I] using h.symm
    omega
  · have hker_le : ∑ a : Fin t, Module.finrank ℝ (LinearMap.ker (F_a a).T.mulVecLin) ≤
        Module.finrank ℝ (LinearMap.ker F₁.T.mulVecLin) := by
      let evalBlk : (∀ a : Fin t, LinearMap.ker (F_a a).T.mulVecLin) → Fin t → Fin r₁ → ℝ :=
        fun v a l => if h : l ∈ I a then (v a).1 ((I a).equivFin ⟨l, h⟩) else 0
      have heval_sum : ∀ (v : ∀ a : Fin t, LinearMap.ker (F_a a).T.mulVecLin) (a : Fin t)
          (l : Fin r₁) (hl : l ∈ I a),
          (∑ b : Fin t, evalBlk v b l) = (v a).1 ((I a).equivFin ⟨l, hl⟩) := by
        intro v a l hl
        have hblk_eq : blk l = a := (Finset.mem_filter.mp hl).2
        rw [Finset.sum_eq_single a]
        · simp only [evalBlk, hl, ↓reduceDIte]
        · intro b _ hba
          have hnot : l ∉ I b := by
            intro hb
            exact hba ((Finset.mem_filter.mp hb).2.symm.trans hblk_eq)
          simp only [evalBlk, hnot, ↓reduceDIte]
        · intro h; exact absurd (Finset.mem_univ a) h
      let Φ : (∀ a : Fin t, LinearMap.ker (F_a a).T.mulVecLin) →ₗ[ℝ]
          LinearMap.ker F₁.T.mulVecLin :=
        { toFun := fun v =>
            ⟨fun l => ∑ b : Fin t, evalBlk v b l, by
              rw [LinearMap.mem_ker]
              ext Row
              set p := finProdFinEquiv.symm Row
              have hRow : Row = finProdFinEquiv p := (Equiv.apply_symm_apply _ _).symm
              rw [hRow]
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
              have hsub : (∑ l : Fin r₁, F₁.T (finProdFinEquiv p) l * (∑ b : Fin t, evalBlk v b l)) =
                  ∑ l ∈ I p.1, F₁.T (finProdFinEquiv p) l * (∑ b : Fin t, evalBlk v b l) := by
                symm
                refine Finset.sum_subset (Finset.subset_univ (I p.1)) ?_
                intro l _ hl
                simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hl
                rw [hT_off l p.1 p.2 (Ne.symm hl), zero_mul]
              rw [hsub]
              let e := (I p.1).equivFin
              have hbij : (∑ l ∈ I p.1, F₁.T (finProdFinEquiv p) l * (∑ b : Fin t, evalBlk v b l)) =
                  ∑ k : Fin (r_a p.1), (F_a p.1).T p.2 k * (v p.1).1 k := by
                symm
                refine Finset.sum_bij (fun k _ => (e.symm k).1)
                  (fun k _ => (e.symm k).2)
                  (fun k₁ _ k₂ _ h => e.symm.injective (Subtype.ext h))
                  (fun l hl => ⟨e ⟨l, hl⟩, Finset.mem_univ _, by simp⟩)
                  (fun k _ => by
                    rw [heval_sum v p.1 (e.symm k).1 (e.symm k).2]
                    change F₁.T (finProdFinEquiv (p.1, p.2)) (e.symm k).1 * (v p.1).1 k =
                      F₁.T (finProdFinEquiv p) (e.symm k).1 * (v p.1).1 (e (e.symm k))
                    simp [e])
              rw [hbij]
              have h0 := congr_fun (v p.1).2 p.2
              exact h0⟩
          map_add' := fun u v => by
            apply Subtype.ext; ext l
            simp only [Pi.add_apply, Submodule.coe_add, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            dsimp only [evalBlk]; split_ifs <;> simp
          map_smul' := fun c v => by
            apply Subtype.ext; ext l
            simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply, smul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            dsimp only [evalBlk]; split_ifs <;> simp }
      have hΦ_inj : Function.Injective Φ := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        ext a k
        let l := ((I a).equivFin.symm k).1
        have hl : l ∈ I a := ((I a).equivFin.symm k).2
        have hl0 := congr_fun (congr_arg Subtype.val hv) l
        change (∑ b : Fin t, evalBlk v b l) = 0 at hl0
        rw [heval_sum v a l hl] at hl0
        simpa [l] using hl0
      calc
        ∑ a : Fin t, Module.finrank ℝ (LinearMap.ker (F_a a).T.mulVecLin)
            = Module.finrank ℝ (∀ a : Fin t, LinearMap.ker (F_a a).T.mulVecLin) :=
              (Module.finrank_pi_fintype ℝ).symm
        _ ≤ Module.finrank ℝ (LinearMap.ker F₁.T.mulVecLin) :=
              LinearMap.finrank_le_finrank_of_injective hΦ_inj
    have hrew : (∑ a : Fin t, (r_a a - (F_a a).T.rank)) =
        ∑ a : Fin t, Module.finrank ℝ (LinearMap.ker (F_a a).T.mulVecLin) :=
      Finset.sum_congr rfl fun a _ => sub_rank_eq_finrank_ker (F_a a).T
    rw [hrew]
    rw [sub_rank_eq_finrank_ker F₁.T] at hnull₁
    omega

/-! ### Exact `t`-Fold Free Join `P₀^{*t}` -/

/-- Coordinate equivalence for the `t`-fold free join in `ℝ^{t(d₀+1)-1}`:
    `x^{(0)}, ..., x^{(t-1)} ∈ ℝ^{d₀}` together with simplex weights `λ_1, ..., λ_{t-1}`
    (where `λ_0 = 1 - ∑_{c} λ_{c+1}`). -/
def joinIdx (t d₀ : ℕ) (ht : 1 ≤ t) :
    Fin (t * (d₀ + 1) - 1) ≃ (Fin t × Fin d₀) ⊕ Fin (t - 1) :=
  (finCongr (by
    have hmul : t * (d₀ + 1) = t * d₀ + t := by ring
    omega : t * (d₀ + 1) - 1 = t * d₀ + (t - 1))).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))

/-- The `a`-th coordinate block `x^{(a)} ∈ ℝ^{d₀}` of `z ∈ ℝ^{t(d₀+1)-1}`. -/
def joinXPart (t d₀ : ℕ) (ht : 1 ≤ t) (z : Fin (t * (d₀ + 1) - 1) → ℝ)
    (a : Fin t) (q : Fin d₀) : ℝ :=
  z ((joinIdx t d₀ ht).symm (Sum.inl (a, q)))

/-- The `a`-th simplex weight `λ_a` of `z ∈ ℝ^{t(d₀+1)-1}`, with `λ_0 = 1 - ∑_{c} λ_{c+1}`. -/
def joinLamPart (t d₀ : ℕ) (ht : 1 ≤ t) (z : Fin (t * (d₀ + 1) - 1) → ℝ) (a : Fin t) : ℝ :=
  if h : a.1 = 0 then
    1 - ∑ c : Fin (t - 1), z ((joinIdx t d₀ ht).symm (Sum.inr c))
  else
    z ((joinIdx t d₀ ht).symm (Sum.inr ⟨a.1 - 1, by omega⟩))

lemma sum_joinLamPart (t d₀ : ℕ) (ht : 1 ≤ t) (z : Fin (t * (d₀ + 1) - 1) → ℝ) :
    ∑ a : Fin t, joinLamPart t d₀ ht z a = 1 := by
  let a₀ : Fin t := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
  have h0 : joinLamPart t d₀ ht z a₀ =
      1 - ∑ c : Fin (t - 1), z ((joinIdx t d₀ ht).symm (Sum.inr c)) := by
    simp [joinLamPart, a₀]
  have hrest : (∑ a ∈ Finset.univ.erase a₀, joinLamPart t d₀ ht z a) =
      ∑ c : Fin (t - 1), z ((joinIdx t d₀ ht).symm (Sum.inr c)) := by
    symm
    refine Finset.sum_bij (fun c _ => (⟨c.1 + 1, by omega⟩ : Fin t))
      (fun c _ => Finset.mem_erase.mpr ⟨fun h => by
        have := congr_arg Fin.val h; dsimp [a₀] at this; omega, Finset.mem_univ _⟩)
      (fun c₁ _ c₂ _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
      (fun a ha => by
        have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
        have ha0 : a.1 ≠ 0 := fun h => hne (Fin.ext h)
        refine ⟨⟨a.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp; omega)
      (fun c _ => by
        have hne : (⟨c.1 + 1, by omega⟩ : Fin t).1 ≠ 0 := by dsimp; omega
        simp only [joinLamPart, hne, ↓reduceDIte]
        congr 2)
  rw [h0, hrest]
  ring

/-- Facet matrix `A` of the `t`-fold free join `P₀^{*t}`:
    for `(a, i)`, represents `⟨a_i, x^{(a)}⟩ ≤ λ_a`. -/
def freeJoinA (t : ℕ) (ht : 1 ≤ t) {d₀ m₀ : ℕ} (A₀ : Fin m₀ → Fin d₀ → ℝ) :
    Fin (t * m₀) → Fin (t * (d₀ + 1) - 1) → ℝ :=
  fun I coord =>
    let (a, i) := finProdFinEquiv.symm I
    match joinIdx t d₀ ht coord with
    | Sum.inl (a', q) => if a' = a then A₀ i q else 0
    | Sum.inr c =>
        if a.1 = 0 then 1
        else if a.1 = c.1 + 1 then -1 else 0

/-- Facet RHS `b` of the `t`-fold free join `P₀^{*t}`: `1` on block `0`, `0` on blocks `a ≥ 1`. -/
def freeJoinB (t : ℕ) {m₀ : ℕ} : Fin (t * m₀) → ℝ :=
  fun I => if (finProdFinEquiv.symm I).1.1 = 0 then 1 else 0

/-- Vertices of the `t`-fold free join `P₀^{*t}`:
    `(b, j)` places `v_j` in block `b` with simplex weight `e_b`. -/
def freeJoinVert (t : ℕ) (ht : 1 ≤ t) {d₀ n₀ : ℕ} (vert₀ : Fin n₀ → Fin d₀ → ℝ) :
    Fin (t * n₀) → Fin (t * (d₀ + 1) - 1) → ℝ :=
  fun J coord =>
    let (b, j) := finProdFinEquiv.symm J
    match joinIdx t d₀ ht coord with
    | Sum.inl (a, q) => if a = b then vert₀ j q else 0
    | Sum.inr c => if b.1 = c.1 + 1 then 1 else 0

lemma freeJoin_slack_eval (t : ℕ) (ht : 1 ≤ t) {d₀ m₀ : ℕ} (A₀ : Fin m₀ → Fin d₀ → ℝ)
    (z : Fin (t * (d₀ + 1) - 1) → ℝ) (a : Fin t) (i : Fin m₀) :
    freeJoinB t (finProdFinEquiv (a, i)) -
        ∑ coord, freeJoinA t ht A₀ (finProdFinEquiv (a, i)) coord * z coord =
      joinLamPart t d₀ ht z a - ∑ q : Fin d₀, A₀ i q * joinXPart t d₀ ht z a q := by
  have hs : (∑ coord : Fin (t * (d₀ + 1) - 1),
      freeJoinA t ht A₀ (finProdFinEquiv (a, i)) coord * z coord) =
      (∑ s : (Fin t × Fin d₀) ⊕ Fin (t - 1),
        freeJoinA t ht A₀ (finProdFinEquiv (a, i)) ((joinIdx t d₀ ht).symm s) *
          z ((joinIdx t d₀ ht).symm s)) :=
    (Fintype.sum_equiv (joinIdx t d₀ ht).symm _ _ fun _ => rfl).symm
  rw [hs, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hleft : (∑ a' : Fin t, ∑ q : Fin d₀,
      freeJoinA t ht A₀ (finProdFinEquiv (a, i)) ((joinIdx t d₀ ht).symm (Sum.inl (a', q))) *
        z ((joinIdx t d₀ ht).symm (Sum.inl (a', q)))) =
      ∑ q : Fin d₀, A₀ i q * joinXPart t d₀ ht z a q := by
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun q _ => ?_
      simp [freeJoinA, joinXPart]
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [freeJoinA, ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hleft]
  by_cases ha0 : a.1 = 0
  · have hb : freeJoinB t (finProdFinEquiv (a, i)) = 1 := by simp [freeJoinB, ha0]
    have hright : (∑ c : Fin (t - 1),
        freeJoinA t ht A₀ (finProdFinEquiv (a, i)) ((joinIdx t d₀ ht).symm (Sum.inr c)) *
          z ((joinIdx t d₀ ht).symm (Sum.inr c))) =
        ∑ c : Fin (t - 1), z ((joinIdx t d₀ ht).symm (Sum.inr c)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [freeJoinA, ha0]
    rw [hb, hright]
    simp only [joinLamPart, ha0, ↓reduceDIte]
    ring
  · have hb : freeJoinB t (finProdFinEquiv (a, i)) = 0 := by simp [freeJoinB, ha0]
    let c₀ : Fin (t - 1) := ⟨a.1 - 1, by omega⟩
    have hright : (∑ c : Fin (t - 1),
        freeJoinA t ht A₀ (finProdFinEquiv (a, i)) ((joinIdx t d₀ ht).symm (Sum.inr c)) *
          z ((joinIdx t d₀ ht).symm (Sum.inr c))) =
        -z ((joinIdx t d₀ ht).symm (Sum.inr c₀)) := by
      rw [Finset.sum_eq_single c₀]
      · have hca : a.1 = c₀.1 + 1 := by dsimp [c₀]; omega
        simp [freeJoinA, hca]
      · intro c _ hc
        have hne : a.1 ≠ c.1 + 1 := fun h => hc (Fin.ext (by dsimp [c₀]; omega))
        simp [freeJoinA, ha0, hne]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    rw [hb, hright]
    simp only [joinLamPart, ha0, ↓reduceDIte]
    change 0 - ((∑ q : Fin d₀, A₀ i q * joinXPart t d₀ ht z a q) + -z ((joinIdx t d₀ ht).symm (Sum.inr c₀))) =
      z ((joinIdx t d₀ ht).symm (Sum.inr c₀)) - ∑ q : Fin d₀, A₀ i q * joinXPart t d₀ ht z a q
    ring

lemma freeJoin_x_vert (t : ℕ) (ht : 1 ≤ t) {d₀ n₀ : ℕ} (vert₀ : Fin n₀ → Fin d₀ → ℝ)
    (a b : Fin t) (j : Fin n₀) (q : Fin d₀) :
    joinXPart t d₀ ht (freeJoinVert t ht vert₀ (finProdFinEquiv (b, j))) a q =
      if a = b then vert₀ j q else 0 := by
  simp [joinXPart, freeJoinVert]

lemma freeJoin_lam_vert (t : ℕ) (ht : 1 ≤ t) {d₀ n₀ : ℕ} (vert₀ : Fin n₀ → Fin d₀ → ℝ)
    (a b : Fin t) (j : Fin n₀) :
    joinLamPart t d₀ ht (freeJoinVert t ht vert₀ (finProdFinEquiv (b, j))) a =
      if a = b then 1 else 0 := by
  by_cases ha0 : a.1 = 0
  · simp only [joinLamPart, ha0, ↓reduceDIte]
    by_cases hb0 : b.1 = 0
    · have hab : a = b := Fin.ext (ha0.trans hb0.symm)
      rw [ite_eq_left_iff.mpr (fun h => absurd hab h)]
      have hsum0 : (∑ c : Fin (t - 1),
          freeJoinVert t ht vert₀ (finProdFinEquiv (b, j)) ((joinIdx t d₀ ht).symm (Sum.inr c))) = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        have hne : b.1 ≠ c.1 + 1 := by omega
        simp [freeJoinVert, hne]
      rw [hsum0, sub_zero]
    · have hab : a ≠ b := fun h => hb0 (h ▸ ha0)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
      let c₀ : Fin (t - 1) := ⟨b.1 - 1, by omega⟩
      have hsum1 : (∑ c : Fin (t - 1),
          freeJoinVert t ht vert₀ (finProdFinEquiv (b, j)) ((joinIdx t d₀ ht).symm (Sum.inr c))) = 1 := by
        rw [Finset.sum_eq_single c₀]
        · have hcb : b.1 = c₀.1 + 1 := by dsimp [c₀]; omega
          simp [freeJoinVert, hcb]
        · intro c _ hc
          have hne : b.1 ≠ c.1 + 1 := fun h => hc (Fin.ext (by dsimp [c₀]; omega))
          simp [freeJoinVert, hne]
        · intro h; exact absurd (Finset.mem_univ c₀) h
      rw [hsum1, sub_self]
  · simp only [joinLamPart, ha0, ↓reduceDIte]
    simp only [freeJoinVert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    by_cases hab : a = b
    · subst hab
      have heq : a.1 = a.1 - 1 + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd heq h), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    · have hne : b.1 ≠ a.1 - 1 + 1 := fun h => hab (Fin.ext (by omega))
      simp only [hab, hne, ↓reduceIte]

/-- Exact `t`-fold free join polytope `P₀^{*t} ⊆ ℝ^{t(d₀+1)-1}` for `t ≥ 1`,
    with `t * m₀` facets and `t * n₀` vertices. -/
def freeJoinPolytope (t : ℕ) (ht : 1 ≤ t) {d₀ m₀ n₀ : ℕ}
    (P₀ : PolytopeRep d₀ m₀ n₀) (hb1 : ∀ i, P₀.b i = 1)
    (h0int : ∀ i, ∑ j, P₀.A i j * 0 < P₀.b i)
    (h0conv : ∃ μ : Fin m₀ → ℝ, (∀ i, 0 < μ i) ∧ (∑ i, μ i = 1) ∧
      ∀ j, ∑ i, μ i * P₀.A i j = 0) :
    PolytopeRep (t * (d₀ + 1) - 1) (t * m₀) (t * n₀) where
  A := freeJoinA t ht P₀.A
  b := freeJoinB t
  vert := freeJoinVert t ht P₀.vert
  nonempty_V := Nat.mul_pos (by omega) P₀.nonempty_V
  hset := by
    apply Set.Subset.antisymm
    · intro z hz
      have hz_ineq : ∀ (a : Fin t) (i : Fin m₀),
          ∑ q : Fin d₀, P₀.A i q * joinXPart t d₀ ht z a q ≤ joinLamPart t d₀ ht z a := by
        intro a i
        have hI := hz (finProdFinEquiv (a, i))
        have hev := freeJoin_slack_eval t ht P₀.A z a i
        linarith
      obtain ⟨μ, hμ_pos, hμ_sum, hμ_A⟩ := h0conv
      have hlam_nonneg : ∀ a : Fin t, 0 ≤ joinLamPart t d₀ ht z a := by
        intro a
        have hsum_le : ∑ i : Fin m₀, μ i * (∑ q : Fin d₀, P₀.A i q * joinXPart t d₀ ht z a q) ≤
            ∑ i : Fin m₀, μ i * joinLamPart t d₀ ht z a :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz_ineq a i) (le_of_lt (hμ_pos i))
        have hlhs : ∑ i : Fin m₀, μ i * (∑ q : Fin d₀, P₀.A i q * joinXPart t d₀ ht z a q) = 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun q _ => ?_
          have hq : (∑ i : Fin m₀, μ i * (P₀.A i q * joinXPart t d₀ ht z a q)) =
              (∑ i : Fin m₀, μ i * P₀.A i q) * joinXPart t d₀ ht z a q := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hq, hμ_A q, zero_mul]
        have hrhs : ∑ i : Fin m₀, μ i * joinLamPart t d₀ ht z a = joinLamPart t d₀ ht z a := by
          rw [← Finset.sum_mul, hμ_sum, one_mul]
        linarith
      have hzero_x : ∀ a : Fin t, joinLamPart t d₀ ht z a = 0 →
          ∀ q : Fin d₀, joinXPart t d₀ ht z a q = 0 := by
        intro a hlam0
        have hall_le : ∀ i : Fin m₀, ∑ q : Fin d₀, P₀.A i q * joinXPart t d₀ ht z a q ≤ 0 :=
          fun i => hlam0 ▸ hz_ineq a i
        have hsum0 : ∑ i : Fin m₀, μ i * (-(∑ q : Fin d₀, P₀.A i q * joinXPart t d₀ ht z a q)) = 0 := by
          simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
          have h0 : ∑ q : Fin d₀, ∑ i : Fin m₀, μ i * (P₀.A i q * joinXPart t d₀ ht z a q) = 0 := by
            refine Finset.sum_eq_zero fun q _ => ?_
            have hq : (∑ i : Fin m₀, μ i * (P₀.A i q * joinXPart t d₀ ht z a q)) =
                (∑ i : Fin m₀, μ i * P₀.A i q) * joinXPart t d₀ ht z a q := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [hq, hμ_A q, zero_mul]
          linarith
        have hall_eq : ∀ i : Fin m₀, ∑ q : Fin d₀, P₀.A i q * joinXPart t d₀ ht z a q = 0 := by
          intro i
          have hterm_le : μ i * (-(∑ q : Fin d₀, P₀.A i q * joinXPart t d₀ ht z a q)) ≤ 0 := by
            rw [← hsum0]
            exact Finset.single_le_sum (fun i' _ => mul_nonneg (le_of_lt (hμ_pos i'))
              (neg_nonneg.mpr (hall_le i'))) (Finset.mem_univ i)
          have hterm_ge : 0 ≤ μ i * (-(∑ q : Fin d₀, P₀.A i q * joinXPart t d₀ ht z a q)) :=
            mul_nonneg (le_of_lt (hμ_pos i)) (neg_nonneg.mpr (hall_le i))
          have hprod0 : μ i * (-(∑ q : Fin d₀, P₀.A i q * joinXPart t d₀ ht z a q)) = 0 := by linarith
          have hneg0 : -(∑ q : Fin d₀, P₀.A i q * joinXPart t d₀ ht z a q) = 0 :=
            (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt (hμ_pos i))
          linarith
        have hx0 := polytope_ker_A_eq_zero P₀ ⟨0, h0int⟩ (joinXPart t d₀ ht z a) hall_eq
        intro q
        exact congr_fun hx0 q
      have hex_w : ∀ a : Fin t, ∃ w : Fin n₀ → ℝ,
          (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
          ∀ q : Fin d₀, joinXPart t d₀ ht z a q =
            joinLamPart t d₀ ht z a * ∑ j : Fin n₀, w j * P₀.vert j q := by
        intro a
        rcases lt_or_eq_of_le (hlam_nonneg a) with hpos | hzero
        · let y : Fin d₀ → ℝ := fun q => (joinLamPart t d₀ ht z a)⁻¹ * joinXPart t d₀ ht z a q
          have hy : y ∈ P₀.polySet := by
            intro i
            rw [hb1 i]
            have h1 : ∑ q : Fin d₀, P₀.A i q * y q =
                (joinLamPart t d₀ ht z a)⁻¹ * ∑ q : Fin d₀, P₀.A i q * joinXPart t d₀ ht z a q := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by dsimp [y]; ring
            rw [h1]
            have h2 := mul_le_mul_of_nonneg_left (hz_ineq a i) (inv_nonneg.mpr (le_of_lt hpos))
            rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at h2
          obtain ⟨w, hw0, hw1, hwy⟩ := (mem_polySet_iff_convexComb P₀ y).mp hy
          refine ⟨w, hw0, hw1, fun q => ?_⟩
          have hq := hwy q
          dsimp only [y] at hq
          calc
            joinXPart t d₀ ht z a q
                = joinLamPart t d₀ ht z a * ((joinLamPart t d₀ ht z a)⁻¹ * joinXPart t d₀ ht z a q) := by
                  field_simp [ne_of_gt hpos]
            _ = joinLamPart t d₀ ht z a * ∑ j : Fin n₀, w j * P₀.vert j q := by rw [hq]
        · let j₀ : Fin n₀ := ⟨0, P₀.nonempty_V⟩
          refine ⟨Pi.single j₀ 1, fun j => by
            by_cases hj : j = j₀ <;> simp [hj], by simp, fun q => ?_⟩
          rw [← hzero, zero_mul, hzero_x a hzero.symm q]
      choose w hw0 hw1 hwx using hex_w
      let W : Fin (t * n₀) → ℝ := fun J =>
        let (b, j) := finProdFinEquiv.symm J
        joinLamPart t d₀ ht z b * w b j
      have hW0 : ∀ J, 0 ≤ W J := fun J => mul_nonneg (hlam_nonneg _) (hw0 _ _)
      have hW_eval : ∀ p : Fin t × Fin n₀, W (finProdFinEquiv p) = joinLamPart t d₀ ht z p.1 * w p.1 p.2 := by
        intro p; dsimp only [W]; rw [Equiv.symm_apply_apply]
      have hW1 : ∑ J : Fin (t * n₀), W J = 1 := by
        have hs : ∑ J : Fin (t * n₀), W J = ∑ b : Fin t, ∑ j : Fin n₀, joinLamPart t d₀ ht z b * w b j := by
          rw [← Fintype.sum_prod_type']
          exact (Fintype.sum_equiv finProdFinEquiv _ _ fun p => (hW_eval p).symm).symm
        rw [hs]
        simp_rw [← Finset.mul_sum, hw1, mul_one]
        exact sum_joinLamPart t d₀ ht z
      rw [convexHull_range_eq_exists_affineCombination]
      refine ⟨Finset.univ, W, fun J _ => hW0 J, hW1, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination Finset.univ _ W hW1]
      ext coord
      rw [← Equiv.symm_apply_apply (joinIdx t d₀ ht) coord]
      generalize joinIdx t d₀ ht coord = s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hs : (∑ J : Fin (t * n₀), W J * freeJoinVert t ht P₀.vert J ((joinIdx t d₀ ht).symm s)) =
          ∑ b : Fin t, ∑ j : Fin n₀,
            (joinLamPart t d₀ ht z b * w b j) *
              freeJoinVert t ht P₀.vert (finProdFinEquiv (b, j)) ((joinIdx t d₀ ht).symm s) := by
        rw [← Fintype.sum_prod_type']
        exact (Fintype.sum_equiv finProdFinEquiv _ _ fun p => by rw [hW_eval p]).symm
      rw [hs]
      rcases s with ⟨a, q⟩ | c
      · rw [Finset.sum_eq_single a]
        · have hterm : (∑ j : Fin n₀,
              (joinLamPart t d₀ ht z a * w a j) *
                freeJoinVert t ht P₀.vert (finProdFinEquiv (a, j)) ((joinIdx t d₀ ht).symm (Sum.inl (a, q)))) =
              joinLamPart t d₀ ht z a * ∑ j : Fin n₀, w a j * P₀.vert j q := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [freeJoinVert, Equiv.symm_apply_apply, Equiv.apply_symm_apply, ↓reduceIte]
            ring
          rw [hterm, ← hwx a q]; rfl
        · intro b _ hba
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [freeJoinVert, Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      · let b₀ : Fin t := ⟨c.1 + 1, by omega⟩
        rw [Finset.sum_eq_single b₀]
        · have hterm : (∑ j : Fin n₀,
              (joinLamPart t d₀ ht z b₀ * w b₀ j) *
                freeJoinVert t ht P₀.vert (finProdFinEquiv (b₀, j)) ((joinIdx t d₀ ht).symm (Sum.inr c))) =
              joinLamPart t d₀ ht z b₀ := by
            have h1 : ∀ j : Fin n₀,
                freeJoinVert t ht P₀.vert (finProdFinEquiv (b₀, j)) ((joinIdx t d₀ ht).symm (Sum.inr c)) = 1 :=
              fun j => by simp [freeJoinVert, b₀]
            simp_rw [h1, mul_one, ← Finset.mul_sum, hw1, mul_one]
          rw [hterm]
          have hb0_ne : b₀.1 ≠ 0 := by dsimp [b₀]; omega
          simp only [joinLamPart, hb0_ne, ↓reduceDIte]
          congr 2
        · intro b _ hbb₀
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : b.1 ≠ c.1 + 1 := fun h => hbb₀ (Fin.ext h)
          simp [freeJoinVert, hne]
        · intro h; exact absurd (Finset.mem_univ b₀) h
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨J, rfl⟩ I
        rw [← Equiv.apply_symm_apply finProdFinEquiv I, ← Equiv.apply_symm_apply finProdFinEquiv J]
        generalize finProdFinEquiv.symm I = p
        generalize finProdFinEquiv.symm J = q
        have hev := freeJoin_slack_eval t ht P₀.A (freeJoinVert t ht P₀.vert (finProdFinEquiv q)) p.1 p.2
        have hlam := freeJoin_lam_vert t ht P₀.vert p.1 q.1 q.2
        have hx := freeJoin_x_vert t ht P₀.vert p.1 q.1 q.2
        have hslack_ge : 0 ≤ joinLamPart t d₀ ht (freeJoinVert t ht P₀.vert (finProdFinEquiv q)) p.1 -
            ∑ r : Fin d₀, P₀.A p.2 r * joinXPart t d₀ ht (freeJoinVert t ht P₀.vert (finProdFinEquiv q)) p.1 r := by
          rw [hlam]
          simp_rw [hx]
          by_cases hpq : p.1 = q.1
          · simp only [hpq, ↓reduceIte]
            have hnn := slackMatrix_nonneg P₀ p.2 q.2
            unfold slackMatrix at hnn
            rw [hb1 p.2] at hnn
            exact hnn
          · simp [hpq]
        linarith
      · intro x hx y hy a b ha hb hab I
        have hxI := hx I; have hyI := hy I
        have hlin : ∑ coord, freeJoinA t ht P₀.A I coord * (a * x coord + b * y coord) =
            a * (∑ coord, freeJoinA t ht P₀.A I coord * x coord) +
            b * (∑ coord, freeJoinA t ht P₀.A I coord * y coord) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        change ∑ coord, freeJoinA t ht P₀.A I coord * (a * x coord + b * y coord) ≤ freeJoinB t I
        rw [hlin]
        calc
          a * (∑ coord, freeJoinA t ht P₀.A I coord * x coord) +
              b * (∑ coord, freeJoinA t ht P₀.A I coord * y coord)
              ≤ a * freeJoinB t I + b * freeJoinB t I :=
            add_le_add (mul_le_mul_of_nonneg_left hxI ha) (mul_le_mul_of_nonneg_left hyI hb)
          _ = (a + b) * freeJoinB t I := by ring
          _ = freeJoinB t I := by rw [hab, one_mul]

/-- `(0, ..., 0, 1/t, ..., 1/t)` is a strict interior point of `freeJoinPolytope`. -/
theorem freeJoin_hasStrictInterior :
    ∀ (t : ℕ) (ht : 1 ≤ t) {d₀ m₀ n₀ : ℕ} (P₀ : PolytopeRep d₀ m₀ n₀)
      (hb1 : ∀ i, P₀.b i = 1) (h0int : ∀ i, ∑ j, P₀.A i j * 0 < P₀.b i)
      (h0conv : ∃ μ : Fin m₀ → ℝ, (∀ i, 0 < μ i) ∧ (∑ i, μ i = 1) ∧
        ∀ j, ∑ i, μ i * P₀.A i j = 0),
      HasStrictInterior (freeJoinPolytope t ht P₀ hb1 h0int h0conv) := by
  intro t ht d₀ m₀ n₀ P₀ hb1 h0int h0conv
  let z₁ : Fin (t * (d₀ + 1) - 1) → ℝ := fun coord =>
    match joinIdx t d₀ ht coord with
    | Sum.inl _ => 0
    | Sum.inr _ => 1 / (t : ℝ)
  refine ⟨z₁, fun I => ?_⟩
  rw [← Equiv.apply_symm_apply finProdFinEquiv I]
  generalize finProdFinEquiv.symm I = p
  have hev := freeJoin_slack_eval t ht P₀.A z₁ p.1 p.2
  have hx0 : ∀ q : Fin d₀, joinXPart t d₀ ht z₁ p.1 q = 0 := fun q => by
    simp [joinXPart, z₁]
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam : joinLamPart t d₀ ht z₁ p.1 = 1 / (t : ℝ) := by
    by_cases hp0 : p.1.1 = 0
    · simp only [joinLamPart, hp0, ↓reduceDIte]
      have hsum : (∑ c : Fin (t - 1), z₁ ((joinIdx t d₀ ht).symm (Sum.inr c))) =
          ((t - 1 : ℕ) : ℝ) * (1 / (t : ℝ)) := by
        simp [z₁]
      rw [hsum, Nat.cast_sub ht, Nat.cast_one]
      field_simp [ne_of_gt ht_pos]
      ring
    · simp [joinLamPart, hp0, z₁]
  have hpos : (0 : ℝ) < 1 / (t : ℝ) := div_pos one_pos ht_pos
  change ∑ coord, freeJoinA t ht P₀.A (finProdFinEquiv p) coord * z₁ coord <
    freeJoinB t (finProdFinEquiv p)
  simp_rw [hx0, mul_zero, Finset.sum_const_zero, sub_zero, hlam] at hev
  linarith

/-- The slack matrix of `freeJoinPolytope` is literally `blockDiag t (slackMatrix P₀)`. -/
theorem slackMatrix_freeJoin_eq_blockDiag :
    ∀ (t : ℕ) (ht : 1 ≤ t) {d₀ m₀ n₀ : ℕ} (P₀ : PolytopeRep d₀ m₀ n₀)
      (hb1 : ∀ i, P₀.b i = 1) (h0int : ∀ i, ∑ j, P₀.A i j * 0 < P₀.b i)
      (h0conv : ∃ μ : Fin m₀ → ℝ, (∀ i, 0 < μ i) ∧ (∑ i, μ i = 1) ∧
        ∀ j, ∑ i, μ i * P₀.A i j = 0),
      slackMatrix (freeJoinPolytope t ht P₀ hb1 h0int h0conv) =
        blockDiag t (slackMatrix P₀) := by
  intro t ht d₀ m₀ n₀ P₀ hb1 h0int h0conv
  ext I J
  rw [← Equiv.apply_symm_apply finProdFinEquiv I, ← Equiv.apply_symm_apply finProdFinEquiv J]
  generalize finProdFinEquiv.symm I = p
  generalize finProdFinEquiv.symm J = q
  change freeJoinB t (finProdFinEquiv p) -
      ∑ coord, freeJoinA t ht P₀.A (finProdFinEquiv p) coord *
        freeJoinVert t ht P₀.vert (finProdFinEquiv q) coord =
    blockDiag t (slackMatrix P₀) (finProdFinEquiv p) (finProdFinEquiv q)
  rw [freeJoin_slack_eval, freeJoin_lam_vert, blockDiag_apply]
  have hx := freeJoin_x_vert t ht P₀.vert p.1 q.1 q.2
  by_cases hpq : p.1 = q.1
  · rw [ite_eq_left_iff.mpr (fun h => absurd hpq h), ite_eq_left_iff.mpr (fun h => absurd hpq h)]
    unfold slackMatrix
    rw [hb1 p.2]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hx r, ite_eq_left_iff.mpr (fun h => absurd hpq h)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hpq), ite_eq_right_iff.mpr (fun h => absurd h hpq)]
    have hsum0 : ∑ r : Fin d₀, P₀.A p.2 r *
        joinXPart t d₀ ht (freeJoinVert t ht P₀.vert (finProdFinEquiv q)) p.1 r = 0 :=
      Finset.sum_eq_zero fun r _ => by
        rw [hx r, ite_eq_right_iff.mpr (fun h => absurd h hpq), mul_zero]
    rw [hsum0, sub_zero]

/-- Upper bound on `xdExtra (freeJoinPolytope ...)` from any size-`r₀ ≤ k₀` nonnegative
    factorization `F₀` of `slackMatrix P₀`: `xdExtra (P₀^{*t}) (t * k₀) ≤ t * kerInterColDim F₀.T F₀.U`. -/
theorem xdExtra_freeJoin_le_of_fact :
    ∀ (t : ℕ) (ht : 1 ≤ t) {d₀ m₀ n₀ r₀ k₀ : ℕ}, 1 ≤ d₀ →
      ∀ (P₀ : PolytopeRep d₀ m₀ n₀) (hb1 : ∀ i, P₀.b i = 1)
        (h0int : ∀ i, ∑ j, P₀.A i j * 0 < P₀.b i)
        (h0conv : ∃ μ : Fin m₀ → ℝ, (∀ i, 0 < μ i) ∧ (∑ i, μ i = 1) ∧
          ∀ j, ∑ i, μ i * P₀.A i j = 0)
        (F₀ : NonnegFact (slackMatrix P₀) r₀), r₀ ≤ k₀ →
      xdExtra (freeJoinPolytope t ht P₀ hb1 h0int h0conv) (t * k₀) ≤
        t * kerInterColDim F₀.T F₀.U := by
  intro t ht d₀ m₀ n₀ r₀ k₀ hd₀ P₀ hb1 h0int h0conv F₀ hrk
  have hd_join : 1 ≤ t * (d₀ + 1) - 1 := by
    have hmul : 2 ≤ t * (d₀ + 1) := by nlinarith
    omega
  rw [theorem1_xd_extra_eq _ (t * k₀) (freeJoin_hasStrictInterior t ht P₀ hb1 h0int h0conv) hd_join]
  let F_blk : NonnegFact (slackMatrix (freeJoinPolytope t ht P₀ hb1 h0int h0conv)) (t * r₀) :=
    { T := blockDiag t F₀.T
      U := blockDiag t F₀.U
      T_nonneg := blockDiag_nonneg t F₀.T_nonneg
      U_nonneg := blockDiag_nonneg t F₀.U_nonneg
      mul_eq := by
        rw [blockDiag_mul, F₀.mul_eq, ← slackMatrix_freeJoin_eq_blockDiag t ht P₀ hb1 h0int h0conv] }
  have hmem : kerInterColDim F_blk.T F_blk.U ∈
      {dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix (freeJoinPolytope t ht P₀ hb1 h0int h0conv)) r),
        r ≤ t * k₀ ∧ dim = kerInterColDim F.T F.U} :=
    ⟨t * r₀, F_blk, Nat.mul_le_mul_left t hrk, rfl⟩
  have hkd : kerInterColDim F_blk.T F_blk.U = t * kerInterColDim F₀.T F₀.U :=
    kerInterColDim_blockDiag t F₀.T F₀.U
  rw [← hkd]
  exact Nat.sInf_le hmem

/-- Subadditivity of `xdExtra` under `t`-fold free join:
    `xdExtra (P₀^{*t}) (t * k₀) ≤ t * xdExtra P₀ k₀`. -/
theorem xdExtra_freeJoin_le :
    ∀ (t : ℕ) (ht : 1 ≤ t) {d₀ m₀ n₀ k₀ : ℕ}, 1 ≤ d₀ →
      ∀ (P₀ : PolytopeRep d₀ m₀ n₀) (hb1 : ∀ i, P₀.b i = 1)
        (h0int : ∀ i, ∑ j, P₀.A i j * 0 < P₀.b i)
        (h0conv : ∃ μ : Fin m₀ → ℝ, (∀ i, 0 < μ i) ∧ (∑ i, μ i = 1) ∧
          ∀ j, ∑ i, μ i * P₀.A i j = 0),
      (∃ (r₀ : ℕ), r₀ ≤ k₀ ∧ Nonempty (NonnegFact (slackMatrix P₀) r₀)) →
      xdExtra (freeJoinPolytope t ht P₀ hb1 h0int h0conv) (t * k₀) ≤ t * xdExtra P₀ k₀ := by
  intro t ht d₀ m₀ n₀ k₀ hd₀ P₀ hb1 h0int h0conv ⟨r₀, hrk, ⟨F₀⟩⟩
  rw [theorem1_xd_extra_eq P₀ k₀ ⟨0, h0int⟩ hd₀]
  set S_ext := {dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix P₀) r),
    r ≤ k₀ ∧ dim = kerInterColDim F.T F.U}
  have hne : S_ext.Nonempty := ⟨kerInterColDim F₀.T F₀.U, r₀, F₀, hrk, rfl⟩
  obtain ⟨r_opt, F_opt, hr_opt, hdim_opt⟩ := Nat.sInf_mem hne
  rw [hdim_opt]
  exact xdExtra_freeJoin_le_of_fact t ht hd₀ P₀ hb1 h0int h0conv F_opt hr_opt

end BlockDiagFreeJoin

end AprileXd
