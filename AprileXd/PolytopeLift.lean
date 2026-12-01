import AprileXd.Polytope

/-!
# AprileXd.PolytopeLift: `aprilePolytope N`, Canonical `Q_N` Upper Bound,
  and Normalized 4D Lift `Q'° ⊂ ℝ⁴` with Bipartite Graphs `G₁, G₂`

## Module Scope (`AprileXd`)
1. Constructs `aprilePolytope N hN : PolytopeRep 3 (2 * N² + 8) (aprileVertCount N hN)` via
   Krein–Milman and finite tight-constraint extreme points, proves `aprilePolytope_zero_pos_comb`,
   and constructs the canonical 4D extension `aprilePolytopeEF` yielding
   `xdExtra (aprilePolytope N hN) (4 * N + 8) ≤ 1`.
2. Step 3.1: Zero-row elimination, row-space dimension analysis, `rank_four_implies_r_ge_m`
   (`aprilePolytope_nullity_ge_one`), centering at `0 ∈ int(P_N)`, and direct
   `Q'° ∩ L = P_N° × {0}` via `affine_farkas_system`.
3. Step 3.2: Minimal extreme generating subset `E ⊆ Set.range q'`, stochastic pullback matrix `Λ`,
   convex-splitting identity, unique crossing pairs on `(P₁° ∪ P₂°) \ V'_0`, and disjoint
   bipartite graphs `G₁, G₂ ⊆ A ×ˢ B'` with `|G₁| + |G₂| ≥ 2 N² - |V'_0|`.
-/

namespace AprileXd

open Finset Matrix

noncomputable section

/-! ## Section 1: `aprilePolytope N` & Canonical `Q_N` Upper Bound -/

section AprilePolytopeConstruction

/-- The primal H-polytope `P_N = {x ∈ ℝ³ : ∀ r, ⟨p_r, x⟩ ≤ 1}`. -/
def aprileHSet (N : ℕ) (hN : 2 ≤ N) : Set (Fin 3 → ℝ) :=
  {x : Fin 3 → ℝ | ∀ r : Fin (2 * N ^ 2 + 8), ∑ k : Fin 3, aprilePolarRows N hN r k * x k ≤ 1}

lemma aprileHSet_convex (N : ℕ) (hN : 2 ≤ N) : Convex ℝ (aprileHSet N hN) := by
  intro x hx y hy a b ha hb hab r
  exact convex_dot_le (aprilePolarRows N hN r) 1 (hx r) (hy r) ha hb hab

lemma aprileHSet_isCompact (N : ℕ) (hN : 2 ≤ N) : IsCompact (aprileHSet N hN) := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed (aprileHSet N hN) := by
    have heq : aprileHSet N hN =
        ⋂ r : Fin (2 * N ^ 2 + 8), {x : Fin 3 → ℝ | ∑ k : Fin 3, aprilePolarRows N hN r k * x k ≤ 1} := by
      ext x; simp [aprileHSet]
    rw [heq]
    refine isClosed_iInter fun r => isClosed_le ?_ continuous_const
    fun_prop
  refine hbox.of_isClosed_subset hclosed ?_
  intro x hx k _
  have hB : ∀ b : Fin 8, ∑ j : Fin 3, B8 b j * x j ≤ 1 := fun b => by
    have h := hx ((polarIdx N).symm (Sum.inl b))
    rwa [aprilePolarRows_B8] at h
  have h01 := hB 0; have h02 := hB 1; have h03 := hB 2; have h04 := hB 3
  have h05 := hB 4; have h06 := hB 5; have h07 := hB 6; have h08 := hB 7
  simp only [Fin.sum_univ_three, B8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h01 h02 h03 h04 h05 h06 h07 h08
  have hspec := aprileTS_spec N hN
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hcz1 : ∑ j : Fin 3, capPt1 (-1) (-1) j * x j ≤ 1 := by
    have h := hx ((polarIdx N).symm (Sum.inr (Sum.inl (i0, i0))))
    simpa only [aprilePolarRows_cap1, i0, hspec.2.2.1, hspec.2.2.2.2.1] using h
  have hcz2 : ∑ j : Fin 3, capPt1 1 1 j * x j ≤ 1 := by
    have h := hx ((polarIdx N).symm (Sum.inr (Sum.inl (i1, i1))))
    simpa only [aprilePolarRows_cap1, i1, hspec.2.2.2.1, hspec.2.2.2.2.2.1] using h
  have hcz3 : ∑ j : Fin 3, capPt2 (-1) (-1) j * x j ≤ 1 := by
    have h := hx ((polarIdx N).symm (Sum.inr (Sum.inr (i0, i0))))
    simpa only [aprilePolarRows_cap2, i0, hspec.2.2.1, hspec.2.2.2.2.1] using h
  have hcz4 : ∑ j : Fin 3, capPt2 1 1 j * x j ≤ 1 := by
    have h := hx ((polarIdx N).symm (Sum.inr (Sum.inr (i1, i1))))
    simpa only [aprilePolarRows_cap2, i1, hspec.2.2.2.1, hspec.2.2.2.2.2.1] using h
  simp only [Fin.sum_univ_three, capPt1, capPt2, u1Vec, v1Vec, u2Vec, v2Vec, e2Vec, parabF,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcz1 hcz2 hcz3 hcz4
  fin_cases k
  · change -1 ≤ x 0 ∧ x 0 ≤ 1; exact ⟨by linarith, by linarith⟩
  · change -1 ≤ x 1 ∧ x 1 ≤ 1; exact ⟨by linarith, by linarith⟩
  · change -1 ≤ x 2 ∧ x 2 ≤ 1; exact ⟨by linarith, by linarith⟩

/-- Extreme points of `aprileHSet N hN` are finite (via injection into tight-constraint `Finset`s)
    and nonempty, giving Minkowski–Weyl `aprileHSet = convexHull ℝ (extremePoints)`. -/
lemma aprileHSet_extremePoints_finite_and_eq (N : ℕ) (hN : 2 ≤ N) :
    (aprileHSet N hN |>.extremePoints ℝ).Finite ∧
    (aprileHSet N hN |>.extremePoints ℝ).Nonempty ∧
    aprileHSet N hN = convexHull ℝ (aprileHSet N hN |>.extremePoints ℝ) := by
  classical
  have hcomp := aprileHSet_isCompact N hN
  have hconv := aprileHSet_convex N hN
  have h0mem : (0 : Fin 3 → ℝ) ∈ aprileHSet N hN := fun r => by simp
  have hne : (aprileHSet N hN |>.extremePoints ℝ).Nonempty :=
    hcomp.extremePoints_nonempty ⟨0, h0mem⟩
  let tight : (aprileHSet N hN |>.extremePoints ℝ) → Finset (Fin (2 * N ^ 2 + 8)) :=
    fun v => Finset.univ.filter (fun r => ∑ k : Fin 3, aprilePolarRows N hN r k * v.1 k = 1)
  have htight_inj : Function.Injective tight := by
    intro v1 v2 hEq
    apply Subtype.ext
    by_contra hne_v
    let u : Fin 3 → ℝ := v1.1 - v2.1
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne_v
    have hu_tight : ∀ r ∈ tight v1, ∑ k : Fin 3, aprilePolarRows N hN r k * u k = 0 := by
      intro r hr
      have hr1 : ∑ k : Fin 3, aprilePolarRows N hN r k * v1.1 k = 1 := (Finset.mem_filter.mp hr).2
      have hr2_mem : r ∈ tight v2 := hEq ▸ hr
      have hr2 : ∑ k : Fin 3, aprilePolarRows N hN r k * v2.1 k = 1 := (Finset.mem_filter.mp hr2_mem).2
      simp only [u, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      linarith
    let slack : Fin (2 * N ^ 2 + 8) → ℝ := fun r => 1 - ∑ k : Fin 3, aprilePolarRows N hN r k * v1.1 k
    let deriv : Fin (2 * N ^ 2 + 8) → ℝ := fun r => |∑ k : Fin 3, aprilePolarRows N hN r k * u k|
    let U := Finset.univ \ tight v1
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ U, ε * deriv r ≤ slack r := by
      by_cases hU : U.Nonempty
      · let δ : ℝ := U.inf' hU slack
        have hδ : 0 < δ := by
          rw [Finset.lt_inf'_iff hU]
          intro r hr
          have hr_not : r ∉ tight v1 := (Finset.mem_sdiff.mp hr).2
          have hle : ∑ k : Fin 3, aprilePolarRows N hN r k * v1.1 k ≤ 1 := v1.2.1 r
          have hne1 : ∑ k : Fin 3, aprilePolarRows N hN r k * v1.1 k ≠ 1 := fun h =>
            hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact sub_pos.mpr (lt_of_le_of_ne hle hne1)
        let M : ℝ := 1 + ∑ r ∈ U, deriv r
        have hM : 0 < M := by
          have : 0 ≤ ∑ r ∈ U, deriv r := Finset.sum_nonneg fun r _ => abs_nonneg _
          linarith
        refine ⟨δ / M, div_pos hδ hM, fun r hr => ?_⟩
        have hdr : deriv r ≤ M := by
          have h1 : deriv r ≤ ∑ r' ∈ U, deriv r' :=
            Finset.single_le_sum (fun r' _ => abs_nonneg _) hr
          linarith
        calc (δ / M) * deriv r ≤ (δ / M) * M := mul_le_mul_of_nonneg_left hdr (le_of_lt (div_pos hδ hM))
          _ = δ := div_mul_cancel₀ δ (ne_of_gt hM)
          _ ≤ slack r := Finset.inf'_le _ hr
      · rw [Finset.not_nonempty_iff_eq_empty] at hU
        exact ⟨1, one_pos, fun r hr => by rw [hU] at hr; exact absurd hr (Finset.notMem_empty _)⟩
    obtain ⟨ε, hεpos, hε⟩ := hε_ex
    have hmem_pm : v1.1 + ε • u ∈ aprileHSet N hN ∧ v1.1 - ε • u ∈ aprileHSet N hN := by
      constructor <;> intro r
      · have hlin : ∑ k : Fin 3, aprilePolarRows N hN r k * (v1.1 k + ε * u k) =
            (∑ k : Fin 3, aprilePolarRows N hN r k * v1.1 k) +
              ε * (∑ k : Fin 3, aprilePolarRows N hN r k * u k) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ => by ring
        change ∑ k : Fin 3, aprilePolarRows N hN r k * (v1.1 k + ε * u k) ≤ 1
        rw [hlin]
        by_cases hrt : r ∈ tight v1
        · rw [hu_tight r hrt, mul_zero, add_zero]; exact v1.2.1 r
        · have hru : r ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrt⟩
          have h1 := hε r hru
          have h2 : ε * (∑ k : Fin 3, aprilePolarRows N hN r k * u k) ≤ ε * deriv r :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hεpos)
          dsimp [slack] at h1; linarith
      · have hlin : ∑ k : Fin 3, aprilePolarRows N hN r k * (v1.1 k - ε * u k) =
            (∑ k : Fin 3, aprilePolarRows N hN r k * v1.1 k) -
              ε * (∑ k : Fin 3, aprilePolarRows N hN r k * u k) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ => by ring
        change ∑ k : Fin 3, aprilePolarRows N hN r k * (v1.1 k - ε * u k) ≤ 1
        rw [hlin]
        by_cases hrt : r ∈ tight v1
        · rw [hu_tight r hrt, mul_zero, sub_zero]; exact v1.2.1 r
        · have hru : r ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrt⟩
          have h1 := hε r hru
          have h2 : -(ε * (∑ k : Fin 3, aprilePolarRows N hN r k * u k)) ≤ ε * deriv r := by
            have := neg_le_abs (∑ k : Fin 3, aprilePolarRows N hN r k * u k)
            nlinarith
          dsimp [slack] at h1; linarith
    have hmid : v1.1 ∈ openSegment ℝ (v1.1 + ε • u) (v1.1 - ε • u) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext k; simp; ring
    have heq_ext := v1.2.2 hmem_pm.1 hmem_pm.2 hmid
    have h0 : ε • u = 0 := by
      have h1 := congr_arg (fun z => z - v1.1) heq_ext
      simpa using h1
    rcases smul_eq_zero.mp h0 with hε0 | hu0
    · linarith
    · exact hu_ne hu0
  have hfin : (aprileHSet N hN |>.extremePoints ℝ).Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective tight htight_inj)
  have hcl := closure_convexHull_extremePoints hcomp hconv
  have hclosed_ch : IsClosed (convexHull ℝ (aprileHSet N hN |>.extremePoints ℝ)) :=
    (hfin.isCompact_convexHull ℝ).isClosed
  rw [hclosed_ch.closure_eq] at hcl
  exact ⟨hfin, hne, hcl.symm⟩

/-- Vertex count `n(P_N) > 0` of the primal `3-Dir Locked Split-4D(N)` polytope. -/
def aprileVertCount (N : ℕ) (hN : 2 ≤ N) : ℕ :=
  (aprileHSet_extremePoints_finite_and_eq N hN).1.toFinset.card

/-- The primal `3-Dir Locked Split-4D(N)` polytope `P_N = {x ∈ ℝ³ : ∀ r, ⟨p_r, x⟩ ≤ 1}`
    as a `PolytopeRep 3 (2 * N² + 8) (aprileVertCount N hN)`. -/
def aprilePolytope (N : ℕ) (hN : 2 ≤ N) : PolytopeRep 3 (2 * N ^ 2 + 8) (aprileVertCount N hN) where
  A := aprilePolarRows N hN
  b := fun _ => 1
  vert := fun j => ((aprileHSet_extremePoints_finite_and_eq N hN).1.toFinset.equivFin.symm j).1
  nonempty_V := by
    unfold aprileVertCount
    rw [Finset.card_pos]
    obtain ⟨v, hv⟩ := (aprileHSet_extremePoints_finite_and_eq N hN).2.1
    exact ⟨v, (aprileHSet_extremePoints_finite_and_eq N hN).1.mem_toFinset.mpr hv⟩
  hset := by
    have hrange : Set.range (fun j : Fin (aprileVertCount N hN) =>
        ((aprileHSet_extremePoints_finite_and_eq N hN).1.toFinset.equivFin.symm j).1) =
        (aprileHSet N hN |>.extremePoints ℝ) := by
      ext v
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩
        exact (aprileHSet_extremePoints_finite_and_eq N hN).1.mem_toFinset.mp
          ((aprileHSet_extremePoints_finite_and_eq N hN).1.toFinset.equivFin.symm j).2
      · intro hv
        let e := (aprileHSet_extremePoints_finite_and_eq N hN).1.toFinset.equivFin
        refine ⟨e ⟨v, (aprileHSet_extremePoints_finite_and_eq N hN).1.mem_toFinset.mpr hv⟩, ?_⟩
        simp [e]
    rw [hrange]
    exact (aprileHSet_extremePoints_finite_and_eq N hN).2.2

lemma aprilePolytope_b_eq_one (N : ℕ) (hN : 2 ≤ N) (r : Fin (2 * N ^ 2 + 8)) :
    (aprilePolytope N hN).b r = 1 := rfl

lemma aprilePolytope_zero_int (N : ℕ) (hN : 2 ≤ N) (r : Fin (2 * N ^ 2 + 8)) :
    ∑ k : Fin 3, (aprilePolytope N hN).A r k * 0 < (aprilePolytope N hN).b r := by
  simp [aprilePolytope]

lemma aprilePolytope_hasStrictInterior (N : ℕ) (hN : 2 ≤ N) :
    HasStrictInterior (aprilePolytope N hN) :=
  ⟨0, aprilePolytope_zero_int N hN⟩

private lemma cancel_oct_cap_sum (ax ay az : ℝ) (k : Fin 3) :
    let dB : Fin 8 → ℝ :=
      ![ (1 + ax / 2) / 2, (1 + ax / 2) / 2, (1 - ax / 2) / 2, (1 - ax / 2) / 2,
         (1 + ay / 2) / 2, (1 - ay / 2) / 2, (1 + ay / 2) / 2, (1 - ay / 2) / 2 ]
    (∑ b : Fin 8, dB b * B8 b k) +
      ((1 + az / 4) / 2) * (capPt1 (-1) (-1) k + capPt1 1 1 k) +
      ((1 - az / 4) / 2) * (capPt2 (-1) (-1) k + capPt2 1 1 k) =
      (![ax, ay, az] : Fin 3 → ℝ) k := by
  fin_cases k <;> (
    simp [Fin.sum_univ_eight, B8, capPt1, capPt2, u1Vec, v1Vec, u2Vec, v2Vec, e2Vec, parabF]
    ring)

/-- `0` is a strictly positive convex combination of ALL `2 * N² + 8` polar vertices `V(P_N°)`
    (needed by `freeJoinPolytope` in Theorem 4). -/
lemma aprilePolytope_zero_pos_comb (N : ℕ) (hN : 2 ≤ N) :
    ∃ μ : Fin (2 * N ^ 2 + 8) → ℝ,
      (∀ r, 0 < μ r) ∧ (∑ r, μ r = 1) ∧
      ∀ k : Fin 3, ∑ r, μ r * (aprilePolytope N hN).A r k = 0 := by
  have hspec := aprileTS_spec N hN
  let A := (aprilePolytope N hN).A
  let v0 : Fin 3 → ℝ := fun k => ∑ r, A r k
  let M : ℝ := 1 + |v0 0| + |v0 1| + |v0 2|
  have hM : 0 < M := by positivity
  let ε : ℝ := 1 / (4 * M)
  have hε : 0 < ε := by positivity
  let rB : Fin 8 → Fin (2 * N ^ 2 + 8) := fun k => (polarIdx N).symm (Sum.inl k)
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let rC10 : Fin (2 * N ^ 2 + 8) := (polarIdx N).symm (Sum.inr (Sum.inl (i0, i0)))
  let rC11 : Fin (2 * N ^ 2 + 8) := (polarIdx N).symm (Sum.inr (Sum.inl (i1, i1)))
  let rC20 : Fin (2 * N ^ 2 + 8) := (polarIdx N).symm (Sum.inr (Sum.inr (i0, i0)))
  let rC21 : Fin (2 * N ^ 2 + 8) := (polarIdx N).symm (Sum.inr (Sum.inr (i1, i1)))
  let ax : ℝ := -ε * v0 0
  let ay : ℝ := -ε * v0 1
  let az : ℝ := -ε * v0 2
  have hax : |ax| ≤ 1 / 4 := by
    dsimp [ax, ε]; rw [abs_mul, abs_neg, abs_of_pos hε]
    rw [show 1 / (4 * M) * |v0 0| = |v0 0| / (4 * M) by ring, div_le_iff₀ (by positivity)]
    dsimp [M]; linarith [abs_nonneg (v0 1), abs_nonneg (v0 2)]
  have hay : |ay| ≤ 1 / 4 := by
    dsimp [ay, ε]; rw [abs_mul, abs_neg, abs_of_pos hε]
    rw [show 1 / (4 * M) * |v0 1| = |v0 1| / (4 * M) by ring, div_le_iff₀ (by positivity)]
    dsimp [M]; linarith [abs_nonneg (v0 0), abs_nonneg (v0 2)]
  have haz : |az| ≤ 1 / 4 := by
    dsimp [az, ε]; rw [abs_mul, abs_neg, abs_of_pos hε]
    rw [show 1 / (4 * M) * |v0 2| = |v0 2| / (4 * M) by ring, div_le_iff₀ (by positivity)]
    dsimp [M]; linarith [abs_nonneg (v0 0), abs_nonneg (v0 1)]
  let dB : Fin 8 → ℝ :=
    ![ (1 + ax / 2) / 2, (1 + ax / 2) / 2, (1 - ax / 2) / 2, (1 - ax / 2) / 2,
       (1 + ay / 2) / 2, (1 - ay / 2) / 2, (1 + ay / 2) / 2, (1 - ay / 2) / 2 ]
  let w : Fin (2 * N ^ 2 + 8) → ℝ := fun r =>
    ε + (∑ k : Fin 8, if r = rB k then dB k else 0) +
      (if r = rC10 then (1 + az / 4) / 2 else 0) +
      (if r = rC11 then (1 + az / 4) / 2 else 0) +
      (if r = rC20 then (1 - az / 4) / 2 else 0) +
      (if r = rC21 then (1 - az / 4) / 2 else 0)
  have hdB_pos : ∀ k : Fin 8, 0 ≤ dB k := fun k => by
    have h1 := (abs_le.mp hax).1; have h2 := (abs_le.mp hax).2
    have h3 := (abs_le.mp hay).1; have h4 := (abs_le.mp hay).2
    fin_cases k <;> (simp [dB]; linarith)
  have hw_pos : ∀ r, 0 < w r := fun r => by
    have hsumB : 0 ≤ ∑ k : Fin 8, if r = rB k then dB k else 0 :=
      Finset.sum_nonneg fun k _ => by split_ifs; exact hdB_pos k; exact le_refl 0
    have hz1 := (abs_le.mp haz).1; have hz2 := (abs_le.mp haz).2
    have hc1 : 0 ≤ (if r = rC10 then (1 + az / 4) / 2 else 0) := by split_ifs <;> linarith
    have hc2 : 0 ≤ (if r = rC11 then (1 + az / 4) / 2 else 0) := by split_ifs <;> linarith
    have hc3 : 0 ≤ (if r = rC20 then (1 - az / 4) / 2 else 0) := by split_ifs <;> linarith
    have hc4 : 0 ≤ (if r = rC21 then (1 - az / 4) / 2 else 0) := by split_ifs <;> linarith
    dsimp [w]; linarith
  have hW_pos : 0 < ∑ r, w r :=
    Finset.sum_pos (fun r _ => hw_pos r) ⟨rB 0, Finset.mem_univ _⟩
  have hw_zero : ∀ k : Fin 3, ∑ r, w r * A r k = 0 := by
    intro k
    have hsplit : ∑ r, w r * A r k =
        ε * v0 k +
        ((∑ b : Fin 8, dB b * B8 b k) +
         ((1 + az / 4) / 2) * (capPt1 (-1) (-1) k + capPt1 1 1 k) +
         ((1 - az / 4) / 2) * (capPt2 (-1) (-1) k + capPt2 1 1 k)) := by
      have hite : ∀ (r₀ : Fin (2 * N ^ 2 + 8)) (c : ℝ),
          ∑ r, (if r = r₀ then c else 0) * A r k = c * A r₀ k := fun r₀ c => by
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      have hsumB : ∑ r, (∑ b : Fin 8, if r = rB b then dB b else 0) * A r k =
          ∑ b : Fin 8, dB b * B8 b k := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hite (rB b) (dB b)]
        dsimp [A, aprilePolytope, rB]; rw [aprilePolarRows_B8]
      simp only [w, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsumB, hite]
      have h10 : A rC10 k = capPt1 (-1) (-1) k := by
        dsimp [A, aprilePolytope, rC10]
        simpa only [aprilePolarRows_cap1, i0, hspec.2.2.1, hspec.2.2.2.2.1] using rfl
      have h11 : A rC11 k = capPt1 1 1 k := by
        dsimp [A, aprilePolytope, rC11]
        simpa only [aprilePolarRows_cap1, i1, hspec.2.2.2.1, hspec.2.2.2.2.2.1] using rfl
      have h20 : A rC20 k = capPt2 (-1) (-1) k := by
        dsimp [A, aprilePolytope, rC20]
        simpa only [aprilePolarRows_cap2, i0, hspec.2.2.1, hspec.2.2.2.2.1] using rfl
      have h21 : A rC21 k = capPt2 1 1 k := by
        dsimp [A, aprilePolytope, rC21]
        simpa only [aprilePolarRows_cap2, i1, hspec.2.2.2.1, hspec.2.2.2.2.2.1] using rfl
      rw [h10, h11, h20, h21]; dsimp [v0]; ring
    rw [hsplit, cancel_oct_cap_sum ax ay az k]
    fin_cases k <;> simp [ax, ay, az]
  let W := ∑ r, w r
  refine ⟨fun r => w r / W, fun r => div_pos (hw_pos r) hW_pos, ?_, fun k => ?_⟩
  · rw [← Finset.sum_div, div_self (ne_of_gt hW_pos)]
  · simp_rw [div_mul_eq_mul_div]; rw [← Finset.sum_div, hw_zero k, zero_div]

/-- `0` is a strictly positive convex combination of ALL vertices `P_N.vert` (used for Step 3.1
    centering and proving `β_l > 0`). -/
lemma aprilePolytope_zero_pos_vert_comb (N : ℕ) (hN : 2 ≤ N) :
    ∃ μ : Fin (aprileVertCount N hN) → ℝ,
      (∀ j, 0 < μ j) ∧ (∑ j, μ j = 1) ∧
      ∀ k : Fin 3, ∑ j, μ j * (aprilePolytope N hN).vert j k = 0 := by
  let P := aprilePolytope N hN
  let n := aprileVertCount N hN
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr P.nonempty_V
  have hsingle : ∀ j₀ : Fin n, ∃ w : Fin n → ℝ,
      (∀ j, 0 ≤ w j) ∧ 0 < w j₀ ∧ (∑ j, w j = 1) ∧
      ∀ k : Fin 3, ∑ j, w j * P.vert j k = 0 := by
    intro j₀
    let M : ℝ := 1 + ∑ r : Fin (2 * N ^ 2 + 8), |∑ k : Fin 3, P.A r k * P.vert j₀ k|
    have hM : 0 < M := by
      have : 0 ≤ ∑ r : Fin (2 * N ^ 2 + 8), |∑ k : Fin 3, P.A r k * P.vert j₀ k| :=
        Finset.sum_nonneg fun r _ => abs_nonneg _
      linarith
    let δ : ℝ := 1 / M
    have hδ : 0 < δ := by positivity
    let y : Fin 3 → ℝ := fun k => -δ * P.vert j₀ k
    have hy : y ∈ P.polySet := by
      intro r
      change ∑ k : Fin 3, P.A r k * (-δ * P.vert j₀ k) ≤ 1
      have hlin : ∑ k : Fin 3, P.A r k * (-δ * P.vert j₀ k) =
          -δ * (∑ k : Fin 3, P.A r k * P.vert j₀ k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hlin]
      have habs : |∑ k : Fin 3, P.A r k * P.vert j₀ k| ≤ M := by
        have h1 : |∑ k : Fin 3, P.A r k * P.vert j₀ k| ≤
            ∑ r' : Fin (2 * N ^ 2 + 8), |∑ k : Fin 3, P.A r' k * P.vert j₀ k| :=
          Finset.single_le_sum (f := fun r' => |∑ k : Fin 3, P.A r' k * P.vert j₀ k|)
            (fun r' _ => abs_nonneg _) (Finset.mem_univ r)
        linarith
      have hneg : -(∑ k : Fin 3, P.A r k * P.vert j₀ k) ≤ M := (neg_le_abs _).trans habs
      have hmul : δ * (-(∑ k : Fin 3, P.A r k * P.vert j₀ k)) ≤ δ * M :=
        mul_le_mul_of_nonneg_left hneg (le_of_lt hδ)
      have hdm : δ * M = 1 := by dsimp [δ]; field_simp [ne_of_gt hM]
      linarith
    obtain ⟨v, hv0, hv1, hvy⟩ := (mem_polySet_iff_convexComb P y).mp hy
    let α : ℝ := δ / (1 + δ)
    let β : ℝ := 1 / (1 + δ)
    have hα : 0 < α := by positivity
    have hβ : 0 < β := by positivity
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [show (1 : ℝ) + δ ≠ 0 by positivity]; ring
    refine ⟨fun j => α * (if j = j₀ then 1 else 0) + β * v j,
      fun j => add_nonneg (mul_nonneg (le_of_lt hα) (by split_ifs <;> norm_num))
        (mul_nonneg (le_of_lt hβ) (hv0 j)),
      by simp only [↓reduceIte, mul_one]; linarith [mul_nonneg (le_of_lt hβ) (hv0 j₀)],
      ?_, fun k => ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, mul_one]
      rw [hv1, mul_one]; exact hαβ
    · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have h1 : ∑ j : Fin n, (if j = j₀ then (1 : ℝ) else 0) * P.vert j k = P.vert j₀ k := by
        rw [Finset.sum_eq_single j₀]; simp; intro j _ hne; simp [hne]; intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, ← hvy k]
      dsimp [y, α, β]; field_simp [show (1 : ℝ) + δ ≠ 0 by positivity]; ring
  choose w hw0 hwpos hw1 hwz using hsingle
  refine ⟨fun j => (∑ j₀ : Fin n, w j₀ j) / (n : ℝ), fun j => ?_, ?_, fun k => ?_⟩
  · refine div_pos ?_ hn_pos
    exact lt_of_lt_of_le (hwpos j) (Finset.single_le_sum (fun j₀ _ => hw0 j₀ j) (Finset.mem_univ j))
  · rw [← Finset.sum_div, Finset.sum_comm]
    have hsum1 : ∑ j₀ : Fin n, ∑ j : Fin n, w j₀ j = (n : ℝ) := by
      simp_rw [hw1]; simp
    rw [hsum1]
    exact div_self (ne_of_gt hn_pos)
  · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h0 : ∑ j₀ : Fin n, ∑ j : Fin n, w j₀ j * P.vert j k = 0 :=
      Finset.sum_eq_zero fun j₀ _ => hwz j₀ k
    rw [h0, zero_div]

/-- Explicit 4D extended formulation `Q_N` of `aprilePolytope N` with `4 * N + 8` inequalities. -/
def aprilePolytopeEF (N : ℕ) (hN : 2 ≤ N) : PolyhedralEF (aprilePolytope N hN) (4 * N + 8) :=
  let qIdx : Fin (4 * N + 8) ≃ Fin 8 ⊕ ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) :=
    (finCongr (by ring : 4 * N + 8 = 8 + ((N + N) + (N + N)))).trans
      (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl _)
          (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm))))
  let Qrows : Fin (4 * N + 8) → Fin 4 → ℝ := fun s =>
    match qIdx s with
    | Sum.inl k => ![B8 k 0, B8 k 1, B8 k 2, 0]
    | Sum.inr (Sum.inl (Sum.inl i)) =>
        let p := s1pPt (aprileT N hN i); ![p 0, p 1, p 2, 1]
    | Sum.inr (Sum.inl (Sum.inr j)) =>
        let p := s1mPt (aprileS N hN j); ![p 0, p 1, p 2, -1]
    | Sum.inr (Sum.inr (Sum.inl i)) =>
        let p := s2pPt (aprileT N hN i); ![p 0, p 1, p 2, 1]
    | Sum.inr (Sum.inr (Sum.inr j)) =>
        let p := s2mPt (aprileS N hN j); ![p 0, p 1, p 2, -1]
  { e := 4, p := 0, r := 4 * N + 8, hr := le_refl _,
    C := Qrows, h := fun _ => 1,
    E := fun q => Fin.elim0 q, g := fun q => Fin.elim0 q,
    proj := fun a l => if a.1 = l.1 then 1 else 0,
    proj₀ := fun _ => 0,
    proj_mem := fun z _ hC r => by
      have hproj : (fun a : Fin 3 => (0 : ℝ) + ∑ l : Fin 4, (if a.1 = l.1 then (1 : ℝ) else 0) * z l) =
          ![z 0, z 1, z 2] := by
        ext a; fin_cases a <;> simp [Fin.sum_univ_four]
      rw [hproj]
      change ∑ k : Fin 3, aprilePolarRows N hN r k * (![z 0, z 1, z 2] : Fin 3 → ℝ) k ≤ 1
      unfold aprilePolarRows
      rcases polarIdx N r with k0 | ⟨⟨i, j⟩ | ⟨i, j⟩⟩ <;> dsimp only
      · have h := hC (qIdx.symm (Sum.inl k0))
        simp only [Qrows, Equiv.apply_symm_apply, Fin.sum_univ_four, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
        linarith
      · have ha := hC (qIdx.symm (Sum.inr (Sum.inl (Sum.inl i))))
        have hb := hC (qIdx.symm (Sum.inr (Sum.inl (Sum.inr j))))
        simp only [Qrows, Equiv.apply_symm_apply, Fin.sum_univ_four,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha hb
        rw [capPt1_eq_mid]
        simp only [Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      · have ha := hC (qIdx.symm (Sum.inr (Sum.inr (Sum.inl i))))
        have hb := hC (qIdx.symm (Sum.inr (Sum.inr (Sum.inr j))))
        simp only [Qrows, Equiv.apply_symm_apply, Fin.sum_univ_four,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ha hb
        rw [capPt2_eq_mid]
        simp only [Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
    surj := fun x hx => by
      have hdot3 : ∀ (y : Fin 3 → ℝ) (c z : ℝ),
          ∑ l : Fin 4, (![y 0, y 1, y 2, c] : Fin 4 → ℝ) l * (![x 0, x 1, x 2, z] : Fin 4 → ℝ) l =
            (∑ k : Fin 3, y k * x k) + c * z := fun y c z => by
        simp [Fin.sum_univ_four, Fin.sum_univ_three]
      have hcomm : ∀ y : Fin 3 → ℝ, ∑ k : Fin 3, y k * x k = ∑ k : Fin 3, x k * y k :=
        fun y => Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hconv_dot : ∀ y ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)),
          ∑ k : Fin 3, y k * x k ≤ 1 := by
        intro y hy
        rw [hcomm]
        refine convexHull_min ?_ (convex_dot_le x 1) hy
        rintro _ ⟨r, rfl⟩
        change ∑ k : Fin 3, x k * aprilePolarRows N hN r k ≤ 1
        rw [← hcomm]; exact hx r
      have hcross := crossMid_mem_convexHull_polar N hN
      have hpair : ∀ (a b : Fin 3 → ℝ),
          (a ∈ Set.range (fun i => s1pPt (aprileT N hN i)) ∨
           a ∈ Set.range (fun i => s2pPt (aprileT N hN i))) →
          (b ∈ Set.range (fun j => s1mPt (aprileS N hN j)) ∨
           b ∈ Set.range (fun j => s2mPt (aprileS N hN j))) →
          (∑ k : Fin 3, b k * x k) - 1 ≤ 1 - ∑ k : Fin 3, a k * x k := by
        intro a b ha hb
        have hmid_le : ∑ k : Fin 3, ((1 / 2 : ℝ) • (a + b)) k * x k ≤ 1 := by
          rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · rw [← capPt1_eq_mid]
            have h : ∑ k : Fin 3, aprilePolarRows N hN ((polarIdx N).symm (Sum.inr (Sum.inl (i, j)))) k * x k ≤ 1 :=
              hx ((polarIdx N).symm (Sum.inr (Sum.inl (i, j))))
            rwa [aprilePolarRows_cap1] at h
          · exact hconv_dot _ (hcross.2.2.1 i j)
          · exact hconv_dot _ (hcross.2.2.2 i j)
          · rw [← capPt2_eq_mid]
            have h : ∑ k : Fin 3, aprilePolarRows N hN ((polarIdx N).symm (Sum.inr (Sum.inr (i, j)))) k * x k ≤ 1 :=
              hx ((polarIdx N).symm (Sum.inr (Sum.inr (i, j))))
            rwa [aprilePolarRows_cap2] at h
        have hlin : ∑ k : Fin 3, ((1 / 2 : ℝ) • (a + b)) k * x k =
            (1 / 2 : ℝ) * ((∑ k : Fin 3, a k * x k) + (∑ k : Fin 3, b k * x k)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
        linarith
      let loSet : Finset (Fin N ⊕ Fin N) := Finset.univ
      let loFn : Fin N ⊕ Fin N → ℝ :=
        Sum.elim (fun j => (∑ k : Fin 3, s1mPt (aprileS N hN j) k * x k) - 1)
                 (fun j => (∑ k : Fin 3, s2mPt (aprileS N hN j) k * x k) - 1)
      have hne_lo : loSet.Nonempty := ⟨Sum.inl ⟨0, by omega⟩, Finset.mem_univ _⟩
      let z0 : ℝ := loSet.sup' hne_lo loFn
      have hz0_ge : ∀ u : Fin N ⊕ Fin N, loFn u ≤ z0 := fun u => Finset.le_sup' loFn (Finset.mem_univ u)
      have hz0_le : ∀ (a : Fin 3 → ℝ),
          (a ∈ Set.range (fun i => s1pPt (aprileT N hN i)) ∨
           a ∈ Set.range (fun i => s2pPt (aprileT N hN i))) →
          z0 ≤ 1 - ∑ k : Fin 3, a k * x k := by
        intro a ha
        refine Finset.sup'_le hne_lo _ fun u _ => ?_
        rcases u with j | j
        · exact hpair a _ ha (Or.inl ⟨j, rfl⟩)
        · exact hpair a _ ha (Or.inr ⟨j, rfl⟩)
      let w : Fin 4 → ℝ := ![x 0, x 1, x 2, z0]
      refine ⟨w, fun q => Fin.elim0 q, fun s => ?_, ?_⟩
      · dsimp only [Qrows]
        rcases qIdx s with k0 | ⟨⟨i | j⟩ | ⟨i | j⟩⟩ <;> dsimp only
        · rw [hdot3 (B8 k0) 0 z0, zero_mul, add_zero]
          have h : ∑ k : Fin 3, aprilePolarRows N hN ((polarIdx N).symm (Sum.inl k0)) k * x k ≤ 1 :=
            hx ((polarIdx N).symm (Sum.inl k0))
          rwa [aprilePolarRows_B8] at h
        · rw [hdot3 _ 1 z0, one_mul]
          linarith [hz0_le _ (Or.inl ⟨i, rfl⟩)]
        · rw [hdot3 _ (-1) z0]
          have h := hz0_ge (Sum.inl j); dsimp [loFn] at h; linarith
        · rw [hdot3 _ 1 z0, one_mul]
          linarith [hz0_le _ (Or.inr ⟨i, rfl⟩)]
        · rw [hdot3 _ (-1) z0]
          have h := hz0_ge (Sum.inr j); dsimp [loFn] at h; linarith
      · ext a; fin_cases a <;> simp [w, Fin.sum_univ_four] }

/-- **Canonical `Q_N` Upper Bound (`∀ N ≥ 2`):**
    `xdExtra (aprilePolytope N hN) (4 * N + 8) ≤ 1`. -/
theorem aprilePolytope_xdExtra_le_one :
    ∀ (N : ℕ) (hN : 2 ≤ N), xdExtra (aprilePolytope N hN) (4 * N + 8) ≤ 1 := by
  intro N hN
  let EF := aprilePolytopeEF N hN
  have hdim : efDim EF ≤ 4 := by
    unfold efDim
    have hle := Submodule.finrank_le (vectorSpan ℝ EF.polySet)
    rw [Module.finrank_fin_fun] at hle
    exact hle
  have htot : xdTotal (aprilePolytope N hN) (4 * N + 8) ≤ 4 :=
    le_trans (Nat.sInf_le ⟨EF, rfl⟩) hdim
  unfold xdExtra
  omega

/-- Existence of a size-`(4 * N + 8)` nonnegative factorization of `slackMatrix (aprilePolytope N hN)`
    with `kerInterColDim ≤ 1` (used directly by Theorem 4). -/
lemma aprilePolytope_exists_fact_le_one (N : ℕ) (hN : 2 ≤ N) :
    ∃ r₀ ≤ 4 * N + 8, ∃ F₀ : NonnegFact (slackMatrix (aprilePolytope N hN)) r₀,
      kerInterColDim F₀.T F₀.U ≤ 1 := by
  let EF := aprilePolytopeEF N hN
  obtain ⟨F₀, hF₀⟩ := polyhedralEF_to_nonnegFact (aprilePolytope_hasStrictInterior N hN) (by omega) EF
  have hdim : efDim EF ≤ 4 := by
    unfold efDim
    have hle := Submodule.finrank_le (vectorSpan ℝ EF.polySet)
    rw [Module.finrank_fin_fun] at hle
    exact hle
  have hrkS := slackMatrix_rank (aprilePolytope N hN) (aprilePolytope_hasStrictInterior N hN) (by omega)
  have hrkU := rank_U_eq_rank_S_add_kerInterCol F₀
  refine ⟨EF.r, EF.hr, F₀, ?_⟩
  omega

end AprilePolytopeConstruction

/-! ## Section 2: Step 3.1 — Normalized 4D Lift `Q'° ⊂ ℝ⁴` & `k < 2N²+8 → 1 ≤ xdExtra` -/

section Step31Lift

private lemma mem_span_fin_range_iff {m n : ℕ} (v : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    x ∈ Submodule.span ℝ (Set.range v) ↔ ∃ c : Fin m → ℝ, ∑ t : Fin m, c t • v t = x := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c => ∑ t : Fin m, c t • v t
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hrange : LinearMap.range L = Submodule.span ℝ (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      change (∑ t : Fin m, c t • v t) ∈ Submodule.span ℝ (Set.range v)
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      refine ⟨Pi.single t 1, ?_⟩
      simp [L, Pi.single_apply]
  rw [← hrange, LinearMap.mem_range]; rfl

/-- Direct Farkas polar membership without Bipolar Theorem:
    any `q ∈ ℝ³` satisfying `⟨q, v_j⟩ ≤ 1` for every vertex `v_j` of `P_N` lies in `conv(P_N°)`. -/
lemma aprile_farkas_polar_mem (N : ℕ) (hN : 2 ≤ N) (q : Fin 3 → ℝ)
    (hle : ∀ j : Fin (aprileVertCount N hN), ∑ k : Fin 3, q k * (aprilePolytope N hN).vert j k ≤ 1) :
    q ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) := by
  let P := aprilePolytope N hN
  have hpoly : ∀ y : Fin 3 → ℝ, (∀ j : Fin 0, ∑ l : Fin 3, (Fin.elim0 j : Fin 3 → ℝ) l * y l = (Fin.elim0 j : ℝ)) →
      (∀ r : Fin (2 * N ^ 2 + 8), ∑ l : Fin 3, P.A r l * y l ≤ 1) →
      ∑ l : Fin 3, q l * y l ≤ 1 := by
    intro y _ hy
    obtain ⟨w, hw0, hw1, hwy⟩ := (mem_polySet_iff_convexComb P y).mp hy
    calc ∑ l : Fin 3, q l * y l
        = ∑ l : Fin 3, q l * (∑ j, w j * P.vert j l) :=
          Finset.sum_congr rfl fun l _ => by rw [hwy l]
      _ = ∑ j, w j * (∑ l : Fin 3, q l * P.vert j l) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ j, w j * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (hw0 j)
      _ = 1 := by simp [hw1]
  obtain ⟨_, lam, δ, hlam, hδ, hq_eq, h1_eq⟩ :=
    affine_farkas_system (p := 0) (fun j : Fin 0 => (Fin.elim0 j : Fin 3 → ℝ))
      (fun j : Fin 0 => (Fin.elim0 j : ℝ)) P.A (fun _ => 1) q 1
      ⟨0, fun j => Fin.elim0 j, fun r => by simp⟩ hpoly
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, mul_one] at hq_eq h1_eq
  obtain ⟨μ, hμpos, hμ1, hμ0⟩ := aprilePolytope_zero_pos_comb N hN
  let w : Fin (2 * N ^ 2 + 8) → ℝ := fun r => lam r + δ * μ r
  have hw0 : ∀ r, 0 ≤ w r := fun r => add_nonneg (hlam r) (mul_nonneg hδ (le_of_lt (hμpos r)))
  have hw1 : ∑ r, w r = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hμ1, mul_one]; linarith
  rw [convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, w, fun r _ => hw0 r, hw1, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination Finset.univ _ w hw1]
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  change (∑ r, lam r * P.A r k) + δ * (∑ r, μ r * P.A r k) = q k
  rw [hμ0 k, mul_zero, add_zero, ← hq_eq k]

/-- The 4 basis vectors `{1, vert · 0, vert · 1, vert · 2}` span `rowSpace(slackMatrix P_N)`
    and are linearly independent in `Fin n → ℝ`. -/
lemma slackMatrix_rowSpace_basis (N : ℕ) (hN : 2 ≤ N) :
    let P := aprilePolytope N hN
    let n := aprileVertCount N hN
    let b : Fin 4 → (Fin n → ℝ) := ![fun _ => 1, fun j => P.vert j 0, fun j => P.vert j 1, fun j => P.vert j 2]
    LinearMap.range (slackMatrix P)ᵀ.mulVecLin = Submodule.span ℝ (Set.range b) ∧
    LinearIndependent ℝ b := by
  intro P n b
  let S := slackMatrix P
  have hrkST : Module.finrank ℝ (LinearMap.range Sᵀ.mulVecLin) = 4 := by
    change Sᵀ.rank = 4
    rw [Matrix.rank_transpose]
    exact slackMatrix_rank P (aprilePolytope_hasStrictInterior N hN) (by omega)
  have hb0 : b 0 = fun _ => 1 := rfl
  have hb1 : b 1 = fun j => P.vert j 0 := rfl
  have hb2 : b 2 = fun j => P.vert j 1 := rfl
  have hb3 : b 3 = fun j => P.vert j 2 := rfl
  have hPb : ∀ i, P.b i = 1 := fun _ => rfl
  have hle : LinearMap.range Sᵀ.mulVecLin ≤ Submodule.span ℝ (Set.range b) := by
    rintro _ ⟨v, rfl⟩
    have hdecomp : Sᵀ.mulVecLin v =
        (∑ i, v i) • b 0 - (∑ i, v i * P.A i 0) • b 1 -
        (∑ i, v i * P.A i 1) • b 2 - (∑ i, v i * P.A i 2) • b 3 := by
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        S, slackMatrix, hPb, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hb0, hb1, hb2, hb3, Fin.sum_univ_three, sub_mul, add_mul, one_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h0 : ∑ i, P.A i 0 * P.vert j 0 * v i = (∑ i, v i * P.A i 0) * P.vert j 0 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      have h1 : ∑ i, P.A i 1 * P.vert j 1 * v i = (∑ i, v i * P.A i 1) * P.vert j 1 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : ∑ i, P.A i 2 * P.vert j 2 * v i = (∑ i, v i * P.A i 2) * P.vert j 2 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h0, h1, h2]; ring
    rw [hdecomp]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c => ∑ t : Fin 4, c t • b t
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [Finset.smul_sum, smul_smul] }
  have hrange_L : LinearMap.range L = Submodule.span ℝ (Set.range b) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      change (∑ t : Fin 4, c t • b t) ∈ Submodule.span ℝ (Set.range b)
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      refine ⟨Pi.single t 1, ?_⟩
      simp [L, Pi.single_apply]
  have hspan_le : Module.finrank ℝ (Submodule.span ℝ (Set.range b)) ≤ 4 := by
    rw [← hrange_L]
    exact (LinearMap.finrank_range_le L).trans (by rw [Module.finrank_fin_fun])
  have hfin_ge : 4 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range b)) :=
    le_trans hrkST.ge (Submodule.finrank_mono hle)
  have hfin_eq : Module.finrank ℝ (Submodule.span ℝ (Set.range b)) = 4 :=
    le_antisymm hspan_le hfin_ge
  have hEq : LinearMap.range Sᵀ.mulVecLin = Submodule.span ℝ (Set.range b) :=
    Submodule.eq_of_le_of_finrank_eq hle (hrkST.trans hfin_eq.symm)
  have hker0 : Module.finrank ℝ (LinearMap.ker L) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hrange_L, hfin_eq, Module.finrank_fin_fun] at hrn
    omega
  have hker_bot : LinearMap.ker L = ⊥ := Submodule.finrank_eq_zero.mp hker0
  have hLI : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : c ∈ LinearMap.ker L := hc
    rw [hker_bot, Submodule.mem_bot] at hmem
    exact fun t => congr_fun hmem t
  exact ⟨hEq, hLI⟩

/-- **No-Extra-Dimension Barrier (`rank(U) = 4 ⇒ r ≥ 2 N² + 8`):**
    Any nonnegative factorization `S(P_N) = T * U` with `kerInterColDim T U = 0` must have
    size `r ≥ 2 * N² + 8`. (Yields Regime 2 of Theorem 4 and rules out `rank(U) = 4` in Step 3.1.) -/
theorem rank_four_implies_r_ge_m :
    ∀ (N : ℕ) (hN : 2 ≤ N) {r : ℕ} (F : NonnegFact (slackMatrix (aprilePolytope N hN)) r),
      kerInterColDim F.T F.U = 0 → 2 * N ^ 2 + 8 ≤ r := by
  intro N hN r F hker0
  let P := aprilePolytope N hN
  let S := slackMatrix P
  obtain ⟨r₁, F₁, hr₁, _, hker₁, hUpos⟩ := F.eliminateZeroRows
  have hker₁0 : kerInterColDim F₁.T F₁.U = 0 := by omega
  have hrkS : S.rank = 4 := slackMatrix_rank P (aprilePolytope_hasStrictInterior N hN) (by omega)
  have hrkU₁ : F₁.U.rank = 4 := by
    have h := rank_U_eq_rank_S_add_kerInterCol F₁
    dsimp only [S, P] at hrkS; omega
  have hrow_le : LinearMap.range Sᵀ.mulVecLin ≤ LinearMap.range F₁.Uᵀ.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨F₁.Tᵀ.mulVecLin v, ?_⟩
    have htr : Sᵀ = F₁.Uᵀ * F₁.Tᵀ := by rw [← Matrix.transpose_mul, F₁.mul_eq]
    rw [htr, Matrix.mulVecLin_mul]; rfl
  have hrow_eq : LinearMap.range F₁.Uᵀ.mulVecLin = LinearMap.range Sᵀ.mulVecLin := by
    refine (Submodule.eq_of_le_of_finrank_eq hrow_le ?_).symm
    change Sᵀ.rank = F₁.Uᵀ.rank
    rw [Matrix.rank_transpose, Matrix.rank_transpose, hrkS, hrkU₁]
  obtain ⟨hS_span, hLI⟩ := slackMatrix_rowSpace_basis N hN
  let b : Fin 4 → (Fin (aprileVertCount N hN) → ℝ) :=
    ![fun _ => 1, fun j => P.vert j 0, fun j => P.vert j 1, fun j => P.vert j 2]
  have hrow_mem : ∀ l : Fin r₁, (fun j => F₁.U l j) ∈ Submodule.span ℝ (Set.range b) := by
    intro l
    rw [← hS_span, ← hrow_eq]
    refine ⟨Pi.single l 1, ?_⟩
    ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hcoeff : ∀ l : Fin r₁, ∃ c : Fin 4 → ℝ,
      ∀ j, F₁.U l j = c 0 - (c 1 * P.vert j 0 + c 2 * P.vert j 1 + c 3 * P.vert j 2) := by
    intro l
    have hm := hrow_mem l
    rw [mem_span_fin_range_iff] at hm
    rcases hm with ⟨a, ha⟩
    refine ⟨![a 0, -a 1, -a 2, -a 3], fun j => ?_⟩
    have hj := congr_fun ha j
    simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj ⊢
    linarith
  choose c hc using hcoeff
  obtain ⟨μ, hμpos, hμ1, hμ0⟩ := aprilePolytope_zero_pos_vert_comb N hN
  have hc0_pos : ∀ l : Fin r₁, 0 < c l 0 := by
    intro l
    have hsum : ∑ j, μ j * F₁.U l j = c l 0 := by
      simp_rw [hc l, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h0 : ∑ j, μ j * c l 0 = c l 0 := by rw [← Finset.sum_mul, hμ1, one_mul]
      have h1 : ∑ j, μ j * (c l 1 * P.vert j 0) = 0 := by
        rw [show (∑ j, μ j * (c l 1 * P.vert j 0)) = c l 1 * ∑ j, μ j * P.vert j 0 from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hμ0 0, mul_zero]
      have h2 : ∑ j, μ j * (c l 2 * P.vert j 1) = 0 := by
        rw [show (∑ j, μ j * (c l 2 * P.vert j 1)) = c l 2 * ∑ j, μ j * P.vert j 1 from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hμ0 1, mul_zero]
      have h3 : ∑ j, μ j * (c l 3 * P.vert j 2) = 0 := by
        rw [show (∑ j, μ j * (c l 3 * P.vert j 2)) = c l 3 * ∑ j, μ j * P.vert j 2 from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hμ0 2, mul_zero]
      linarith
    rw [← hsum]
    obtain ⟨j₀, hj₀⟩ := hUpos l
    exact lt_of_lt_of_le (mul_pos (hμpos j₀) hj₀)
      (Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hμpos j)) (F₁.U_nonneg l j)) (Finset.mem_univ j₀))
  let q : Fin r₁ → Fin 3 → ℝ := fun l => ![c l 1 / c l 0, c l 2 / c l 0, c l 3 / c l 0]
  have hq_polar : ∀ l : Fin r₁, q l ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) := by
    intro l
    refine aprile_farkas_polar_mem N hN (q l) fun j => ?_
    have hnn := F₁.U_nonneg l j
    rw [hc l j] at hnn
    have hp := hc0_pos l
    simp only [Fin.sum_univ_three, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hdiv : (c l 1 * P.vert j 0 + c l 2 * P.vert j 1 + c l 3 * P.vert j 2) / c l 0 ≤ 1 :=
      (div_le_one hp).mpr (by linarith)
    linarith [show c l 1 / c l 0 * P.vert j 0 + c l 2 / c l 0 * P.vert j 1 + c l 3 / c l 0 * P.vert j 2 =
      (c l 1 * P.vert j 0 + c l 2 * P.vert j 1 + c l 3 * P.vert j 2) / c l 0 by ring]
  let T₁ : Matrix (Fin (2 * N ^ 2 + 8)) (Fin r₁) ℝ := fun i l => F₁.T i l * c l 0
  have hT₁_eq : ∀ i : Fin (2 * N ^ 2 + 8),
      (∑ l, T₁ i l = 1) ∧ ∑ l, T₁ i l • q l = aprilePolarRows N hN i := by
    intro i
    let coeffs : Fin 4 → ℝ :=
      ![(∑ l, T₁ i l) - 1,
        aprilePolarRows N hN i 0 - ∑ l, T₁ i l * q l 0,
        aprilePolarRows N hN i 1 - ∑ l, T₁ i l * q l 1,
        aprilePolarRows N hN i 2 - ∑ l, T₁ i l * q l 2]
    have hcomb : ∑ t : Fin 4, coeffs t • b t = 0 := by
      ext j
      have hmul := congr_fun (congr_fun F₁.mul_eq i) j
      simp only [Matrix.mul_apply, S, slackMatrix, aprilePolytope_b_eq_one,
        Finset.sum_apply, Fin.sum_univ_four, Fin.sum_univ_three, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, coeffs, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmul ⊢
      have hUsum : ∑ l : Fin r₁, F₁.T i l * F₁.U l j =
          (∑ l, T₁ i l) - (∑ l, T₁ i l * q l 0) * P.vert j 0 -
          (∑ l, T₁ i l * q l 1) * P.vert j 1 - (∑ l, T₁ i l * q l 2) * P.vert j 2 := by
        have hterm : ∀ l : Fin r₁, F₁.T i l * F₁.U l j =
            T₁ i l - (T₁ i l * q l 0) * P.vert j 0 - (T₁ i l * q l 1) * P.vert j 1 -
              (T₁ i l * q l 2) * P.vert j 2 := fun l => by
          rw [hc l j]
          have hne := ne_of_gt (hc0_pos l)
          simp only [T₁, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hne]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change ((∑ l, T₁ i l) - 1) * 1 + (P.A i 0 - ∑ l, T₁ i l * q l 0) * P.vert j 0 +
        (P.A i 1 - ∑ l, T₁ i l * q l 1) * P.vert j 1 + (P.A i 2 - ∑ l, T₁ i l * q l 2) * P.vert j 2 = 0
      linarith
    have hzero := (Fintype.linearIndependent_iff.mp hLI) coeffs hcomb
    have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2; have h3 := hzero 3
    simp only [coeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    refine ⟨by linarith, ?_⟩
    ext k; fin_cases k <;> simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] <;> linarith
  have hex_hit : ∀ i : Fin (2 * N ^ 2 + 8), ∃ l : Fin r₁, q l = aprilePolarRows N hN i := by
    intro i
    obtain ⟨hsum1, hvec⟩ := hT₁_eq i
    have hnn : ∀ l ∈ Finset.univ, 0 ≤ T₁ i l := fun l _ => mul_nonneg (F₁.T_nonneg i l) (le_of_lt (hc0_pos l))
    have hex_pos : ∃ l : Fin r₁, 0 < T₁ i l := by
      by_contra hall; push Not at hall
      have h0 : ∑ l : Fin r₁, T₁ i l = 0 := Finset.sum_eq_zero fun l _ => le_antisymm (hall l) (hnn l (Finset.mem_univ _))
      linarith
    obtain ⟨l, hl⟩ := hex_pos
    exact ⟨l, aprilePolarRows_extreme_comb N hN i Finset.univ (T₁ i) q hnn hsum1 (fun l _ => hq_polar l) hvec l (Finset.mem_univ _) hl⟩
  choose f hf using hex_hit
  have hf_inj : Function.Injective f := fun i1 i2 h =>
    aprilePolarRows_injective N hN ((hf i1).symm.trans (h ▸ hf i2))
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Immediate corollary for Theorem 4 Regime 2: every factorization of size `r < 2 N² + 8` has
    `1 ≤ r - rank(T)`. -/
lemma aprilePolytope_nullity_ge_one (N : ℕ) (hN : 2 ≤ N) {r : ℕ}
    (F : NonnegFact (slackMatrix (aprilePolytope N hN)) r) (hr : r < 2 * N ^ 2 + 8) :
    1 ≤ r - F.T.rank := by
  have hk : 1 ≤ kerInterColDim F.T F.U := by
    by_contra h0
    have hz : kerInterColDim F.T F.U = 0 := by omega
    have hge := rank_four_implies_r_ge_m N hN F hz
    omega
  exact le_trans hk (kerInterCol_le_nullity F)

/-- **Step 3.1 (`step31_lift_normalized_Qprime`):**
    Any nonnegative factorization `S(P_N) = T' * U'` of size `r' < 2 * N² + 8` with
    `r' - rank(T') ≤ 1` reduces to a normalized 4D lift `(r₁, T₁, q')` with `r₁ ≤ r'`,
    `finrank(ker T₁) = 1`, `T₁ ≥ 0`, `∑_l T₁ i l = 1`, `∑_l T₁ i l • q'_l = (p_i, 0)`,
    and `conv(q') ∩ {x₃ = 0} ⊆ conv(P_N°) × {0}` (direct via Farkas, no Bipolar Theorem). -/
theorem step31_lift_normalized_Qprime :
    ∀ (N : ℕ) (hN : 2 ≤ N) {r' : ℕ} (F : NonnegFact (slackMatrix (aprilePolytope N hN)) r'),
      r' < 2 * N ^ 2 + 8 → r' - F.T.rank ≤ 1 →
      ∃ (r₁ : ℕ) (T₁ : Matrix (Fin (2 * N ^ 2 + 8)) (Fin r₁) ℝ) (q' : Fin r₁ → Fin 4 → ℝ),
        r₁ ≤ r' ∧
        Module.finrank ℝ (LinearMap.ker T₁.mulVecLin) = 1 ∧
        (∀ i l, 0 ≤ T₁ i l) ∧
        (∀ i, ∑ l, T₁ i l = 1) ∧
        (∀ i, (∀ k : Fin 3, ∑ l, T₁ i l * q' l k.castSucc = aprilePolarRows N hN i k) ∧
              ∑ l, T₁ i l * q' l 3 = 0) ∧
        (∀ y : Fin 4 → ℝ, y ∈ convexHull ℝ (Set.range q') → y 3 = 0 →
          (fun k : Fin 3 => y k.castSucc) ∈ convexHull ℝ (Set.range (aprilePolarRows N hN))) := by
  intro N hN r' F hr'_lt hnull
  let P := aprilePolytope N hN
  let S := slackMatrix P
  let n := aprileVertCount N hN
  obtain ⟨r₁, F₁, hr₁_le, hnull₁, _, hUpos⟩ := F.eliminateZeroRows
  have hr₁_lt : r₁ < 2 * N ^ 2 + 8 := lt_of_le_of_lt hr₁_le hr'_lt
  have hker₁_ge : 1 ≤ kerInterColDim F₁.T F₁.U := by
    by_contra h0; have hz : kerInterColDim F₁.T F₁.U = 0 := by omega
    exact absurd (rank_four_implies_r_ge_m N hN F₁ hz) (by omega)
  have hker₁_le : kerInterColDim F₁.T F₁.U ≤ r₁ - F₁.T.rank := kerInterCol_le_nullity F₁
  have hker₁_eq : kerInterColDim F₁.T F₁.U = 1 := by omega
  have hnull₁_eq : r₁ - F₁.T.rank = 1 := by omega
  have hrkS : S.rank = 4 := slackMatrix_rank P (aprilePolytope_hasStrictInterior N hN) (by omega)
  have hrkU₁ : F₁.U.rank = 5 := by
    have h := rank_U_eq_rank_S_add_kerInterCol F₁
    dsimp only [S, P] at hrkS; omega
  have hrow_le : LinearMap.range Sᵀ.mulVecLin ≤ LinearMap.range F₁.Uᵀ.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨F₁.Tᵀ.mulVecLin v, ?_⟩
    have htr : Sᵀ = F₁.Uᵀ * F₁.Tᵀ := by rw [← Matrix.transpose_mul, F₁.mul_eq]
    rw [htr, Matrix.mulVecLin_mul]; rfl
  have hdim_S : Module.finrank ℝ (LinearMap.range Sᵀ.mulVecLin) = 4 := by
    change Sᵀ.rank = 4; rw [Matrix.rank_transpose]; exact hrkS
  have hdim_U : Module.finrank ℝ (LinearMap.range F₁.Uᵀ.mulVecLin) = 5 := by
    change F₁.Uᵀ.rank = 5; rw [Matrix.rank_transpose]; exact hrkU₁
  have hex_z0 : ∃ z₀ ∈ LinearMap.range F₁.Uᵀ.mulVecLin, z₀ ∉ LinearMap.range Sᵀ.mulVecLin := by
    by_contra hall; push Not at hall
    have heq : LinearMap.range F₁.Uᵀ.mulVecLin = LinearMap.range Sᵀ.mulVecLin :=
      le_antisymm hall hrow_le
    rw [heq, hdim_S] at hdim_U; omega
  obtain ⟨z₀, hz₀U, hz₀nS⟩ := hex_z0
  obtain ⟨μ, hμpos, hμ1, hμ0⟩ := aprilePolytope_zero_pos_vert_comb N hN
  obtain ⟨hS_span, hLI4⟩ := slackMatrix_rowSpace_basis N hN
  let b4 : Fin 4 → (Fin n → ℝ) :=
    ![fun _ => 1, fun j => P.vert j 0, fun j => P.vert j 1, fun j => P.vert j 2]
  have hone_in_S : (fun _ : Fin n => (1 : ℝ)) ∈ LinearMap.range Sᵀ.mulVecLin := by
    rw [hS_span]; exact Submodule.subset_span ⟨0, rfl⟩
  let zmean : ℝ := ∑ j, μ j * z₀ j
  let z : Fin n → ℝ := fun j => z₀ j - zmean
  have hz_mean0 : ∑ j, μ j * z j = 0 := by
    simp only [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ1, one_mul, zmean]; ring
  have hzU : z ∈ LinearMap.range F₁.Uᵀ.mulVecLin := by
    have heq : z = z₀ - zmean • (fun _ : Fin n => (1 : ℝ)) := by ext j; simp [z]
    rw [heq]
    exact Submodule.sub_mem _ hz₀U (Submodule.smul_mem _ _ (hrow_le hone_in_S))
  have hznS : z ∉ LinearMap.range Sᵀ.mulVecLin := by
    intro hzS
    apply hz₀nS
    have heq : z₀ = z + zmean • (fun _ : Fin n => (1 : ℝ)) := by ext j; simp [z]
    rw [heq]
    exact Submodule.add_mem _ hzS (Submodule.smul_mem _ _ hone_in_S)
  let b5 : Fin 5 → (Fin n → ℝ) :=
    ![fun _ => 1, fun j => P.vert j 0, fun j => P.vert j 1, fun j => P.vert j 2, z]
  have hspan5_le : Submodule.span ℝ (Set.range b5) ≤ LinearMap.range F₁.Uᵀ.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    fin_cases t
    · exact hrow_le hone_in_S
    · exact hrow_le (hS_span ▸ Submodule.subset_span ⟨1, rfl⟩)
    · exact hrow_le (hS_span ▸ Submodule.subset_span ⟨2, rfl⟩)
    · exact hrow_le (hS_span ▸ Submodule.subset_span ⟨3, rfl⟩)
    · exact hzU
  have hLI5 : LinearIndependent ℝ b5 := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have ha4 : a 4 = 0 := by
      by_contra hne
      apply hznS
      rw [hS_span, mem_span_fin_range_iff]
      refine ⟨fun t => -(a t.castSucc / a 4), ?_⟩
      ext j
      have hj := congr_fun ha j
      have hcs2 : (Fin.castSucc (2 : Fin 4) : Fin 5) = 2 := rfl
      have hcs3 : (Fin.castSucc (3 : Fin 4) : Fin 5) = 3 := rfl
      simp only [Finset.sum_apply, Fin.sum_univ_five, Fin.sum_univ_four, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, b5, Fin.castSucc_zero, Fin.castSucc_one, hcs2, hcs3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj ⊢
      change -(a 0 / a 4) * 1 + -(a 1 / a 4) * P.vert j 0 +
          -(a 2 / a 4) * P.vert j 1 + -(a 3 / a 4) * P.vert j 2 = z j
      have hcalc : -(a 0 / a 4) * 1 + -(a 1 / a 4) * P.vert j 0 +
          -(a 2 / a 4) * P.vert j 1 + -(a 3 / a 4) * P.vert j 2 =
          -(a 0 * 1 + a 1 * P.vert j 0 + a 2 * P.vert j 1 + a 3 * P.vert j 2) / a 4 := by ring
      rw [hcalc]
      have : a 0 * 1 + a 1 * P.vert j 0 + a 2 * P.vert j 1 + a 3 * P.vert j 2 = -(a 4 * z j) := by linarith
      rw [this, neg_neg, mul_div_cancel_left₀ _ hne]
    have hcomb4 : ∑ t : Fin 4, a t.castSucc • b4 t = 0 := by
      ext j
      have hj := congr_fun ha j
      simp only [Finset.sum_apply, Fin.sum_univ_five, Fin.sum_univ_four, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, b4, b5, ha4, zero_mul, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj ⊢
      exact hj
    have h04 := (Fintype.linearIndependent_iff.mp hLI4) (fun t => a t.castSucc) hcomb4
    intro t
    fin_cases t
    · exact h04 0
    · exact h04 1
    · exact h04 2
    · exact h04 3
    · exact ha4
  have hrow5_eq : LinearMap.range F₁.Uᵀ.mulVecLin = Submodule.span ℝ (Set.range b5) := by
    refine (Submodule.eq_of_le_of_finrank_eq hspan5_le ?_).symm
    rw [finrank_span_eq_card hLI5, Fintype.card_fin, hdim_U]
  have hcoeff5 : ∀ l : Fin r₁, ∃ c : Fin 5 → ℝ,
      ∀ j, F₁.U l j = c 0 - (c 1 * P.vert j 0 + c 2 * P.vert j 1 + c 3 * P.vert j 2 + c 4 * z j) := by
    intro l
    have hm : (fun j => F₁.U l j) ∈ Submodule.span ℝ (Set.range b5) := by
      rw [← hrow5_eq]; refine ⟨Pi.single l 1, ?_⟩
      ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [mem_span_fin_range_iff] at hm
    rcases hm with ⟨a, ha⟩
    refine ⟨![a 0, -a 1, -a 2, -a 3, -a 4], fun j => ?_⟩
    have hj := congr_fun ha j
    simp only [Finset.sum_apply, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul, b5,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hj ⊢
    linarith
  choose c hc using hcoeff5
  have hc0_pos : ∀ l : Fin r₁, 0 < c l 0 := by
    intro l
    have hsum : ∑ j, μ j * F₁.U l j = c l 0 := by
      simp_rw [hc l, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h0 : ∑ j, μ j * c l 0 = c l 0 := by rw [← Finset.sum_mul, hμ1, one_mul]
      have h1 : ∑ j, μ j * (c l 1 * P.vert j 0) = 0 := by
        rw [show (∑ j, μ j * (c l 1 * P.vert j 0)) = c l 1 * ∑ j, μ j * P.vert j 0 from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hμ0 0, mul_zero]
      have h2 : ∑ j, μ j * (c l 2 * P.vert j 1) = 0 := by
        rw [show (∑ j, μ j * (c l 2 * P.vert j 1)) = c l 2 * ∑ j, μ j * P.vert j 1 from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hμ0 1, mul_zero]
      have h3 : ∑ j, μ j * (c l 3 * P.vert j 2) = 0 := by
        rw [show (∑ j, μ j * (c l 3 * P.vert j 2)) = c l 3 * ∑ j, μ j * P.vert j 2 from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hμ0 2, mul_zero]
      have h4 : ∑ j, μ j * (c l 4 * z j) = 0 := by
        rw [show (∑ j, μ j * (c l 4 * z j)) = c l 4 * ∑ j, μ j * z j from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hz_mean0, mul_zero]
      linarith
    rw [← hsum]
    obtain ⟨j₀, hj₀⟩ := hUpos l
    exact lt_of_lt_of_le (mul_pos (hμpos j₀) hj₀)
      (Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hμpos j)) (F₁.U_nonneg l j)) (Finset.mem_univ j₀))
  let T₁ : Matrix (Fin (2 * N ^ 2 + 8)) (Fin r₁) ℝ := fun i l => F₁.T i l * c l 0
  let q' : Fin r₁ → Fin 4 → ℝ := fun l => ![c l 1 / c l 0, c l 2 / c l 0, c l 3 / c l 0, c l 4 / c l 0]
  have hker_eq : Module.finrank ℝ (LinearMap.ker T₁.mulVecLin) = 1 := by
    let eKer : LinearMap.ker T₁.mulVecLin ≃ₗ[ℝ] LinearMap.ker F₁.T.mulVecLin :=
      { toFun := fun ⟨v, hv⟩ => ⟨fun l => c l 0 * v l, by
          rw [LinearMap.mem_ker]; ext i
          have hi := congr_fun hv i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, T₁, Pi.zero_apply] at hi ⊢
          convert hi using 1; exact Finset.sum_congr rfl fun l _ => by ring⟩
        map_add' := fun _ _ => Subtype.ext (by ext l; simp [mul_add])
        map_smul' := fun s _ => Subtype.ext (by ext l; simp; ring)
        invFun := fun ⟨w, hw⟩ => ⟨fun l => w l / c l 0, by
          rw [LinearMap.mem_ker]; ext i
          have hi : ∑ l : Fin r₁, F₁.T i l * w l = 0 := congr_fun hw i
          change ∑ l : Fin r₁, (F₁.T i l * c l 0) * (w l / c l 0) = 0
          rw [← hi]; exact Finset.sum_congr rfl fun l _ => by
            rw [mul_assoc, mul_div_cancel₀ _ (ne_of_gt (hc0_pos l))]⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (by ext l; simp [mul_div_cancel_left₀ _ (ne_of_gt (hc0_pos l))])
        right_inv := fun ⟨w, _⟩ => Subtype.ext (by ext l; simp [mul_div_cancel₀ _ (ne_of_gt (hc0_pos l))]) }
    rw [LinearEquiv.finrank_eq eKer, ← sub_rank_eq_finrank_ker F₁.T, hnull₁_eq]
  have hT₁_rows : ∀ i : Fin (2 * N ^ 2 + 8),
      (∑ l, T₁ i l = 1) ∧
      ((∀ k : Fin 3, ∑ l, T₁ i l * q' l k.castSucc = aprilePolarRows N hN i k) ∧
       ∑ l, T₁ i l * q' l 3 = 0) := by
    intro i
    let coeffs : Fin 5 → ℝ :=
      ![(∑ l, T₁ i l) - 1,
        aprilePolarRows N hN i 0 - ∑ l, T₁ i l * q' l 0,
        aprilePolarRows N hN i 1 - ∑ l, T₁ i l * q' l 1,
        aprilePolarRows N hN i 2 - ∑ l, T₁ i l * q' l 2,
        -(∑ l, T₁ i l * q' l 3)]
    have hcomb : ∑ t : Fin 5, coeffs t • b5 t = 0 := by
      ext j
      have hmul := congr_fun (congr_fun F₁.mul_eq i) j
      simp only [Matrix.mul_apply, S, slackMatrix, aprilePolytope_b_eq_one,
        Finset.sum_apply, Fin.sum_univ_five, Fin.sum_univ_three, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, coeffs, b5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmul ⊢
      have hUsum : ∑ l : Fin r₁, F₁.T i l * F₁.U l j =
          (∑ l, T₁ i l) - (∑ l, T₁ i l * q' l 0) * P.vert j 0 -
          (∑ l, T₁ i l * q' l 1) * P.vert j 1 - (∑ l, T₁ i l * q' l 2) * P.vert j 2 -
          (∑ l, T₁ i l * q' l 3) * z j := by
        have hterm : ∀ l : Fin r₁, F₁.T i l * F₁.U l j =
            T₁ i l - (T₁ i l * q' l 0) * P.vert j 0 - (T₁ i l * q' l 1) * P.vert j 1 -
              (T₁ i l * q' l 2) * P.vert j 2 - (T₁ i l * q' l 3) * z j := fun l => by
          rw [hc l j]
          have hne := ne_of_gt (hc0_pos l)
          simp only [T₁, q', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hne]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change ((∑ l, T₁ i l) - 1) * 1 + (P.A i 0 - ∑ l, T₁ i l * q' l 0) * P.vert j 0 +
        (P.A i 1 - ∑ l, T₁ i l * q' l 1) * P.vert j 1 + (P.A i 2 - ∑ l, T₁ i l * q' l 2) * P.vert j 2 +
        -(∑ l, T₁ i l * q' l 3) * z j = 0
      linarith
    have hzero := (Fintype.linearIndependent_iff.mp hLI5) coeffs hcomb
    have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2; have h3 := hzero 3; have h4 := hzero 4
    simp only [coeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
    refine ⟨by linarith, ⟨fun k => ?_, by linarith⟩⟩
    fin_cases k
    · change ∑ l, T₁ i l * q' l 0 = aprilePolarRows N hN i 0; linarith
    · change ∑ l, T₁ i l * q' l 1 = aprilePolarRows N hN i 1; linarith
    · change ∑ l, T₁ i l * q' l 2 = aprilePolarRows N hN i 2; linarith
  refine ⟨r₁, T₁, q', hr₁_le, hker_eq,
    fun i l => mul_nonneg (F₁.T_nonneg i l) (le_of_lt (hc0_pos l)),
    fun i => (hT₁_rows i).1,
    fun i => (hT₁_rows i).2,
    fun y hy hy3 => ?_⟩
  refine aprile_farkas_polar_mem N hN (fun k => y k.castSucc) fun j => ?_
  rw [convexHull_range_eq_exists_affineCombination] at hy
  rcases hy with ⟨s, w, hw0, hw1, rfl⟩
  rw [Finset.affineCombination_eq_linear_combination s q' w hw1] at hy3 ⊢
  have hy3' : ∑ l ∈ s, w l * q' l 3 = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hy3
  have hge0 : 0 ≤ ∑ l ∈ s, w l * (F₁.U l j / c l 0) :=
    Finset.sum_nonneg fun l hl => mul_nonneg (hw0 l hl) (div_nonneg (F₁.U_nonneg l j) (le_of_lt (hc0_pos l)))
  have hrew : ∑ l ∈ s, w l * (F₁.U l j / c l 0) =
      1 - (∑ k : Fin 3, (∑ l ∈ s, w l • q' l) k.castSucc * P.vert j k) := by
    have hterm : ∀ l : Fin r₁, F₁.U l j / c l 0 =
        1 - (q' l 0 * P.vert j 0 + q' l 1 * P.vert j 1 + q' l 2 * P.vert j 2 + q' l 3 * z j) := fun l => by
      rw [hc l j]
      have hne := ne_of_gt (hc0_pos l)
      simp only [q', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hne]
    simp_rw [hterm, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_one, hw1]
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    have hz0 : ∑ l ∈ s, w l * (q' l 3 * z j) = 0 := by
      rw [show (∑ l ∈ s, w l * (q' l 3 * z j)) = (∑ l ∈ s, w l * q' l 3) * z j from by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring, hy3', zero_mul]
    have h0 : ∑ l ∈ s, w l * (q' l 0 * P.vert j 0) = ∑ l ∈ s, w l * q' l 0 * P.vert j 0 :=
      Finset.sum_congr rfl fun l _ => by ring
    have h1 : ∑ l ∈ s, w l * (q' l 1 * P.vert j 1) = ∑ l ∈ s, w l * q' l 1 * P.vert j 1 :=
      Finset.sum_congr rfl fun l _ => by ring
    have h2 : ∑ l ∈ s, w l * (q' l 2 * P.vert j 2) = ∑ l ∈ s, w l * q' l 2 * P.vert j 2 :=
      Finset.sum_congr rfl fun l _ => by ring
    change 1 - ((∑ l ∈ s, w l * (q' l 0 * P.vert j 0)) + (∑ l ∈ s, w l * (q' l 1 * P.vert j 1)) +
      (∑ l ∈ s, w l * (q' l 2 * P.vert j 2)) + ∑ l ∈ s, w l * (q' l 3 * z j)) =
      1 - ((∑ l ∈ s, w l * q' l 0 * P.vert j 0) + (∑ l ∈ s, w l * q' l 1 * P.vert j 1) +
      (∑ l ∈ s, w l * q' l 2 * P.vert j 2))
    rw [hz0, h0, h1, h2]; ring
  linarith

end Step31Lift

/-! ## Section 3: Step 3.2 — Minimal Extreme Set `E`, Pullback `Λ`, Convex-Splitting & `G₁, G₂` -/

section Step32Graphs

/-- Every finite set `X ⊂ ℝ⁴` contains a minimal generating subset `E ⊆ X` with
    `convexHull ℝ E = convexHull ℝ X` and `∀ u ∈ E, u ∉ convexHull ℝ (E.erase u)`. -/
lemma exists_minimal_generating_subset (X : Finset (Fin 4 → ℝ)) :
    ∃ E : Finset (Fin 4 → ℝ), E ⊆ X ∧
      convexHull ℝ (E : Set (Fin 4 → ℝ)) = convexHull ℝ (X : Set (Fin 4 → ℝ)) ∧
      ∀ u ∈ E, u ∉ convexHull ℝ ((E.erase u : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) := by
  classical
  have haux : ∀ (k : ℕ) (S : Finset (Fin 4 → ℝ)), S.card ≤ k →
      ∃ E : Finset (Fin 4 → ℝ), E ⊆ S ∧
        convexHull ℝ (E : Set (Fin 4 → ℝ)) = convexHull ℝ (S : Set (Fin 4 → ℝ)) ∧
        ∀ u ∈ E, u ∉ convexHull ℝ ((E.erase u : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro S hS
      have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
      subst h0; exact ⟨∅, Finset.Subset.refl _, rfl, fun u hu => absurd hu (Finset.notMem_empty _)⟩
    | succ k ih =>
      intro S hS
      by_cases hred : ∃ u ∈ S, u ∈ convexHull ℝ ((S.erase u : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ))
      · obtain ⟨u, huS, hu_in⟩ := hred
        have hcard : (S.erase u).card ≤ k := by
          have := Finset.card_erase_of_mem huS; omega
        obtain ⟨E, hEsub, hEch, hEmin⟩ := ih (S.erase u) hcard
        refine ⟨E, hEsub.trans (Finset.erase_subset u S), ?_, hEmin⟩
        rw [hEch]
        apply le_antisymm (convexHull_mono (by exact_mod_cast Finset.erase_subset u S))
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        intro v hv
        by_cases hvu : v = u
        · exact hvu ▸ hu_in
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvu, hv⟩))
      · push Not at hred
        exact ⟨S, Finset.Subset.refl _, rfl, hred⟩
  exact haux X.card X (le_refl _)

/-- Every element of a minimal generating set `E` is an extreme point of `convexHull ℝ E`,
    and in particular no 3 distinct points of `E` are collinear. -/
lemma minimal_gen_mem_extremePoints (E : Finset (Fin 4 → ℝ))
    (hmin : ∀ u ∈ E, u ∉ convexHull ℝ ((E.erase u : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)))
    {u : Fin 4 → ℝ} (hu : u ∈ E) :
    u ∈ (convexHull ℝ (E : Set (Fin 4 → ℝ))).extremePoints ℝ := by
  classical
  refine ⟨subset_convexHull ℝ _ hu, fun x hx y hy hxy => ?_⟩
  rcases hxy with ⟨a, b, ha, hb, hab, hcomb⟩
  rw [Finset.convexHull_eq] at hx hy
  rcases hx with ⟨cx, hcx0, hcx1, rfl⟩
  rcases hy with ⟨cy, hcy0, hcy1, rfl⟩
  let w : (Fin 4 → ℝ) → ℝ := fun v => a * cx v + b * cy v
  have hw0 : ∀ v ∈ E, 0 ≤ w v := fun v hv =>
    add_nonneg (mul_nonneg (le_of_lt ha) (hcx0 v hv)) (mul_nonneg (le_of_lt hb) (hcy0 v hv))
  have hw1 : ∑ v ∈ E, w v = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hcx1, hcy1, mul_one]; exact hab
  have hu_eq : ∑ v ∈ E, w v • v = u := by
    rw [← hcomb]
    simp only [Finset.centerMass_eq_of_sum_1 _ _ hcx1, Finset.centerMass_eq_of_sum_1 _ _ hcy1,
      id_eq, Finset.smul_sum, smul_smul, w, add_smul, Finset.sum_add_distrib]
  have hwu : w u = 1 := by
    by_contra hne
    have hle : w u ≤ 1 := by
      rw [← hw1]; exact Finset.single_le_sum hw0 hu
    have hlt : w u < 1 := lt_of_le_of_ne hle hne
    have hrem : 0 < 1 - w u := sub_pos.mpr hlt
    apply hmin u hu
    rw [Finset.convexHull_eq]
    refine ⟨fun v => w v / (1 - w u), fun v hv => div_nonneg (hw0 v (Finset.mem_of_mem_erase hv)) (le_of_lt hrem), ?_, ?_⟩
    · rw [← Finset.sum_div, Finset.sum_erase_eq_sub hu, hw1, div_self (ne_of_gt hrem)]
    · rw [Finset.centerMass_eq_of_sum_1 _ _ (by rw [← Finset.sum_div, Finset.sum_erase_eq_sub hu, hw1, div_self (ne_of_gt hrem)])]
      have hsplit : w u • u + ∑ v ∈ E.erase u, w v • v = u := by
        rw [Finset.add_sum_erase E (fun v => w v • v) hu]; exact hu_eq
      ext k
      have hk := congr_fun hsplit k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq] at hk ⊢
      have hdiv : ∑ v ∈ E.erase u, w v / (1 - w u) * v k =
          (∑ v ∈ E.erase u, w v * v k) / (1 - w u) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun v _ => by ring
      rw [hdiv, div_eq_iff (ne_of_gt hrem)]; linarith
  have hcx_le : cx u ≤ 1 := hcx1 ▸ Finset.single_le_sum hcx0 hu
  have hcy_le : cy u ≤ 1 := hcy1 ▸ Finset.single_le_sum hcy0 hu
  have hcxu : cx u = 1 := by nlinarith
  have hcx_zero : ∀ v ∈ E, v ≠ u → cx v = 0 := by
    intro v hv hne
    have hsum : ∑ t ∈ E.erase u, cx t = 0 := by rw [Finset.sum_erase_eq_sub hu, hcx1, hcxu, sub_self]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun t ht => hcx0 t (Finset.mem_of_mem_erase ht))).mp hsum v
      (Finset.mem_erase.mpr ⟨hne, hv⟩)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hcx1, Finset.sum_eq_single u]
  · simp [hcxu]
  · intro v hv hne; simp [hcx_zero v hv hne]
  · intro h; exact absurd hu h

/-- No three distinct extreme points of a convex set are affinely dependent (collinear). -/
lemma extremePoints_no_three_collinear {S : Set (Fin 4 → ℝ)}
    {p0 p1 p2 : Fin 4 → ℝ}
    (hp0 : p0 ∈ S.extremePoints ℝ) (hp1 : p1 ∈ S.extremePoints ℝ) (hp2 : p2 ∈ S.extremePoints ℝ)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2)
    (c0 c1 c2 : ℝ) (hsum : c0 + c1 + c2 = 0)
    (hcomb : c0 • p0 + c1 • p1 + c2 • p2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have kill_one : ∀ (q0 q1 q2 : Fin 4 → ℝ) (hq0 : q0 ∈ S.extremePoints ℝ)
      (hq1 : q1 ∈ S) (hq2 : q2 ∈ S) (hne1 : q1 ≠ q0)
      (a0 a1 a2 : ℝ), a0 + a1 + a2 = 0 → a0 • q0 + a1 • q1 + a2 • q2 = 0 →
      0 < a1 → 0 < a2 → False := by
    intro q0 q1 q2 hq0 hq1 hq2 hne1 a0 a1 a2 hs hc ha1 ha2
    have hpos : 0 < a1 + a2 := by linarith
    have hmem : q0 ∈ openSegment ℝ q1 q2 := by
      refine ⟨a1 / (a1 + a2), a2 / (a1 + a2), div_pos ha1 hpos, div_pos ha2 hpos,
        by field_simp [ne_of_gt hpos], ?_⟩
      ext k
      have hk := congr_fun hc k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
      have ha0 : a0 = -(a1 + a2) := by linarith
      rw [ha0] at hk
      field_simp [ne_of_gt hpos]; linarith
    exact hne1 (hq0.2 hq1 hq2 hmem)
  by_contra hall
  have hne_all : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 := by tauto
  have hno_zero : c0 ≠ 0 ∧ c1 ≠ 0 ∧ c2 ≠ 0 := by
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
    · subst h0
      have hc2 : c2 = -c1 := by linarith
      have hc1 : c1 ≠ 0 := by rcases hne_all with h | h | h; exact absurd rfl h; exact h; intro h1; apply h; linarith
      apply h12
      have hsub : c1 • (p1 - p2) = 0 := by
        rw [smul_sub]; ext k; have hk := congr_fun hcomb k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, zero_mul, zero_add, smul_eq_mul, hc2] at hk ⊢; linarith
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hc1)
    · subst h1
      have hc2 : c2 = -c0 := by linarith
      have hc0 : c0 ≠ 0 := by rcases hne_all with h | h | h; exact h; exact absurd rfl h; intro h0; apply h; linarith
      apply h02
      have hsub : c0 • (p0 - p2) = 0 := by
        rw [smul_sub]; ext k; have hk := congr_fun hcomb k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, zero_mul, add_zero, smul_eq_mul, hc2] at hk ⊢; linarith
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hc0)
    · subst h2
      have hc1 : c1 = -c0 := by linarith
      have hc0 : c0 ≠ 0 := by rcases hne_all with h | h | h; exact h; intro h0; apply h; linarith; exact absurd rfl h
      apply h01
      have hsub : c0 • (p0 - p1) = 0 := by
        rw [smul_sub]; ext k; have hk := congr_fun hcomb k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, zero_mul, add_zero, smul_eq_mul, hc1] at hk ⊢; linarith
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hc0)
  rcases lt_or_gt_of_ne hno_zero.1 with h0 | h0 <;>
  rcases lt_or_gt_of_ne hno_zero.2.1 with h1 | h1 <;>
  rcases lt_or_gt_of_ne hno_zero.2.2 with h2 | h2
  · linarith
  · exact kill_one p2 p0 p1 hp2 hp0.1 hp1.1 h02 (-c2) (-c0) (-c1) (by linarith)
      (by ext k; have hk := congr_fun hcomb k; simp at hk ⊢; linarith) (by linarith) (by linarith)
  · exact kill_one p1 p0 p2 hp1 hp0.1 hp2.1 h01 (-c1) (-c0) (-c2) (by linarith)
      (by ext k; have hk := congr_fun hcomb k; simp at hk ⊢; linarith) (by linarith) (by linarith)
  · exact kill_one p0 p1 p2 hp0 hp1.1 hp2.1 h01.symm c0 c1 c2 hsum hcomb h1 h2
  · exact kill_one p0 p1 p2 hp0 hp1.1 hp2.1 h01.symm (-c0) (-c1) (-c2) (by linarith)
      (by ext k; have hk := congr_fun hcomb k; simp at hk ⊢; linarith) (by linarith) (by linarith)
  · exact kill_one p1 p0 p2 hp1 hp0.1 hp2.1 h01 c1 c0 c2 (by linarith)
      (by ext k; have hk := congr_fun hcomb k; simp at hk ⊢; linarith) h0 h2
  · exact kill_one p2 p0 p1 hp2 hp0.1 hp1.1 h02 c2 c0 c1 (by linarith)
      (by ext k; have hk := congr_fun hcomb k; simp at hk ⊢; linarith) h0 h1
  · linarith

/-- The 3D crossing point `m(a, b) ∈ ℝ³` where segment `[a, b]` crosses `L = {x₃ = 0}`
    (for `a 3 > 0` and `b 3 < 0`). -/
def crossMid4 (a b : Fin 4 → ℝ) : Fin 3 → ℝ :=
  fun k => ((-b 3) * a k.castSucc + a 3 * b k.castSucc) / (a 3 - b 3)

lemma crossMid4_lifted_eq (a b : Fin 4 → ℝ) (ha : 0 < a 3) (hb : b 3 < 0) :
    let m := crossMid4 a b
    (![m 0, m 1, m 2, 0] : Fin 4 → ℝ) =
      ((-b 3) / (a 3 - b 3)) • a + (a 3 / (a 3 - b 3)) • b := by
  have hden : a 3 - b 3 ≠ 0 := by linarith
  ext k; fin_cases k <;> simp [crossMid4] <;> field_simp [hden] <;> ring

/-- Algebraic convex-splitting lemma: any convex combination over `E` evaluating to `(p_r, 0)`
    forces every positive-weight `u ∈ V_0` to equal `p_r` and every positive-weight crossing pair
    `(a, b) ∈ A × B'` to satisfy `crossMid4 a b = p_r`. -/
private lemma convex_split_extreme_polar (N : ℕ) (hN : 2 ≤ N) (E : Finset (Fin 4 → ℝ))
    (hcross_mem : ∀ a ∈ E, ∀ b ∈ E, 0 < a 3 → b 3 < 0 →
      crossMid4 a b ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)))
    (hV0_mem_polar : ∀ v ∈ E, v 3 = 0 →
      (fun k : Fin 3 => v k.castSucc) ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)))
    (r : Fin (2 * N ^ 2 + 8)) (c : E → ℝ)
    (hc0 : ∀ u, 0 ≤ c u) (hc1 : ∑ u, c u = 1)
    (hcrepr : ∀ k : Fin 3, ∑ u, c u * u.1 k.castSucc = aprilePolarRows N hN r k)
    (hc3 : ∑ u, c u * u.1 3 = 0) :
    (∀ u : E, u.1 3 = 0 → 0 < c u →
      (fun k : Fin 3 => u.1 k.castSucc) = aprilePolarRows N hN r) ∧
    (∀ a b : E, 0 < a.1 3 → b.1 3 < 0 → 0 < c a → 0 < c b →
      crossMid4 a.1 b.1 = aprilePolarRows N hN r) := by
  classical
  let Ep : Finset E := Finset.univ.filter (fun u : E => 0 < u.1 3)
  let Em : Finset E := Finset.univ.filter (fun u : E => u.1 3 < 0)
  let E0 : Finset E := Finset.univ.filter (fun u : E => u.1 3 = 0)
  let Sp : ℝ := ∑ a ∈ Ep, c a * a.1 3
  let Sm : ℝ := ∑ b ∈ Em, c b * (-b.1 3)
  have hpart : ∀ f : E → ℝ, ∑ u : E, f u =
      (∑ u ∈ E0, f u) + (∑ a ∈ Ep, f a) + (∑ b ∈ Em, f b) := by
    intro f
    have hdisj0p : Disjoint E0 Ep := Finset.disjoint_filter.mpr fun _ _ h0 hp => by linarith
    have hdisj0pm : Disjoint (E0 ∪ Ep) Em := Finset.disjoint_left.mpr fun u hu hm => by
      simp only [E0, Ep, Em, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu hm
      rcases hu with h0 | hp <;> linarith
    have hunion : E0 ∪ Ep ∪ Em = Finset.univ := by
      ext u; simp only [E0, Ep, Em, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy (u.1 3) 0 with h | h | h
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    rw [← hunion, Finset.sum_union hdisj0pm, Finset.sum_union hdisj0p]
  have hSp_eq_Sm : Sp = Sm := by
    have h3 := hpart (fun u => c u * u.1 3)
    rw [hc3] at h3
    have h0 : ∑ u ∈ E0, c u * u.1 3 = 0 := Finset.sum_eq_zero fun u hu => by
      rw [(Finset.mem_filter.mp hu).2, mul_zero]
    have hm : ∑ b ∈ Em, c b * b.1 3 = -Sm := by
      dsimp [Sm]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
    dsimp [Sp] at *; linarith
  by_cases hSp0 : Sp = 0
  · have hca0 : ∀ a ∈ Ep, c a = 0 := fun a ha => by
      have hpos := (Finset.mem_filter.mp ha).2
      have hprod : c a * a.1 3 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u hu => mul_nonneg (hc0 u) (le_of_lt (Finset.mem_filter.mp hu).2))).mp hSp0 a ha
      exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hpos)
    have hcb0 : ∀ b ∈ Em, c b = 0 := fun b hb => by
      have hneg := (Finset.mem_filter.mp hb).2
      have hSm0 : Sm = 0 := hSp_eq_Sm.symm.trans hSp0
      have hprod : c b * (-b.1 3) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u hu => mul_nonneg (hc0 u) (by linarith [(Finset.mem_filter.mp hu).2]))).mp hSm0 b hb
      exact (mul_eq_zero.mp hprod).resolve_right (by linarith)
    refine ⟨fun u hu0 hcu => ?_, fun a b ha3 _ hca _ =>
      absurd (hca0 a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha3⟩)) (ne_of_gt hca)⟩
    have hE0_sum : ∑ v ∈ E0, c v = 1 := by
      have h1 := hpart c; rw [hc1] at h1
      have hp0 : ∑ a ∈ Ep, c a = 0 := Finset.sum_eq_zero hca0
      have hm0 : ∑ b ∈ Em, c b = 0 := Finset.sum_eq_zero hcb0
      linarith
    have hE0_vec : ∑ v ∈ E0, c v • (fun k : Fin 3 => v.1 k.castSucc) = aprilePolarRows N hN r := by
      ext k
      have hk := hpart (fun v => c v * v.1 k.castSucc); rw [hcrepr k] at hk
      have hp0 : ∑ a ∈ Ep, c a * a.1 k.castSucc = 0 := Finset.sum_eq_zero fun a ha => by rw [hca0 a ha, zero_mul]
      have hm0 : ∑ b ∈ Em, c b * b.1 k.castSucc = 0 := Finset.sum_eq_zero fun b hb => by rw [hcb0 b hb, zero_mul]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; linarith
    exact aprilePolarRows_extreme_comb N hN r E0 c (fun v => fun k => v.1 k.castSucc)
      (fun v _ => hc0 v) hE0_sum (fun v hv => hV0_mem_polar v.1 v.2 (Finset.mem_filter.mp hv).2)
      hE0_vec u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩) hcu
  · have hSp_pos : 0 < Sp := lt_of_le_of_ne
      (Finset.sum_nonneg fun a ha => mul_nonneg (hc0 a) (le_of_lt (Finset.mem_filter.mp ha).2)) (Ne.symm hSp0)
    let idx : Finset (E ⊕ (E × E)) := E0.image Sum.inl ∪ (Ep ×ˢ Em).image Sum.inr
    let w : E ⊕ (E × E) → ℝ :=
      Sum.elim c (fun ab => c ab.1 * c ab.2 * (ab.1.1 3 - ab.2.1 3) / Sp)
    let pts : E ⊕ (E × E) → Fin 3 → ℝ :=
      Sum.elim (fun v => fun k => v.1 k.castSucc) (fun ab => crossMid4 ab.1.1 ab.2.1)
    have hdisj_idx : Disjoint (E0.image Sum.inl) ((Ep ×ˢ Em).image Sum.inr) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩; exact Sum.inr_ne_inl h
    have hw_nn : ∀ x ∈ idx, 0 ≤ w x := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩; exact hc0 v
      · rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hab, rfl⟩
        have ha3 := (Finset.mem_filter.mp (Finset.mem_product.mp hab).1).2
        have hb3 := (Finset.mem_filter.mp (Finset.mem_product.mp hab).2).2
        exact div_nonneg (mul_nonneg (mul_nonneg (hc0 a) (hc0 b)) (by linarith)) (le_of_lt hSp_pos)
    have hpts_polar : ∀ x ∈ idx, pts x ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩
        exact hV0_mem_polar v.1 v.2 (Finset.mem_filter.mp hv).2
      · rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hab, rfl⟩
        exact hcross_mem a.1 a.2 b.1 b.2
          (Finset.mem_filter.mp (Finset.mem_product.mp hab).1).2
          (Finset.mem_filter.mp (Finset.mem_product.mp hab).2).2
    have hw_sum1 : ∑ x ∈ idx, w x = 1 := by
      rw [Finset.sum_union hdisj_idx, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
          Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
      simp only [w, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_product]
      dsimp only
      simp_rw [← Finset.sum_div]
      have hnum : ∑ a ∈ Ep, ∑ b ∈ Em, c a * c b * (a.1 3 - b.1 3) =
          Sp * (∑ b ∈ Em, c b) + (∑ a ∈ Ep, c a) * Sm := by
        have h1 : ∀ a ∈ Ep, ∑ b ∈ Em, c a * c b * (a.1 3 - b.1 3) =
            (c a * a.1 3) * (∑ b ∈ Em, c b) + c a * (∑ b ∈ Em, c b * (-b.1 3)) := fun a _ => by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      rw [hnum, ← hSp_eq_Sm]
      have hdiv : (Sp * ∑ b ∈ Em, c b + (∑ a ∈ Ep, c a) * Sp) / Sp =
          (∑ a ∈ Ep, c a) + (∑ b ∈ Em, c b) := by
        field_simp [ne_of_gt hSp_pos]; ring
      rw [hdiv]
      have h1 := hpart c; linarith
    have hw_vec : ∑ x ∈ idx, w x • pts x = aprilePolarRows N hN r := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_union hdisj_idx, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
          Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
      simp only [w, pts, Sum.elim_inl, Sum.elim_inr, Finset.sum_product]
      have hterm : ∀ a ∈ Ep, ∀ b ∈ Em,
          c a * c b * (a.1 3 - b.1 3) / Sp * crossMid4 a.1 b.1 k =
          (c b * (-b.1 3) * (c a * a.1 k.castSucc) + c a * a.1 3 * (c b * b.1 k.castSucc)) / Sp := by
        intro a ha b hb
        have ha3 := (Finset.mem_filter.mp ha).2
        have hb3 := (Finset.mem_filter.mp hb).2
        have hne : a.1 3 - b.1 3 ≠ 0 := by linarith
        dsimp [crossMid4]; field_simp [hne, ne_of_gt hSp_pos] <;> ring
      have hsum2 : ∑ a ∈ Ep, ∑ b ∈ Em, c a * c b * (a.1 3 - b.1 3) / Sp * crossMid4 a.1 b.1 k =
          (∑ a ∈ Ep, c a * a.1 k.castSucc) + (∑ b ∈ Em, c b * b.1 k.castSucc) := by
        rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
        simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
        have hleft : ∑ a ∈ Ep, ∑ b ∈ Em, c b * (-b.1 3) * (c a * a.1 k.castSucc) =
            Sm * (∑ a ∈ Ep, c a * a.1 k.castSucc) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
        have hright : ∑ a ∈ Ep, ∑ b ∈ Em, c a * a.1 3 * (c b * b.1 k.castSucc) =
            Sp * (∑ b ∈ Em, c b * b.1 k.castSucc) := by
          dsimp only [Sp]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
        rw [hleft, hright, ← hSp_eq_Sm]
        field_simp [ne_of_gt hSp_pos]
      rw [hsum2]
      have hk := hpart (fun u => c u * u.1 k.castSucc)
      rw [hcrepr k] at hk; linarith
    have hext := aprilePolarRows_extreme_comb N hN r idx w pts hw_nn hw_sum1 hpts_polar hw_vec
    refine ⟨fun u hu0 hcu => ?_, fun a b ha3 hb3 hca hcb => ?_⟩
    · exact hext (Sum.inl u) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩))) hcu
    · have hpos_w : 0 < w (Sum.inr (a, b)) :=
        div_pos (mul_pos (mul_pos hca hcb) (by linarith)) hSp_pos
      exact hext (Sum.inr (a, b)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha3⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb3⟩⟩))) hpos_w

/-- Bundled output of Steps 3.1–3.2 for any size-`r' < 2 N² + 8` factorization with `r' - rank(T') ≤ 1`. -/
structure NormalizedLiftData (N : ℕ) (hN : 2 ≤ N) (r' : ℕ) where
  r₁ : ℕ
  hr₁_le : r₁ ≤ r'
  T₁ : Matrix (Fin (2 * N ^ 2 + 8)) (Fin r₁) ℝ
  hker_dim : Module.finrank ℝ (LinearMap.ker T₁.mulVecLin) = 1
  E : Finset (Fin 4 → ℝ)
  hE_card : E.card ≤ r₁
  hE_extreme : ∀ u ∈ E, u ∈ (convexHull ℝ (E : Set (Fin 4 → ℝ))).extremePoints ℝ
  Λ : Matrix (Fin r₁) E ℝ
  hΛ_nonneg : ∀ l u, 0 ≤ Λ l u
  hΛ_exact : ∀ u : E, ∃ l : Fin r₁, ∀ u' : E, Λ l u' = if u' = u then 1 else 0
  Ttilde : Matrix (Fin (2 * N ^ 2 + 8)) E ℝ
  hTtilde_eq : Ttilde = T₁ * Λ
  hTtilde_nonneg : ∀ r u, 0 ≤ Ttilde r u
  hTtilde_sum : ∀ r, ∑ u : E, Ttilde r u = 1
  hTtilde_repr : ∀ r,
    (∀ k : Fin 3, ∑ u : E, Ttilde r u * u.1 k.castSucc = aprilePolarRows N hN r k) ∧
    ∑ u : E, Ttilde r u * u.1 3 = 0
  hcross_mem : ∀ a ∈ E, ∀ b ∈ E, 0 < a 3 → b 3 < 0 →
    crossMid4 a b ∈ convexHull ℝ (Set.range (aprilePolarRows N hN))
  A : Finset (Fin 4 → ℝ)
  B' : Finset (Fin 4 → ℝ)
  V0 : Finset (Fin 4 → ℝ)
  hA_def : A = E.filter (fun u => 0 < u 3)
  hB'_def : B' = E.filter (fun u => u 3 < 0)
  hV0_def : V0 = E.filter (fun u => u 3 = 0)
  hrow_unique_pair : ∀ r : Fin (2 * N ^ 2 + 8),
    let p := aprilePolarRows N hN r
    (![p 0, p 1, p 2, 0] : Fin 4 → ℝ) ∉ V0 →
    ∃! ab : (Fin 4 → ℝ) × (Fin 4 → ℝ), ab.1 ∈ A ∧ ab.2 ∈ B' ∧ crossMid4 ab.1 ab.2 = p
  hrow_support : ∀ (r : Fin (2 * N ^ 2 + 8)) (a b : Fin 4 → ℝ),
    let p := aprilePolarRows N hN r
    (![p 0, p 1, p 2, 0] : Fin 4 → ℝ) ∉ V0 →
    a ∈ A → b ∈ B' → crossMid4 a b = p →
    (∀ u : E, u.1 = a → Ttilde r u = (-b 3) / (a 3 - b 3)) ∧
    (∀ u : E, u.1 = b → Ttilde r u = a 3 / (a 3 - b 3)) ∧
    (∀ u : E, u.1 ≠ a → u.1 ≠ b → Ttilde r u = 0)
  hrow_pos_partner_A : ∀ (r : Fin (2 * N ^ 2 + 8)) (u : E),
    0 < u.1 3 → 0 < Ttilde r u →
    ∃ w : E, w.1 3 < 0 ∧ 0 < Ttilde r w ∧ crossMid4 u.1 w.1 = aprilePolarRows N hN r
  hrow_pos_partner_B : ∀ (r : Fin (2 * N ^ 2 + 8)) (u : E),
    u.1 3 < 0 → 0 < Ttilde r u →
    ∃ w : E, 0 < w.1 3 ∧ 0 < Ttilde r w ∧ crossMid4 w.1 u.1 = aprilePolarRows N hN r
  G1 : Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ))
  G2 : Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ))
  hG1_sub : G1 ⊆ A ×ˢ B'
  hG2_sub : G2 ⊆ A ×ˢ B'
  hG1_mem : ∀ ab, ab ∈ G1 ↔ ab.1 ∈ A ∧ ab.2 ∈ B' ∧
    ∃ i j : Fin N, crossMid4 ab.1 ab.2 = capPt1 (aprileT N hN i) (aprileS N hN j) ∧
      (![capPt1 (aprileT N hN i) (aprileS N hN j) 0,
         capPt1 (aprileT N hN i) (aprileS N hN j) 1,
         capPt1 (aprileT N hN i) (aprileS N hN j) 2, 0] : Fin 4 → ℝ) ∉ V0
  hG2_mem : ∀ ab, ab ∈ G2 ↔ ab.1 ∈ A ∧ ab.2 ∈ B' ∧
    ∃ i j : Fin N, crossMid4 ab.1 ab.2 = capPt2 (aprileT N hN i) (aprileS N hN j) ∧
      (![capPt2 (aprileT N hN i) (aprileS N hN j) 0,
         capPt2 (aprileT N hN i) (aprileS N hN j) 1,
         capPt2 (aprileT N hN i) (aprileS N hN j) 2, 0] : Fin 4 → ℝ) ∉ V0
  hG_disj : Disjoint G1 G2
  hG1_card : N ^ 2 ≤ G1.card + V0.card
  hG2_card : N ^ 2 ≤ G2.card + V0.card
  hG12_card : 2 * N ^ 2 ≤ G1.card + G2.card + V0.card

/-- **Step 3.2 (`step32_normalized_lift_and_graphs`):**
    Constructs `NormalizedLiftData N hN r'` from any `F : NonnegFact S(P_N) r'` with
    `r' < 2 N² + 8` and `r' - rank(T') ≤ 1`. -/
theorem step32_normalized_lift_and_graphs :
    ∀ (N : ℕ) (hN : 2 ≤ N) {r' : ℕ} (F : NonnegFact (slackMatrix (aprilePolytope N hN)) r'),
      r' < 2 * N ^ 2 + 8 → r' - F.T.rank ≤ 1 →
      Nonempty (NormalizedLiftData N hN r') := by
  classical
  intro N hN r' F hr'_lt hnull
  obtain ⟨r₁, T₁, q', hr₁_le, hker_dim, hT₁_nn, hT₁_sum, hT₁_repr, hslice⟩ :=
    step31_lift_normalized_Qprime N hN F hr'_lt hnull
  let X : Finset (Fin 4 → ℝ) := Finset.univ.image q'
  obtain ⟨E, hEX, hEch, hEmin⟩ := exists_minimal_generating_subset X
  have hE_card : E.card ≤ r₁ := (Finset.card_le_card hEX).trans (by
    simpa [X] using Finset.card_image_le (f := q') (s := Finset.univ))
  have hE_ext : ∀ u ∈ E, u ∈ (convexHull ℝ (E : Set (Fin 4 → ℝ))).extremePoints ℝ :=
    fun u hu => minimal_gen_mem_extremePoints E hEmin hu
  have hE_ch_eq : convexHull ℝ (E : Set (Fin 4 → ℝ)) = convexHull ℝ (Set.range q') := by
    rw [hEch]; congr 1; ext v; simp [X]
  -- Construct stochastic pullback matrix `Λ : Fin r₁ → E → ℝ` with exact rows on `q' l ∈ E`
  have hΛ_ex : ∀ l : Fin r₁, ∃ row : E → ℝ,
      (∀ u, 0 ≤ row u) ∧ (∑ u, row u = 1) ∧
      (∑ u, row u • u.1 = q' l) ∧
      (∀ hmem : q' l ∈ E, ∀ u' : E, row u' = if u' = ⟨q' l, hmem⟩ then 1 else 0) := by
    intro l
    by_cases hmem : q' l ∈ E
    · refine ⟨fun u' => if u' = ⟨q' l, hmem⟩ then 1 else 0,
        fun u' => by dsimp only; split_ifs <;> norm_num,
        by simp, by simp, fun _ _ => rfl⟩
    · have hq_in : q' l ∈ convexHull ℝ (E : Set (Fin 4 → ℝ)) := by
        rw [hE_ch_eq]; exact subset_convexHull ℝ _ ⟨l, rfl⟩
      rw [Finset.convexHull_eq] at hq_in
      rcases hq_in with ⟨w, hw0, hw1, hweq⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hweq
      refine ⟨fun u => w u.1, fun u => hw0 u.1 u.2, ?_, ?_, fun h => absurd h hmem⟩
      · rw [Finset.sum_coe_sort E w]; exact hw1
      · rw [Finset.sum_coe_sort E (fun v => w v • v)]; simpa [id_eq] using hweq
  choose Λfn hΛ_nn hΛ_sum hΛ_repr hΛ_id using hΛ_ex
  let Λ : Matrix (Fin r₁) E ℝ := Matrix.of Λfn
  have hΛ_exact : ∀ u : E, ∃ l : Fin r₁, ∀ u' : E, Λ l u' = if u' = u then 1 else 0 := by
    intro u
    have huX : u.1 ∈ X := hEX u.2
    rcases Finset.mem_image.mp huX with ⟨l, _, hl⟩
    refine ⟨l, fun u' => ?_⟩
    have hmem : q' l ∈ E := hl ▸ u.2
    change Λfn l u' = _
    rw [hΛ_id l hmem u']
    have hsub : (⟨q' l, hmem⟩ : E) = u := Subtype.ext hl
    rw [hsub]
  let Ttilde : Matrix (Fin (2 * N ^ 2 + 8)) E ℝ := T₁ * Λ
  have hTtilde_nn : ∀ r u, 0 ≤ Ttilde r u := fun r u => by
    change 0 ≤ ∑ l, T₁ r l * Λ l u
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hT₁_nn r l) (hΛ_nn l u)
  have hTtilde_sum : ∀ r, ∑ u : E, Ttilde r u = 1 := fun r => by
    simp only [Ttilde, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hΛs : ∀ l : Fin r₁, ∑ u : E, Λ l u = 1 := hΛ_sum
    simp_rw [hΛs, mul_one]
    exact hT₁_sum r
  have hTtilde_repr : ∀ r,
      (∀ k : Fin 3, ∑ u : E, Ttilde r u * u.1 k.castSucc = aprilePolarRows N hN r k) ∧
      ∑ u : E, Ttilde r u * u.1 3 = 0 := by
    intro r
    have hcoord : ∀ j : Fin 4, ∑ u : E, Ttilde r u * u.1 j = ∑ l : Fin r₁, T₁ r l * q' l j := fun j => by
      simp only [Ttilde, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show (∑ u : E, T₁ r l * Λ l u * u.1 j) = T₁ r l * ∑ u : E, Λ l u * u.1 j from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring]
      congr 1
      have hj := congr_fun (hΛ_repr l) j
      simpa [Λ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    exact ⟨fun k => (hcoord k.castSucc).trans ((hT₁_repr r).1 k), (hcoord 3).trans (hT₁_repr r).2⟩
  have hcross_mem : ∀ a ∈ E, ∀ b ∈ E, 0 < a 3 → b 3 < 0 →
      crossMid4 a b ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) := by
    intro a ha b hb ha3 hb3
    let m := crossMid4 a b
    let y : Fin 4 → ℝ := ![m 0, m 1, m 2, 0]
    have hy_in : y ∈ convexHull ℝ (Set.range q') := by
      dsimp only [y, m]
      rw [← hE_ch_eq, crossMid4_lifted_eq a b ha3 hb3]
      have hden : 0 < a 3 - b 3 := by linarith
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
        (div_nonneg (by linarith) (le_of_lt hden)) (div_nonneg (le_of_lt ha3) (le_of_lt hden))
        (by field_simp [ne_of_gt hden]; ring)
    have hres := hslice y hy_in (by simp [y])
    convert hres using 1; ext k; fin_cases k <;> simp [y, m]
  have hV0_mem_polar : ∀ v ∈ E, v 3 = 0 →
      (fun k : Fin 3 => v k.castSucc) ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) := fun v hv hv3 =>
    hslice v (hE_ch_eq ▸ subset_convexHull ℝ _ hv) hv3
  let A : Finset (Fin 4 → ℝ) := E.filter (fun u => 0 < u 3)
  let B' : Finset (Fin 4 → ℝ) := E.filter (fun u => u 3 < 0)
  let V0 : Finset (Fin 4 → ℝ) := E.filter (fun u => u 3 = 0)
  have hsplit_core := convex_split_extreme_polar N hN E hcross_mem hV0_mem_polar
  -- Collinearity uniqueness: if `crossMid4 a1 b = crossMid4 a2 b` for `a1, a2 ∈ A, b ∈ B'`, then `a1 = a2`
  have huniq_a : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b ∈ B', crossMid4 a1 b = crossMid4 a2 b → a1 = a2 := by
    intro a1 ha1 a2 ha2 b hb heq
    by_contra hne
    have ha1E := (Finset.mem_filter.mp ha1).1; have ha13 := (Finset.mem_filter.mp ha1).2
    have ha2E := (Finset.mem_filter.mp ha2).1; have ha23 := (Finset.mem_filter.mp ha2).2
    have hbE := (Finset.mem_filter.mp hb).1; have hb3 := (Finset.mem_filter.mp hb).2
    have h1 := crossMid4_lifted_eq a1 b ha13 hb3
    have h2 := crossMid4_lifted_eq a2 b ha23 hb3
    rw [heq] at h1
    have hdiff := h1.symm.trans h2
    let c1 : ℝ := (-b 3) / (a1 3 - b 3)
    let c2 : ℝ := -((-b 3) / (a2 3 - b 3))
    let cb : ℝ := a1 3 / (a1 3 - b 3) - a2 3 / (a2 3 - b 3)
    have h0 := extremePoints_no_three_collinear (hE_ext a1 ha1E) (hE_ext a2 ha2E) (hE_ext b hbE)
      hne (fun h => by linarith [congr_fun h 3]) (fun h => by linarith [congr_fun h 3])
      c1 c2 cb (by dsimp [c1, c2, cb]; field_simp [show a1 3 - b 3 ≠ 0 by linarith, show a2 3 - b 3 ≠ 0 by linarith]; ring)
      (by ext k; have hk := congr_fun hdiff k; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, c1, c2, cb] at hk ⊢; linarith)
    have hc1_pos : 0 < c1 := div_pos (by linarith) (by linarith)
    linarith [h0.1]
  have huniq_b : ∀ a ∈ A, ∀ b1 ∈ B', ∀ b2 ∈ B', crossMid4 a b1 = crossMid4 a b2 → b1 = b2 := by
    intro a ha b1 hb1 b2 hb2 heq
    by_contra hne
    have haE := (Finset.mem_filter.mp ha).1; have ha3 := (Finset.mem_filter.mp ha).2
    have hb1E := (Finset.mem_filter.mp hb1).1; have hb13 := (Finset.mem_filter.mp hb1).2
    have hb2E := (Finset.mem_filter.mp hb2).1; have hb23 := (Finset.mem_filter.mp hb2).2
    have h1 := crossMid4_lifted_eq a b1 ha3 hb13
    have h2 := crossMid4_lifted_eq a b2 ha3 hb23
    rw [heq] at h1
    have hdiff := h1.symm.trans h2
    let c1 : ℝ := a 3 / (a 3 - b1 3)
    let c2 : ℝ := -(a 3 / (a 3 - b2 3))
    let ca : ℝ := (-b1 3) / (a 3 - b1 3) - (-b2 3) / (a 3 - b2 3)
    have h0 := extremePoints_no_three_collinear (hE_ext b1 hb1E) (hE_ext b2 hb2E) (hE_ext a haE)
      hne (fun h => by linarith [congr_fun h 3]) (fun h => by linarith [congr_fun h 3])
      c1 c2 ca (by dsimp [c1, c2, ca]; field_simp [show a 3 - b1 3 ≠ 0 by linarith, show a 3 - b2 3 ≠ 0 by linarith]; ring)
      (by ext k; have hk := congr_fun hdiff k; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, c1, c2, ca] at hk ⊢; linarith)
    have hc1_pos : 0 < c1 := div_pos ha3 (by linarith)
    linarith [h0.1]
  -- Global uniqueness of crossing pair `(a, b) ∈ A × B'` for any `p_r`
  have hglobal_uniq : ∀ (r : Fin (2 * N ^ 2 + 8)) (a1 b1 a2 b2 : Fin 4 → ℝ),
      a1 ∈ A → b1 ∈ B' → a2 ∈ A → b2 ∈ B' →
      crossMid4 a1 b1 = aprilePolarRows N hN r →
      crossMid4 a2 b2 = aprilePolarRows N hN r →
      a1 = a2 ∧ b1 = b2 := by
    intro r a1 b1 a2 b2 ha1 hb1 ha2 hb2 hm1 hm2
    have ha1E := (Finset.mem_filter.mp ha1).1; have ha13 := (Finset.mem_filter.mp ha1).2
    have hb1E := (Finset.mem_filter.mp hb1).1; have hb13 := (Finset.mem_filter.mp hb1).2
    have ha2E := (Finset.mem_filter.mp ha2).1; have ha23 := (Finset.mem_filter.mp ha2).2
    have hb2E := (Finset.mem_filter.mp hb2).1; have hb23 := (Finset.mem_filter.mp hb2).2
    let u_a1 : E := ⟨a1, ha1E⟩; let u_b1 : E := ⟨b1, hb1E⟩
    let u_a2 : E := ⟨a2, ha2E⟩; let u_b2 : E := ⟨b2, hb2E⟩
    let w1a : ℝ := (-b1 3) / (a1 3 - b1 3); let w1b : ℝ := a1 3 / (a1 3 - b1 3)
    let w2a : ℝ := (-b2 3) / (a2 3 - b2 3); let w2b : ℝ := a2 3 / (a2 3 - b2 3)
    let c : E → ℝ := fun u =>
      (if u = u_a1 then w1a / 2 else 0) + (if u = u_b1 then w1b / 2 else 0) +
      (if u = u_a2 then w2a / 2 else 0) + (if u = u_b2 then w2b / 2 else 0)
    have hw1a : 0 < w1a := div_pos (by linarith) (by linarith)
    have hw1b : 0 < w1b := div_pos ha13 (by linarith)
    have hw2a : 0 < w2a := div_pos (by linarith) (by linarith)
    have hw2b : 0 < w2b := div_pos ha23 (by linarith)
    have hc_nn : ∀ u, 0 ≤ c u := fun u => by
      dsimp [c]
      have h1 : 0 ≤ (if u = u_a1 then w1a / 2 else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if u = u_b1 then w1b / 2 else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ (if u = u_a2 then w2a / 2 else 0) := by split_ifs <;> linarith
      have h4 : 0 ≤ (if u = u_b2 then w2b / 2 else 0) := by split_ifs <;> linarith
      linarith
    have hc_sum : ∑ u : E, c u = 1 := by
      simp only [c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp [w1a, w1b, w2a, w2b]
      field_simp [show a1 3 - b1 3 ≠ 0 by linarith, show a2 3 - b2 3 ≠ 0 by linarith]; ring
    have hite_mul : ∀ (u0 : E) (α : ℝ) (f : E → ℝ), ∑ u : E, (if u = u0 then α else 0) * f u = α * f u0 :=
      fun u0 α f => by rw [Finset.sum_eq_single u0]; simp; intro u _ h; simp [h]; intro h; exact absurd (Finset.mem_univ _) h
    have hc_repr : ∀ k : Fin 3, ∑ u : E, c u * u.1 k.castSucc = aprilePolarRows N hN r k := fun k => by
      simp only [c, add_mul, Finset.sum_add_distrib, hite_mul]
      have h1 : w1a / 2 * a1 k.castSucc + w1b / 2 * b1 k.castSucc = (1 / 2 : ℝ) * crossMid4 a1 b1 k := by
        dsimp [w1a, w1b, crossMid4]; field_simp [show a1 3 - b1 3 ≠ 0 by linarith]
      have h2 : w2a / 2 * a2 k.castSucc + w2b / 2 * b2 k.castSucc = (1 / 2 : ℝ) * crossMid4 a2 b2 k := by
        dsimp [w2a, w2b, crossMid4]; field_simp [show a2 3 - b2 3 ≠ 0 by linarith]
      dsimp [u_a1, u_b1, u_a2, u_b2]
      rw [show w1a / 2 * a1 k.castSucc + w1b / 2 * b1 k.castSucc +
            w2a / 2 * a2 k.castSucc + w2b / 2 * b2 k.castSucc =
            (w1a / 2 * a1 k.castSucc + w1b / 2 * b1 k.castSucc) +
            (w2a / 2 * a2 k.castSucc + w2b / 2 * b2 k.castSucc) by ring,
          h1, h2, hm1, hm2]
      ring
    have hc_3 : ∑ u : E, c u * u.1 3 = 0 := by
      simp only [c, add_mul, Finset.sum_add_distrib, hite_mul]
      dsimp [u_a1, u_b1, u_a2, u_b2, w1a, w1b, w2a, w2b]
      field_simp [show a1 3 - b1 3 ≠ 0 by linarith, show a2 3 - b2 3 ≠ 0 by linarith]; ring
    have hsp := (hsplit_core r c hc_nn hc_sum hc_repr hc_3).2
    have hca1 : 0 < c u_a1 := by
      dsimp [c]; simp only [↓reduceIte]
      have h2 : 0 ≤ (if u_a1 = u_b1 then w1b / 2 else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ (if u_a1 = u_a2 then w2a / 2 else 0) := by split_ifs <;> linarith
      have h4 : 0 ≤ (if u_a1 = u_b2 then w2b / 2 else 0) := by split_ifs <;> linarith
      linarith
    have hcb2 : 0 < c u_b2 := by
      dsimp [c]; simp only [↓reduceIte]
      have h1 : 0 ≤ (if u_b2 = u_a1 then w1a / 2 else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if u_b2 = u_b1 then w1b / 2 else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ (if u_b2 = u_a2 then w2a / 2 else 0) := by split_ifs <;> linarith
      linarith
    have hcross12 : crossMid4 a1 b2 = aprilePolarRows N hN r := hsp u_a1 u_b2 ha13 hb23 hca1 hcb2
    have ha_eq : a1 = a2 := huniq_a a1 ha1 a2 ha2 b2 hb2 (hcross12.trans hm2.symm)
    have hb_eq : b1 = b2 := huniq_b a1 ha1 b1 hb1 b2 hb2 (hm1.trans hcross12.symm)
    exact ⟨ha_eq, hb_eq⟩
  -- Partner existence for any positive entry in `Ttilde r`
  have hpartner_A : ∀ (r : Fin (2 * N ^ 2 + 8)) (u : E), 0 < u.1 3 → 0 < Ttilde r u →
      ∃ w : E, w.1 3 < 0 ∧ 0 < Ttilde r w ∧ crossMid4 u.1 w.1 = aprilePolarRows N hN r := by
    intro r u hu3 hTu
    have hex_neg : ∃ w : E, w.1 3 < 0 ∧ 0 < Ttilde r w := by
      by_contra hall; push Not at hall
      have hge0 : ∀ v : E, 0 ≤ Ttilde r v * v.1 3 := fun v => by
        rcases lt_or_ge (v.1 3) 0 with hv | hv
        · rw [le_antisymm (hall v hv) (hTtilde_nn r v), zero_mul]
        · exact mul_nonneg (hTtilde_nn r v) hv
      have hpos : 0 < ∑ v : E, Ttilde r v * v.1 3 :=
        lt_of_lt_of_le (mul_pos hTu hu3) (Finset.single_le_sum (fun v _ => hge0 v) (Finset.mem_univ u))
      linarith [(hTtilde_repr r).2]
    obtain ⟨w, hw3, hTw⟩ := hex_neg
    exact ⟨w, hw3, hTw, (hsplit_core r (Ttilde r) (hTtilde_nn r) (hTtilde_sum r)
      (hTtilde_repr r).1 (hTtilde_repr r).2).2 u w hu3 hw3 hTu hTw⟩
  have hpartner_B : ∀ (r : Fin (2 * N ^ 2 + 8)) (u : E), u.1 3 < 0 → 0 < Ttilde r u →
      ∃ w : E, 0 < w.1 3 ∧ 0 < Ttilde r w ∧ crossMid4 w.1 u.1 = aprilePolarRows N hN r := by
    intro r u hu3 hTu
    have hex_pos : ∃ w : E, 0 < w.1 3 ∧ 0 < Ttilde r w := by
      by_contra hall; push Not at hall
      have hle0 : ∀ v : E, Ttilde r v * v.1 3 ≤ 0 := fun v => by
        rcases lt_or_ge 0 (v.1 3) with hv | hv
        · rw [le_antisymm (hall v hv) (hTtilde_nn r v), zero_mul]
        · exact mul_nonpos_of_nonneg_of_nonpos (hTtilde_nn r v) hv
      have hneg : ∑ v : E, Ttilde r v * v.1 3 < 0 :=
        lt_of_le_of_lt (Finset.single_le_sum (f := fun v : E => -(Ttilde r v * v.1 3))
          (fun v _ => neg_nonneg.mpr (hle0 v)) (Finset.mem_univ u) |> fun h => by
            simp only [Finset.sum_neg_distrib] at h; linarith)
          (mul_neg_of_pos_of_neg hTu hu3)
      linarith [(hTtilde_repr r).2]
    obtain ⟨w, hw3, hTw⟩ := hex_pos
    exact ⟨w, hw3, hTw, (hsplit_core r (Ttilde r) (hTtilde_nn r) (hTtilde_sum r)
      (hTtilde_repr r).1 (hTtilde_repr r).2).2 w u hw3 hu3 hTw hTu⟩
  -- Row uniqueness & support when `(p_r, 0) ∉ V0`
  have hrow_unique_pair : ∀ r : Fin (2 * N ^ 2 + 8),
      let p := aprilePolarRows N hN r
      (![p 0, p 1, p 2, 0] : Fin 4 → ℝ) ∉ V0 →
      ∃! ab : (Fin 4 → ℝ) × (Fin 4 → ℝ), ab.1 ∈ A ∧ ab.2 ∈ B' ∧ crossMid4 ab.1 ab.2 = p := by
    intro r p hp_not
    have hsp := hsplit_core r (Ttilde r) (hTtilde_nn r) (hTtilde_sum r) (hTtilde_repr r).1 (hTtilde_repr r).2
    have hV0_zero : ∀ u : E, u.1 3 = 0 → Ttilde r u = 0 := fun u hu0 => by
      by_contra hne
      have hpos : 0 < Ttilde r u := lt_of_le_of_ne (hTtilde_nn r u) (Ne.symm hne)
      have heq3 := hsp.1 u hu0 hpos
      have heq4 : u.1 = ![p 0, p 1, p 2, 0] := by
        ext k; fin_cases k
        · exact congr_fun heq3 0
        · exact congr_fun heq3 1
        · exact congr_fun heq3 2
        · exact hu0
      exact hp_not (Finset.mem_filter.mpr ⟨heq4 ▸ u.2, by simp⟩)
    have hex_A : ∃ u : E, 0 < u.1 3 ∧ 0 < Ttilde r u := by
      by_contra hall; push Not at hall
      have hpos_sum : ∃ u : E, 0 < Ttilde r u := by
        by_contra h0; push Not at h0
        have : ∑ u : E, Ttilde r u = 0 := Finset.sum_eq_zero fun u _ => le_antisymm (h0 u) (hTtilde_nn r u)
        linarith [hTtilde_sum r]
      obtain ⟨u, hTu⟩ := hpos_sum
      rcases lt_trichotomy (u.1 3) 0 with hneg | hz | hpos
      · obtain ⟨w, hw3, hTw, _⟩ := hpartner_B r u hneg hTu
        linarith [hall w hw3]
      · exact absurd (hV0_zero u hz) (ne_of_gt hTu)
      · linarith [hall u hpos]
    obtain ⟨ua, hua3, hTua⟩ := hex_A
    obtain ⟨ub, hub3, _, hcross⟩ := hpartner_A r ua hua3 hTua
    refine ⟨(ua.1, ub.1), ⟨Finset.mem_filter.mpr ⟨ua.2, hua3⟩, Finset.mem_filter.mpr ⟨ub.2, hub3⟩, hcross⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨ha', hb', hcross'⟩
    obtain ⟨h1, h2⟩ := hglobal_uniq r a' b' ua.1 ub.1 ha' hb'
      (Finset.mem_filter.mpr ⟨ua.2, hua3⟩) (Finset.mem_filter.mpr ⟨ub.2, hub3⟩) hcross' hcross
    exact Prod.ext h1 h2
  have hrow_support : ∀ (r : Fin (2 * N ^ 2 + 8)) (a b : Fin 4 → ℝ),
      let p := aprilePolarRows N hN r
      (![p 0, p 1, p 2, 0] : Fin 4 → ℝ) ∉ V0 →
      a ∈ A → b ∈ B' → crossMid4 a b = p →
      (∀ u : E, u.1 = a → Ttilde r u = (-b 3) / (a 3 - b 3)) ∧
      (∀ u : E, u.1 = b → Ttilde r u = a 3 / (a 3 - b 3)) ∧
      (∀ u : E, u.1 ≠ a → u.1 ≠ b → Ttilde r u = 0) := by
    intro r a b p hp_not ha hb hcross
    have hsp := hsplit_core r (Ttilde r) (hTtilde_nn r) (hTtilde_sum r) (hTtilde_repr r).1 (hTtilde_repr r).2
    have hother0 : ∀ u : E, u.1 ≠ a → u.1 ≠ b → Ttilde r u = 0 := by
      intro u hne_a hne_b
      by_contra hne
      have hpos : 0 < Ttilde r u := lt_of_le_of_ne (hTtilde_nn r u) (Ne.symm hne)
      rcases lt_trichotomy (u.1 3) 0 with hneg | hz | hpos3
      · obtain ⟨w, hw3, _, hcw⟩ := hpartner_B r u hneg hpos
        exact hne_b (hglobal_uniq r w.1 u.1 a b (Finset.mem_filter.mpr ⟨w.2, hw3⟩)
          (Finset.mem_filter.mpr ⟨u.2, hneg⟩) ha hb hcw hcross).2
      · have heq3 := hsp.1 u hz hpos
        have heq4 : u.1 = ![p 0, p 1, p 2, 0] := by
          ext k; fin_cases k
          · exact congr_fun heq3 0
          · exact congr_fun heq3 1
          · exact congr_fun heq3 2
          · exact hz
        exact hp_not (Finset.mem_filter.mpr ⟨heq4 ▸ u.2, by simp⟩)
      · obtain ⟨w, hw3, _, hcw⟩ := hpartner_A r u hpos3 hpos
        exact hne_a (hglobal_uniq r u.1 w.1 a b (Finset.mem_filter.mpr ⟨u.2, hpos3⟩)
          (Finset.mem_filter.mpr ⟨w.2, hw3⟩) ha hb hcw hcross).1
    have haE := (Finset.mem_filter.mp ha).1; have ha3 := (Finset.mem_filter.mp ha).2
    have hbE := (Finset.mem_filter.mp hb).1; have hb3 := (Finset.mem_filter.mp hb).2
    let ua : E := ⟨a, haE⟩; let ub : E := ⟨b, hbE⟩
    have huab : ua ≠ ub := fun h => by linarith [congr_fun (congr_arg Subtype.val h) 3]
    have hsum2 : Ttilde r ua + Ttilde r ub = 1 := by
      rw [← hTtilde_sum r]
      have hsub : ∑ u : E, Ttilde r u = ∑ u ∈ ({ua, ub} : Finset E), Ttilde r u := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        exact hother0 u (fun h => hu.1 (Subtype.ext h)) (fun h => hu.2 (Subtype.ext h))
      rw [hsub, Finset.sum_pair huab]
    have hbal : Ttilde r ua * a 3 + Ttilde r ub * b 3 = 0 := by
      rw [← (hTtilde_repr r).2]
      have hsub : ∑ u : E, Ttilde r u * u.1 3 = ∑ u ∈ ({ua, ub} : Finset E), Ttilde r u * u.1 3 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rw [hother0 u (fun h => hu.1 (Subtype.ext h)) (fun h => hu.2 (Subtype.ext h)), zero_mul]
      rw [hsub, Finset.sum_pair huab]
    have hden : a 3 - b 3 ≠ 0 := by linarith
    have hTa : Ttilde r ua = (-b 3) / (a 3 - b 3) := by rw [eq_div_iff hden]; nlinarith
    have hTb : Ttilde r ub = a 3 / (a 3 - b 3) := by rw [eq_div_iff hden]; nlinarith
    refine ⟨fun u hu => (Subtype.ext hu : u = ua) ▸ hTa,
            fun u hu => (Subtype.ext hu : u = ub) ▸ hTb, hother0⟩
  -- Bipartite crossing graphs `G₁, G₂ ⊆ A ×ˢ B'`
  let G1 : Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
    (A ×ˢ B').filter fun ab =>
      ∃ i j : Fin N, crossMid4 ab.1 ab.2 = capPt1 (aprileT N hN i) (aprileS N hN j) ∧
        (![capPt1 (aprileT N hN i) (aprileS N hN j) 0,
           capPt1 (aprileT N hN i) (aprileS N hN j) 1,
           capPt1 (aprileT N hN i) (aprileS N hN j) 2, 0] : Fin 4 → ℝ) ∉ V0
  let G2 : Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
    (A ×ˢ B').filter fun ab =>
      ∃ i j : Fin N, crossMid4 ab.1 ab.2 = capPt2 (aprileT N hN i) (aprileS N hN j) ∧
        (![capPt2 (aprileT N hN i) (aprileS N hN j) 0,
           capPt2 (aprileT N hN i) (aprileS N hN j) 1,
           capPt2 (aprileT N hN i) (aprileS N hN j) 2, 0] : Fin 4 → ℝ) ∉ V0
  have hspec := aprileTS_spec N hN
  have hcap1_z : ∀ i j : Fin N, 2 ≤ capPt1 (aprileT N hN i) (aprileS N hN j) 2 := fun i j => by
    rw [(capPt1_coords _ _).2.2]; nlinarith [hspec.2.2.2.2.2.2.1 i, hspec.2.2.2.2.2.2.2.1 j]
  have hcap2_z : ∀ i j : Fin N, capPt2 (aprileT N hN i) (aprileS N hN j) 2 ≤ -2 := fun i j => by
    rw [(capPt2_coords _ _).2.2]; nlinarith [hspec.2.2.2.2.2.2.1 i, hspec.2.2.2.2.2.2.2.1 j]
  have hG_disj : Disjoint G1 G2 := Finset.disjoint_filter.mpr fun ab _ h1 h2 => by
    rcases h1 with ⟨i1, j1, heq1, _⟩
    rcases h2 with ⟨i2, j2, heq2, _⟩
    have hz := congr_fun (heq1.symm.trans heq2) 2
    linarith [hcap1_z i1 j1, hcap2_z i2 j2]
  -- Injections from uncovered cap points into `G1`, `G2`, and covered cap points into `V0`
  let lift0 : (Fin 3 → ℝ) → (Fin 4 → ℝ) := fun p => ![p 0, p 1, p 2, 0]
  have hlift0_inj : Function.Injective lift0 := fun p q h => by
    ext k; fin_cases k
    · exact congr_fun h 0
    · exact congr_fun h 1
    · exact congr_fun h 2
  let cap1Fin : Finset (Fin N × Fin N) := Finset.univ.filter fun ij =>
    lift0 (capPt1 (aprileT N hN ij.1) (aprileS N hN ij.2)) ∉ V0
  let cap2Fin : Finset (Fin N × Fin N) := Finset.univ.filter fun ij =>
    lift0 (capPt2 (aprileT N hN ij.1) (aprileS N hN ij.2)) ∉ V0
  let cap1V0 : Finset (Fin N × Fin N) := Finset.univ.filter fun ij =>
    lift0 (capPt1 (aprileT N hN ij.1) (aprileS N hN ij.2)) ∈ V0
  let cap2V0 : Finset (Fin N × Fin N) := Finset.univ.filter fun ij =>
    lift0 (capPt2 (aprileT N hN ij.1) (aprileS N hN ij.2)) ∈ V0
  have hG1_ge : cap1Fin.card ≤ G1.card := by
    have hex : ∀ ij ∈ cap1Fin, ∃ ab ∈ G1, crossMid4 ab.1 ab.2 = capPt1 (aprileT N hN ij.1) (aprileS N hN ij.2) := by
      intro ij hij
      have hnot : lift0 (capPt1 (aprileT N hN ij.1) (aprileS N hN ij.2)) ∉ V0 := (Finset.mem_filter.mp hij).2
      let r := (polarIdx N).symm (Sum.inr (Sum.inl ij))
      have hrp : aprilePolarRows N hN r = capPt1 (aprileT N hN ij.1) (aprileS N hN ij.2) := aprilePolarRows_cap1 N hN ij.1 ij.2
      obtain ⟨ab, ⟨ha, hb, hm⟩, _⟩ := hrow_unique_pair r (by simpa [hrp, lift0] using hnot)
      exact ⟨ab, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ⟨ij.1, ij.2, hrp ▸ hm, hnot⟩⟩, hrp ▸ hm⟩
    choose f hfG hfm using hex
    have hfinj : ∀ (x) (hx : x ∈ cap1Fin) (y) (hy : y ∈ cap1Fin), f x hx = f y hy → x = y := by
      intro x hx y hy hEq
      have h1 := hfm x hx; have h2 := hfm y hy
      rw [hEq] at h1
      obtain ⟨ht, hs⟩ := capPt1_injective_coords (h1.symm.trans h2)
      exact Prod.ext (hspec.1 ht) (hspec.2.1 hs)
    exact Finset.card_le_card_of_injOn (fun x => if h : x ∈ cap1Fin then f x h else (0, 0))
      (fun x hx => by
        have hx' : x ∈ cap1Fin := Finset.mem_coe.mp hx
        dsimp only; rw [dif_pos hx']; exact Finset.mem_coe.mpr (hfG x hx'))
      (fun x hx y hy h => by
        have hx' : x ∈ cap1Fin := Finset.mem_coe.mp hx
        have hy' : y ∈ cap1Fin := Finset.mem_coe.mp hy
        dsimp only at h; rw [dif_pos hx', dif_pos hy'] at h; exact hfinj x hx' y hy' h)
  have hG2_ge : cap2Fin.card ≤ G2.card := by
    have hex : ∀ ij ∈ cap2Fin, ∃ ab ∈ G2, crossMid4 ab.1 ab.2 = capPt2 (aprileT N hN ij.1) (aprileS N hN ij.2) := by
      intro ij hij
      have hnot : lift0 (capPt2 (aprileT N hN ij.1) (aprileS N hN ij.2)) ∉ V0 := (Finset.mem_filter.mp hij).2
      let r := (polarIdx N).symm (Sum.inr (Sum.inr ij))
      have hrp : aprilePolarRows N hN r = capPt2 (aprileT N hN ij.1) (aprileS N hN ij.2) := aprilePolarRows_cap2 N hN ij.1 ij.2
      obtain ⟨ab, ⟨ha, hb, hm⟩, _⟩ := hrow_unique_pair r (by simpa [hrp, lift0] using hnot)
      exact ⟨ab, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ⟨ij.1, ij.2, hrp ▸ hm, hnot⟩⟩, hrp ▸ hm⟩
    choose f hfG hfm using hex
    have hfinj : ∀ (x) (hx : x ∈ cap2Fin) (y) (hy : y ∈ cap2Fin), f x hx = f y hy → x = y := by
      intro x hx y hy hEq
      have h1 := hfm x hx; have h2 := hfm y hy
      rw [hEq] at h1
      obtain ⟨ht, hs⟩ := capPt2_injective_coords (h1.symm.trans h2)
      exact Prod.ext (hspec.1 ht) (hspec.2.1 hs)
    exact Finset.card_le_card_of_injOn (fun x => if h : x ∈ cap2Fin then f x h else (0, 0))
      (fun x hx => by
        have hx' : x ∈ cap2Fin := Finset.mem_coe.mp hx
        dsimp only; rw [dif_pos hx']; exact Finset.mem_coe.mpr (hfG x hx'))
      (fun x hx y hy h => by
        have hx' : x ∈ cap2Fin := Finset.mem_coe.mp hx
        have hy' : y ∈ cap2Fin := Finset.mem_coe.mp hy
        dsimp only at h; rw [dif_pos hx', dif_pos hy'] at h; exact hfinj x hx' y hy' h)
  have hV0_sum : cap1V0.card + cap2V0.card ≤ V0.card := by
    let img1 := cap1V0.image (fun ij => lift0 (capPt1 (aprileT N hN ij.1) (aprileS N hN ij.2)))
    let img2 := cap2V0.image (fun ij => lift0 (capPt2 (aprileT N hN ij.1) (aprileS N hN ij.2)))
    have hc1 : img1.card = cap1V0.card := Finset.card_image_of_injective _ fun x y h => by
      obtain ⟨ht, hs⟩ := capPt1_injective_coords (hlift0_inj h)
      exact Prod.ext (hspec.1 ht) (hspec.2.1 hs)
    have hc2 : img2.card = cap2V0.card := Finset.card_image_of_injective _ fun x y h => by
      obtain ⟨ht, hs⟩ := capPt2_injective_coords (hlift0_inj h)
      exact Prod.ext (hspec.1 ht) (hspec.2.1 hs)
    have hdisj12 : Disjoint img1 img2 := Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rcases Finset.mem_image.mp hv1 with ⟨ij1, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨ij2, _, hEq⟩
      have hz := congr_fun (hlift0_inj hEq) 2
      linarith [hcap1_z ij1.1 ij1.2, hcap2_z ij2.1 ij2.2]
    have hsub : img1 ∪ img2 ⊆ V0 := Finset.union_subset
      (Finset.image_subset_iff.mpr fun ij hij => (Finset.mem_filter.mp hij).2)
      (Finset.image_subset_iff.mpr fun ij hij => (Finset.mem_filter.mp hij).2)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj12, hc1, hc2] at hle
    exact hle
  have htot1 : cap1Fin.card + cap1V0.card = N ^ 2 := by
    have hdisj : Disjoint cap1Fin cap1V0 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hun : cap1Fin ∪ cap1V0 = Finset.univ := by
      ext ij; simp only [cap1Fin, cap1V0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (em _).symm
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    simpa [sq] using hc.symm
  have htot2 : cap2Fin.card + cap2V0.card = N ^ 2 := by
    have hdisj : Disjoint cap2Fin cap2V0 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hun : cap2Fin ∪ cap2V0 = Finset.univ := by
      ext ij; simp only [cap2Fin, cap2V0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (em _).symm
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    simpa [sq] using hc.symm
  exact ⟨{
    r₁ := r₁, hr₁_le := hr₁_le, T₁ := T₁, hker_dim := hker_dim,
    E := E, hE_card := hE_card, hE_extreme := hE_ext,
    Λ := Λ, hΛ_nonneg := hΛ_nn, hΛ_exact := hΛ_exact,
    Ttilde := Ttilde, hTtilde_eq := rfl, hTtilde_nonneg := hTtilde_nn,
    hTtilde_sum := hTtilde_sum, hTtilde_repr := hTtilde_repr,
    hcross_mem := hcross_mem,
    A := A, B' := B', V0 := V0, hA_def := rfl, hB'_def := rfl, hV0_def := rfl,
    hrow_unique_pair := hrow_unique_pair, hrow_support := hrow_support,
    hrow_pos_partner_A := hpartner_A, hrow_pos_partner_B := hpartner_B,
    G1 := G1, G2 := G2,
    hG1_sub := Finset.filter_subset _ _, hG2_sub := Finset.filter_subset _ _,
    hG1_mem := fun ab => by simp [G1, and_assoc],
    hG2_mem := fun ab => by simp [G2, and_assoc],
    hG_disj := hG_disj,
    hG1_card := by omega,
    hG2_card := by omega,
    hG12_card := by omega }⟩

end Step32Graphs

end

end AprileXd
