import AprileXd.PolytopeLift

/-!
# AprileXd.Rigidity: Algebraic `K_{3,3}` Locking (Step 3.3)

## Module Scope (`AprileXd`)
- `k33_vandermonde_identity`: explicit 3×3 Vandermonde determinant identity.
- `k22_coplanar_det4_zero`: any `K_{2,2}` in `A × B'` produces 4 coplanar crossing points.
- `k33_parabola_plane_impossible` & `k33_single_parabola_impossible`: Euler-free exclusion of
  single-parabola `K_{3,3}` subgraphs.
- `k22_rect_height_locking`, `sidon_no_parallel_parabola_chord`, & `k33_locks_to_curve`:
  Sidon-forced locking of every `K_{3,3}` in `G₁` or `G₂` onto a unique `LockedCurve ℓ`.

*(Steps 3.4–3.5 live in `AprileXd/Bootstrap.lean`; Steps 3.6–3.7 and Theorems 3–4
live in `AprileXd/Disproof.lean`.)*
-/

namespace AprileXd

open Finset Matrix

noncomputable section

/-! ## Section 1: Step 3.3 — Unified Cap/Curve Geometry, `K_{2,2}` Coplanarity & `K_{3,3}` Locking -/

section Step33Locking

/-- Explicit 3×3 Vandermonde determinant identity (explicit 3×3 Vandermonde expansion). -/
lemma k33_vandermonde_identity (x0 x1 x2 : ℝ) :
    Matrix.det (Matrix.of ![![(1 : ℝ), x0, x0 ^ 2], ![1, x1, x1 ^ 2], ![1, x2, x2 ^ 2]]) =
      (x1 - x0) * (x2 - x0) * (x2 - x1) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Unified cap parameterization: `side = true` is upper cap `capPt1`, `side = false` is lower cap `capPt2`. -/
def capPt (side : Bool) (t s : ℝ) : Fin 3 → ℝ :=
  if side then capPt1 t s else capPt2 t s

/-- Unified lens functional matching `capPt side`: `Φ₁` for `true`, `Φ₂` for `false`. -/
def lensPhi (side : Bool) (x : Fin 3 → ℝ) : ℝ :=
  if side then lensPhi1 x else lensPhi2 x

/-- Unified generator curve on the `A` side (`x₃ > 0`) for `(side, ori)`. -/
def curveA (side ori : Bool) (x : ℝ) : Fin 3 → ℝ :=
  if side then (if ori then s1pPt x else s1mPt x)
  else (if ori then s2pPt x else s2mPt x)

/-- Unified generator curve on the `B` side (`x₃ < 0`) for `(side, ori)`. -/
def curveB (side ori : Bool) (y : ℝ) : Fin 3 → ℝ :=
  if side then (if ori then s1mPt y else s1pPt y)
  else (if ori then s2mPt y else s2pPt y)

lemma curveAB_mid_eq (side ori : Bool) (x y : ℝ) :
    (1 / 2 : ℝ) • (curveA side ori x + curveB side ori y) =
      if ori then capPt side x y else capPt side y x := by
  cases side <;> cases ori <;> simp only [capPt, curveA, curveB, ↓reduceIte, Bool.false_eq_true]
  · rw [add_comm, capPt2_eq_mid]
  · rw [capPt2_eq_mid]
  · rw [add_comm, capPt1_eq_mid]
  · rw [capPt1_eq_mid]

lemma lensPhi_capPt (side : Bool) (t s : ℝ) : lensPhi side (capPt side t s) = 41 / 20 := by
  cases side <;> simp [lensPhi, capPt, lensPhi1_capPt1, lensPhi2_capPt2]

lemma lensPhi_le_of_mem_convexHull (N : ℕ) (hN : 2 ≤ N) (side : Bool) {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range (aprilePolarRows N hN))) :
    lensPhi side x ≤ 41 / 20 := by
  have hspec := aprileTS_spec N hN
  cases side
  · refine convexHull_min ?_ (convex_lensPhi2_le (41 / 20)) hx
    rintro _ ⟨r, rfl⟩
    change lensPhi2 (aprilePolarRows N hN r) ≤ 41 / 20
    unfold aprilePolarRows
    rcases polarIdx N r with k | ⟨⟨i, j⟩ | ⟨i, j⟩⟩ <;> dsimp only
    · rw [lensPhi2_B8 k]; norm_num
    · exact le_of_lt (lensPhi2_capPt1_lt _ _ (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j))
    · rw [lensPhi2_capPt2]
  · refine convexHull_min ?_ (convex_lensPhi1_le (41 / 20)) hx
    rintro _ ⟨r, rfl⟩
    change lensPhi1 (aprilePolarRows N hN r) ≤ 41 / 20
    unfold aprilePolarRows
    rcases polarIdx N r with k | ⟨⟨i, j⟩ | ⟨i, j⟩⟩ <;> dsimp only
    · rw [lensPhi1_B8 k]; norm_num
    · rw [lensPhi1_capPt1]
    · exact le_of_lt (lensPhi1_capPt2_lt _ _ (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j))

/-- A height-locked 4D generator curve pair `ℓ = (c₀, h, k, side, ori)`. -/
structure LockedCurve where
  c0 : Fin 3 → ℝ
  h : ℝ
  k : ℝ
  hh : 0 < h
  hk : 0 < k
  side : Bool
  ori : Bool

lemma LockedCurve.ext_iff (ℓ1 ℓ2 : LockedCurve) :
    ℓ1 = ℓ2 ↔ ℓ1.c0 = ℓ2.c0 ∧ ℓ1.h = ℓ2.h ∧ ℓ1.k = ℓ2.k ∧ ℓ1.side = ℓ2.side ∧ ℓ1.ori = ℓ2.ori := by
  cases ℓ1; cases ℓ2; simp

/-- Lifted `A`-side point `lockedA ℓ x ∈ {x₃ = ℓ.h}`. -/
def lockedA (ℓ : LockedCurve) (x : ℝ) : Fin 4 → ℝ :=
  let p := ℓ.c0 + ((ℓ.h + ℓ.k) / (2 * ℓ.k)) • curveA ℓ.side ℓ.ori x
  ![p 0, p 1, p 2, ℓ.h]

/-- Lifted `B`-side point `lockedB ℓ y ∈ {x₃ = -ℓ.k}`. -/
def lockedB (ℓ : LockedCurve) (y : ℝ) : Fin 4 → ℝ :=
  let q := (-(ℓ.k / ℓ.h)) • ℓ.c0 + ((ℓ.h + ℓ.k) / (2 * ℓ.h)) • curveB ℓ.side ℓ.ori y
  ![q 0, q 1, q 2, -ℓ.k]

lemma lockedA_three (ℓ : LockedCurve) (x : ℝ) : lockedA ℓ x 3 = ℓ.h := rfl
lemma lockedB_three (ℓ : LockedCurve) (y : ℝ) : lockedB ℓ y 3 = -ℓ.k := rfl

lemma lockedA_castSucc (ℓ : LockedCurve) (x : ℝ) (j : Fin 3) :
    lockedA ℓ x j.castSucc = ℓ.c0 j + ((ℓ.h + ℓ.k) / (2 * ℓ.k)) * curveA ℓ.side ℓ.ori x j := by
  fin_cases j <;> simp [lockedA]

lemma lockedB_castSucc (ℓ : LockedCurve) (y : ℝ) (j : Fin 3) :
    lockedB ℓ y j.castSucc = -(ℓ.k / ℓ.h) * ℓ.c0 j + ((ℓ.h + ℓ.k) / (2 * ℓ.h)) * curveB ℓ.side ℓ.ori y j := by
  fin_cases j <;> simp [lockedB]

lemma curveAB_mid_true (side : Bool) (x y : ℝ) :
    (1 / 2 : ℝ) • (curveA side true x + curveB side true y) = capPt side x y := by
  simpa using curveAB_mid_eq side true x y

lemma curveAB_mid_false (side : Bool) (x y : ℝ) :
    (1 / 2 : ℝ) • (curveA side false x + curveB side false y) = capPt side y x := by
  simpa using curveAB_mid_eq side false x y

lemma crossMid4_locked (ℓ : LockedCurve) (x y : ℝ) :
    crossMid4 (lockedA ℓ x) (lockedB ℓ y) =
      if ℓ.ori then capPt ℓ.side x y else capPt ℓ.side y x := by
  rw [← curveAB_mid_eq ℓ.side ℓ.ori x y]
  have hh : ℓ.h ≠ 0 := ne_of_gt ℓ.hh
  have hk : ℓ.k ≠ 0 := ne_of_gt ℓ.hk
  have hsum : ℓ.h + ℓ.k ≠ 0 := ne_of_gt (add_pos ℓ.hh ℓ.hk)
  have hcoord : ∀ j : Fin 3,
      ((-(-ℓ.k)) * (ℓ.c0 j + ((ℓ.h + ℓ.k) / (2 * ℓ.k)) * curveA ℓ.side ℓ.ori x j) +
        ℓ.h * ((-(ℓ.k / ℓ.h)) * ℓ.c0 j + ((ℓ.h + ℓ.k) / (2 * ℓ.h)) * curveB ℓ.side ℓ.ori y j)) /
        (ℓ.h - -ℓ.k) = (1 / 2 : ℝ) * (curveA ℓ.side ℓ.ori x j + curveB ℓ.side ℓ.ori y j) := by
    intro j
    have hden : ℓ.h - -ℓ.k = ℓ.h + ℓ.k := by ring
    rw [hden]; field_simp [hh, hk, hsum]; ring
  ext j
  fin_cases j
  · exact hcoord 0
  · exact hcoord 1
  · exact hcoord 2

lemma lockedA_injective (ℓ : LockedCurve) : Function.Injective (lockedA ℓ) := by
  intro x1 x2 heq
  have hm := congr_arg (fun a => crossMid4 a (lockedB ℓ 0)) heq
  rw [crossMid4_locked, crossMid4_locked] at hm
  cases hside : ℓ.side <;> cases hori : ℓ.ori <;> simp only [hside, hori, ↓reduceIte, Bool.false_eq_true, capPt] at hm
  · exact (capPt2_injective_coords hm).2
  · exact (capPt2_injective_coords hm).1
  · exact (capPt1_injective_coords hm).2
  · exact (capPt1_injective_coords hm).1

lemma lockedB_injective (ℓ : LockedCurve) : Function.Injective (lockedB ℓ) := by
  intro y1 y2 heq
  have hm := congr_arg (fun b => crossMid4 (lockedA ℓ 0) b) heq
  rw [crossMid4_locked, crossMid4_locked] at hm
  cases hside : ℓ.side <;> cases hori : ℓ.ori <;> simp only [hside, hori, ↓reduceIte, Bool.false_eq_true, capPt] at hm
  · exact (capPt2_injective_coords hm).1
  · exact (capPt2_injective_coords hm).2
  · exact (capPt1_injective_coords hm).1
  · exact (capPt1_injective_coords hm).2

/-- Exact 4-point affine dependence on any `K_{2,2}` in `A × B'`. -/
lemma k22_crossMid4_affine_rel {a0 a1 b0 b1 : Fin 4 → ℝ}
    (ha0 : 0 < a0 3) (ha1 : 0 < a1 3) (hb0 : b0 3 < 0) (hb1 : b1 3 < 0) :
    let w00 := 1 / a0 3 + 1 / (-b0 3)
    let w01 := 1 / a0 3 + 1 / (-b1 3)
    let w10 := 1 / a1 3 + 1 / (-b0 3)
    let w11 := 1 / a1 3 + 1 / (-b1 3)
    w00 • crossMid4 a0 b0 - w01 • crossMid4 a0 b1 -
      w10 • crossMid4 a1 b0 + w11 • crossMid4 a1 b1 = 0 := by
  intro w00 w01 w10 w11
  have h1 : ∀ (a b : Fin 4 → ℝ), 0 < a 3 → b 3 < 0 → ∀ k : Fin 3,
      (1 / a 3 + 1 / (-b 3)) * crossMid4 a b k = a k.castSucc / a 3 + b k.castSucc / (-b 3) := by
    intro a b ha hb k
    set ha_v := a 3
    set hb_v := -b 3
    have ha' : ha_v ≠ 0 := ne_of_gt ha
    have hb' : hb_v ≠ 0 := by dsimp [hb_v]; linarith
    have hd' : ha_v + hb_v ≠ 0 := by dsimp [ha_v, hb_v]; linarith
    have hsub : a 3 - b 3 = ha_v + hb_v := by dsimp [ha_v, hb_v]; ring
    dsimp [crossMid4]
    rw [hsub]
    field_simp [ha', hb', hd']; ring
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  rw [h1 a0 b0 ha0 hb0 k, h1 a0 b1 ha0 hb1 k, h1 a1 b0 ha1 hb0 k, h1 a1 b1 ha1 hb1 k]
  ring

/-- Any `K_{2,2}` in `A × B'` produces 4 coplanar crossing points (`det4 = 0`). -/
lemma k22_coplanar_det4_zero {a0 a1 b0 b1 : Fin 4 → ℝ}
    (ha0 : 0 < a0 3) (ha1 : 0 < a1 3) (hb0 : b0 3 < 0) (hb1 : b1 3 < 0) :
    det4 (crossMid4 a0 b0) (crossMid4 a0 b1) (crossMid4 a1 b0) (crossMid4 a1 b1) = 0 := by
  have hrel := k22_crossMid4_affine_rel ha0 ha1 hb0 hb1
  set m00 := crossMid4 a0 b0; set m01 := crossMid4 a0 b1
  set m10 := crossMid4 a1 b0; set m11 := crossMid4 a1 b1
  set w00 := 1 / a0 3 + 1 / (-b0 3)
  set w01 := 1 / a0 3 + 1 / (-b1 3)
  set w10 := 1 / a1 3 + 1 / (-b0 3)
  set w11 := 1 / a1 3 + 1 / (-b1 3)
  have hw11 : 0 < w11 := add_pos (div_pos one_pos ha1) (div_pos one_pos (by linarith))
  have hwsum : w00 - w01 - w10 + w11 = 0 := by dsimp [w00, w01, w10, w11]; ring
  have hcomb : ∀ k : Fin 3,
      m11 k - m00 k = (w01 / w11) * (m01 k - m00 k) + (w10 / w11) * (m10 k - m00 k) := by
    intro k
    have hk := congr_fun hrel k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk
    field_simp [ne_of_gt hw11]
    nlinarith
  rw [det4_eq, hcomb 0, hcomb 1, hcomb 2]
  ring

/-- Pure-scalar 3D cross-product dependence helper (avoids unfolding `let`-bound expressions). -/
private lemma cross_zero_dep {u10 u11 u12 u20 u21 u22 v0 v1 v2 : ℝ}
    (hv : v0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0)
    (hu1 : u10 ≠ 0 ∨ u11 ≠ 0 ∨ u12 ≠ 0)
    (p10 : u11 * v2 - u12 * v1 = 0) (p11 : u12 * v0 - u10 * v2 = 0) (p12 : u10 * v1 - u11 * v0 = 0)
    (p20 : u21 * v2 - u22 * v1 = 0) (p21 : u22 * v0 - u20 * v2 = 0) (p22 : u20 * v1 - u21 * v0 = 0) :
    ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * u10 + β * u20 = 0 ∧ α * u11 + β * u21 = 0 ∧ α * u12 + β * u22 = 0 := by
  rcases hv with hv0 | hv1 | hv2
  · by_cases hu : u10 ≠ 0
    · refine ⟨u20, -u10, Or.inr (neg_ne_zero.mpr hu), by ring, ?_, ?_⟩
      · have hid : v0 * (u20 * u11 - u10 * u21) = u10 * (u20 * v1 - u21 * v0) - u20 * (u10 * v1 - u11 * v0) := by ring
        rw [p22, p12] at hid
        have := (mul_eq_zero.mp (by linarith only [hid] : v0 * (u20 * u11 - u10 * u21) = 0)).resolve_left hv0
        linarith only [this]
      · have hid : v0 * (u20 * u12 - u10 * u22) = u20 * (u12 * v0 - u10 * v2) - u10 * (u22 * v0 - u20 * v2) := by ring
        rw [p11, p21] at hid
        have := (mul_eq_zero.mp (by linarith only [hid] : v0 * (u20 * u12 - u10 * u22) = 0)).resolve_left hv0
        linarith only [this]
    · push Not at hu
      have h11 : u11 = 0 := (mul_eq_zero.mp (by rw [hu] at p12; linarith only [p12] : v0 * u11 = 0)).resolve_left hv0
      have h12 : u12 = 0 := (mul_eq_zero.mp (by rw [hu] at p11; linarith only [p11] : v0 * u12 = 0)).resolve_left hv0
      rcases hu1 with h | h | h <;> contradiction
  · by_cases hu : u11 ≠ 0
    · refine ⟨u21, -u11, Or.inr (neg_ne_zero.mpr hu), ?_, by ring, ?_⟩
      · have hid : v1 * (u21 * u10 - u11 * u20) = u21 * (u10 * v1 - u11 * v0) - u11 * (u20 * v1 - u21 * v0) := by ring
        rw [p12, p22] at hid
        have := (mul_eq_zero.mp (by linarith only [hid] : v1 * (u21 * u10 - u11 * u20) = 0)).resolve_left hv1
        linarith only [this]
      · have hid : v1 * (u21 * u12 - u11 * u22) = u11 * (u21 * v2 - u22 * v1) - u21 * (u11 * v2 - u12 * v1) := by ring
        rw [p20, p10] at hid
        have := (mul_eq_zero.mp (by linarith only [hid] : v1 * (u21 * u12 - u11 * u22) = 0)).resolve_left hv1
        linarith only [this]
    · push Not at hu
      have h10 : u10 = 0 := (mul_eq_zero.mp (by rw [hu] at p12; linarith only [p12] : v1 * u10 = 0)).resolve_left hv1
      have h12 : u12 = 0 := (mul_eq_zero.mp (by rw [hu] at p10; linarith only [p10] : v1 * u12 = 0)).resolve_left hv1
      rcases hu1 with h | h | h <;> contradiction
  · by_cases hu : u12 ≠ 0
    · refine ⟨u22, -u12, Or.inr (neg_ne_zero.mpr hu), ?_, ?_, by ring⟩
      · have hid : v2 * (u22 * u10 - u12 * u20) = u12 * (u22 * v0 - u20 * v2) - u22 * (u12 * v0 - u10 * v2) := by ring
        rw [p21, p11] at hid
        have := (mul_eq_zero.mp (by linarith only [hid] : v2 * (u22 * u10 - u12 * u20) = 0)).resolve_left hv2
        linarith only [this]
      · have hid : v2 * (u22 * u11 - u12 * u21) = u22 * (u11 * v2 - u12 * v1) - u12 * (u21 * v2 - u22 * v1) := by ring
        rw [p10, p20] at hid
        have := (mul_eq_zero.mp (by linarith only [hid] : v2 * (u22 * u11 - u12 * u21) = 0)).resolve_left hv2
        linarith only [this]
    · push Not at hu
      have h10 : u10 = 0 := (mul_eq_zero.mp (by rw [hu] at p11; linarith only [p11] : v2 * u10 = 0)).resolve_left hv2
      have h11 : u11 = 0 := (mul_eq_zero.mp (by rw [hu] at p10; linarith only [p10] : v2 * u11 = 0)).resolve_left hv2
      rcases hu1 with h | h | h <;> contradiction

/-- Single-parabola `K_{3,3}` impossibility via 3D cross-product linear algebra +
    `extremePoints_no_three_collinear` (zero ordering/case-splits on heights). -/
lemma k33_parabola_plane_impossible {S : Set (Fin 4 → ℝ)}
    {a b : Fin 3 → Fin 4 → ℝ}
    (ha_ext : ∀ p, a p ∈ S.extremePoints ℝ) (hb_ext : ∀ q, b q ∈ S.extremePoints ℝ)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha3 : ∀ p, 0 < a p 3) (hb3 : ∀ q, b q 3 < 0)
    (W X Y : (Fin 3 → ℝ) → ℝ)
    (haff_W : ∀ u v : Fin 3 → ℝ, ∀ α β : ℝ, α + β = 1 → W (α • u + β • v) = α * W u + β * W v)
    (haff_X : ∀ u v : Fin 3 → ℝ, ∀ α β : ℝ, α + β = 1 → X (α • u + β • v) = α * X u + β * X v)
    (haff_Y : ∀ u v : Fin 3 → ℝ, ∀ α β : ℝ, α + β = 1 → Y (α • u + β • v) = α * Y u + β * Y v)
    (haff_inj : ∀ p0 p1 p2 : Fin 3 → ℝ, ∀ c0 c1 c2 : ℝ, c0 + c1 + c2 = 0 →
      c0 * W p0 + c1 * W p1 + c2 * W p2 = 0 →
      c0 * X p0 + c1 * X p1 + c2 * X p2 = 0 →
      c0 * Y p0 + c1 * Y p1 + c2 * Y p2 = 0 →
      c0 • p0 + c1 • p1 + c2 • p2 = 0)
    (hW0 : ∀ p q : Fin 3, W (crossMid4 (a p) (b q)) = 0)
    (hparab : ∀ p q : Fin 3, Y (crossMid4 (a p) (b q)) + X (crossMid4 (a p) (b q)) ^ 2 = 0) :
    False := by
  let a3d : Fin 3 → Fin 3 → ℝ := fun p k => a p k.castSucc
  let b3d : Fin 3 → Fin 3 → ℝ := fun q k => b q k.castSucc
  let h : Fin 3 → ℝ := fun p => a p 3
  let k : Fin 3 → ℝ := fun q => -b q 3
  have hh : ∀ p, 0 < h p := ha3
  have hk : ∀ q, 0 < k q := fun q => by dsimp [k]; linarith [hb3 q]
  have hmid_aff : ∀ (L : (Fin 3 → ℝ) → ℝ),
      (∀ u v α β, α + β = 1 → L (α • u + β • v) = α * L u + β * L v) →
      ∀ p q, L (crossMid4 (a p) (b q)) = (k q * L (a3d p) + h p * L (b3d q)) / (h p + k q) := by
    intro L hL p q
    have hden : h p + k q ≠ 0 := ne_of_gt (add_pos (hh p) (hk q))
    have heq : crossMid4 (a p) (b q) = (k q / (h p + k q)) • a3d p + (h p / (h p + k q)) • b3d q := by
      ext j; simp only [crossMid4, a3d, b3d, h, k, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : a p 3 - b q 3 = a p 3 + -b q 3 := by ring
      rw [this]; field_simp [hden]
    rw [heq, hL _ _ _ _ (by field_simp [hden]; ring)]
    field_simp [hden]
  -- Plane equation `W(a_p) = C0 * h_p`, `W(b_q) = -C0 * k_q`
  let C0 : ℝ := W (a3d 0) / h 0
  have hWb : ∀ q, W (b3d q) = -C0 * k q := fun q => by
    have h0 := hW0 0 q
    rw [hmid_aff W haff_W 0 q, div_eq_zero_iff] at h0
    have hnum : k q * W (a3d 0) + h 0 * W (b3d q) = 0 := h0.resolve_right (ne_of_gt (add_pos (hh 0) (hk q)))
    dsimp [C0]; field_simp [ne_of_gt (hh 0)]; linarith
  have hWa : ∀ p, W (a3d p) = C0 * h p := fun p => by
    have h0 := hW0 p 0
    rw [hmid_aff W haff_W p 0, div_eq_zero_iff] at h0
    have hnum : k 0 * W (a3d p) + h p * W (b3d 0) = 0 := h0.resolve_right (ne_of_gt (add_pos (hh p) (hk 0)))
    rw [hWb 0] at hnum
    have hfac : k 0 * (W (a3d p) - C0 * h p) = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_left (ne_of_gt (hk 0))]
  -- Parabola bilinearization: `E_q(a_p) = -(Y(a_p) + X(a_p)²) / h_p` independent of `q`
  let z : Fin 3 → ℝ := fun q => 1 / k q
  let γ : Fin 3 → ℝ := fun q => X (b3d q) / k q
  let δ : Fin 3 → ℝ := fun q => Y (b3d q) / k q
  let E : Fin 3 → Fin 3 → ℝ := fun q p =>
    z q * Y (a3d p) + 2 * γ q * X (a3d p) + (δ q * z q + γ q ^ 2) * h p + δ q
  have hE_eq : ∀ p q, E q p = -(Y (a3d p) + X (a3d p) ^ 2) / h p := by
    intro p q
    have hpq := hparab p q
    rw [hmid_aff Y haff_Y p q, hmid_aff X haff_X p q] at hpq
    have hden : h p + k q ≠ 0 := ne_of_gt (add_pos (hh p) (hk q))
    have hhp : h p ≠ 0 := ne_of_gt (hh p)
    have hkq : k q ≠ 0 := ne_of_gt (hk q)
    dsimp [E, z, γ, δ]
    field_simp [hden, hhp, hkq] at hpq ⊢
    nlinarith
  -- Scalar normal components `(n10, n11, n12)` and `(n20, n21, n22)` for `E_1 - E_0`, `E_2 - E_0`
  let n10 : ℝ := 2 * (γ 1 - γ 0)
  let n11 : ℝ := z 1 - z 0
  let n12 : ℝ := (δ 1 * z 1 + γ 1 ^ 2) - (δ 0 * z 0 + γ 0 ^ 2)
  let n20 : ℝ := 2 * (γ 2 - γ 0)
  let n21 : ℝ := z 2 - z 0
  let n22 : ℝ := (δ 2 * z 2 + γ 2 ^ 2) - (δ 0 * z 0 + γ 0 ^ 2)
  let u10 : ℝ := X (a3d 1) - X (a3d 0)
  let u11 : ℝ := Y (a3d 1) - Y (a3d 0)
  let u12 : ℝ := h 1 - h 0
  let u20 : ℝ := X (a3d 2) - X (a3d 0)
  let u21 : ℝ := Y (a3d 2) - Y (a3d 0)
  let u22 : ℝ := h 2 - h 0
  have hE10 : E 1 0 - E 0 0 = 0 := sub_eq_zero.mpr ((hE_eq 0 1).trans (hE_eq 0 0).symm)
  have hE11 : E 1 1 - E 0 1 = 0 := sub_eq_zero.mpr ((hE_eq 1 1).trans (hE_eq 1 0).symm)
  have hE12 : E 1 2 - E 0 2 = 0 := sub_eq_zero.mpr ((hE_eq 2 1).trans (hE_eq 2 0).symm)
  have hE20 : E 2 0 - E 0 0 = 0 := sub_eq_zero.mpr ((hE_eq 0 2).trans (hE_eq 0 0).symm)
  have hE21 : E 2 1 - E 0 1 = 0 := sub_eq_zero.mpr ((hE_eq 1 2).trans (hE_eq 1 0).symm)
  have hE22 : E 2 2 - E 0 2 = 0 := sub_eq_zero.mpr ((hE_eq 2 2).trans (hE_eq 2 0).symm)
  have ho11 : n10 * u10 + n11 * u11 + n12 * u12 = 0 := by
    have : n10 * u10 + n11 * u11 + n12 * u12 = (E 1 1 - E 0 1) - (E 1 0 - E 0 0) := by
      dsimp [n10, n11, n12, u10, u11, u12, E]; ring
    rw [this, hE11, hE10, sub_self]
  have ho21 : n20 * u10 + n21 * u11 + n22 * u12 = 0 := by
    have : n20 * u10 + n21 * u11 + n22 * u12 = (E 2 1 - E 0 1) - (E 2 0 - E 0 0) := by
      dsimp [n20, n21, n22, u10, u11, u12, E]; ring
    rw [this, hE21, hE20, sub_self]
  have ho12 : n10 * u20 + n11 * u21 + n12 * u22 = 0 := by
    have : n10 * u20 + n11 * u21 + n12 * u22 = (E 1 2 - E 0 2) - (E 1 0 - E 0 0) := by
      dsimp [n10, n11, n12, u20, u21, u22, E]; ring
    rw [this, hE12, hE10, sub_self]
  have ho22 : n20 * u20 + n21 * u21 + n22 * u22 = 0 := by
    have : n20 * u20 + n21 * u21 + n22 * u22 = (E 2 2 - E 0 2) - (E 2 0 - E 0 0) := by
      dsimp [n20, n21, n22, u20, u21, u22, E]; ring
    rw [this, hE22, hE20, sub_self]
  -- Cross product `v = n1 × n2` as plain scalars `(v0, v1, v2)`
  let v0 : ℝ := n11 * n22 - n12 * n21
  let v1 : ℝ := n12 * n20 - n10 * n22
  let v2 : ℝ := n10 * n21 - n11 * n20
  -- Helper: lifting 3D affine dependence + `h`-dependence to 4D affine dependence
  have hlift4 : ∀ (pts : Fin 3 → Fin 4 → ℝ) (c0 c1 c2 : ℝ),
      c0 + c1 + c2 = 0 →
      c0 * W (fun k => pts 0 k.castSucc) + c1 * W (fun k => pts 1 k.castSucc) + c2 * W (fun k => pts 2 k.castSucc) = 0 →
      c0 * X (fun k => pts 0 k.castSucc) + c1 * X (fun k => pts 1 k.castSucc) + c2 * X (fun k => pts 2 k.castSucc) = 0 →
      c0 * Y (fun k => pts 0 k.castSucc) + c1 * Y (fun k => pts 1 k.castSucc) + c2 * Y (fun k => pts 2 k.castSucc) = 0 →
      c0 * pts 0 3 + c1 * pts 1 3 + c2 * pts 2 3 = 0 →
      c0 • pts 0 + c1 • pts 1 + c2 • pts 2 = 0 := by
    intro pts c0 c1 c2 hs hW hX hY h3
    have h3d := haff_inj (fun k => pts 0 k.castSucc) (fun k => pts 1 k.castSucc) (fun k => pts 2 k.castSucc)
      c0 c1 c2 hs hW hX hY
    ext j; fin_cases j
    · exact congr_fun h3d 0
    · exact congr_fun h3d 1
    · exact congr_fun h3d 2
    · exact h3
  by_cases hv_zero : v0 = 0 ∧ v1 = 0 ∧ v2 = 0
  · -- `n1` and `n2` are linearly dependent ⇒ `b 0, b 1, b 2` are affinely dependent
    rcases hv_zero with ⟨hv0, hv1, hv2⟩
    have hdep : ∃ lam mu : ℝ, (lam ≠ 0 ∨ mu ≠ 0) ∧
        (lam * n10 + mu * n20 = 0) ∧ (lam * n11 + mu * n21 = 0) ∧ (lam * n12 + mu * n22 = 0) := by
      by_cases h0 : n10 ≠ 0
      · exact ⟨n20, -n10, Or.inr (neg_ne_zero.mpr h0), by ring, by dsimp [v2] at hv2; linarith, by dsimp [v1] at hv1; linarith⟩
      · by_cases h1 : n11 ≠ 0
        · exact ⟨n21, -n11, Or.inr (neg_ne_zero.mpr h1), by dsimp [v2] at hv2; linarith, by ring, by dsimp [v0] at hv0; linarith⟩
        · by_cases h2 : n12 ≠ 0
          · exact ⟨n22, -n12, Or.inr (neg_ne_zero.mpr h2), by dsimp [v1] at hv1; linarith, by dsimp [v0] at hv0; linarith, by ring⟩
          · push Not at h0 h1 h2
            exact ⟨1, 0, Or.inl one_ne_zero, by rw [h0]; ring, by rw [h1]; ring, by rw [h2]; ring⟩
    obtain ⟨lam, mu, hne_lm, hd0, hd1, hd2⟩ := hdep
    have hδ_rel : lam * (δ 1 - δ 0) + mu * (δ 2 - δ 0) = 0 := by
      have hid : lam * (E 1 0 - E 0 0) + mu * (E 2 0 - E 0 0) =
          (lam * n10 + mu * n20) * X (a3d 0) + (lam * n11 + mu * n21) * Y (a3d 0) +
          (lam * n12 + mu * n22) * h 0 + (lam * (δ 1 - δ 0) + mu * (δ 2 - δ 0)) := by
        dsimp [n10, n11, n12, n20, n21, n22, E]; ring
      rw [hE10, hE20, hd0, hd1, hd2] at hid; linarith
    let c0 : ℝ := -(lam + mu) * z 0
    let c1 : ℝ := lam * z 1
    let c2 : ℝ := mu * z 2
    have hsum : c0 + c1 + c2 = 0 := by dsimp [c0, c1, c2, n11, n21] at hd1 ⊢; linarith
    have hX : c0 * X (b3d 0) + c1 * X (b3d 1) + c2 * X (b3d 2) = 0 := by
      have hxb : ∀ q, z q * X (b3d q) = γ q := fun q => by dsimp [z, γ]; ring
      dsimp [c0, c1, c2, n10, n20] at hd0 ⊢
      have : -(lam + mu) * z 0 * X (b3d 0) + lam * z 1 * X (b3d 1) + mu * z 2 * X (b3d 2) =
          -(lam + mu) * γ 0 + lam * γ 1 + mu * γ 2 := by simp only [mul_assoc, hxb]
      rw [this]; linarith
    have hY : c0 * Y (b3d 0) + c1 * Y (b3d 1) + c2 * Y (b3d 2) = 0 := by
      have hyb : ∀ q, z q * Y (b3d q) = δ q := fun q => by dsimp [z, δ]; ring
      dsimp [c0, c1, c2]
      have : -(lam + mu) * z 0 * Y (b3d 0) + lam * z 1 * Y (b3d 1) + mu * z 2 * Y (b3d 2) =
          -(lam + mu) * δ 0 + lam * δ 1 + mu * δ 2 := by simp only [mul_assoc, hyb]
      rw [this]; linarith
    have h3 : c0 * b 0 3 + c1 * b 1 3 + c2 * b 2 3 = 0 := by
      have hzk : ∀ q, z q * b q 3 = -1 := fun q => by
        dsimp [z, k]
        rw [one_div, inv_mul_eq_iff_eq_mul₀ (show -b q 3 ≠ 0 by linarith [hb3 q])]; ring
      dsimp [c0, c1, c2]
      have : -(lam + mu) * z 0 * b 0 3 + lam * z 1 * b 1 3 + mu * z 2 * b 2 3 =
          -(lam + mu) * (-1) + lam * (-1) + mu * (-1) := by simp only [mul_assoc, hzk]
      rw [this]; ring
    have hW : c0 * W (b3d 0) + c1 * W (b3d 1) + c2 * W (b3d 2) = 0 := by
      rw [hWb 0, hWb 1, hWb 2]
      have hid : c0 * (-C0 * k 0) + c1 * (-C0 * k 1) + c2 * (-C0 * k 2) =
          C0 * (c0 * b 0 3 + c1 * b 1 3 + c2 * b 2 3) := by dsimp [k]; ring
      rw [hid, h3, mul_zero]
    have h4 := hlift4 b c0 c1 c2 hsum hW hX hY h3
    have hzero := extremePoints_no_three_collinear (hb_ext 0) (hb_ext 1) (hb_ext 2)
      (fun h => by have := hb_inj h; omega) (fun h => by have := hb_inj h; omega)
      (fun h => by have := hb_inj h; omega) c0 c1 c2 hsum h4
    rcases hne_lm with hlam | hmu
    · exact mul_ne_zero hlam (div_ne_zero one_ne_zero (ne_of_gt (hk 1))) hzero.2.1
    · exact mul_ne_zero hmu (div_ne_zero one_ne_zero (ne_of_gt (hk 2))) hzero.2.2
  · -- `(v0, v1, v2) ≠ 0` ⇒ both `u1, u2` are parallel to `v` ⇒ `a 0, a 1, a 2` are affinely dependent
    have hcross : ∀ x0 x1 x2 : ℝ, n10 * x0 + n11 * x1 + n12 * x2 = 0 →
        n20 * x0 + n21 * x1 + n22 * x2 = 0 →
        x1 * v2 - x2 * v1 = 0 ∧ x2 * v0 - x0 * v2 = 0 ∧ x0 * v1 - x1 * v0 = 0 := by
      intro x0 x1 x2 h1 h2
      have i0 : x1 * v2 - x2 * v1 = n10 * (n20 * x0 + n21 * x1 + n22 * x2) - n20 * (n10 * x0 + n11 * x1 + n12 * x2) := by
        dsimp [v0, v1, v2]; ring
      have i1 : x2 * v0 - x0 * v2 = n11 * (n20 * x0 + n21 * x1 + n22 * x2) - n21 * (n10 * x0 + n11 * x1 + n12 * x2) := by
        dsimp [v0, v1, v2]; ring
      have i2 : x0 * v1 - x1 * v0 = n12 * (n20 * x0 + n21 * x1 + n22 * x2) - n22 * (n10 * x0 + n11 * x1 + n12 * x2) := by
        dsimp [v0, v1, v2]; ring
      rw [h1, h2] at i0 i1 i2
      exact ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨p10, p11, p12⟩ := hcross u10 u11 u12 ho11 ho21
    obtain ⟨p20, p21, p22⟩ := hcross u20 u21 u22 ho12 ho22
    have hv_ex : v0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0 := by tauto
    have hu1_ne : u10 ≠ 0 ∨ u11 ≠ 0 ∨ u12 ≠ 0 := by
      by_contra hall; push Not at hall
      rcases hall with ⟨hu10, hu11, hu12⟩
      have h3 : (1 : ℝ) * a 1 3 + (-1 : ℝ) * a 0 3 + 0 * a 2 3 = 0 := by dsimp [u12, h] at hu12; linarith
      have hW : (1 : ℝ) * W (a3d 1) + (-1 : ℝ) * W (a3d 0) + 0 * W (a3d 2) = 0 := by
        rw [hWa 1, hWa 0, hWa 2]; dsimp [u12, h] at hu12
        have : 1 * (C0 * h 1) + -1 * (C0 * h 0) + 0 * (C0 * h 2) = C0 * (h 1 - h 0) := by ring
        rw [this, hu12, mul_zero]
      have hX : (1 : ℝ) * X (a3d 1) + (-1 : ℝ) * X (a3d 0) + 0 * X (a3d 2) = 0 := by dsimp [u10] at hu10; linarith
      have hY : (1 : ℝ) * Y (a3d 1) + (-1 : ℝ) * Y (a3d 0) + 0 * Y (a3d 2) = 0 := by dsimp [u11] at hu11; linarith
      have h4 := hlift4 ![a 1, a 0, a 2] 1 (-1) 0 (by norm_num) hW hX hY h3
      have ha10 : a 1 = a 0 := by
        ext j; have hj := congr_fun h4 j; simp at hj; linarith
      have := ha_inj ha10; omega
    have hex_ab : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
        α * u10 + β * u20 = 0 ∧ α * u11 + β * u21 = 0 ∧ α * u12 + β * u22 = 0 :=
      cross_zero_dep hv_ex hu1_ne p10 p11 p12 p20 p21 p22
    obtain ⟨α, β, hne_ab, haX, haY, haH⟩ := hex_ab
    have h4 := hlift4 a (-(α + β)) α β (by ring)
      (by rw [hWa 0, hWa 1, hWa 2]
          have hid : -(α + β) * (C0 * h 0) + α * (C0 * h 1) + β * (C0 * h 2) = C0 * (α * u12 + β * u22) := by
            dsimp [u12, u22]; ring
          rw [hid, haH, mul_zero])
      (by dsimp [u10, u20] at haX; linarith only [haX])
      (by dsimp [u11, u21] at haY; linarith only [haY])
      (by dsimp [u12, u22, h] at haH; linarith only [haH])
    have hzero := extremePoints_no_three_collinear (ha_ext 0) (ha_ext 1) (ha_ext 2)
      (fun h => by have := ha_inj h; omega) (fun h => by have := ha_inj h; omega)
      (fun h => by have := ha_inj h; omega) (-(α + β)) α β (by ring) h4
    rcases hne_ab with hα | hβ
    · exact hα hzero.2.1
    · exact hβ hzero.2.2

/-- Instantiation of `k33_parabola_plane_impossible` for any single `t = t₀` or `s = s₀` parabola
    on either cap (`side = true` or `side = false`). -/
lemma k33_single_parabola_impossible {S : Set (Fin 4 → ℝ)}
    {a b : Fin 3 → Fin 4 → ℝ}
    (ha_ext : ∀ p, a p ∈ S.extremePoints ℝ) (hb_ext : ∀ q, b q ∈ S.extremePoints ℝ)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha3 : ∀ p, 0 < a p 3) (hb3 : ∀ q, b q 3 < 0)
    (side : Bool) (t s : Fin 3 → Fin 3 → ℝ)
    (hmid : ∀ p q, crossMid4 (a p) (b q) = capPt side (t p q) (s p q))
    (hconst : (∃ t0, ∀ p q, t p q = t0) ∨ (∃ s0, ∀ p q, s p q = s0)) :
    False := by
  have hlin_aff : ∀ (L : (Fin 3 → ℝ) → ℝ) (c0 c1 c2 d : ℝ),
      (∀ x, L x = c0 * x 0 + c1 * x 1 + c2 * x 2 + d) →
      ∀ u v α β, α + β = 1 → L (α • u + β • v) = α * L u + β * L v := by
    intro L c0 c1 c2 d hL u v α β hab
    rw [hL, hL, hL]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hd : d = α * d + β * d := by rw [← add_mul, hab, one_mul]
    linarith
  have hsum_const : ∀ (c0 c1 c2 K : ℝ), c0 + c1 + c2 = 0 → c0 * K + c1 * K + c2 * K = 0 :=
    fun c0 c1 c2 K hs => by rw [← add_mul, ← add_mul, hs, zero_mul]
  cases side
  · rcases hconst with ⟨t0, ht⟩ | ⟨s0, hs⟩
    · let W : (Fin 3 → ℝ) → ℝ := fun x => (5 / 13 : ℝ) * x 0 + (25 / 13 : ℝ) * x 1 - t0
      let X : (Fin 3 → ℝ) → ℝ := fun x => (25 / 13 : ℝ) * x 0 - (5 / 13 : ℝ) * x 1
      let Y : (Fin 3 → ℝ) → ℝ := fun x => -40 * x 2 - (82 - t0 ^ 2)
      refine k33_parabola_plane_impossible ha_ext hb_ext ha_inj hb_inj ha3 hb3 W X Y
        (hlin_aff W (5/13) (25/13) 0 (-t0) fun x => by dsimp [W]; ring)
        (hlin_aff X (25/13) (-5/13) 0 0 fun x => by dsimp [X]; ring)
        (hlin_aff Y 0 0 (-40) (-(82 - t0^2)) fun x => by dsimp [Y]; ring)
        (fun p0 p1 p2 c0 c1 c2 hsum hW hX hY => by
          dsimp [W, X, Y] at hW hX hY
          have ht0 := hsum_const c0 c1 c2 t0 hsum
          have hy0 := hsum_const c0 c1 c2 (82 - t0 ^ 2) hsum
          have h0 : c0 * p0 0 + c1 * p1 0 + c2 * p2 0 = 0 := by linarith
          have h1 : c0 * p0 1 + c1 * p1 1 + c2 * p2 1 = 0 := by linarith
          have h2 : c0 * p0 2 + c1 * p1 2 + c2 * p2 2 = 0 := by linarith
          ext k; fin_cases k
          · exact h0
          · exact h1
          · exact h2)
        (fun p q => by
          rw [hmid p q, ht p q]; dsimp [W, capPt]
          rcases capPt2_coords t0 (s p q) with ⟨h0, h1, _⟩; rw [h0, h1]; ring)
        (fun p q => by
          rw [hmid p q, ht p q]; dsimp [X, Y, capPt]
          rcases capPt2_coords t0 (s p q) with ⟨h0, h1, h2⟩; rw [h0, h1, h2]; ring)
    · let W : (Fin 3 → ℝ) → ℝ := fun x => (25 / 13 : ℝ) * x 0 - (5 / 13 : ℝ) * x 1 - s0
      let X : (Fin 3 → ℝ) → ℝ := fun x => (5 / 13 : ℝ) * x 0 + (25 / 13 : ℝ) * x 1
      let Y : (Fin 3 → ℝ) → ℝ := fun x => -40 * x 2 - (82 - s0 ^ 2)
      refine k33_parabola_plane_impossible ha_ext hb_ext ha_inj hb_inj ha3 hb3 W X Y
        (hlin_aff W (25/13) (-5/13) 0 (-s0) fun x => by dsimp [W]; ring)
        (hlin_aff X (5/13) (25/13) 0 0 fun x => by dsimp [X]; ring)
        (hlin_aff Y 0 0 (-40) (-(82 - s0^2)) fun x => by dsimp [Y]; ring)
        (fun p0 p1 p2 c0 c1 c2 hsum hW hX hY => by
          dsimp [W, X, Y] at hW hX hY
          have hs0 := hsum_const c0 c1 c2 s0 hsum
          have hy0 := hsum_const c0 c1 c2 (82 - s0 ^ 2) hsum
          have h0 : c0 * p0 0 + c1 * p1 0 + c2 * p2 0 = 0 := by linarith
          have h1 : c0 * p0 1 + c1 * p1 1 + c2 * p2 1 = 0 := by linarith
          have h2 : c0 * p0 2 + c1 * p1 2 + c2 * p2 2 = 0 := by linarith
          ext k; fin_cases k
          · exact h0
          · exact h1
          · exact h2)
        (fun p q => by
          rw [hmid p q, hs p q]; dsimp [W, capPt]
          rcases capPt2_coords (t p q) s0 with ⟨h0, h1, _⟩; rw [h0, h1]; ring)
        (fun p q => by
          rw [hmid p q, hs p q]; dsimp [X, Y, capPt]
          rcases capPt2_coords (t p q) s0 with ⟨h0, h1, h2⟩; rw [h0, h1, h2]; ring)
  · rcases hconst with ⟨t0, ht⟩ | ⟨s0, hs⟩
    · let W : (Fin 3 → ℝ) → ℝ := fun x => (25 / 13 : ℝ) * x 0 + (5 / 13 : ℝ) * x 1 - t0
      let X : (Fin 3 → ℝ) → ℝ := fun x => (-5 / 13 : ℝ) * x 0 + (25 / 13 : ℝ) * x 1
      let Y : (Fin 3 → ℝ) → ℝ := fun x => 40 * x 2 - (82 - t0 ^ 2)
      refine k33_parabola_plane_impossible ha_ext hb_ext ha_inj hb_inj ha3 hb3 W X Y
        (hlin_aff W (25/13) (5/13) 0 (-t0) fun x => by dsimp [W]; ring)
        (hlin_aff X (-5/13) (25/13) 0 0 fun x => by dsimp [X]; ring)
        (hlin_aff Y 0 0 40 (-(82 - t0^2)) fun x => by dsimp [Y]; ring)
        (fun p0 p1 p2 c0 c1 c2 hsum hW hX hY => by
          dsimp [W, X, Y] at hW hX hY
          have ht0 := hsum_const c0 c1 c2 t0 hsum
          have hy0 := hsum_const c0 c1 c2 (82 - t0 ^ 2) hsum
          have h0 : c0 * p0 0 + c1 * p1 0 + c2 * p2 0 = 0 := by linarith
          have h1 : c0 * p0 1 + c1 * p1 1 + c2 * p2 1 = 0 := by linarith
          have h2 : c0 * p0 2 + c1 * p1 2 + c2 * p2 2 = 0 := by linarith
          ext k; fin_cases k
          · exact h0
          · exact h1
          · exact h2)
        (fun p q => by
          rw [hmid p q, ht p q]; dsimp [W, capPt]
          rcases capPt1_coords t0 (s p q) with ⟨h0, h1, _⟩; rw [h0, h1]; ring)
        (fun p q => by
          rw [hmid p q, ht p q]; dsimp [X, Y, capPt]
          rcases capPt1_coords t0 (s p q) with ⟨h0, h1, h2⟩; rw [h0, h1, h2]; ring)
    · let W : (Fin 3 → ℝ) → ℝ := fun x => (-5 / 13 : ℝ) * x 0 + (25 / 13 : ℝ) * x 1 - s0
      let X : (Fin 3 → ℝ) → ℝ := fun x => (25 / 13 : ℝ) * x 0 + (5 / 13 : ℝ) * x 1
      let Y : (Fin 3 → ℝ) → ℝ := fun x => 40 * x 2 - (82 - s0 ^ 2)
      refine k33_parabola_plane_impossible ha_ext hb_ext ha_inj hb_inj ha3 hb3 W X Y
        (hlin_aff W (-5/13) (25/13) 0 (-s0) fun x => by dsimp [W]; ring)
        (hlin_aff X (25/13) (5/13) 0 0 fun x => by dsimp [X]; ring)
        (hlin_aff Y 0 0 40 (-(82 - s0^2)) fun x => by dsimp [Y]; ring)
        (fun p0 p1 p2 c0 c1 c2 hsum hW hX hY => by
          dsimp [W, X, Y] at hW hX hY
          have hs0 := hsum_const c0 c1 c2 s0 hsum
          have hy0 := hsum_const c0 c1 c2 (82 - s0 ^ 2) hsum
          have h0 : c0 * p0 0 + c1 * p1 0 + c2 * p2 0 = 0 := by linarith
          have h1 : c0 * p0 1 + c1 * p1 1 + c2 * p2 1 = 0 := by linarith
          have h2 : c0 * p0 2 + c1 * p1 2 + c2 * p2 2 = 0 := by linarith
          ext k; fin_cases k
          · exact h0
          · exact h1
          · exact h2)
        (fun p q => by
          rw [hmid p q, hs p q]; dsimp [W, capPt]
          rcases capPt1_coords (t p q) s0 with ⟨h0, h1, _⟩; rw [h0, h1]; ring)
        (fun p q => by
          rw [hmid p q, hs p q]; dsimp [X, Y, capPt]
          rcases capPt1_coords (t p q) s0 with ⟨h0, h1, h2⟩; rw [h0, h1, h2]; ring)

/-- Unique affine relation on 4 distinct rectangle corners of `capPt side`:
    any vanishing affine combination `λ₀₀ p₀₀ + λ₀₁ p₀₁ + λ₁₀ p₁₀ + λ₁₁ p₁₁ = 0`
    forces `λ₀₀ = λ₁₁ = -λ₀₁ = -λ₁₀`. -/
lemma rect_unique_affine_rel (side : Bool) {t0 t1 s0 s1 : ℝ} (ht : t0 ≠ t1) (hs : s0 ≠ s1)
    (l00 l01 l10 l11 : ℝ) (hsum : l00 + l01 + l10 + l11 = 0)
    (hcomb : l00 • capPt side t0 s0 + l01 • capPt side t0 s1 +
             l10 • capPt side t1 s0 + l11 • capPt side t1 s1 = 0) :
    l00 = l11 ∧ l01 = -l11 ∧ l10 = -l11 := by
  have h0 := congr_fun hcomb 0
  have h1 := congr_fun hcomb 1
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h0 h1
  have hl00 : l00 = -(l01 + l10 + l11) := by linarith
  cases side <;> simp only [capPt, ↓reduceIte, Bool.false_eq_true] at h0 h1
  · rcases capPt2_coords t0 s0 with ⟨a0, a1, _⟩; rcases capPt2_coords t0 s1 with ⟨b0, b1, _⟩
    rcases capPt2_coords t1 s0 with ⟨c0, c1, _⟩; rcases capPt2_coords t1 s1 with ⟨d0, d1, _⟩
    rw [a0, b0, c0, d0, hl00] at h0; rw [a1, b1, c1, d1, hl00] at h1
    have hdt : t1 - t0 ≠ 0 := sub_ne_zero.mpr ht.symm
    have hds : s1 - s0 ≠ 0 := sub_ne_zero.mpr hs.symm
    have h0' : (l10 + l11) * ((t1 - t0) / 10) + (l01 + l11) * ((s1 - s0) / 2) = 0 := by linarith
    have h1' : (l10 + l11) * ((t1 - t0) / 2) - (l01 + l11) * ((s1 - s0) / 10) = 0 := by linarith
    have hA : (l01 + l11) * (s1 - s0) = 0 := by linarith
    have hB : (l10 + l11) * (t1 - t0) = 0 := by linarith
    have h01 : l01 + l11 = 0 := (mul_eq_zero.mp hA).resolve_right hds
    have h10 : l10 + l11 = 0 := (mul_eq_zero.mp hB).resolve_right hdt
    exact ⟨by linarith, by linarith, by linarith⟩
  · rcases capPt1_coords t0 s0 with ⟨a0, a1, _⟩; rcases capPt1_coords t0 s1 with ⟨b0, b1, _⟩
    rcases capPt1_coords t1 s0 with ⟨c0, c1, _⟩; rcases capPt1_coords t1 s1 with ⟨d0, d1, _⟩
    rw [a0, b0, c0, d0, hl00] at h0; rw [a1, b1, c1, d1, hl00] at h1
    have hdt : t1 - t0 ≠ 0 := sub_ne_zero.mpr ht.symm
    have hds : s1 - s0 ≠ 0 := sub_ne_zero.mpr hs.symm
    have h0' : (l10 + l11) * ((t1 - t0) / 2) - (l01 + l11) * ((s1 - s0) / 10) = 0 := by linarith
    have h1' : (l10 + l11) * ((t1 - t0) / 10) + (l01 + l11) * ((s1 - s0) / 2) = 0 := by linarith
    have hA : (l01 + l11) * (s1 - s0) = 0 := by linarith
    have hB : (l10 + l11) * (t1 - t0) = 0 := by linarith
    have h01 : l01 + l11 = 0 := (mul_eq_zero.mp hA).resolve_right hds
    have h10 : l10 + l11 = 0 := (mul_eq_zero.mp hB).resolve_right hdt
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **Rectangle Height-Locking Lemma (`k22_rect_height_locking`):**
    If the 4 distinct crossing points `m(a_p, b_q)` (`p, q ∈ {0, 1}`) of a `K_{2,2}` in `A × B'`
    occupy the 4 corners of a grid rectangle `{t₀, t₁} × {s₀, s₁}` on `capPt side`, then
    `a₀ 3 = a₁ 3`, `b₀ 3 = b₁ 3`, and there exists `ℓ : LockedCurve` with `ℓ.side = side`
    such that `a₀, a₁ = lockedA ℓ x₀, lockedA ℓ x₁` and `b₀, b₁ = lockedB ℓ y₀, lockedB ℓ y₁`. -/
lemma k22_rect_height_locking {a0 a1 b0 b1 : Fin 4 → ℝ}
    (ha0 : 0 < a0 3) (ha1 : 0 < a1 3) (hb0 : b0 3 < 0) (hb1 : b1 3 < 0)
    (side : Bool) (t s : Fin 2 → Fin 2 → ℝ)
    (hmid : ∀ p q : Fin 2, crossMid4 (if p = 0 then a0 else a1) (if q = 0 then b0 else b1) =
      capPt side (t p q) (s p q))
    (hinj : Function.Injective (fun pq : Fin 2 × Fin 2 => (t pq.1 pq.2, s pq.1 pq.2)))
    (tA tB sA sB : ℝ) (htAB : tA ≠ tB) (hsAB : sA ≠ sB)
    (hrect_t : ∀ p q, t p q = tA ∨ t p q = tB)
    (hrect_s : ∀ p q, s p q = sA ∨ s p q = sB) :
    ∃ ℓ : LockedCurve, ℓ.side = side ∧
      ∃ x0 x1 y0 y1 : ℝ, x0 ≠ x1 ∧ y0 ≠ y1 ∧
        a0 = lockedA ℓ x0 ∧ a1 = lockedA ℓ x1 ∧
        b0 = lockedB ℓ y0 ∧ b1 = lockedB ℓ y1 ∧
        ((ℓ.ori = true ∧ x0 = t 0 0 ∧ x1 = t 1 0 ∧ y0 = s 0 0 ∧ y1 = s 0 1 ∧
          t 0 1 = t 0 0 ∧ t 1 1 = t 1 0 ∧ s 1 0 = s 0 0 ∧ s 1 1 = s 0 1) ∨
         (ℓ.ori = false ∧ x0 = s 0 0 ∧ x1 = s 1 0 ∧ y0 = t 0 0 ∧ y1 = t 0 1 ∧
          s 0 1 = s 0 0 ∧ s 1 1 = s 1 0 ∧ t 1 0 = t 0 0 ∧ t 1 1 = t 0 1)) := by
  set w00 := 1 / a0 3 + 1 / (-b0 3)
  set w01 := 1 / a0 3 + 1 / (-b1 3)
  set w10 := 1 / a1 3 + 1 / (-b0 3)
  set w11 := 1 / a1 3 + 1 / (-b1 3)
  have hw00 : 0 < w00 := add_pos (div_pos one_pos ha0) (div_pos one_pos (by linarith))
  have hw01 : 0 < w01 := add_pos (div_pos one_pos ha0) (div_pos one_pos (by linarith))
  have hw10 : 0 < w10 := add_pos (div_pos one_pos ha1) (div_pos one_pos (by linarith))
  have hw11 : 0 < w11 := add_pos (div_pos one_pos ha1) (div_pos one_pos (by linarith))
  have hrel := k22_crossMid4_affine_rel ha0 ha1 hb0 hb1
  have hm00 : crossMid4 a0 b0 = capPt side (t 0 0) (s 0 0) := hmid 0 0
  have hm01 : crossMid4 a0 b1 = capPt side (t 0 1) (s 0 1) := hmid 0 1
  have hm10 : crossMid4 a1 b0 = capPt side (t 1 0) (s 1 0) := hmid 1 0
  have hm11 : crossMid4 a1 b1 = capPt side (t 1 1) (s 1 1) := hmid 1 1
  rw [hm00, hm01, hm10, hm11] at hrel
  -- Fix `ta := t 0 0, sa := s 0 0` and let `tb ≠ ta, sb ≠ sa` be the other rectangle coordinates!
  -- Only 6 permutations of the remaining 3 corners remain (zero blowup!).
  have hdiag : (t 0 0 ≠ t 1 1 ∧ s 0 0 ≠ s 1 1) ∧
      ((t 0 1 = t 0 0 ∧ s 0 1 = s 1 1 ∧ t 1 0 = t 1 1 ∧ s 1 0 = s 0 0) ∨
       (t 0 1 = t 1 1 ∧ s 0 1 = s 0 0 ∧ t 1 0 = t 0 0 ∧ s 1 0 = s 1 1)) := by
    let ta : ℝ := t 0 0
    let sa : ℝ := s 0 0
    let tb : ℝ := if ta = tA then tB else tA
    let sb : ℝ := if sa = sA then sB else sA
    have htab : ta ≠ tb := by
      rcases hrect_t 0 0 with h | h <;> simp [ta, tb, h, htAB, htAB.symm]
    have hsab : sa ≠ sb := by
      rcases hrect_s 0 0 with h | h <;> simp [sa, sb, h, hsAB, hsAB.symm]
    have ht_mem : ∀ p q, t p q = ta ∨ t p q = tb := fun p q => by
      rcases hrect_t 0 0 with h0 | h0 <;> rcases hrect_t p q with h1 | h1 <;>
        simp [ta, tb, h0, h1, htAB, htAB.symm]
    have hs_mem : ∀ p q, s p q = sa ∨ s p q = sb := fun p q => by
      rcases hrect_s 0 0 with h0 | h0 <;> rcases hrect_s p q with h1 | h1 <;>
        simp [sa, sb, h0, h1, hsAB, hsAB.symm]
    have hkill_opp : ∀ (laa lab lba lbb : ℝ), laa + lab + lba + lbb = 0 →
        laa • capPt side ta sa + lab • capPt side ta sb +
          lba • capPt side tb sa + lbb • capPt side tb sb = 0 →
        0 < laa → lbb < 0 → False := by
      intro laa lab lba lbb hs hc hpos hneg
      have h := rect_unique_affine_rel side htab hsab laa lab lba lbb hs hc
      linarith [h.1]
    have hrel' : w00 • capPt side ta sa - w01 • capPt side (t 0 1) (s 0 1) -
        w10 • capPt side (t 1 0) (s 1 0) + w11 • capPt side (t 1 1) (s 1 1) = 0 := hrel
    have hinj' : ∀ p1 q1 p2 q2 : Fin 2, t p1 q1 = t p2 q2 → s p1 q1 = s p2 q2 → p1 = p2 ∧ q1 = q2 :=
      fun p1 q1 p2 q2 ht hs => Prod.ext_iff.mp (@hinj (p1, q1) (p2, q2) (Prod.ext ht hs))
    have h01_ne00 : ¬(t 0 1 = ta ∧ s 0 1 = sa) := fun ⟨ht, hs⟩ => by
      have := (hinj' 0 1 0 0 ht hs).2; cases this
    have h10_ne00 : ¬(t 1 0 = ta ∧ s 1 0 = sa) := fun ⟨ht, hs⟩ => by
      have := (hinj' 1 0 0 0 ht hs).1; cases this
    have h11_ne00 : ¬(t 1 1 = ta ∧ s 1 1 = sa) := fun ⟨ht, hs⟩ => by
      have := (hinj' 1 1 0 0 ht hs).1; cases this
    rcases ht_mem 0 1 with ht01 | ht01 <;> rcases hs_mem 0 1 with hs01 | hs01
    · exact absurd ⟨ht01, hs01⟩ h01_ne00
    · rcases ht_mem 1 0 with ht10 | ht10 <;> rcases hs_mem 1 0 with hs10 | hs10
      · exact absurd ⟨ht10, hs10⟩ h10_ne00
      · exfalso; have := (hinj' 0 1 1 0 (ht01.trans ht10.symm) (hs01.trans hs10.symm)).1; cases this
      · rcases ht_mem 1 1 with ht11 | ht11 <;> rcases hs_mem 1 1 with hs11 | hs11
        · exact absurd ⟨ht11, hs11⟩ h11_ne00
        · exfalso; have := (hinj' 0 1 1 1 (ht01.trans ht11.symm) (hs01.trans hs11.symm)).1; cases this
        · exfalso; have := (hinj' 1 0 1 1 (ht10.trans ht11.symm) (hs10.trans hs11.symm)).2; cases this
        · rw [ht01, hs01, ht10, hs10, ht11, hs11]; exact ⟨⟨htab, hsab⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      · rcases ht_mem 1 1 with ht11 | ht11 <;> rcases hs_mem 1 1 with hs11 | hs11
        · exact absurd ⟨ht11, hs11⟩ h11_ne00
        · exfalso; have := (hinj' 0 1 1 1 (ht01.trans ht11.symm) (hs01.trans hs11.symm)).1; cases this
        · exfalso; rw [ht01, hs01, ht10, hs10, ht11, hs11] at hrel'
          exact hkill_opp w00 (-w01) w11 (-w10) (by dsimp [w00, w01, w10, w11]; ring)
            (by ext j; have hj := congr_fun hrel' j; simp at hj ⊢; linarith) hw00 (by linarith)
        · exfalso; have := (hinj' 1 0 1 1 (ht10.trans ht11.symm) (hs10.trans hs11.symm)).2; cases this
    · rcases ht_mem 1 0 with ht10 | ht10 <;> rcases hs_mem 1 0 with hs10 | hs10
      · exact absurd ⟨ht10, hs10⟩ h10_ne00
      · rcases ht_mem 1 1 with ht11 | ht11 <;> rcases hs_mem 1 1 with hs11 | hs11
        · exact absurd ⟨ht11, hs11⟩ h11_ne00
        · exfalso; have := (hinj' 1 0 1 1 (ht10.trans ht11.symm) (hs10.trans hs11.symm)).2; cases this
        · exfalso; have := (hinj' 0 1 1 1 (ht01.trans ht11.symm) (hs01.trans hs11.symm)).1; cases this
        · rw [ht01, hs01, ht10, hs10, ht11, hs11]; exact ⟨⟨htab, hsab⟩, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
      · exfalso; have := (hinj' 0 1 1 0 (ht01.trans ht10.symm) (hs01.trans hs10.symm)).1; cases this
      · rcases ht_mem 1 1 with ht11 | ht11 <;> rcases hs_mem 1 1 with hs11 | hs11
        · exact absurd ⟨ht11, hs11⟩ h11_ne00
        · exfalso; rw [ht01, hs01, ht10, hs10, ht11, hs11] at hrel'
          exact hkill_opp w00 w11 (-w01) (-w10) (by dsimp [w00, w01, w10, w11]; ring)
            (by ext j; have hj := congr_fun hrel' j; simp at hj ⊢; linarith) hw00 (by linarith)
        · exfalso; have := (hinj' 0 1 1 1 (ht01.trans ht11.symm) (hs01.trans hs11.symm)).1; cases this
        · exfalso; have := (hinj' 1 0 1 1 (ht10.trans ht11.symm) (hs10.trans hs11.symm)).2; cases this
    · rcases ht_mem 1 0 with ht10 | ht10 <;> rcases hs_mem 1 0 with hs10 | hs10
      · exact absurd ⟨ht10, hs10⟩ h10_ne00
      · rcases ht_mem 1 1 with ht11 | ht11 <;> rcases hs_mem 1 1 with hs11 | hs11
        · exact absurd ⟨ht11, hs11⟩ h11_ne00
        · exfalso; have := (hinj' 1 0 1 1 (ht10.trans ht11.symm) (hs10.trans hs11.symm)).2; cases this
        · exfalso; rw [ht01, hs01, ht10, hs10, ht11, hs11] at hrel'
          exact hkill_opp w00 (-w10) w11 (-w01) (by dsimp [w00, w01, w10, w11]; ring)
            (by ext j; have hj := congr_fun hrel' j; simp at hj ⊢; linarith) hw00 (by linarith)
        · exfalso; have := (hinj' 0 1 1 1 (ht01.trans ht11.symm) (hs01.trans hs11.symm)).1; cases this
      · rcases ht_mem 1 1 with ht11 | ht11 <;> rcases hs_mem 1 1 with hs11 | hs11
        · exact absurd ⟨ht11, hs11⟩ h11_ne00
        · exfalso; rw [ht01, hs01, ht10, hs10, ht11, hs11] at hrel'
          exact hkill_opp w00 w11 (-w10) (-w01) (by dsimp [w00, w01, w10, w11]; ring)
            (by ext j; have hj := congr_fun hrel' j; simp at hj ⊢; linarith) hw00 (by linarith)
        · exfalso; have := (hinj' 1 0 1 1 (ht10.trans ht11.symm) (hs10.trans hs11.symm)).2; cases this
        · exfalso; have := (hinj' 0 1 1 1 (ht01.trans ht11.symm) (hs01.trans hs11.symm)).1; cases this
      · exfalso; have := (hinj' 0 1 1 0 (ht01.trans ht10.symm) (hs01.trans hs10.symm)).1; cases this
  -- Helper: given equal weights `w00 = w11 = w01 = w10`, extract `h` and `k` equality and locked curve!
  have hbuild : ∀ (ori : Bool) (x0 x1 y0 y1 : ℝ),
      x0 ≠ x1 → y0 ≠ y1 →
      crossMid4 a0 b0 = (1 / 2 : ℝ) • (curveA side ori x0 + curveB side ori y0) →
      crossMid4 a0 b1 = (1 / 2 : ℝ) • (curveA side ori x0 + curveB side ori y1) →
      crossMid4 a1 b0 = (1 / 2 : ℝ) • (curveA side ori x1 + curveB side ori y0) →
      crossMid4 a1 b1 = (1 / 2 : ℝ) • (curveA side ori x1 + curveB side ori y1) →
      w00 = w11 → w01 = w11 → w10 = w11 →
      ∃ ℓ : LockedCurve, ℓ.side = side ∧ ℓ.ori = ori ∧
        a0 = lockedA ℓ x0 ∧ a1 = lockedA ℓ x1 ∧ b0 = lockedB ℓ y0 ∧ b1 = lockedB ℓ y1 := by
    intro ori x0 x1 y0 y1 _ _ h00 h01 h10 _ _ hw01_eq hw10_eq
    have ha_eq : a0 3 = a1 3 := by
      have : 1 / a0 3 = 1 / a1 3 := by dsimp [w01, w11] at hw01_eq; linarith
      exact inv_injective (by simpa [one_div] using this)
    have hb_eq : b0 3 = b1 3 := by
      have : 1 / (-b0 3) = 1 / (-b1 3) := by dsimp [w10, w11] at hw10_eq; linarith
      have : -b0 3 = -b1 3 := inv_injective (by simpa [one_div] using this)
      linarith
    let h := a0 3
    let k := -b0 3
    have hh : 0 < h := ha0
    have hk : 0 < k := by dsimp [k]; linarith
    let c0 : Fin 3 → ℝ := fun j => a0 j.castSucc - ((h + k) / (2 * k)) * curveA side ori x0 j
    let ℓ : LockedCurve := { c0 := c0, h := h, k := k, hh := hh, hk := hk, side := side, ori := ori }
    have hsum_ne : h + k ≠ 0 := ne_of_gt (add_pos hh hk)
    have hh_ne : h ≠ 0 := ne_of_gt hh
    have hk_ne : k ≠ 0 := ne_of_gt hk
    have ha0_eq : a0 = lockedA ℓ x0 := by
      ext j; fin_cases j <;> simp [lockedA, ℓ, c0, h]
    have hsolve_b : ∀ (a b : Fin 4 → ℝ) (x y : ℝ), a = lockedA ℓ x → b 3 = -k →
        crossMid4 a b = (1 / 2 : ℝ) • (curveA side ori x + curveB side ori y) → b = lockedB ℓ y := by
      intro a b x y hae hb3 hm
      have hcoord : ∀ j : Fin 3, b j.castSucc = -(k / h) * c0 j + ((h + k) / (2 * h)) * curveB side ori y j := by
        intro j
        have hmj := congr_fun hm j
        have haj : a j.castSucc = c0 j + ((h + k) / (2 * k)) * curveA side ori x j := by
          rw [hae]; fin_cases j <;> simp [lockedA, ℓ]
        have ha3' : a 3 = h := by rw [hae]; rfl
        simp only [crossMid4, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ha3', hb3, haj] at hmj
        have hden : h - -k = h + k := by ring
        rw [hden] at hmj
        field_simp [hsum_ne, hh_ne, hk_ne] at hmj ⊢; linarith
      ext j; fin_cases j
      · exact hcoord 0
      · exact hcoord 1
      · exact hcoord 2
      · exact hb3
    have hsolve_a : ∀ (a b : Fin 4 → ℝ) (x y : ℝ), b = lockedB ℓ y → a 3 = h →
        crossMid4 a b = (1 / 2 : ℝ) • (curveA side ori x + curveB side ori y) → a = lockedA ℓ x := by
      intro a b x y hbe ha3' hm
      have hcoord : ∀ j : Fin 3, a j.castSucc = c0 j + ((h + k) / (2 * k)) * curveA side ori x j := by
        intro j
        have hmj := congr_fun hm j
        have hbj : b j.castSucc = -(k / h) * c0 j + ((h + k) / (2 * h)) * curveB side ori y j := by
          rw [hbe]; fin_cases j <;> simp [lockedB, ℓ]
        have hb3' : b 3 = -k := by rw [hbe]; rfl
        simp only [crossMid4, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ha3', hb3', hbj] at hmj
        have hden : h - -k = h + k := by ring
        rw [hden] at hmj
        field_simp [hsum_ne, hh_ne, hk_ne] at hmj ⊢; linarith
      ext j; fin_cases j
      · exact hcoord 0
      · exact hcoord 1
      · exact hcoord 2
      · exact ha3'
    have hb0_eq : b0 = lockedB ℓ y0 := hsolve_b a0 b0 x0 y0 ha0_eq (by dsimp [k]; ring) h00
    have ha1_eq : a1 = lockedA ℓ x1 := hsolve_a a1 b0 x1 y0 hb0_eq ha_eq.symm h10
    have hb1_eq : b1 = lockedB ℓ y1 := hsolve_b a0 b1 x0 y1 ha0_eq (by dsimp [k]; linarith) h01
    exact ⟨ℓ, rfl, rfl, ha0_eq, ha1_eq, hb0_eq, hb1_eq⟩
  rcases hdiag with ⟨⟨ht01_ne, hs01_ne⟩, ⟨ht01, hs01, ht10, hs10⟩ | ⟨ht01, hs01, ht10, hs10⟩⟩
  · -- Direct orientation (`ori = true`)
    have huniq := rect_unique_affine_rel side ht01_ne hs01_ne w00 (-w01) (-w10) w11
      (by dsimp [w00, w01, w10, w11]; ring)
      (by rw [ht01, hs01, ht10, hs10] at hrel; ext j; have hj := congr_fun hrel j
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
          dsimp [w00, w01, w10, w11]; linarith)
    obtain ⟨ℓ, hside, hori, ha0e, ha1e, hb0e, hb1e⟩ :=
      hbuild true (t 0 0) (t 1 1) (s 0 0) (s 1 1) ht01_ne hs01_ne
        (by rw [hm00, ← curveAB_mid_true side])
        (by rw [hm01, ht01, hs01, ← curveAB_mid_true side])
        (by rw [hm10, ht10, hs10, ← curveAB_mid_true side])
        (by rw [hm11, ← curveAB_mid_true side])
        huniq.1 (by linarith [huniq.2.1]) (by linarith [huniq.2.2])
    exact ⟨ℓ, hside, t 0 0, t 1 1, s 0 0, s 1 1, ht01_ne, hs01_ne, ha0e, ha1e, hb0e, hb1e,
      Or.inl ⟨hori, rfl, ht10.symm, rfl, hs01.symm, ht01, ht10.symm, hs10, hs01.symm⟩⟩
  · -- Transposed orientation (`ori = false`)
    have huniq := rect_unique_affine_rel side ht01_ne hs01_ne w00 (-w10) (-w01) w11
      (by dsimp [w00, w01, w10, w11]; ring)
      (by rw [ht01, hs01, ht10, hs10] at hrel; ext j; have hj := congr_fun hrel j
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
          dsimp [w00, w01, w10, w11]; linarith)
    obtain ⟨ℓ, hside, hori, ha0e, ha1e, hb0e, hb1e⟩ :=
      hbuild false (s 0 0) (s 1 1) (t 0 0) (t 1 1) hs01_ne ht01_ne
        (by rw [hm00, ← curveAB_mid_false side])
        (by rw [hm01, ht01, hs01, ← curveAB_mid_false side])
        (by rw [hm10, ht10, hs10, ← curveAB_mid_false side])
        (by rw [hm11, ← curveAB_mid_false side])
        huniq.1 (by linarith [huniq.2.2]) (by linarith [huniq.2.1])
    exact ⟨ℓ, hside, s 0 0, s 1 1, t 0 0, t 1 1, hs01_ne, ht01_ne, ha0e, ha1e, hb0e, hb1e,
      Or.inr ⟨hori, rfl, hs10.symm, rfl, ht01.symm, hs01, hs10.symm, ht10, ht01.symm⟩⟩

/-- Parallel chords on a single generator parabola are ruled out by `IsSidonSet`:
    if `curveB side ori y1' - curveB side ori y0' = λ • (curveB side ori y1 - curveB side ori y0)`
    with `λ ≠ 0`, `y0 ≠ y1`, and all four in a Sidon set, then `{y0', y1'} = {y0, y1}`. -/
lemma sidon_no_parallel_parabola_chord (side ori : Bool) {S : Finset ℝ} (hSid : IsSidonSet S)
    {y0 y1 y0' y1' lam : ℝ} (hy0 : y0 ∈ S) (hy1 : y1 ∈ S) (hy0' : y0' ∈ S) (hy1' : y1' ∈ S)
    (hne : y0 ≠ y1) (hlam : lam ≠ 0)
    (hpar : curveB side ori y1' - curveB side ori y0' = lam • (curveB side ori y1 - curveB side ori y0)) :
    (y0' = y0 ∧ y1' = y1) ∨ (y0' = y1 ∧ y1' = y0) := by
  have h0 := congr_fun hpar 0
  have h1 := congr_fun hpar 1
  have h2 := congr_fun hpar 2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  have hdiff_sum : y1' - y0' = lam * (y1 - y0) ∧ (y1' ^ 2 - y0' ^ 2) = lam * (y1 ^ 2 - y0 ^ 2) := by
    cases side <;> cases ori <;>
      simp only [curveB, s1pPt, s1mPt, s2pPt, s2mPt, u1Vec, v1Vec, u2Vec, v2Vec, e2Vec, parabF,
        ↓reduceIte, Bool.false_eq_true, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 <;>
      exact ⟨by linarith, by linarith⟩
  have hdy : y1 - y0 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdy' : y1' - y0' ≠ 0 := by rw [hdiff_sum.1]; exact mul_ne_zero hlam hdy
  have hsum_eq : y0' + y1' = y0 + y1 := by
    have hfac : (y1' - y0') * (y1' + y0' - (y1 + y0)) = 0 := by
      have hid : (y1' - y0') * (y1' + y0' - (y1 + y0)) = (y1' ^ 2 - y0' ^ 2) - (y1' - y0') * (y1 + y0) := by ring
      rw [hid, hdiff_sum.2, hdiff_sum.1]; ring
    have := (mul_eq_zero.mp hfac).resolve_left hdy'
    linarith
  have hset := hSid y0' hy0' y1' hy1' y0 hy0 y1 hy1 hsum_eq
  have hmem : y0' ∈ ({y0, y1} : Finset ℝ) := hset ▸ Finset.mem_insert_self y0' {y1'}
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact Or.inl ⟨rfl, by linarith⟩
  · exact Or.inr ⟨rfl, by linarith⟩

/-- **Step 3.3 Main Locking Theorem (`k33_locks_to_curve`):**
    Any `K_{3,3}` in `G₁` (`side = true`) or `G₂` (`side = false`) of a `NormalizedLiftData`
    locks all 6 vertices onto a single `LockedCurve ℓ` with `ℓ.side = side`. -/
theorem k33_locks_to_curve {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r')
    (side : Bool) (a b : Fin 3 → Fin 4 → ℝ)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hedge : ∀ p q : Fin 3, (a p, b q) ∈ if side then D.G1 else D.G2) :
    ∃ ℓ : LockedCurve, ℓ.side = side ∧
      (∀ p : Fin 3, ∃ i : Fin N, a p = lockedA ℓ (if ℓ.ori then aprileT N hN i else aprileS N hN i)) ∧
      (∀ q : Fin 3, ∃ j : Fin N, b q = lockedB ℓ (if ℓ.ori then aprileS N hN j else aprileT N hN j)) := by
  classical
  have hspec := aprileTS_spec N hN
  have hpair : ∀ p q : Fin 3, a p ∈ D.A ∧ b q ∈ D.B' ∧
      ∃ i j : Fin N, crossMid4 (a p) (b q) = capPt side (aprileT N hN i) (aprileS N hN j) := by
    intro p q
    have h := hedge p q
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases (D.hG2_mem (a p, b q)).mp h with ⟨ha, hb, i, j, hm, _⟩
      exact ⟨ha, hb, i, j, hm⟩
    · simp only [↓reduceIte] at h
      rcases (D.hG1_mem (a p, b q)).mp h with ⟨ha, hb, i, j, hm, _⟩
      exact ⟨ha, hb, i, j, hm⟩
  choose I J hIJ using fun p q => (hpair p q).2.2
  have haA : ∀ p, a p ∈ D.A := fun p => (hpair p 0).1
  have hbB : ∀ q, b q ∈ D.B' := fun q => (hpair 0 q).2.1
  have haE : ∀ p, a p ∈ D.E := fun p => (Finset.mem_filter.mp (show a p ∈ D.E.filter (fun u => 0 < u 3) from D.hA_def ▸ haA p)).1
  have ha3 : ∀ p, 0 < a p 3 := fun p => (Finset.mem_filter.mp (show a p ∈ D.E.filter (fun u => 0 < u 3) from D.hA_def ▸ haA p)).2
  have hbE : ∀ q, b q ∈ D.E := fun q => (Finset.mem_filter.mp (show b q ∈ D.E.filter (fun u => u 3 < 0) from D.hB'_def ▸ hbB q)).1
  have hb3 : ∀ q, b q 3 < 0 := fun q => (Finset.mem_filter.mp (show b q ∈ D.E.filter (fun u => u 3 < 0) from D.hB'_def ▸ hbB q)).2
  -- Injectivity of `(p, q) ↦ (I p q, J p q)` via `D.hrow_unique_pair`
  have hIJ_inj : ∀ p1 q1 p2 q2 : Fin 3, I p1 q1 = I p2 q2 → J p1 q1 = J p2 q2 → p1 = p2 ∧ q1 = q2 := by
    intro p1 q1 p2 q2 hI hJ
    have h1 := hedge p1 q1
    have hnot : (![capPt side (aprileT N hN (I p1 q1)) (aprileS N hN (J p1 q1)) 0,
                   capPt side (aprileT N hN (I p1 q1)) (aprileS N hN (J p1 q1)) 1,
                   capPt side (aprileT N hN (I p1 q1)) (aprileS N hN (J p1 q1)) 2, 0] : Fin 4 → ℝ) ∉ D.V0 := by
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rcases (D.hG2_mem (a p1, b q1)).mp h1 with ⟨_, _, i', j', hm', hnot'⟩
        obtain ⟨ht, hs⟩ := capPt2_injective_coords ((hIJ p1 q1).symm.trans hm')
        rw [hspec.1 ht, hspec.2.1 hs]; exact hnot'
      · simp only [↓reduceIte] at h1
        rcases (D.hG1_mem (a p1, b q1)).mp h1 with ⟨_, _, i', j', hm', hnot'⟩
        obtain ⟨ht, hs⟩ := capPt1_injective_coords ((hIJ p1 q1).symm.trans hm')
        rw [hspec.1 ht, hspec.2.1 hs]; exact hnot'
    let r : Fin (2 * N ^ 2 + 8) :=
      if side then (polarIdx N).symm (Sum.inr (Sum.inl (I p1 q1, J p1 q1)))
      else (polarIdx N).symm (Sum.inr (Sum.inr (I p1 q1, J p1 q1)))
    have hrp : aprilePolarRows N hN r = capPt side (aprileT N hN (I p1 q1)) (aprileS N hN (J p1 q1)) := by
      cases side <;> simp [r, capPt, aprilePolarRows_cap1, aprilePolarRows_cap2]
    obtain ⟨ab0, _, hab0_uniq⟩ := D.hrow_unique_pair r (by simpa [hrp] using hnot)
    have heq1 : (a p1, b q1) = ab0 := hab0_uniq (a p1, b q1) ⟨haA p1, hbB q1, (hIJ p1 q1).trans hrp.symm⟩
    have heq2 : (a p2, b q2) = ab0 := hab0_uniq (a p2, b q2) ⟨haA p2, hbB q2, (hIJ p2 q2).trans (by rw [← hI, ← hJ, ← hrp])⟩
    have hpair_eq := heq1.trans heq2.symm
    exact ⟨ha_inj (congr_arg Prod.fst hpair_eq), hb_inj (congr_arg Prod.snd hpair_eq)⟩
  -- Classification of every `2×2` subgrid `(p0 ≠ p1, q0 ≠ q1)` into `(R)`, `(C)`, or `(Rect)`
  have h22_class : ∀ (p0 p1 q0 q1 : Fin 3), p0 ≠ p1 → q0 ≠ q1 →
      (I p0 q0 = I p0 q1 ∧ I p0 q0 = I p1 q0 ∧ I p0 q0 = I p1 q1) ∨
      (J p0 q0 = J p0 q1 ∧ J p0 q0 = J p1 q0 ∧ J p0 q0 = J p1 q1) ∨
      (({I p0 q0, I p0 q1, I p1 q0, I p1 q1} : Finset (Fin N)).card = 2 ∧
       ({J p0 q0, J p0 q1, J p1 q0, J p1 q1} : Finset (Fin N)).card = 2) := by
    intro p0 p1 q0 q1 hp hq
    have hdet := k22_coplanar_det4_zero (ha3 p0) (ha3 p1) (hb3 q0) (hb3 q1)
    rw [hIJ p0 q0, hIJ p0 q1, hIJ p1 q0, hIJ p1 q1] at hdet
    have hne01 : (I p0 q0, J p0 q0) ≠ (I p0 q1, J p0 q1) := fun h => hq (hIJ_inj p0 q0 p0 q1 (congr_arg Prod.fst h) (congr_arg Prod.snd h)).2
    have hne02 : (I p0 q0, J p0 q0) ≠ (I p1 q0, J p1 q0) := fun h => hp (hIJ_inj p0 q0 p1 q0 (congr_arg Prod.fst h) (congr_arg Prod.snd h)).1
    have hne03 : (I p0 q0, J p0 q0) ≠ (I p1 q1, J p1 q1) := fun h => hp (hIJ_inj p0 q0 p1 q1 (congr_arg Prod.fst h) (congr_arg Prod.snd h)).1
    have hne12 : (I p0 q1, J p0 q1) ≠ (I p1 q0, J p1 q0) := fun h => hp (hIJ_inj p0 q1 p1 q0 (congr_arg Prod.fst h) (congr_arg Prod.snd h)).1
    have hne13 : (I p0 q1, J p0 q1) ≠ (I p1 q1, J p1 q1) := fun h => hp (hIJ_inj p0 q1 p1 q1 (congr_arg Prod.fst h) (congr_arg Prod.snd h)).1
    have hne23 : (I p1 q0, J p1 q0) ≠ (I p1 q1, J p1 q1) := fun h => hq (hIJ_inj p1 q0 p1 q1 (congr_arg Prod.fst h) (congr_arg Prod.snd h)).2
    have hcopl := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (I p0 q0) (J p0 q0) (I p0 q1) (J p0 q1) (I p1 q0) (J p1 q0) (I p1 q1) (J p1 q1)
      hne01 hne02 hne03 hne12 hne13 hne23
    cases side
    · exact hcopl (Or.inr hdet)
    · exact hcopl (Or.inl hdet)
  -- At least one `2×2` subgrid MUST be `(Rect)` (otherwise all 9 lie on one parabola ⇒ contradiction!)
  have hex_rect : ∃ p0 p1 q0 q1 : Fin 3, p0 ≠ p1 ∧ q0 ≠ q1 ∧
      ({I p0 q0, I p0 q1, I p1 q0, I p1 q1} : Finset (Fin N)).card = 2 ∧
      ({J p0 q0, J p0 q1, J p1 q0, J p1 q1} : Finset (Fin N)).card = 2 := by
    by_contra hno
    push Not at hno
    have hRC : ∀ p0 p1 q0 q1 : Fin 3, p0 ≠ p1 → q0 ≠ q1 →
        (I p0 q0 = I p0 q1 ∧ I p0 q0 = I p1 q0 ∧ I p0 q0 = I p1 q1) ∨
        (J p0 q0 = J p0 q1 ∧ J p0 q0 = J p1 q0 ∧ J p0 q0 = J p1 q1) := fun p0 p1 q0 q1 hp hq => by
      rcases h22_class p0 p1 q0 q1 hp hq with h | h | ⟨hI, hJ⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd hJ (hno p0 p1 q0 q1 hp hq hI)
    have hconst : (∃ t0, ∀ p q, aprileT N hN (I p q) = t0) ∨ (∃ s0, ∀ p q, aprileS N hN (J p q) = s0) := by
      rcases hRC 0 1 0 1 (by decide) (by decide) with ⟨hI01, hI10, hI11⟩ | ⟨hJ01, hJ10, hJ11⟩
      · left; refine ⟨aprileT N hN (I 0 0), fun p q => congr_arg (aprileT N hN) ?_⟩
        have h0102 : I 0 0 = I 0 2 ∧ I 0 0 = I 1 0 ∧ I 0 0 = I 1 2 :=
          (hRC 0 1 0 2 (by decide) (by decide)).resolve_right fun ⟨_, hJ, _⟩ => by
            have := (hIJ_inj 0 0 1 0 hI10 hJ).1; cases this
        have h0201 : I 0 0 = I 0 1 ∧ I 0 0 = I 2 0 ∧ I 0 0 = I 2 1 :=
          (hRC 0 2 0 1 (by decide) (by decide)).resolve_right fun ⟨hJ, _, _⟩ => by
            have := (hIJ_inj 0 0 0 1 hI01 hJ).2; cases this
        have h0202 : I 0 0 = I 0 2 ∧ I 0 0 = I 2 0 ∧ I 0 0 = I 2 2 :=
          (hRC 0 2 0 2 (by decide) (by decide)).resolve_right fun ⟨hJ, _, _⟩ => by
            have := (hIJ_inj 0 0 0 2 h0102.1 hJ).2; cases this
        fin_cases p <;> fin_cases q
        · rfl
        · exact hI01.symm
        · exact h0102.1.symm
        · exact hI10.symm
        · exact hI11.symm
        · exact h0102.2.2.symm
        · exact h0201.2.1.symm
        · exact h0201.2.2.symm
        · exact h0202.2.2.symm
      · right; refine ⟨aprileS N hN (J 0 0), fun p q => congr_arg (aprileS N hN) ?_⟩
        have h0102 : J 0 0 = J 0 2 ∧ J 0 0 = J 1 0 ∧ J 0 0 = J 1 2 :=
          (hRC 0 1 0 2 (by decide) (by decide)).resolve_left fun ⟨_, hI, _⟩ => by
            have := (hIJ_inj 0 0 1 0 hI hJ10).1; cases this
        have h0201 : J 0 0 = J 0 1 ∧ J 0 0 = J 2 0 ∧ J 0 0 = J 2 1 :=
          (hRC 0 2 0 1 (by decide) (by decide)).resolve_left fun ⟨hI, _, _⟩ => by
            have := (hIJ_inj 0 0 0 1 hI hJ01).2; cases this
        have h0202 : J 0 0 = J 0 2 ∧ J 0 0 = J 2 0 ∧ J 0 0 = J 2 2 :=
          (hRC 0 2 0 2 (by decide) (by decide)).resolve_left fun ⟨hI, _, _⟩ => by
            have := (hIJ_inj 0 0 0 2 hI h0102.1).2; cases this
        fin_cases p <;> fin_cases q
        · rfl
        · exact hJ01.symm
        · exact h0102.1.symm
        · exact hJ10.symm
        · exact hJ11.symm
        · exact h0102.2.2.symm
        · exact h0201.2.1.symm
        · exact h0201.2.2.symm
        · exact h0202.2.2.symm
    exact k33_single_parabola_impossible (fun p => D.hE_extreme _ (haE p)) (fun q => D.hE_extreme _ (hbE q))
      ha_inj hb_inj ha3 hb3 side (fun p q => aprileT N hN (I p q)) (fun p q => aprileS N hN (J p q))
      hIJ hconst
  -- Lock the `(Rect)` `2×2` onto a `LockedCurve ℓ`, then lock the third row `p2` and third col `q2` via Sidon!
  obtain ⟨p0, p1, q0, q1, hp01, hq01, hIcard, hJcard⟩ := hex_rect
  have hex_two : ∀ (S : Finset (Fin N)), S.card = 2 → ∃ u v : Fin N, u ≠ v ∧ ∀ z ∈ S, z = u ∨ z = v := by
    intro S hS; obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS
    exact ⟨u, v, huv, fun z hz => by simpa using hz⟩
  obtain ⟨iA, iB, hiAB, hI2⟩ := hex_two _ hIcard
  obtain ⟨jA, jB, hjAB, hJ2⟩ := hex_two _ hJcard
  let subP : Fin 2 → Fin 3 := fun r => if r = 0 then p0 else p1
  let subQ : Fin 2 → Fin 3 := fun c => if c = 0 then q0 else q1
  have hsub_inj : Function.Injective (fun rc : Fin 2 × Fin 2 =>
      (aprileT N hN (I (subP rc.1) (subQ rc.2)), aprileS N hN (J (subP rc.1) (subQ rc.2)))) := by
    rintro ⟨r1, c1⟩ ⟨r2, c2⟩ hEq
    have h1 := hspec.1 (congr_arg Prod.fst hEq)
    have h2 := hspec.2.1 (congr_arg Prod.snd hEq)
    obtain ⟨hp_eq, hq_eq⟩ := hIJ_inj (subP r1) (subQ c1) (subP r2) (subQ c2) h1 h2
    have hr : r1 = r2 := by
      fin_cases r1 <;> fin_cases r2 <;>
        simp only [subP, Fin.isValue] at hp_eq <;>
        first | rfl | exact absurd hp_eq hp01 | exact absurd hp_eq.symm hp01
    have hc : c1 = c2 := by
      fin_cases c1 <;> fin_cases c2 <;>
        simp only [subQ, Fin.isValue] at hq_eq <;>
        first | rfl | exact absurd hq_eq hq01 | exact absurd hq_eq.symm hq01
    exact Prod.ext hr hc
  obtain ⟨ℓ, hside, x0, x1, y0, y1, hx01, hy01, ha0e, ha1e, hb0e, hb1e, hori_case⟩ :=
    k22_rect_height_locking (ha3 p0) (ha3 p1) (hb3 q0) (hb3 q1) side
      (fun r c => aprileT N hN (I (subP r) (subQ c)))
      (fun r c => aprileS N hN (J (subP r) (subQ c)))
      (fun r c => by fin_cases r <;> fin_cases c <;> simp [subP, subQ, hIJ])
      hsub_inj (aprileT N hN iA) (aprileT N hN iB) (aprileS N hN jA) (aprileS N hN jB)
      (fun h => hiAB (hspec.1 h)) (fun h => hjAB (hspec.2.1 h))
      (fun r c => by
        have hm : I (subP r) (subQ c) ∈ ({I p0 q0, I p0 q1, I p1 q0, I p1 q1} : Finset (Fin N)) := by
          fin_cases r <;> fin_cases c <;> simp [subP, subQ]
        rcases hI2 _ hm with h | h <;> simp [h])
      (fun r c => by
        have hm : J (subP r) (subQ c) ∈ ({J p0 q0, J p0 q1, J p1 q0, J p1 q1} : Finset (Fin N)) := by
          fin_cases r <;> fin_cases c <;> simp [subP, subQ]
        rcases hJ2 _ hm with h | h <;> simp [h])
  have hdiff_B : ∀ (ap : Fin 4 → ℝ), 0 < ap 3 →
      crossMid4 ap (lockedB ℓ y1) - crossMid4 ap (lockedB ℓ y0) =
        ((ap 3 * (ℓ.h + ℓ.k)) / (ℓ.h * (ap 3 + ℓ.k))) •
          ((1 / 2 : ℝ) • (curveB ℓ.side ℓ.ori y1 - curveB ℓ.side ℓ.ori y0)) := by
    intro ap hap
    have h1 : ap 3 + ℓ.k ≠ 0 := ne_of_gt (add_pos hap ℓ.hk)
    have hh : ℓ.h ≠ 0 := ne_of_gt ℓ.hh
    ext j
    have hden : ap 3 - -ℓ.k = ap 3 + ℓ.k := by ring
    simp only [crossMid4, lockedB_castSucc, lockedB_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      neg_neg, hden]
    field_simp [h1, hh]; ring
  have hdiff_A : ∀ (bq : Fin 4 → ℝ), bq 3 < 0 →
      crossMid4 (lockedA ℓ x1) bq - crossMid4 (lockedA ℓ x0) bq =
        (((-bq 3) * (ℓ.h + ℓ.k)) / (ℓ.k * (ℓ.h - bq 3))) •
          ((1 / 2 : ℝ) • (curveA ℓ.side ℓ.ori x1 - curveA ℓ.side ℓ.ori x0)) := by
    intro bq hbq
    have h1 : ℓ.h - bq 3 ≠ 0 := by linarith [ℓ.hh]
    have hk : ℓ.k ≠ 0 := ne_of_gt ℓ.hk
    ext j
    simp only [crossMid4, lockedA_castSucc, lockedA_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [h1, hk]; ring
  have hc0_match : ∀ (ℓ' : LockedCurve) (x' : ℝ), lockedA ℓ' x' = lockedA ℓ x0 →
      ℓ'.h = ℓ.h → ℓ'.k = ℓ.k → ℓ'.side = ℓ.side → ℓ'.ori = ℓ.ori → x' = x0 → ℓ'.c0 = ℓ.c0 := by
    intro ℓ' x' heq hh hk hs ho hx
    ext j
    have hj := congr_fun heq j.castSucc
    rw [lockedA_castSucc, lockedA_castSucc, hh, hk, hs, ho, hx] at hj
    linarith
  have hlock_a : ∀ p : Fin 3, ∃ i : Fin N, a p = lockedA ℓ (if ℓ.ori then aprileT N hN i else aprileS N hN i) := by
    intro p
    by_cases hp0 : p = p0
    · rw [hp0]
      rcases hori_case with ⟨hori, hx0, _, _, _, _, _, _, _⟩ | ⟨hori, hx0, _, _, _, _, _, _, _⟩
      · exact ⟨I p0 q0, by simpa [hori, subP, subQ, hx0] using ha0e⟩
      · exact ⟨J p0 q0, by simpa [hori, subP, subQ, hx0] using ha0e⟩
    · by_cases hp1 : p = p1
      · rw [hp1]
        rcases hori_case with ⟨hori, _, hx1, _, _, _, _, _, _⟩ | ⟨hori, _, hx1, _, _, _, _, _, _⟩
        · exact ⟨I p1 q0, by simpa [hori, subP, subQ, hx1] using ha1e⟩
        · exact ⟨J p1 q0, by simpa [hori, subP, subQ, hx1] using ha1e⟩
      · have hcls := h22_class p0 p q0 q1 (Ne.symm hp0) hq01
        have hrect_p : ({I p0 q0, I p0 q1, I p q0, I p q1} : Finset (Fin N)).card = 2 ∧
            ({J p0 q0, J p0 q1, J p q0, J p q1} : Finset (Fin N)).card = 2 := by
          rcases hcls with ⟨hIeq01, hIeq10, hIeq11⟩ | ⟨hJeq01, hJeq10, hJeq11⟩ | hR
          · exfalso
            rcases hori_case with ⟨hori, _, _, hy0, hy1, _, _, _, _⟩ | ⟨hori, _, _, hy0, hy1, _, _, _, _⟩
            · have hdiff : crossMid4 (a p) (b q1) - crossMid4 (a p) (b q0) =
                  ((a p 3 * (ℓ.h + ℓ.k)) / (ℓ.h * (a p 3 + ℓ.k))) •
                    ((1 / 2 : ℝ) • (curveB ℓ.side ℓ.ori y1 - curveB ℓ.side ℓ.ori y0)) := by
                rw [hb0e, hb1e]; exact hdiff_B (a p) (ha3 p)
              have hdiff2 : crossMid4 (a p) (b q1) - crossMid4 (a p) (b q0) =
                  (1 / 2 : ℝ) • (curveB ℓ.side ℓ.ori (aprileS N hN (J p q1)) -
                                 curveB ℓ.side ℓ.ori (aprileS N hN (J p q0))) := by
                rw [hIJ p q1, hIJ p q0, ← hIeq10, ← hIeq11, ← hside]
                have h1 := curveAB_mid_eq ℓ.side ℓ.ori (aprileT N hN (I p0 q0)) (aprileS N hN (J p q1))
                have h0 := curveAB_mid_eq ℓ.side ℓ.ori (aprileT N hN (I p0 q0)) (aprileS N hN (J p q0))
                simp only [hori, ↓reduceIte] at h1 h0
                rw [← h1, ← h0, hori]; ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              have hpar : curveB ℓ.side ℓ.ori (aprileS N hN (J p q1)) - curveB ℓ.side ℓ.ori (aprileS N hN (J p q0)) =
                  ((a p 3 * (ℓ.h + ℓ.k)) / (ℓ.h * (a p 3 + ℓ.k))) •
                    (curveB ℓ.side ℓ.ori y1 - curveB ℓ.side ℓ.ori y0) := by
                have h := hdiff2.symm.trans hdiff
                ext k; have hk := congr_fun h k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢; linarith
              have hsid := sidon_no_parallel_parabola_chord ℓ.side ℓ.ori hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                (Finset.mem_image_of_mem _ (Finset.mem_univ (J p0 q0)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ (J p0 q1)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ (J p q0)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ (J p q1)))
                (by simpa [hy0, hy1, subP, subQ] using hy01)
                (div_ne_zero (mul_ne_zero (ne_of_gt (ha3 p)) (ne_of_gt (add_pos ℓ.hh ℓ.hk)))
                  (mul_ne_zero (ne_of_gt ℓ.hh) (ne_of_gt (add_pos (ha3 p) ℓ.hk))))
                (by simpa [hy0, hy1, subP, subQ] using hpar)
              rcases hsid with ⟨h0, _⟩ | ⟨h0, _⟩
              · exact hp0 (hIJ_inj p0 q0 p q0 hIeq10 (hspec.2.1 h0.symm)).1.symm
              · exact hp0 (hIJ_inj p0 q1 p q0 (hIeq01.symm.trans hIeq10) (hspec.2.1 h0.symm)).1.symm
            · apply hy01; rw [hy0, hy1]; dsimp [subP, subQ]; exact congr_arg (aprileT N hN) hIeq01
          · exfalso
            rcases hori_case with ⟨hori, _, _, hy0, hy1, _, _, _, _⟩ | ⟨hori, _, _, hy0, hy1, _, _, _, _⟩
            · apply hy01; rw [hy0, hy1]; dsimp [subP, subQ]; exact congr_arg (aprileS N hN) hJeq01
            · have hdiff : crossMid4 (a p) (b q1) - crossMid4 (a p) (b q0) =
                  ((a p 3 * (ℓ.h + ℓ.k)) / (ℓ.h * (a p 3 + ℓ.k))) •
                    ((1 / 2 : ℝ) • (curveB ℓ.side ℓ.ori y1 - curveB ℓ.side ℓ.ori y0)) := by
                rw [hb0e, hb1e]; exact hdiff_B (a p) (ha3 p)
              have hdiff2 : crossMid4 (a p) (b q1) - crossMid4 (a p) (b q0) =
                  (1 / 2 : ℝ) • (curveB ℓ.side ℓ.ori (aprileT N hN (I p q1)) -
                                 curveB ℓ.side ℓ.ori (aprileT N hN (I p q0))) := by
                rw [hIJ p q1, hIJ p q0, ← hJeq10, ← hJeq11, ← hside]
                have h1 := curveAB_mid_eq ℓ.side ℓ.ori (aprileS N hN (J p0 q0)) (aprileT N hN (I p q1))
                have h0 := curveAB_mid_eq ℓ.side ℓ.ori (aprileS N hN (J p0 q0)) (aprileT N hN (I p q0))
                simp only [hori, Bool.false_eq_true, ↓reduceIte] at h1 h0
                rw [← h1, ← h0, hori]; ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              have hpar : curveB ℓ.side ℓ.ori (aprileT N hN (I p q1)) - curveB ℓ.side ℓ.ori (aprileT N hN (I p q0)) =
                  ((a p 3 * (ℓ.h + ℓ.k)) / (ℓ.h * (a p 3 + ℓ.k))) •
                    (curveB ℓ.side ℓ.ori y1 - curveB ℓ.side ℓ.ori y0) := by
                have h := hdiff2.symm.trans hdiff
                ext k; have hk := congr_fun h k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢; linarith
              have hsid := sidon_no_parallel_parabola_chord ℓ.side ℓ.ori hspec.2.2.2.2.2.2.2.2.2.2.2.2.1
                (Finset.mem_image_of_mem _ (Finset.mem_univ (I p0 q0)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ (I p0 q1)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ (I p q0)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ (I p q1)))
                (by simpa [hy0, hy1, subP, subQ] using hy01)
                (div_ne_zero (mul_ne_zero (ne_of_gt (ha3 p)) (ne_of_gt (add_pos ℓ.hh ℓ.hk)))
                  (mul_ne_zero (ne_of_gt ℓ.hh) (ne_of_gt (add_pos (ha3 p) ℓ.hk))))
                (by simpa [hy0, hy1, subP, subQ] using hpar)
              rcases hsid with ⟨h0, _⟩ | ⟨h0, _⟩
              · exact hp0 (hIJ_inj p0 q0 p q0 (hspec.1 h0.symm) hJeq10).1.symm
              · exact hp0 (hIJ_inj p0 q1 p q0 (hspec.1 h0.symm) (hJeq01.symm.trans hJeq10)).1.symm
          · exact hR
        obtain ⟨iA', iB', hiAB', hI2'⟩ := hex_two _ hrect_p.1
        obtain ⟨jA', jB', hjAB', hJ2'⟩ := hex_two _ hrect_p.2
        let subP' : Fin 2 → Fin 3 := fun r => if r = 0 then p0 else p
        have hsub_inj' : Function.Injective (fun rc : Fin 2 × Fin 2 =>
            (aprileT N hN (I (subP' rc.1) (subQ rc.2)), aprileS N hN (J (subP' rc.1) (subQ rc.2)))) := by
          rintro ⟨r1, c1⟩ ⟨r2, c2⟩ hEq
          obtain ⟨hp_eq, hq_eq⟩ := hIJ_inj (subP' r1) (subQ c1) (subP' r2) (subQ c2)
            (hspec.1 (congr_arg Prod.fst hEq)) (hspec.2.1 (congr_arg Prod.snd hEq))
          have hr : r1 = r2 := by
            fin_cases r1 <;> fin_cases r2 <;>
              simp only [subP', Fin.isValue, ↓reduceIte, OfNat.one_ne_ofNat] at hp_eq <;>
              first | rfl | exact absurd hp_eq.symm hp0 | exact absurd hp_eq hp0
          have hc : c1 = c2 := by
            fin_cases c1 <;> fin_cases c2 <;>
              simp only [subQ, Fin.isValue, ↓reduceIte, OfNat.one_ne_ofNat] at hq_eq <;>
              first | rfl | exact absurd hq_eq hq01 | exact absurd hq_eq.symm hq01
          exact Prod.ext hr hc
        obtain ⟨ℓ', hside', x0', x1', y0', y1', _, hy01', ha0e', ha1e', hb0e', hb1e', hori'⟩ :=
          k22_rect_height_locking (ha3 p0) (ha3 p) (hb3 q0) (hb3 q1) side
            (fun r c => aprileT N hN (I (subP' r) (subQ c)))
            (fun r c => aprileS N hN (J (subP' r) (subQ c)))
            (fun r c => by fin_cases r <;> fin_cases c <;> simp [subP', subQ, hIJ])
            hsub_inj' (aprileT N hN iA') (aprileT N hN iB') (aprileS N hN jA') (aprileS N hN jB')
            (fun h => hiAB' (hspec.1 h)) (fun h => hjAB' (hspec.2.1 h))
            (fun r c => by
              have hm : I (subP' r) (subQ c) ∈ ({I p0 q0, I p0 q1, I p q0, I p q1} : Finset (Fin N)) := by
                fin_cases r <;> fin_cases c <;> simp [subP', subQ]
              rcases hI2' _ hm with h | h <;> simp [h])
            (fun r c => by
              have hm : J (subP' r) (subQ c) ∈ ({J p0 q0, J p0 q1, J p q0, J p q1} : Finset (Fin N)) := by
                fin_cases r <;> fin_cases c <;> simp [subP', subQ]
              rcases hJ2' _ hm with h | h <;> simp [h])
        have hh_eq : ℓ'.h = ℓ.h := by
          have := congr_fun (ha0e'.symm.trans ha0e) 3; simpa [lockedA] using this
        have hk_eq : ℓ'.k = ℓ.k := by
          have := congr_fun (hb0e'.symm.trans hb0e) 3; simp [lockedB] at this; linarith
        have hori_eq : ℓ'.ori = ℓ.ori := by
          rcases hori_case with ⟨ho1, _, _, hy0a, hy1a, ht01a, _, _, _⟩ | ⟨ho1, _, _, hy0a, hy1a, hs01a, _, _, _⟩ <;>
          rcases hori' with ⟨ho2, _, _, hy0b, hy1b, ht01b, _, _, _⟩ | ⟨ho2, _, _, hy0b, hy1b, hs01b, _, _, _⟩
          · rw [ho1, ho2]
          · exfalso; apply hy01'; rw [hy0b, hy1b]; dsimp [subP', subQ]
            simpa [subP, subQ] using ht01a.symm
          · exfalso; apply hy01; rw [hy0a, hy1a]; dsimp [subP, subQ]
            simpa [subP', subQ] using ht01b.symm
          · rw [ho1, ho2]
        have hx0_eq : x0' = x0 := by
          rcases hori_case with ⟨ho1, hx0a, _, _, _, _, _, _, _⟩ | ⟨ho1, hx0a, _, _, _, _, _, _, _⟩ <;>
          rcases hori' with ⟨ho2, hx0b, _, _, _, _, _, _, _⟩ | ⟨ho2, hx0b, _, _, _, _, _, _, _⟩
          · rw [hx0a, hx0b]; rfl
          · rw [ho1, ho2] at hori_eq; cases hori_eq
          · rw [ho1, ho2] at hori_eq; cases hori_eq
          · rw [hx0a, hx0b]; rfl
        have hc0_eq : ℓ'.c0 = ℓ.c0 := hc0_match ℓ' x0' (ha0e'.symm.trans ha0e) hh_eq hk_eq (hside'.trans hside.symm) hori_eq hx0_eq
        have hℓ_eq : ℓ' = ℓ := (LockedCurve.ext_iff ℓ' ℓ).mpr ⟨hc0_eq, hh_eq, hk_eq, hside'.trans hside.symm, hori_eq⟩
        subst hℓ_eq
        rcases hori' with ⟨ho, _, hx1b, _, _, _, _, _, _⟩ | ⟨ho, _, hx1b, _, _, _, _, _, _⟩
        · exact ⟨I p q0, by simpa [ho, subP', subQ, hx1b] using ha1e'⟩
        · exact ⟨J p q0, by simpa [ho, subP', subQ, hx1b] using ha1e'⟩
  -- Symmetric locking for all 3 columns `b q`!
  have hlock_b : ∀ q : Fin 3, ∃ j : Fin N, b q = lockedB ℓ (if ℓ.ori then aprileS N hN j else aprileT N hN j) := by
    intro q
    by_cases hq0 : q = q0
    · rw [hq0]
      rcases hori_case with ⟨hori, _, _, hy0, _, _, _, _, _⟩ | ⟨hori, _, _, hy0, _, _, _, _, _⟩
      · exact ⟨J p0 q0, by simpa [hori, subP, subQ, hy0] using hb0e⟩
      · exact ⟨I p0 q0, by simpa [hori, subP, subQ, hy0] using hb0e⟩
    · by_cases hq1 : q = q1
      · rw [hq1]
        rcases hori_case with ⟨hori, _, _, _, hy1, _, _, _, _⟩ | ⟨hori, _, _, _, hy1, _, _, _, _⟩
        · exact ⟨J p0 q1, by simpa [hori, subP, subQ, hy1] using hb1e⟩
        · exact ⟨I p0 q1, by simpa [hori, subP, subQ, hy1] using hb1e⟩
      · have hcls := h22_class p0 p1 q0 q hp01 (Ne.symm hq0)
        have hrect_q : ({I p0 q0, I p0 q, I p1 q0, I p1 q} : Finset (Fin N)).card = 2 ∧
            ({J p0 q0, J p0 q, J p1 q0, J p1 q} : Finset (Fin N)).card = 2 := by
          rcases hcls with ⟨hIeq01, hIeq10, hIeq11⟩ | ⟨hJeq01, hJeq10, hJeq11⟩ | hR
          · exfalso
            rcases hori_case with ⟨hori, hx0, hx1, _, _, _, _, _, _⟩ | ⟨hori, hx0, hx1, _, _, _, _, _, _⟩
            · apply hx01; rw [hx0, hx1]; dsimp [subP, subQ]; exact congr_arg (aprileT N hN) hIeq10
            · have hdiff : crossMid4 (a p1) (b q) - crossMid4 (a p0) (b q) =
                  (((-b q 3) * (ℓ.h + ℓ.k)) / (ℓ.k * (ℓ.h - b q 3))) •
                    ((1 / 2 : ℝ) • (curveA ℓ.side ℓ.ori x1 - curveA ℓ.side ℓ.ori x0)) := by
                rw [ha0e, ha1e]; exact hdiff_A (b q) (hb3 q)
              have hdiff2 : crossMid4 (a p1) (b q) - crossMid4 (a p0) (b q) =
                  (1 / 2 : ℝ) • (curveA ℓ.side ℓ.ori (aprileS N hN (J p1 q)) -
                                 curveA ℓ.side ℓ.ori (aprileS N hN (J p0 q))) := by
                rw [hIJ p1 q, hIJ p0 q, ← hIeq01, ← hIeq11, ← hside]
                have h1 := curveAB_mid_eq ℓ.side ℓ.ori (aprileS N hN (J p1 q)) (aprileT N hN (I p0 q0))
                have h0 := curveAB_mid_eq ℓ.side ℓ.ori (aprileS N hN (J p0 q)) (aprileT N hN (I p0 q0))
                simp only [hori, Bool.false_eq_true, ↓reduceIte] at h1 h0
                rw [← h1, ← h0, hori]; ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              let lam_q : ℝ := ((-b q 3) * (ℓ.h + ℓ.k)) / (ℓ.k * (ℓ.h - b q 3))
              have hlam_ne : lam_q ≠ 0 :=
                div_ne_zero (mul_ne_zero (by linarith [hb3 q]) (ne_of_gt (add_pos ℓ.hh ℓ.hk)))
                  (mul_ne_zero (ne_of_gt ℓ.hk) (by linarith [ℓ.hh, hb3 q]))
              have hpar : curveB ℓ.side (!ℓ.ori) (aprileS N hN (J p1 q)) - curveB ℓ.side (!ℓ.ori) (aprileS N hN (J p0 q)) =
                  lam_q • (curveB ℓ.side (!ℓ.ori) x1 - curveB ℓ.side (!ℓ.ori) x0) := by
                have h := hdiff2.symm.trans hdiff
                have hsw : ∀ z, curveB ℓ.side (!ℓ.ori) z = curveA ℓ.side ℓ.ori z := fun z => by
                  cases ℓ.side <;> cases ℓ.ori <;> rfl
                simp_rw [hsw]; ext k; have hk := congr_fun h k
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢; dsimp [lam_q]; linarith
              have hsid := sidon_no_parallel_parabola_chord ℓ.side (!ℓ.ori) hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                (Finset.mem_image_of_mem _ (Finset.mem_univ (J p0 q0)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ (J p1 q0)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ (J p0 q)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ (J p1 q)))
                (by simpa [hx0, hx1, subP, subQ] using hx01) hlam_ne
                (by simpa [hx0, hx1, subP, subQ] using hpar)
              rcases hsid with ⟨h0, _⟩ | ⟨h0, _⟩
              · exact hq0 (hIJ_inj p0 q0 p0 q hIeq01 (hspec.2.1 h0.symm)).2.symm
              · exact hq0 (hIJ_inj p1 q0 p0 q (hIeq10.symm.trans hIeq01) (hspec.2.1 h0.symm)).2.symm
          · exfalso
            rcases hori_case with ⟨hori, hx0, hx1, _, _, _, _, _, _⟩ | ⟨hori, hx0, hx1, _, _, _, _, _, _⟩
            · have hdiff : crossMid4 (a p1) (b q) - crossMid4 (a p0) (b q) =
                  (((-b q 3) * (ℓ.h + ℓ.k)) / (ℓ.k * (ℓ.h - b q 3))) •
                    ((1 / 2 : ℝ) • (curveA ℓ.side ℓ.ori x1 - curveA ℓ.side ℓ.ori x0)) := by
                rw [ha0e, ha1e]; exact hdiff_A (b q) (hb3 q)
              have hdiff2 : crossMid4 (a p1) (b q) - crossMid4 (a p0) (b q) =
                  (1 / 2 : ℝ) • (curveA ℓ.side ℓ.ori (aprileT N hN (I p1 q)) -
                                 curveA ℓ.side ℓ.ori (aprileT N hN (I p0 q))) := by
                rw [hIJ p1 q, hIJ p0 q, ← hJeq01, ← hJeq11, ← hside]
                have h1 := curveAB_mid_eq ℓ.side ℓ.ori (aprileT N hN (I p1 q)) (aprileS N hN (J p0 q0))
                have h0 := curveAB_mid_eq ℓ.side ℓ.ori (aprileT N hN (I p0 q)) (aprileS N hN (J p0 q0))
                simp only [hori, ↓reduceIte] at h1 h0
                rw [← h1, ← h0, hori]; ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              let lam_q : ℝ := ((-b q 3) * (ℓ.h + ℓ.k)) / (ℓ.k * (ℓ.h - b q 3))
              have hlam_ne : lam_q ≠ 0 :=
                div_ne_zero (mul_ne_zero (by linarith [hb3 q]) (ne_of_gt (add_pos ℓ.hh ℓ.hk)))
                  (mul_ne_zero (ne_of_gt ℓ.hk) (by linarith [ℓ.hh, hb3 q]))
              have hpar : curveB ℓ.side (!ℓ.ori) (aprileT N hN (I p1 q)) - curveB ℓ.side (!ℓ.ori) (aprileT N hN (I p0 q)) =
                  lam_q • (curveB ℓ.side (!ℓ.ori) x1 - curveB ℓ.side (!ℓ.ori) x0) := by
                have h := hdiff2.symm.trans hdiff
                have hsw : ∀ z, curveB ℓ.side (!ℓ.ori) z = curveA ℓ.side ℓ.ori z := fun z => by
                  cases ℓ.side <;> cases ℓ.ori <;> rfl
                simp_rw [hsw]; ext k; have hk := congr_fun h k
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢; dsimp [lam_q]; linarith
              have hsid := sidon_no_parallel_parabola_chord ℓ.side (!ℓ.ori) hspec.2.2.2.2.2.2.2.2.2.2.2.2.1
                (Finset.mem_image_of_mem _ (Finset.mem_univ (I p0 q0)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ (I p1 q0)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ (I p0 q)))
                (Finset.mem_image_of_mem _ (Finset.mem_univ (I p1 q)))
                (by simpa [hx0, hx1, subP, subQ] using hx01) hlam_ne
                (by simpa [hx0, hx1, subP, subQ] using hpar)
              rcases hsid with ⟨h0, _⟩ | ⟨h0, _⟩
              · exact hq0 (hIJ_inj p0 q0 p0 q (hspec.1 h0.symm) hJeq01).2.symm
              · exact hq0 (hIJ_inj p1 q0 p0 q (hspec.1 h0.symm) (hJeq10.symm.trans hJeq01)).2.symm
            · apply hx01; rw [hx0, hx1]; dsimp [subP, subQ]; exact congr_arg (aprileS N hN) hJeq10
          · exact hR
        obtain ⟨iA', iB', hiAB', hI2'⟩ := hex_two _ hrect_q.1
        obtain ⟨jA', jB', hjAB', hJ2'⟩ := hex_two _ hrect_q.2
        let subQ' : Fin 2 → Fin 3 := fun c => if c = 0 then q0 else q
        have hsub_inj' : Function.Injective (fun rc : Fin 2 × Fin 2 =>
            (aprileT N hN (I (subP rc.1) (subQ' rc.2)), aprileS N hN (J (subP rc.1) (subQ' rc.2)))) := by
          rintro ⟨r1, c1⟩ ⟨r2, c2⟩ hEq
          obtain ⟨hp_eq, hq_eq⟩ := hIJ_inj (subP r1) (subQ' c1) (subP r2) (subQ' c2)
            (hspec.1 (congr_arg Prod.fst hEq)) (hspec.2.1 (congr_arg Prod.snd hEq))
          have hr : r1 = r2 := by
            fin_cases r1 <;> fin_cases r2 <;>
              simp only [subP, Fin.isValue, ↓reduceIte, OfNat.one_ne_ofNat] at hp_eq <;>
              first | rfl | exact absurd hp_eq hp01 | exact absurd hp_eq.symm hp01
          have hc : c1 = c2 := by
            fin_cases c1 <;> fin_cases c2 <;>
              simp only [subQ', Fin.isValue, ↓reduceIte, OfNat.one_ne_ofNat] at hq_eq <;>
              first | rfl | exact absurd hq_eq.symm hq0 | exact absurd hq_eq hq0
          exact Prod.ext hr hc
        obtain ⟨ℓ', hside', x0', x1', y0', y1', hx01', _, ha0e', ha1e', hb0e', hb1e', hori'⟩ :=
          k22_rect_height_locking (ha3 p0) (ha3 p1) (hb3 q0) (hb3 q) side
            (fun r c => aprileT N hN (I (subP r) (subQ' c)))
            (fun r c => aprileS N hN (J (subP r) (subQ' c)))
            (fun r c => by fin_cases r <;> fin_cases c <;> simp [subP, subQ', hIJ])
            hsub_inj' (aprileT N hN iA') (aprileT N hN iB') (aprileS N hN jA') (aprileS N hN jB')
            (fun h => hiAB' (hspec.1 h)) (fun h => hjAB' (hspec.2.1 h))
            (fun r c => by
              have hm : I (subP r) (subQ' c) ∈ ({I p0 q0, I p0 q, I p1 q0, I p1 q} : Finset (Fin N)) := by
                fin_cases r <;> fin_cases c <;> simp [subP, subQ']
              rcases hI2' _ hm with h | h <;> simp [h])
            (fun r c => by
              have hm : J (subP r) (subQ' c) ∈ ({J p0 q0, J p0 q, J p1 q0, J p1 q} : Finset (Fin N)) := by
                fin_cases r <;> fin_cases c <;> simp [subP, subQ']
              rcases hJ2' _ hm with h | h <;> simp [h])
        have hh_eq : ℓ'.h = ℓ.h := by
          have := congr_fun (ha0e'.symm.trans ha0e) 3; simpa [lockedA] using this
        have hk_eq : ℓ'.k = ℓ.k := by
          have := congr_fun (hb0e'.symm.trans hb0e) 3; simp [lockedB] at this; linarith
        have hori_eq : ℓ'.ori = ℓ.ori := by
          rcases hori_case with ⟨ho1, hx0a, hx1a, _, _, _, _, hs10a, _⟩ | ⟨ho1, hx0a, hx1a, _, _, _, _, ht10a, _⟩ <;>
          rcases hori' with ⟨ho2, hx0b, hx1b, _, _, _, _, hs10b, _⟩ | ⟨ho2, hx0b, hx1b, _, _, _, _, ht10b, _⟩
          · rw [ho1, ho2]
          · exfalso; apply hx01'; rw [hx0b, hx1b]; dsimp [subP, subQ']
            simpa [subP, subQ] using hs10a.symm
          · exfalso; apply hx01; rw [hx0a, hx1a]; dsimp [subP, subQ]
            simpa [subP, subQ'] using hs10b.symm
          · rw [ho1, ho2]
        have hx0_eq : x0' = x0 := by
          rcases hori_case with ⟨ho1, hx0a, _, _, _, _, _, _, _⟩ | ⟨ho1, hx0a, _, _, _, _, _, _, _⟩ <;>
          rcases hori' with ⟨ho2, hx0b, _, _, _, _, _, _, _⟩ | ⟨ho2, hx0b, _, _, _, _, _, _, _⟩
          · rw [hx0a, hx0b]; rfl
          · rw [ho1, ho2] at hori_eq; cases hori_eq
          · rw [ho1, ho2] at hori_eq; cases hori_eq
          · rw [hx0a, hx0b]; rfl
        have hc0_eq : ℓ'.c0 = ℓ.c0 := hc0_match ℓ' x0' (ha0e'.symm.trans ha0e) hh_eq hk_eq (hside'.trans hside.symm) hori_eq hx0_eq
        have hℓ_eq : ℓ' = ℓ := (LockedCurve.ext_iff ℓ' ℓ).mpr ⟨hc0_eq, hh_eq, hk_eq, hside'.trans hside.symm, hori_eq⟩
        subst hℓ_eq
        rcases hori' with ⟨ho, _, _, _, hy1b, _, _, _, _⟩ | ⟨ho, _, _, _, hy1b, _, _, _, _⟩
        · exact ⟨J p0 q, by simpa [ho, subP, subQ', hy1b] using hb1e'⟩
        · exact ⟨I p0 q, by simpa [ho, subP, subQ', hy1b] using hb1e'⟩
  exact ⟨ℓ, hside, hlock_a, hlock_b⟩

end Step33Locking

end

end AprileXd
