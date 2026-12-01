import AprileXd.Thm2Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# AprileXd.Polytope: `3-Dir Locked Split-4D(N)` Geometry, Inductive ε-Clustered Sidon Sets,
  and Bi-Paraboloid Lens Supporting Hyperplanes

## Module Scope (`AprileXd`)
1. Exact constants `B8`, `u1Vec`, `v1Vec`, `u2Vec`, `v2Vec`, `parabF`, `capPt1`, `capPt2`;
   coplanarity determinant `det4` and proportionality to the canonical paraboloid determinant
   `parabDet`; inductive finite-exclusion theorem `exists_eps_clustered_sidon_pair`.
2. Bi-paraboloid lens functionals `lensPhi1`, `lensPhi2`, convexity and linear bounds on
   `conv(P_N°)`, bipyramid containment of cross-midpoints, and strict supporting hyperplanes
   (`aprilePolarRows_strict_support`, `aprilePolarRows_extreme_comb`) on all `2 * N² + 8` polar vertices.

The primal polytope `aprilePolytope`, canonical 4D extension `aprilePolytopeEF`, and normalized
lift extraction live in `AprileXd/PolytopeLift.lean`.
-/

namespace AprileXd

open Finset Matrix

/-! ## Section 1: Geometry of `3-Dir Locked Split-4D(N)` & Inductive ε-Clustered Sidon Sets -/

noncomputable section

section GeometryAndSidon

/-- The 8 equatorial octagon vertices `B8 = {(±1, ±1/10, 0), (±1/10, ±1, 0)}` in `ℝ³`. -/
def B8 : Fin 8 → Fin 3 → ℝ :=
  ![ ![1, 1/10, 0], ![1, -1/10, 0], ![-1, 1/10, 0], ![-1, -1/10, 0],
     ![1/10, 1, 0], ![1/10, -1, 0], ![-1/10, 1, 0], ![-1/10, -1, 0] ]

/-- Direction vectors `u₁, v₁, u₂, v₂ ∈ ℝ³` for the upper and lower parabolic caps. -/
def u1Vec : Fin 3 → ℝ := ![1, 1/5, 0]
def v1Vec : Fin 3 → ℝ := ![-1/5, 1, 0]
def u2Vec : Fin 3 → ℝ := ![1/5, 1, 0]
def v2Vec : Fin 3 → ℝ := ![1, -1/5, 0]

/-- Standard vertical unit vector `e₂ = (0, 0, 1)` in `ℝ³`. -/
def e2Vec : Fin 3 → ℝ := ![0, 0, 1]

/-- Parabolic height profile `f(t) = 41/20 - (1/20) t²`. -/
def parabF (t : ℝ) : ℝ := 41 / 20 - (1 / 20) * t ^ 2

/-- Upper cap point `capPt1 t s = (t u₁ + s v₁)/2 + ((f(t) + f(s))/2) e₂`. -/
def capPt1 (t s : ℝ) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • (t • u1Vec + s • v1Vec) + ((parabF t + parabF s) / 2) • e2Vec

/-- Lower cap point `capPt2 t s = (t u₂ + s v₂)/2 - ((f(t) + f(s))/2) e₂`. -/
def capPt2 (t s : ℝ) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • (t • u2Vec + s • v2Vec) - ((parabF t + parabF s) / 2) • e2Vec

lemma capPt1_coords (t s : ℝ) :
    capPt1 t s 0 = (t - s / 5) / 2 ∧
    capPt1 t s 1 = (t / 5 + s) / 2 ∧
    capPt1 t s 2 = 41 / 20 - (t ^ 2 + s ^ 2) / 40 := by
  simp only [capPt1, u1Vec, v1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by ring, by ring, by ring⟩

lemma capPt2_coords (t s : ℝ) :
    capPt2 t s 0 = (t / 5 + s) / 2 ∧
    capPt2 t s 1 = (t - s / 5) / 2 ∧
    capPt2 t s 2 = -(41 / 20 - (t ^ 2 + s ^ 2) / 40) := by
  simp only [capPt2, u2Vec, v2Vec, e2Vec, parabF, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by ring, by ring, by ring⟩

/-- 4-point coplanarity determinant in `ℝ³`: `det [p₁ - p₀, p₂ - p₀, p₃ - p₀]`. -/
def det4 (p0 p1 p2 p3 : Fin 3 → ℝ) : ℝ :=
  Matrix.det (Matrix.of ![p1 - p0, p2 - p0, p3 - p0])

lemma det4_eq (p0 p1 p2 p3 : Fin 3 → ℝ) :
    det4 p0 p1 p2 p3 =
      (p1 0 - p0 0) * ((p2 1 - p0 1) * (p3 2 - p0 2) - (p2 2 - p0 2) * (p3 1 - p0 1)) -
      (p1 1 - p0 1) * ((p2 0 - p0 0) * (p3 2 - p0 2) - (p2 2 - p0 2) * (p3 0 - p0 0)) +
      (p1 2 - p0 2) * ((p2 0 - p0 0) * (p3 1 - p0 1) - (p2 1 - p0 1) * (p3 0 - p0 0)) := by
  unfold det4
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  ring

/-- Canonical paraboloid point `(t, s, -(t² + s²))` in `ℝ³`. -/
def parabPt (t s : ℝ) : Fin 3 → ℝ := ![t, s, -(t ^ 2 + s ^ 2)]

/-- Canonical paraboloid 4-point determinant `parabDet`. -/
def parabDet (t0 s0 t1 s1 t2 s2 t3 s3 : ℝ) : ℝ :=
  det4 (parabPt t0 s0) (parabPt t1 s1) (parabPt t2 s2) (parabPt t3 s3)

lemma det4_capPt1_eq (t0 s0 t1 s1 t2 s2 t3 s3 : ℝ) :
    det4 (capPt1 t0 s0) (capPt1 t1 s1) (capPt1 t2 s2) (capPt1 t3 s3) =
      (13 / 2000 : ℝ) * parabDet t0 s0 t1 s1 t2 s2 t3 s3 := by
  unfold parabDet
  rw [det4_eq, det4_eq]
  rcases capPt1_coords t0 s0 with ⟨h00, h01, h02⟩
  rcases capPt1_coords t1 s1 with ⟨h10, h11, h12⟩
  rcases capPt1_coords t2 s2 with ⟨h20, h21, h22⟩
  rcases capPt1_coords t3 s3 with ⟨h30, h31, h32⟩
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma det4_capPt2_eq (t0 s0 t1 s1 t2 s2 t3 s3 : ℝ) :
    det4 (capPt2 t0 s0) (capPt2 t1 s1) (capPt2 t2 s2) (capPt2 t3 s3) =
      (13 / 2000 : ℝ) * parabDet t0 s0 t1 s1 t2 s2 t3 s3 := by
  unfold parabDet
  rw [det4_eq, det4_eq]
  rcases capPt2_coords t0 s0 with ⟨h00, h01, h02⟩
  rcases capPt2_coords t1 s1 with ⟨h10, h11, h12⟩
  rcases capPt2_coords t2 s2 with ⟨h20, h21, h22⟩
  rcases capPt2_coords t3 s3 with ⟨h30, h31, h32⟩
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma parabDet_swap_coords (t0 s0 t1 s1 t2 s2 t3 s3 : ℝ) :
    parabDet s0 t0 s1 t1 s2 t2 s3 t3 = -parabDet t0 s0 t1 s1 t2 s2 t3 s3 := by
  unfold parabDet
  rw [det4_eq, det4_eq]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Every non-zero real quadratic `a x² + b x + c = 0` has at most 2 real roots. -/
lemma quadratic_roots_finite (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ B : Finset ℝ, ∀ x : ℝ, a * x ^ 2 + b * x + c = 0 → x ∈ B := by
  classical
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hne.resolve_left (by simp)
    refine ⟨{-c / b}, fun x hx => ?_⟩
    rw [Finset.mem_singleton]
    have h1 : b * x = -c := by linarith
    exact eq_div_of_mul_eq hb (by linarith)
  · by_cases hdisc : 0 ≤ b ^ 2 - 4 * a * c
    · refine ⟨{(-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a),
                (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)}, fun x hx => ?_⟩
      have hsq : (2 * a * x + b) ^ 2 = (Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 := by
        rw [Real.sq_sqrt hdisc]; linear_combination 4 * a * hx
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
      · rw [Finset.mem_insert]
        left
        have h2a : (2 : ℝ) * a ≠ 0 := mul_ne_zero two_ne_zero ha
        exact eq_div_of_mul_eq h2a (by linarith)
      · rw [Finset.mem_insert, Finset.mem_singleton]
        right
        have h2a : (2 : ℝ) * a ≠ 0 := mul_ne_zero two_ne_zero ha
        exact eq_div_of_mul_eq h2a (by linarith)
    · refine ⟨∅, fun x hx => ?_⟩
      exfalso
      have hsq : (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * c := by linear_combination 4 * a * hx
      have hnn : 0 ≤ (2 * a * x + b) ^ 2 := sq_nonneg _
      linarith

/-- Any closed interval `[l, r]` with `l < r` contains a point outside any finite set `B`. -/
lemma exists_mem_Icc_not_mem_finset (l r : ℝ) (hlr : l < r) (B : Finset ℝ) :
    ∃ x : ℝ, l ≤ x ∧ x ≤ r ∧ x ∉ B := by
  let f : ℕ → ℝ := fun n => l + (r - l) / ((n : ℝ) + 2)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    dsimp only [f] at hmn
    have h1 : (r - l) / ((m : ℝ) + 2) = (r - l) / ((n : ℝ) + 2) := by linarith
    have hrl : r - l ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlr)
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h2 : (r - l) * ((n : ℝ) + 2) = (r - l) * ((m : ℝ) + 2) := by
      have := (div_eq_div_iff hm2 hn2).mp h1
      linarith
    have h3 : (m : ℝ) = (n : ℝ) := by
      have := mul_left_cancel₀ hrl h2
      linarith
    exact Nat.cast_injective h3
  have hex : ∃ n : ℕ, f n ∉ B := by
    by_contra hall
    push Not at hall
    let g : Fin (B.card + 1) → B := fun k => ⟨f k.1, hall k.1⟩
    have hg_inj : Function.Injective g := fun a b hab =>
      Fin.ext (hf_inj (congr_arg Subtype.val hab))
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  obtain ⟨n, hn⟩ := hex
  refine ⟨f n, ?_, ?_, hn⟩
  · dsimp only [f]
    have : 0 ≤ (r - l) / ((n : ℝ) + 2) := div_nonneg (by linarith) (by positivity)
    linarith
  · dsimp only [f]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : (r - l) / ((n : ℝ) + 2) ≤ r - l := by
      rw [div_le_iff₀ hpos]
      have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    linarith

/-- Sidon property on a finite set `X : Finset ℝ`. -/
def IsSidonSet (X : Finset ℝ) : Prop :=
  ∀ x1 ∈ X, ∀ x2 ∈ X, ∀ x3 ∈ X, ∀ x4 ∈ X,
    x1 + x2 = x3 + x4 → ({x1, x2} : Finset ℝ) = {x3, x4}

/-- A 4-tuple of pairs `(t_k, s_k)` is trivial (single row, single column, or `2 × 2` rectangle). -/
def IsTrivialQuad (p0 p1 p2 p3 : ℝ × ℝ) : Prop :=
  (p0.1 = p1.1 ∧ p0.1 = p2.1 ∧ p0.1 = p3.1) ∨
  (p0.2 = p1.2 ∧ p0.2 = p2.2 ∧ p0.2 = p3.2) ∨
  ((({p0.1, p1.1, p2.1, p3.1} : Finset ℝ).card = 2) ∧
   (({p0.2, p1.2, p2.2, p3.2} : Finset ℝ).card = 2))

/-- Pair `(T, S)` of finite sets in `ℝ` has zero non-trivial coplanar 4-tuples on `parabPt`. -/
def NoNonTrivialCoplanar (T S : Finset ℝ) : Prop :=
  ∀ t0 ∈ T, ∀ s0 ∈ S, ∀ t1 ∈ T, ∀ s1 ∈ S, ∀ t2 ∈ T, ∀ s2 ∈ S, ∀ t3 ∈ T, ∀ s3 ∈ S,
    (t0, s0) ≠ (t1, s1) → (t0, s0) ≠ (t2, s2) → (t0, s0) ≠ (t3, s3) →
    (t1, s1) ≠ (t2, s2) → (t1, s1) ≠ (t3, s3) → (t2, s2) ≠ (t3, s3) →
    parabDet t0 s0 t1 s1 t2 s2 t3 s3 = 0 →
    IsTrivialQuad (t0, s0) (t1, s1) (t2, s2) (t3, s3)

/-- Exact `(2, 1, 1)` quadratic identity: `parabDet x s0 x s1 t2 s2 t3 s3` has leading `x²`
    coefficient `+(s0 - s1) * (t2 - t3)`. -/
lemma parabDet_two_new_quad (x s0 s1 t2 s2 t3 s3 : ℝ) :
    parabDet x s0 x s1 t2 s2 t3 s3 =
      ((s0 - s1) * (t2 - t3)) * x ^ 2 +
      ((s1 - s0) * (s2 ^ 2 - s3 ^ 2 + t2 ^ 2 - t3 ^ 2) +
        (s0 ^ 2 - s1 ^ 2) * (s2 - s3)) * x +
      ((s1 - s0) * (t2 * (t3 ^ 2 + s3 ^ 2 - s0 ^ 2) - t3 * (t2 ^ 2 + s2 ^ 2 - s0 ^ 2)) +
        (s0 ^ 2 - s1 ^ 2) * (t2 * (s3 - s0) - t3 * (s2 - s0))) := by
  unfold parabDet
  rw [det4_eq]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- 3-new, 1-old determinant factorization: never vanishes for distinct `s0, s1, s2` and `t3 ≠ x`. -/
lemma parabDet_three_new (x s0 s1 s2 t3 s3 : ℝ) :
    parabDet x s0 x s1 x s2 t3 s3 =
      (t3 - x) * (s1 - s0) * (s2 - s0) * (s1 - s2) := by
  unfold parabDet
  rw [det4_eq]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- 2-new, 2-old with same `t2 = t3`: vanishes only when `s0 + s1 = s2 + s3`. -/
lemma parabDet_two_new_same_t (x s0 s1 t2 s2 s3 : ℝ) :
    parabDet x s0 x s1 t2 s2 t2 s3 =
      -(t2 - x) * (s1 - s0) * (s3 - s2) * ((s0 + s1) - (s2 + s3)) := by
  unfold parabDet
  rw [det4_eq]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- 1-new, 3-old quadratic expansion in `x`, with leading `x²` coefficient `+area3`. -/
lemma parabDet_one_new_quad (x s0 t1 s1 t2 s2 t3 s3 : ℝ) :
    parabDet x s0 t1 s1 t2 s2 t3 s3 =
      ((t2 - t1) * (s3 - s1) - (t3 - t1) * (s2 - s1)) * x ^ 2 +
      ((s2 - s1) * (t3 ^ 2 + s3 ^ 2 - t1 ^ 2 - s1 ^ 2) -
        (s3 - s1) * (t2 ^ 2 + s2 ^ 2 - t1 ^ 2 - s1 ^ 2)) * x +
      parabDet 0 s0 t1 s1 t2 s2 t3 s3 := by
  unfold parabDet
  rw [det4_eq, det4_eq]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Collinear 3-old-points identity: when `(t1, s1), (t2, s2), (t3, s3)` are collinear,
    `parabDet x s0 t1 s1 t2 s2 t3 s3` factors cleanly so its `x`-coefficient is nonzero
    whenever `s1, s2, s3` are not all equal. -/
lemma parabDet_one_new_collinear_coeff (t1 s1 t2 s2 t3 s3 : ℝ)
    (h12 : (t1, s1) ≠ (t2, s2)) (h13 : (t1, s1) ≠ (t3, s3)) (h23 : (t2, s2) ≠ (t3, s3))
    (hcol : (t2 - t1) * (s3 - s1) - (t3 - t1) * (s2 - s1) = 0)
    (hns : ¬ (s1 = s2 ∧ s1 = s3)) :
    (s2 - s1) * (t3 ^ 2 + s3 ^ 2 - t1 ^ 2 - s1 ^ 2) -
      (s3 - s1) * (t2 ^ 2 + s2 ^ 2 - t1 ^ 2 - s1 ^ 2) ≠ 0 := by
  intro hzero
  have h13_ne : (t3 - t1) ^ 2 + (s3 - s1) ^ 2 ≠ 0 := by
    intro h
    have ht : t3 - t1 = 0 := by nlinarith
    have hs : s3 - s1 = 0 := by nlinarith
    exact h13 (Prod.ext (by linarith) (by linarith))
  have hs3_ne : s3 - s1 ≠ 0 ∨ s2 - s1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hns ⟨by linarith, by linarith⟩
  -- Express (t2 - t1, s2 - s1) = λ * (t3 - t1, s3 - s1)
  have hlam : ∃ lam : ℝ, t2 - t1 = lam * (t3 - t1) ∧ s2 - s1 = lam * (s3 - s1) := by
    by_cases h3 : t3 - t1 ≠ 0
    · refine ⟨(t2 - t1) / (t3 - t1), by field_simp [h3], ?_⟩
      field_simp [h3]; linarith
    · push Not at h3
      have hs3 : s3 - s1 ≠ 0 := by
        intro h; exact h13 (Prod.ext (by linarith) (by linarith))
      refine ⟨(s2 - s1) / (s3 - s1), ?_, by field_simp [hs3]⟩
      have h2t : t2 - t1 = 0 := by
        have : (t2 - t1) * (s3 - s1) = 0 := by rw [h3] at hcol; linarith
        exact (mul_eq_zero.mp this).resolve_right hs3
      rw [h3, h2t, mul_zero]
  obtain ⟨lam, hlt, hls⟩ := hlam
  have hlam0 : lam ≠ 0 := by
    intro h0; subst h0
    exact h12 (Prod.ext (by linarith) (by linarith))
  have hlam1 : lam ≠ 1 := by
    intro h1; subst h1
    exact h23 (Prod.ext (by linarith) (by linarith))
  have hs3_ne0 : s3 - s1 ≠ 0 := by
    intro h0
    have h20 : s2 - s1 = 0 := by rw [hls, h0, mul_zero]
    exact hns ⟨by linarith, by linarith⟩
  have hfactor :
      (s2 - s1) * (t3 ^ 2 + s3 ^ 2 - t1 ^ 2 - s1 ^ 2) -
        (s3 - s1) * (t2 ^ 2 + s2 ^ 2 - t1 ^ 2 - s1 ^ 2) =
      (s3 - s1) * lam * (1 - lam) * ((t3 - t1) ^ 2 + (s3 - s1) ^ 2) := by
    have ht2 : t2 = t1 + lam * (t3 - t1) := by linarith
    have hs2 : s2 = s1 + lam * (s3 - s1) := by linarith
    rw [ht2, hs2]
    ring
  rw [hfactor] at hzero
  have hprod_ne : (s3 - s1) * lam * (1 - lam) * ((t3 - t1) ^ 2 + (s3 - s1) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hs3_ne0 hlam0) (sub_ne_zero.mpr (Ne.symm hlam1))) h13_ne
  exact hprod_ne hzero

/-- Permutation symmetries of `parabDet = 0`. -/
lemma parabDet_swap01 (t0 s0 t1 s1 t2 s2 t3 s3 : ℝ) :
    parabDet t1 s1 t0 s0 t2 s2 t3 s3 = -parabDet t0 s0 t1 s1 t2 s2 t3 s3 := by
  unfold parabDet; rw [det4_eq, det4_eq]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma parabDet_swap02 (t0 s0 t1 s1 t2 s2 t3 s3 : ℝ) :
    parabDet t2 s2 t1 s1 t0 s0 t3 s3 = -parabDet t0 s0 t1 s1 t2 s2 t3 s3 := by
  unfold parabDet; rw [det4_eq, det4_eq]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma parabDet_swap03 (t0 s0 t1 s1 t2 s2 t3 s3 : ℝ) :
    parabDet t3 s3 t1 s1 t2 s2 t0 s0 = -parabDet t0 s0 t1 s1 t2 s2 t3 s3 := by
  unfold parabDet; rw [det4_eq, det4_eq]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma parabDet_swap12 (t0 s0 t1 s1 t2 s2 t3 s3 : ℝ) :
    parabDet t0 s0 t2 s2 t1 s1 t3 s3 = -parabDet t0 s0 t1 s1 t2 s2 t3 s3 := by
  unfold parabDet; rw [det4_eq, det4_eq]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma parabDet_swap13 (t0 s0 t1 s1 t2 s2 t3 s3 : ℝ) :
    parabDet t0 s0 t3 s3 t2 s2 t1 s1 = -parabDet t0 s0 t1 s1 t2 s2 t3 s3 := by
  unfold parabDet; rw [det4_eq, det4_eq]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma parabDet_swap23 (t0 s0 t1 s1 t2 s2 t3 s3 : ℝ) :
    parabDet t0 s0 t1 s1 t3 s3 t2 s2 = -parabDet t0 s0 t1 s1 t2 s2 t3 s3 := by
  unfold parabDet; rw [det4_eq, det4_eq]
  simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma isTrivialQuad_of_perm (p0 p1 p2 p3 q0 q1 q2 q3 : ℝ × ℝ)
    (heq : ({p0, p1, p2, p3} : Finset (ℝ × ℝ)) = {q0, q1, q2, q3}) :
    IsTrivialQuad p0 p1 p2 p3 → IsTrivialQuad q0 q1 q2 q3 := by
  have h1 : ({p0.1, p1.1, p2.1, p3.1} : Finset ℝ) = {q0.1, q1.1, q2.1, q3.1} := by
    have := congr_arg (Finset.image Prod.fst) heq
    simpa [Finset.image_insert, Finset.image_singleton] using this
  have h2 : ({p0.2, p1.2, p2.2, p3.2} : Finset ℝ) = {q0.2, q1.2, q2.2, q3.2} := by
    have := congr_arg (Finset.image Prod.snd) heq
    simpa [Finset.image_insert, Finset.image_singleton] using this
  have hsame1 : (p0.1 = p1.1 ∧ p0.1 = p2.1 ∧ p0.1 = p3.1) ↔
      (q0.1 = q1.1 ∧ q0.1 = q2.1 ∧ q0.1 = q3.1) := by
    have hcard : ∀ (a b c d : ℝ), (a = b ∧ a = c ∧ a = d) ↔ ({a, b, c, d} : Finset ℝ).card = 1 := by
      intro a b c d
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; simp
      · intro hc
        rw [Finset.card_eq_one] at hc
        obtain ⟨x, hx⟩ := hc
        have ha : a = x := by
          have : a ∈ ({a, b, c, d} : Finset ℝ) := by simp
          rw [hx, Finset.mem_singleton] at this; exact this
        have hb : b = x := by
          have : b ∈ ({a, b, c, d} : Finset ℝ) := by simp
          rw [hx, Finset.mem_singleton] at this; exact this
        have hc' : c = x := by
          have : c ∈ ({a, b, c, d} : Finset ℝ) := by simp
          rw [hx, Finset.mem_singleton] at this; exact this
        have hd : d = x := by
          have : d ∈ ({a, b, c, d} : Finset ℝ) := by simp
          rw [hx, Finset.mem_singleton] at this; exact this
        exact ⟨ha.trans hb.symm, ha.trans hc'.symm, ha.trans hd.symm⟩
    rw [hcard, hcard, h1]
  have hsame2 : (p0.2 = p1.2 ∧ p0.2 = p2.2 ∧ p0.2 = p3.2) ↔
      (q0.2 = q1.2 ∧ q0.2 = q2.2 ∧ q0.2 = q3.2) := by
    have hcard : ∀ (a b c d : ℝ), (a = b ∧ a = c ∧ a = d) ↔ ({a, b, c, d} : Finset ℝ).card = 1 := by
      intro a b c d
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; simp
      · intro hc
        rw [Finset.card_eq_one] at hc
        obtain ⟨x, hx⟩ := hc
        have ha : a = x := by
          have : a ∈ ({a, b, c, d} : Finset ℝ) := by simp
          rw [hx, Finset.mem_singleton] at this; exact this
        have hb : b = x := by
          have : b ∈ ({a, b, c, d} : Finset ℝ) := by simp
          rw [hx, Finset.mem_singleton] at this; exact this
        have hc' : c = x := by
          have : c ∈ ({a, b, c, d} : Finset ℝ) := by simp
          rw [hx, Finset.mem_singleton] at this; exact this
        have hd : d = x := by
          have : d ∈ ({a, b, c, d} : Finset ℝ) := by simp
          rw [hx, Finset.mem_singleton] at this; exact this
        exact ⟨ha.trans hb.symm, ha.trans hc'.symm, ha.trans hd.symm⟩
    rw [hcard, hcard, h2]
  intro ht
  rcases ht with hr | hc | ⟨hr2, hc2⟩
  · exact Or.inl (hsame1.mp hr)
  · exact Or.inr (Or.inl (hsame2.mp hc))
  · exact Or.inr (Or.inr ⟨h1 ▸ hr2, h2 ▸ hc2⟩)

/-- Pure permutation dispatcher for `NoNonTrivialCoplanar (insert x T) S` given the 1-new, 2-new, and 3-new cases. -/
lemma noNonTrivialCoplanar_insert_left (x : ℝ) (T S : Finset ℝ)
    (hcop : NoNonTrivialCoplanar T S)
    (hcase1 : ∀ s0 ∈ S, ∀ t1 ∈ T, ∀ s1 ∈ S, ∀ t2 ∈ T, ∀ s2 ∈ S, ∀ t3 ∈ T, ∀ s3 ∈ S,
      (t1, s1) ≠ (t2, s2) → (t1, s1) ≠ (t3, s3) → (t2, s2) ≠ (t3, s3) →
      parabDet x s0 t1 s1 t2 s2 t3 s3 = 0 →
      IsTrivialQuad (x, s0) (t1, s1) (t2, s2) (t3, s3))
    (hcase2 : ∀ s0 ∈ S, ∀ s1 ∈ S, ∀ t2 ∈ T, ∀ s2 ∈ S, ∀ t3 ∈ T, ∀ s3 ∈ S,
      s0 ≠ s1 → (t2, s2) ≠ (t3, s3) →
      parabDet x s0 x s1 t2 s2 t3 s3 = 0 →
      IsTrivialQuad (x, s0) (x, s1) (t2, s2) (t3, s3))
    (hcase3 : ∀ s0 s1 s2 t3 s3 : ℝ, t3 ∈ T → s0 ≠ s1 → s0 ≠ s2 → s1 ≠ s2 →
      parabDet x s0 x s1 x s2 t3 s3 = 0 → False) :
    NoNonTrivialCoplanar (insert x T) S := by
  intro t0 ht0 s0 hs0 t1 ht1 s1 hs1 t2 ht2 s2 hs2 t3 ht3 s3 hs3 h01 h02 h03 h12 h13 h23 hdet
  have hmem : ∀ {t : ℝ}, t ∈ insert x T → x = t ∨ t ∈ T := fun h =>
    (Finset.mem_insert.mp h).imp Eq.symm id
  rcases hmem ht0 with rfl | ht0 <;> rcases hmem ht1 with rfl | ht1 <;>
  rcases hmem ht2 with rfl | ht2 <;> rcases hmem ht3 with rfl | ht3
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact False.elim (hcase3 s0 s1 s2 t3 s3 ht3 (fun h => h01 (Prod.ext rfl h))
      (fun h => h02 (Prod.ext rfl h)) (fun h => h12 (Prod.ext rfl h)) hdet)
  · rw [← neg_eq_zero, ← parabDet_swap23] at hdet
    exact False.elim (hcase3 s0 s1 s3 t2 s2 ht2 (fun h => h01 (Prod.ext rfl h))
      (fun h => h03 (Prod.ext rfl h)) (fun h => h13 (Prod.ext rfl h)) hdet)
  · exact hcase2 s0 hs0 s1 hs1 t2 ht2 s2 hs2 t3 ht3 s3 hs3 (fun h => h01 (Prod.ext rfl h)) h23 hdet
  · rw [← neg_eq_zero, ← parabDet_swap13] at hdet
    exact False.elim (hcase3 s0 s3 s2 t1 s1 ht1 (fun h => h03 (Prod.ext rfl h))
      (fun h => h02 (Prod.ext rfl h)) (fun h => h23 (Prod.ext rfl h.symm)) hdet)
  · rw [← neg_eq_zero, ← parabDet_swap12] at hdet
    exact isTrivialQuad_of_perm (x, s0) (x, s2) (t1, s1) (t3, s3) (x, s0) (t1, s1) (x, s2) (t3, s3)
      (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (hcase2 s0 hs0 s2 hs2 t1 ht1 s1 hs1 t3 ht3 s3 hs3 (fun h => h02 (Prod.ext rfl h)) h13 hdet)
  · rw [← neg_eq_zero, ← parabDet_swap13] at hdet
    exact isTrivialQuad_of_perm (x, s0) (x, s3) (t2, s2) (t1, s1) (x, s0) (t1, s1) (t2, s2) (x, s3)
      (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (hcase2 s0 hs0 s3 hs3 t2 ht2 s2 hs2 t1 ht1 s1 hs1 (fun h => h03 (Prod.ext rfl h)) h12.symm hdet)
  · exact hcase1 s0 hs0 t1 ht1 s1 hs1 t2 ht2 s2 hs2 t3 ht3 s3 hs3 h12 h13 h23 hdet
  · rw [← neg_eq_zero, ← parabDet_swap03] at hdet
    exact False.elim (hcase3 s3 s1 s2 t0 s0 ht0 (fun h => h13 (Prod.ext rfl h.symm))
      (fun h => h23 (Prod.ext rfl h.symm)) (fun h => h12 (Prod.ext rfl h)) hdet)
  · rw [← neg_eq_zero, ← parabDet_swap02] at hdet
    exact isTrivialQuad_of_perm (x, s2) (x, s1) (t0, s0) (t3, s3) (t0, s0) (x, s1) (x, s2) (t3, s3)
      (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (hcase2 s2 hs2 s1 hs1 t0 ht0 s0 hs0 t3 ht3 s3 hs3 (fun h => h12 (Prod.ext rfl h.symm)) h03 hdet)
  · rw [← neg_eq_zero, ← parabDet_swap03] at hdet
    exact isTrivialQuad_of_perm (x, s3) (x, s1) (t2, s2) (t0, s0) (t0, s0) (x, s1) (t2, s2) (x, s3)
      (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (hcase2 s3 hs3 s1 hs1 t2 ht2 s2 hs2 t0 ht0 s0 hs0 (fun h => h13 (Prod.ext rfl h.symm)) h02.symm hdet)
  · rw [← neg_eq_zero, ← parabDet_swap01] at hdet
    exact isTrivialQuad_of_perm (x, s1) (t0, s0) (t2, s2) (t3, s3) (t0, s0) (x, s1) (t2, s2) (t3, s3)
      (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (hcase1 s1 hs1 t0 ht0 s0 hs0 t2 ht2 s2 hs2 t3 ht3 s3 hs3 h02 h03 h23 hdet)
  · rw [← neg_eq_zero, ← parabDet_swap02] at hdet
    rw [← neg_eq_zero, ← parabDet_swap13] at hdet
    exact isTrivialQuad_of_perm (x, s2) (x, s3) (t0, s0) (t1, s1) (t0, s0) (t1, s1) (x, s2) (x, s3)
      (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (hcase2 s2 hs2 s3 hs3 t0 ht0 s0 hs0 t1 ht1 s1 hs1 (fun h => h23 (Prod.ext rfl h)) h01 hdet)
  · rw [← neg_eq_zero, ← parabDet_swap02] at hdet
    exact isTrivialQuad_of_perm (x, s2) (t1, s1) (t0, s0) (t3, s3) (t0, s0) (t1, s1) (x, s2) (t3, s3)
      (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (hcase1 s2 hs2 t1 ht1 s1 hs1 t0 ht0 s0 hs0 t3 ht3 s3 hs3 h01.symm h13 h03 hdet)
  · rw [← neg_eq_zero, ← parabDet_swap03] at hdet
    exact isTrivialQuad_of_perm (x, s3) (t1, s1) (t2, s2) (t0, s0) (t0, s0) (t1, s1) (t2, s2) (x, s3)
      (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (hcase1 s3 hs3 t1 ht1 s1 hs1 t2 ht2 s2 hs2 t0 ht0 s0 hs0 h12 h01.symm h02.symm hdet)
  · exact hcop t0 ht0 s0 hs0 t1 ht1 s1 hs1 t2 ht2 s2 hs2 t3 ht3 s3 hs3 h01 h02 h03 h12 h13 h23 hdet

/-- Inductive extension step on `T`: given Sidon `T, S` with `NoNonTrivialCoplanar T S`
    and any interval `[l, r]` (`l < r`), there exists `x ∈ [l, r] \ T` such that
    `insert x T` is Sidon and `NoNonTrivialCoplanar (insert x T) S`. -/
lemma sidon_extend_left (T S : Finset ℝ) (hT : IsSidonSet T) (hS : IsSidonSet S)
    (hcop : NoNonTrivialCoplanar T S) (l r : ℝ) (hlr : l < r) :
    ∃ x : ℝ, l ≤ x ∧ x ≤ r ∧ x ∉ T ∧
      IsSidonSet (insert x T) ∧ NoNonTrivialCoplanar (insert x T) S := by
  classical
  -- Bad set 1: Sidon exclusions `T ∪ {a + b - c} ∪ {(a + b)/2}`
  let B_sidon : Finset ℝ :=
    T ∪ ((T ×ˢ (T ×ˢ T)).image (fun p => p.1 + p.2.1 - p.2.2))
      ∪ ((T ×ˢ T).image (fun p => (p.1 + p.2) / 2))
  -- Bad set 2: 2-new, 2-old quadratic roots (`s0 ≠ s1, t2 ≠ t3`)
  let P2 := (S ×ˢ S) ×ˢ ((T ×ˢ S) ×ˢ (T ×ˢ S))
  let bad2 : ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) → Finset ℝ := fun q =>
    let s0 := q.1.1; let s1 := q.1.2
    let t2 := q.2.1.1; let s2 := q.2.1.2; let t3 := q.2.2.1; let s3 := q.2.2.2
    if h : s0 ≠ s1 ∧ t2 ≠ t3 then
      (quadratic_roots_finite ((s0 - s1) * (t2 - t3))
        ((s1 - s0) * (s2 ^ 2 - s3 ^ 2 + t2 ^ 2 - t3 ^ 2) + (s0 ^ 2 - s1 ^ 2) * (s2 - s3))
        ((s1 - s0) * (t2 * (t3 ^ 2 + s3 ^ 2 - s0 ^ 2) - t3 * (t2 ^ 2 + s2 ^ 2 - s0 ^ 2)) +
          (s0 ^ 2 - s1 ^ 2) * (t2 * (s3 - s0) - t3 * (s2 - s0)))
        (Or.inl (mul_ne_zero (sub_ne_zero.mpr h.1) (sub_ne_zero.mpr h.2)))).choose
    else ∅
  -- Bad set 3: 1-new, 3-old quadratic/linear roots
  let P1 := S ×ˢ ((T ×ˢ S) ×ˢ ((T ×ˢ S) ×ˢ (T ×ˢ S)))
  let bad1 : (ℝ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)))) → Finset ℝ := fun q =>
    let s0 := q.1
    let t1 := q.2.1.1; let s1 := q.2.1.2
    let t2 := q.2.2.1.1; let s2 := q.2.2.1.2
    let t3 := q.2.2.2.1; let s3 := q.2.2.2.2
    let a := (t2 - t1) * (s3 - s1) - (t3 - t1) * (s2 - s1)
    let b := (s2 - s1) * (t3 ^ 2 + s3 ^ 2 - t1 ^ 2 - s1 ^ 2) -
             (s3 - s1) * (t2 ^ 2 + s2 ^ 2 - t1 ^ 2 - s1 ^ 2)
    let c := parabDet 0 s0 t1 s1 t2 s2 t3 s3
    if h : a ≠ 0 ∨ b ≠ 0 then
      (quadratic_roots_finite a b c h).choose
    else ∅
  let B_all : Finset ℝ := B_sidon ∪ (P2.biUnion bad2) ∪ (P1.biUnion bad1)
  obtain ⟨x, hlx, hxr, hxB⟩ := exists_mem_Icc_not_mem_finset l r hlr B_all
  have hx_not_sidon : x ∉ B_sidon := fun h => hxB (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hxT : x ∉ T := fun h => hx_not_sidon (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hx_not_diff : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, x ≠ a + b - c := by
    intro a ha b hb c hc heq
    apply hx_not_sidon
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(a, (b, c)), Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, heq.symm⟩
  have hx_not_mid : ∀ a ∈ T, ∀ b ∈ T, x ≠ (a + b) / 2 := by
    intro a ha b hb heq
    apply hx_not_sidon
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, heq.symm⟩
  -- Proof of IsSidonSet (insert x T)
  have hSidon_new : IsSidonSet (insert x T) := by
    intro a ha b hb c hc d hd heq
    simp only [Finset.mem_insert] at ha hb hc hd
    rcases ha with rfl | ha <;> rcases hb with rfl | hb <;>
    rcases hc with rfl | hc <;> rcases hd with rfl | hd
    · rfl
    · exfalso; have h1 : c = d := by linarith
      exact hxT (h1 ▸ hd)
    · exfalso; have h1 : d = c := by linarith
      exact hxT (h1 ▸ hc)
    · exfalso; exact hx_not_mid c hc d hd (by linarith)
    · exfalso; have h1 : d = b := by linarith
      exact hxT (h1 ▸ hb)
    · have : b = d := by linarith
      subst this; rfl
    · have : b = c := by linarith
      subst this; ext z; simp [or_comm]
    · exfalso; exact hx_not_diff c hc d hd b hb (by linarith)
    · exfalso; have h1 : d = a := by linarith
      exact hxT (h1 ▸ ha)
    · have : a = d := by linarith
      subst this; ext z; simp [or_comm]
    · have : a = c := by linarith
      subst this; rfl
    · exfalso; exact hx_not_diff c hc d hd a ha (by linarith)
    · exfalso; exact hx_not_mid a ha b hb (by linarith)
    · exfalso; exact hx_not_diff a ha b hb d hd (by linarith)
    · exfalso; exact hx_not_diff a ha b hb c hc (by linarith)
    · exact hT a ha b hb c hc d hd heq
  -- Helper: check 1-new (t0 = x, t1,t2,t3 ∈ T)
  have hcase1 : ∀ s0 ∈ S, ∀ t1 ∈ T, ∀ s1 ∈ S, ∀ t2 ∈ T, ∀ s2 ∈ S, ∀ t3 ∈ T, ∀ s3 ∈ S,
      (t1, s1) ≠ (t2, s2) → (t1, s1) ≠ (t3, s3) → (t2, s2) ≠ (t3, s3) →
      parabDet x s0 t1 s1 t2 s2 t3 s3 = 0 →
      IsTrivialQuad (x, s0) (t1, s1) (t2, s2) (t3, s3) := by
    intro s0 hs0 t1 ht1 s1 hs1 t2 ht2 s2 hs2 t3 ht3 s3 hs3 h12 h13 h23 hdet
    by_cases hns : ¬ (s1 = s2 ∧ s1 = s3)
    · exfalso
      let a := (t2 - t1) * (s3 - s1) - (t3 - t1) * (s2 - s1)
      let b := (s2 - s1) * (t3 ^ 2 + s3 ^ 2 - t1 ^ 2 - s1 ^ 2) -
               (s3 - s1) * (t2 ^ 2 + s2 ^ 2 - t1 ^ 2 - s1 ^ 2)
      let c := parabDet 0 s0 t1 s1 t2 s2 t3 s3
      have hne : a ≠ 0 ∨ b ≠ 0 := by
        by_cases ha : a = 0
        · right
          have hcol : (t2 - t1) * (s3 - s1) - (t3 - t1) * (s2 - s1) = 0 := ha
          exact parabDet_one_new_collinear_coeff t1 s1 t2 s2 t3 s3 h12 h13 h23 hcol hns
        · exact Or.inl ha
      have hroot : a * x ^ 2 + b * x + c = 0 := by
        rw [← parabDet_one_new_quad]; exact hdet
      let q : ℝ × ((ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) := (s0, ((t1, s1), ((t2, s2), (t3, s3))))
      have hq : q ∈ P1 := Finset.mem_product.mpr ⟨hs0, Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨ht1, hs1⟩, Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨ht2, hs2⟩, Finset.mem_product.mpr ⟨ht3, hs3⟩⟩⟩⟩
      have hx_in : x ∈ bad1 q := by
        dsimp only [bad1, q]
        split_ifs with h'
        · exact (quadratic_roots_finite a b c h').choose_spec x hroot
        · exact absurd hne h'
      exact hxB (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, hx_in⟩))
    · push Not at hns
      rcases hns with ⟨rfl, rfl⟩
      have ht12 : t1 ≠ t2 := fun h => h12 (Prod.ext h rfl)
      have ht13 : t1 ≠ t3 := fun h => h13 (Prod.ext h rfl)
      have ht23 : t2 ≠ t3 := fun h => h23 (Prod.ext h rfl)
      have hfac : parabDet x s0 t1 s1 t2 s1 t3 s1 =
          (s0 - s1) * (t1 - t2) * (t1 - t3) * (t2 - t3) := by
        unfold parabDet; rw [det4_eq]
        simp only [parabPt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hfac] at hdet
      have hs01 : s0 = s1 := by
        have hne : (t1 - t2) * (t1 - t3) * (t2 - t3) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht12) (sub_ne_zero.mpr ht13)) (sub_ne_zero.mpr ht23)
        have : (s0 - s1) * ((t1 - t2) * (t1 - t3) * (t2 - t3)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
      exact Or.inr (Or.inl ⟨hs01, hs01, hs01⟩)
  -- Helper: check 2-new (t0 = t1 = x, t2,t3 ∈ T)
  have hcase2 : ∀ s0 ∈ S, ∀ s1 ∈ S, ∀ t2 ∈ T, ∀ s2 ∈ S, ∀ t3 ∈ T, ∀ s3 ∈ S,
      s0 ≠ s1 → (t2, s2) ≠ (t3, s3) →
      parabDet x s0 x s1 t2 s2 t3 s3 = 0 →
      IsTrivialQuad (x, s0) (x, s1) (t2, s2) (t3, s3) := by
    intro s0 hs0 s1 hs1 t2 ht2 s2 hs2 t3 ht3 s3 hs3 hs01 h23 hdet
    by_cases ht23 : t2 = t3
    · subst ht23
      have hs23 : s2 ≠ s3 := fun h => h23 (Prod.ext rfl h)
      have htx : t2 ≠ x := fun h => hxT (h ▸ ht2)
      rw [parabDet_two_new_same_t] at hdet
      have hsum : s0 + s1 = s2 + s3 := by
        have hne : -(t2 - x) * (s1 - s0) * (s3 - s2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr htx)) (sub_ne_zero.mpr (Ne.symm hs01)))
            (sub_ne_zero.mpr (Ne.symm hs23))
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_left hne)
      have hpair := hS s0 hs0 s1 hs1 s2 hs2 s3 hs3 hsum
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · have h1 : ({x, x, t2, t2} : Finset ℝ) = {x, t2} := by ext z; simp
        rw [h1, Finset.card_pair (Ne.symm htx)]
      · have h2 : ({s0, s1, s2, s3} : Finset ℝ) = {s0, s1} := by
          ext z
          have hz : z ∈ ({s2, s3} : Finset ℝ) ↔ z ∈ ({s0, s1} : Finset ℝ) := by rw [hpair]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto
        rw [h2, Finset.card_pair hs01]
    · exfalso
      let q : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) := ((s0, s1), ((t2, s2), (t3, s3)))
      have hq : q ∈ P2 := Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hs0, hs1⟩,
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ht2, hs2⟩, Finset.mem_product.mpr ⟨ht3, hs3⟩⟩⟩
      have hcond : s0 ≠ s1 ∧ t2 ≠ t3 := ⟨hs01, ht23⟩
      have hroot := parabDet_two_new_quad x s0 s1 t2 s2 t3 s3
      rw [hdet] at hroot
      have hx_in : x ∈ bad2 q := by
        dsimp only [bad2, q]
        split_ifs
        exact (quadratic_roots_finite _ _ _ (Or.inl (mul_ne_zero (sub_ne_zero.mpr hs01) (sub_ne_zero.mpr ht23)))).choose_spec x hroot.symm
      exact hxB (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, hx_in⟩)))
  -- Helper: check 3-new (t0 = t1 = t2 = x, t3 ∈ T) -> impossible
  have hcase3 : ∀ s0 s1 s2 t3 s3 : ℝ, t3 ∈ T → s0 ≠ s1 → s0 ≠ s2 → s1 ≠ s2 →
      parabDet x s0 x s1 x s2 t3 s3 = 0 → False := by
    intro s0 s1 s2 t3 s3 ht3 hs01 hs02 hs12 hdet
    rw [parabDet_three_new] at hdet
    have htx : t3 ≠ x := fun h => hxT (h ▸ ht3)
    have hne : (t3 - x) * (s1 - s0) * (s2 - s0) * (s1 - s2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr htx)
        (sub_ne_zero.mpr (Ne.symm hs01))) (sub_ne_zero.mpr (Ne.symm hs02)))
        (sub_ne_zero.mpr hs12)
    exact hne hdet
  -- Now verify NoNonTrivialCoplanar (insert x T) S using the permutation dispatcher
  exact ⟨x, hlx, hxr, hxT, hSidon_new,
    noNonTrivialCoplanar_insert_left x T S hcop hcase1 hcase2 hcase3⟩

/-- Symmetric inductive extension step on `S`. -/
lemma sidon_extend_right (T S : Finset ℝ) (hT : IsSidonSet T) (hS : IsSidonSet S)
    (hcop : NoNonTrivialCoplanar T S) (l r : ℝ) (hlr : l < r) :
    ∃ y : ℝ, l ≤ y ∧ y ≤ r ∧ y ∉ S ∧
      IsSidonSet (insert y S) ∧ NoNonTrivialCoplanar T (insert y S) := by
  have hcop_swap : NoNonTrivialCoplanar S T := by
    intro s0 hs0 t0 ht0 s1 hs1 t1 ht1 s2 hs2 t2 ht2 s3 hs3 t3 ht3 h01 h02 h03 h12 h13 h23 hdet
    rw [parabDet_swap_coords, neg_eq_zero] at hdet
    have htr := hcop t0 ht0 s0 hs0 t1 ht1 s1 hs1 t2 ht2 s2 hs2 t3 ht3 s3 hs3
      (fun h => h01 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)))
      (fun h => h02 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)))
      (fun h => h03 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)))
      (fun h => h12 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)))
      (fun h => h13 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)))
      (fun h => h23 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))) hdet
    rcases htr with hr | hc | ⟨h1, h2⟩
    · exact Or.inr (Or.inl hr)
    · exact Or.inl hc
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
  obtain ⟨y, hly, hyr, hyS, hS', hcop'⟩ := sidon_extend_left S T hS hT hcop_swap l r hlr
  refine ⟨y, hly, hyr, hyS, hS', ?_⟩
  intro t0 ht0 s0 hs0 t1 ht1 s1 hs1 t2 ht2 s2 hs2 t3 ht3 s3 hs3 h01 h02 h03 h12 h13 h23 hdet
  have hdet' : parabDet s0 t0 s1 t1 s2 t2 s3 t3 = 0 := by rw [parabDet_swap_coords, hdet, neg_zero]
  have htr := hcop' s0 hs0 t0 ht0 s1 hs1 t1 ht1 s2 hs2 t2 ht2 s3 hs3 t3 ht3
    (fun h => h01 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)))
    (fun h => h02 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)))
    (fun h => h03 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)))
    (fun h => h12 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)))
    (fun h => h13 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)))
    (fun h => h23 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))) hdet'
  rcases htr with hr | hc | ⟨h1, h2⟩
  · exact Or.inr (Or.inl hr)
  · exact Or.inl hc
  · exact Or.inr (Or.inr ⟨h2, h1⟩)

/-- Base case `{-1, 1}` is a Sidon set and `({-1, 1}, {-1, 1})` has no non-trivial coplanar 4-tuples. -/
lemma base_sidon_pair :
    IsSidonSet ({-1, 1} : Finset ℝ) ∧ NoNonTrivialCoplanar ({-1, 1} : Finset ℝ) ({-1, 1} : Finset ℝ) := by
  constructor
  · intro a ha b hb c hc d hd heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    first | rfl | linarith | (ext z; simp [or_comm])
  · intro t0 ht0 s0 hs0 t1 ht1 s1 hs1 t2 ht2 s2 hs2 t3 ht3 s3 hs3 h01 h02 h03 h12 h13 h23 _
    have hcard_le : ∀ (a b c d : ℝ), a ∈ ({-1, 1} : Finset ℝ) → b ∈ ({-1, 1} : Finset ℝ) →
        c ∈ ({-1, 1} : Finset ℝ) → d ∈ ({-1, 1} : Finset ℝ) →
        ({a, b, c, d} : Finset ℝ) ⊆ {-1, 1} := by
      intro a b c d ha hb hc hd z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hTsub := hcard_le t0 t1 t2 t3 ht0 ht1 ht2 ht3
    have hSsub := hcard_le s0 s1 s2 s3 hs0 hs1 hs2 hs3
    have h4 : ({(t0, s0), (t1, s1), (t2, s2), (t3, s3)} : Finset (ℝ × ℝ)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hprod : ({(t0, s0), (t1, s1), (t2, s2), (t3, s3)} : Finset (ℝ × ℝ)) ⊆
        ({t0, t1, t2, t3} : Finset ℝ) ×ˢ ({s0, s1, s2, s3} : Finset ℝ) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    have hmul := Finset.card_le_card hprod
    rw [h4, Finset.card_product] at hmul
    have hcT : ({t0, t1, t2, t3} : Finset ℝ).card ≤ 2 :=
      (Finset.card_le_card hTsub).trans (by norm_num)
    have hcS : ({s0, s1, s2, s3} : Finset ℝ).card ≤ 2 :=
      (Finset.card_le_card hSsub).trans (by norm_num)
    exact Or.inr (Or.inr ⟨by nlinarith, by nlinarith⟩)

/-- **Inductive Existence of $\epsilon$-Clustered Sidon Pairs (`exists_eps_clustered_sidon_pair`):**
    For every `N ≥ 2` and `0 < ε ≤ 1/2`, there exist injective maps `T_N, S_N : Fin N → ℝ` in
    `[-1, 1]` with `T_N 0 = -1, T_N 1 = 1, S_N 0 = -1, S_N 1 = 1`, at least `N / 4` indices in
    `[-1, -1 + ε]` and at least `N / 4` indices in `[1 - ε, 1]`, Sidon property on both `T_N` and
    `S_N`, and zero non-trivial coplanar 4-tuples on BOTH `capPt1` and `capPt2`. -/
theorem exists_eps_clustered_sidon_pair :
    ∀ (N : ℕ) (hN : 2 ≤ N) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ (T_N S_N : Fin N → ℝ),
        Function.Injective T_N ∧ Function.Injective S_N ∧
        T_N ⟨0, by omega⟩ = -1 ∧ T_N ⟨1, by omega⟩ = 1 ∧
        S_N ⟨0, by omega⟩ = -1 ∧ S_N ⟨1, by omega⟩ = 1 ∧
        (∀ i, -1 ≤ T_N i ∧ T_N i ≤ 1) ∧
        (∀ j, -1 ≤ S_N j ∧ S_N j ≤ 1) ∧
        N / 4 ≤ (Finset.univ.filter (fun i : Fin N => T_N i ≤ -1 + ε)).card ∧
        N / 4 ≤ (Finset.univ.filter (fun i : Fin N => 1 - ε ≤ T_N i)).card ∧
        N / 4 ≤ (Finset.univ.filter (fun j : Fin N => S_N j ≤ -1 + ε)).card ∧
        N / 4 ≤ (Finset.univ.filter (fun j : Fin N => 1 - ε ≤ S_N j)).card ∧
        IsSidonSet (Finset.univ.image T_N) ∧
        IsSidonSet (Finset.univ.image S_N) ∧
        (∀ (i0 j0 i1 j1 i2 j2 i3 j3 : Fin N),
          (i0, j0) ≠ (i1, j1) → (i0, j0) ≠ (i2, j2) → (i0, j0) ≠ (i3, j3) →
          (i1, j1) ≠ (i2, j2) → (i1, j1) ≠ (i3, j3) → (i2, j2) ≠ (i3, j3) →
          (det4 (capPt1 (T_N i0) (S_N j0)) (capPt1 (T_N i1) (S_N j1))
                (capPt1 (T_N i2) (S_N j2)) (capPt1 (T_N i3) (S_N j3)) = 0 ∨
           det4 (capPt2 (T_N i0) (S_N j0)) (capPt2 (T_N i1) (S_N j1))
                (capPt2 (T_N i2) (S_N j2)) (capPt2 (T_N i3) (S_N j3)) = 0) →
          (i0 = i1 ∧ i0 = i2 ∧ i0 = i3) ∨
          (j0 = j1 ∧ j0 = j2 ∧ j0 = j3) ∨
          (({i0, i1, i2, i3} : Finset (Fin N)).card = 2 ∧
           ({j0, j1, j2, j3} : Finset (Fin N)).card = 2)) := by
  intro N hN ε hε0 hε1
  classical
  -- Inductive helper producing Finsets of size `k` with `k / 2` in each cluster
  have hind : ∀ (k : ℕ) (hk : 2 ≤ k),
      ∃ (T_k S_k : Fin k → ℝ),
        Function.Injective T_k ∧ Function.Injective S_k ∧
        T_k ⟨0, by omega⟩ = -1 ∧ T_k ⟨1, by omega⟩ = 1 ∧
        S_k ⟨0, by omega⟩ = -1 ∧ S_k ⟨1, by omega⟩ = 1 ∧
        (∀ i, -1 ≤ T_k i ∧ T_k i ≤ 1) ∧
        (∀ j, -1 ≤ S_k j ∧ S_k j ≤ 1) ∧
        (∀ i : Fin k, i.1 % 2 = 0 → T_k i ≤ -1 + ε) ∧
        (∀ i : Fin k, i.1 % 2 = 1 → 1 - ε ≤ T_k i) ∧
        (∀ j : Fin k, j.1 % 2 = 0 → S_k j ≤ -1 + ε) ∧
        (∀ j : Fin k, j.1 % 2 = 1 → 1 - ε ≤ S_k j) ∧
        IsSidonSet (Finset.univ.image T_k) ∧
        IsSidonSet (Finset.univ.image S_k) ∧
        NoNonTrivialCoplanar (Finset.univ.image T_k) (Finset.univ.image S_k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      let f : Fin 2 → ℝ := ![-1, 1]
      have hfinj : Function.Injective f := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;> norm_num at hab
      have himg : Finset.univ.image f = ({-1, 1} : Finset ℝ) := by
        ext z; simp [f, Fin.exists_fin_two, eq_comm]
      refine ⟨f, f, hfinj, hfinj, rfl, rfl, rfl, rfl,
        fun i => by fin_cases i <;> simp [f],
        fun j => by fin_cases j <;> simp [f],
        fun i hi => match i with | ⟨0, _⟩ => by simp [f]; linarith | ⟨1, _⟩ => by simp at hi,
        fun i hi => match i with | ⟨0, _⟩ => by simp at hi | ⟨1, _⟩ => by simp [f]; linarith,
        fun j hj => match j with | ⟨0, _⟩ => by simp [f]; linarith | ⟨1, _⟩ => by simp at hj,
        fun j hj => match j with | ⟨0, _⟩ => by simp at hj | ⟨1, _⟩ => by simp [f]; linarith,
        himg ▸ base_sidon_pair.1, himg ▸ base_sidon_pair.1, himg ▸ base_sidon_pair.2⟩
    | succ k hk ih =>
      obtain ⟨Tk, Sk, hTinj, hSinj, hT0, hT1, hS0, hS1, hTb, hSb,
              hTl, hTr, hSl, hSr, hTS, hSS, hcop⟩ := ih
      let l : ℝ := if k % 2 = 0 then -1 else 1 - ε
      let r : ℝ := if k % 2 = 0 then -1 + ε else 1
      have hlr : l < r := by dsimp [l, r]; split_ifs <;> linarith
      obtain ⟨x, hlx, hxr, hxT, hTS', hcop1⟩ :=
        sidon_extend_left (Finset.univ.image Tk) (Finset.univ.image Sk) hTS hSS hcop l r hlr
      obtain ⟨y, hly, hyr, hyS, hSS', hcop2⟩ :=
        sidon_extend_right (insert x (Finset.univ.image Tk)) (Finset.univ.image Sk)
          hTS' hSS hcop1 l r hlr
      let T' : Fin (k + 1) → ℝ := Fin.snoc Tk x
      let S' : Fin (k + 1) → ℝ := Fin.snoc Sk y
      have hT'_inj : Function.Injective T' := by
        intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
        · rfl
        · simp only [T', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, hab.symm⟩) hxT
        · simp only [T', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, hab⟩) hxT
        · simp only [T', Fin.snoc_castSucc] at hab
          exact congr_arg Fin.castSucc (hTinj hab)
      have hS'_inj : Function.Injective S' := by
        intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
        · rfl
        · simp only [S', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, hab.symm⟩) hyS
        · simp only [S', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, hab⟩) hyS
        · simp only [S', Fin.snoc_castSucc] at hab
          exact congr_arg Fin.castSucc (hSinj hab)
      have hT'_img : Finset.univ.image T' = insert x (Finset.univ.image Tk) := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.lastCases (Or.inl (by simp [T'])) (fun j => Or.inr ⟨j, by simp [T']⟩) i
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨Fin.last k, by simp [T']⟩
          · exact ⟨j.castSucc, by simp [T']⟩
      have hS'_img : Finset.univ.image S' = insert y (Finset.univ.image Sk) := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.lastCases (Or.inl (by simp [S'])) (fun j => Or.inr ⟨j, by simp [S']⟩) i
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨Fin.last k, by simp [S']⟩
          · exact ⟨j.castSucc, by simp [S']⟩
      have hxb : -1 ≤ x ∧ x ≤ 1 := by dsimp [l, r] at hlx hxr; split_ifs at hlx hxr <;> constructor <;> linarith
      have hyb : -1 ≤ y ∧ y ≤ 1 := by dsimp [l, r] at hly hyr; split_ifs at hly hyr <;> constructor <;> linarith
      refine ⟨T', S', hT'_inj, hS'_inj,
        by change Fin.snoc (α := fun _ => ℝ) Tk x (Fin.castSucc (⟨0, by omega⟩ : Fin k)) = -1; rw [Fin.snoc_castSucc]; exact hT0,
        by change Fin.snoc (α := fun _ => ℝ) Tk x (Fin.castSucc (⟨1, by omega⟩ : Fin k)) = 1; rw [Fin.snoc_castSucc]; exact hT1,
        by change Fin.snoc (α := fun _ => ℝ) Sk y (Fin.castSucc (⟨0, by omega⟩ : Fin k)) = -1; rw [Fin.snoc_castSucc]; exact hS0,
        by change Fin.snoc (α := fun _ => ℝ) Sk y (Fin.castSucc (⟨1, by omega⟩ : Fin k)) = 1; rw [Fin.snoc_castSucc]; exact hS1,
        fun i => Fin.lastCases (by simpa [T'] using hxb) (fun j => by simpa [T'] using hTb j) i,
        fun i => Fin.lastCases (by simpa [S'] using hyb) (fun j => by simpa [S'] using hSb j) i,
        fun i => Fin.lastCases (fun hi => by simp only [T', Fin.snoc_last]; dsimp [r] at hxr; simp only [Fin.val_last] at hi; rw [ite_eq_left_iff.mpr (fun h => absurd hi h)] at hxr; exact hxr)
          (fun j hi => by simpa [T'] using hTl j (by simpa using hi)) i,
        fun i => Fin.lastCases (fun hi => by simp only [T', Fin.snoc_last]; dsimp [l] at hlx; simp only [Fin.val_last] at hi; rw [ite_eq_right_iff.mpr (fun h => by omega)] at hlx; exact hlx)
          (fun j hi => by simpa [T'] using hTr j (by simpa using hi)) i,
        fun i => Fin.lastCases (fun hi => by simp only [S', Fin.snoc_last]; dsimp [r] at hyr; simp only [Fin.val_last] at hi; rw [ite_eq_left_iff.mpr (fun h => absurd hi h)] at hyr; exact hyr)
          (fun j hi => by simpa [S'] using hSl j (by simpa using hi)) i,
        fun i => Fin.lastCases (fun hi => by simp only [S', Fin.snoc_last]; dsimp [l] at hly; simp only [Fin.val_last] at hi; rw [ite_eq_right_iff.mpr (fun h => by omega)] at hly; exact hly)
          (fun j hi => by simpa [S'] using hSr j (by simpa using hi)) i,
        hT'_img ▸ hTS', hS'_img ▸ hSS', hT'_img ▸ hS'_img ▸ hcop2⟩
  obtain ⟨TN, SN, hTinj, hSinj, hT0, hT1, hS0, hS1, hTb, hSb,
          hTl, hTr, hSl, hSr, hTS, hSS, hcop⟩ := hind N hN
  have heven_card : N / 4 ≤ (Finset.univ.filter (fun i : Fin N => i.1 % 2 = 0)).card := by
    have hinj : Function.Injective (fun m : Fin (N / 4) => (⟨2 * m.1, by omega⟩ : Fin N)) :=
      fun a b h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    have hsub : (Finset.univ.image (fun m : Fin (N / 4) => (⟨2 * m.1, by omega⟩ : Fin N))) ⊆
        Finset.univ.filter (fun i : Fin N => i.1 % 2 = 0) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨m, _, rfl⟩
      simp
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  have hodd_card : N / 4 ≤ (Finset.univ.filter (fun i : Fin N => i.1 % 2 = 1)).card := by
    have hinj : Function.Injective (fun m : Fin (N / 4) => (⟨2 * m.1 + 1, by omega⟩ : Fin N)) :=
      fun a b h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    have hsub : (Finset.univ.image (fun m : Fin (N / 4) => (⟨2 * m.1 + 1, by omega⟩ : Fin N))) ⊆
        Finset.univ.filter (fun i : Fin N => i.1 % 2 = 1) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨m, _, rfl⟩
      simp
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  refine ⟨TN, SN, hTinj, hSinj, hT0, hT1, hS0, hS1, hTb, hSb,
    heven_card.trans (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hTl i hi),
    hodd_card.trans (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hTr i hi),
    heven_card.trans (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hSl i hi),
    hodd_card.trans (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hSr i hi),
    hTS, hSS, ?_⟩
  intro i0 j0 i1 j1 i2 j2 i3 j3 h01 h02 h03 h12 h13 h23 hdet
  have hpdet : parabDet (TN i0) (SN j0) (TN i1) (SN j1) (TN i2) (SN j2) (TN i3) (SN j3) = 0 := by
    rcases hdet with h1 | h2
    · rw [det4_capPt1_eq] at h1; exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    · rw [det4_capPt2_eq] at h2; exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hneq : ∀ a b c d : Fin N, (a, b) ≠ (c, d) → (TN a, SN b) ≠ (TN c, SN d) :=
    fun a b c d h h' => h (Prod.ext (hTinj (congr_arg Prod.fst h')) (hSinj (congr_arg Prod.snd h')))
  have htr := hcop (TN i0) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (SN j0) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (TN i1) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (SN j1) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (TN i2) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (SN j2) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (TN i3) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (SN j3) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (hneq _ _ _ _ h01) (hneq _ _ _ _ h02) (hneq _ _ _ _ h03)
    (hneq _ _ _ _ h12) (hneq _ _ _ _ h13) (hneq _ _ _ _ h23) hpdet
  rcases htr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨hc1, hc2⟩
  · exact Or.inl ⟨hTinj h1, hTinj h2, hTinj h3⟩
  · exact Or.inr (Or.inl ⟨hSinj h1, hSinj h2, hSinj h3⟩)
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · have hi : ({TN i0, TN i1, TN i2, TN i3} : Finset ℝ) =
          ({i0, i1, i2, i3} : Finset (Fin N)).image TN := by simp [Finset.image_insert]
      rw [hi, Finset.card_image_of_injective _ hTinj] at hc1; exact hc1
    · have hj : ({SN j0, SN j1, SN j2, SN j3} : Finset ℝ) =
          ({j0, j1, j2, j3} : Finset (Fin N)).image SN := by simp [Finset.image_insert]
      rw [hj, Finset.card_image_of_injective _ hSinj] at hc2; exact hc2

end GeometryAndSidon

/-! ## Section 2: Bi-Paraboloid Lens, Linear Bounds, Cross-Midpoints, Strict Hyperplanes & `aprilePolytope` -/

section LensAndPolytope

/-- Upper bi-paraboloid lens functional `Φ₁(x) = x₂ + (5/52)(x₀² + x₁²)`. -/
def lensPhi1 (x : Fin 3 → ℝ) : ℝ :=
  x 2 + (5 / 52 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)

/-- Lower bi-paraboloid lens functional `Φ₂(x) = -x₂ + (5/52)(x₀² + x₁²)`. -/
def lensPhi2 (x : Fin 3 → ℝ) : ℝ :=
  -x 2 + (5 / 52 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)

lemma lensPhi1_capPt1 (t s : ℝ) : lensPhi1 (capPt1 t s) = 41 / 20 := by
  unfold lensPhi1
  rcases capPt1_coords t s with ⟨h0, h1, h2⟩
  rw [h0, h1, h2]; ring

lemma lensPhi2_capPt2 (t s : ℝ) : lensPhi2 (capPt2 t s) = 41 / 20 := by
  unfold lensPhi2
  rcases capPt2_coords t s with ⟨h0, h1, h2⟩
  rw [h0, h1, h2]; ring

lemma lensPhi2_capPt1_lt (t s : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1) :
    lensPhi2 (capPt1 t s) < 41 / 20 := by
  unfold lensPhi2
  rcases capPt1_coords t s with ⟨h0, h1, h2⟩
  rw [h0, h1, h2]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  nlinarith

lemma lensPhi1_capPt2_lt (t s : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1) :
    lensPhi1 (capPt2 t s) < 41 / 20 := by
  unfold lensPhi1
  rcases capPt2_coords t s with ⟨h0, h1, h2⟩
  rw [h0, h1, h2]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  nlinarith

lemma lensPhi1_B8 (k : Fin 8) : lensPhi1 (B8 k) = 101 / 1040 := by
  fin_cases k <;> simp [lensPhi1, B8] <;> norm_num

lemma lensPhi2_B8 (k : Fin 8) : lensPhi2 (B8 k) = 101 / 1040 := by
  fin_cases k <;> simp [lensPhi2, B8] <;> norm_num

/-- Exact second-order Taylor identity for `lensPhi1`:
    `Φ₁(x) - Φ₁(y) = ⟨∇Φ₁(y), x - y⟩ + (5/52)((x₀ - y₀)² + (x₁ - y₁)²)`. -/
lemma lensPhi1_sub_eq (x y : Fin 3 → ℝ) :
    lensPhi1 x - lensPhi1 y =
      ((5 / 26 : ℝ) * y 0 * (x 0 - y 0) + (5 / 26 : ℝ) * y 1 * (x 1 - y 1) + (x 2 - y 2)) +
      (5 / 52 : ℝ) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  unfold lensPhi1; ring

/-- Exact second-order Taylor identity for `lensPhi2`. -/
lemma lensPhi2_sub_eq (x y : Fin 3 → ℝ) :
    lensPhi2 x - lensPhi2 y =
      ((5 / 26 : ℝ) * y 0 * (x 0 - y 0) + (5 / 26 : ℝ) * y 1 * (x 1 - y 1) - (x 2 - y 2)) +
      (5 / 52 : ℝ) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  unfold lensPhi2; ring

lemma convex_lensPhi1_le (C : ℝ) : Convex ℝ {x : Fin 3 → ℝ | lensPhi1 x ≤ C} := by
  intro x hx y hy a b ha hb hab
  change lensPhi1 (a • x + b • y) ≤ C
  set z := a • x + b • y
  have hzx : z 0 = a * x 0 + b * y 0 ∧ z 1 = a * x 1 + b * y 1 ∧ z 2 = a * x 2 + b * y 2 :=
    ⟨rfl, rfl, rfl⟩
  have h1 := lensPhi1_sub_eq x z
  have h2 := lensPhi1_sub_eq y z
  have hlin : a * ((5 / 26 : ℝ) * z 0 * (x 0 - z 0) + (5 / 26 : ℝ) * z 1 * (x 1 - z 1) + (x 2 - z 2)) +
      b * ((5 / 26 : ℝ) * z 0 * (y 0 - z 0) + (5 / 26 : ℝ) * z 1 * (y 1 - z 1) + (y 2 - z 2)) = 0 := by
    rw [hzx.1, hzx.2.1, hzx.2.2]
    have ha' : a = 1 - b := by linarith
    rw [ha']; ring
  have hsq : 0 ≤ a * ((5 / 52 : ℝ) * ((x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2)) +
      b * ((5 / 52 : ℝ) * ((y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2)) := by positivity
  have hcomb : a * (lensPhi1 x - lensPhi1 z) + b * (lensPhi1 y - lensPhi1 z) ≥ 0 := by
    rw [h1, h2]; linarith
  have hC : a * lensPhi1 x + b * lensPhi1 y ≤ C := by
    have : a * lensPhi1 x + b * lensPhi1 y ≤ a * C + b * C :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    linarith [show a * C + b * C = (a + b) * C by ring, show (a + b) * C = C by rw [hab, one_mul]]
  have hmul : (a + b) * lensPhi1 z = lensPhi1 z := by rw [hab, one_mul]
  linarith

lemma convex_lensPhi2_le (C : ℝ) : Convex ℝ {x : Fin 3 → ℝ | lensPhi2 x ≤ C} := by
  intro x hx y hy a b ha hb hab
  change lensPhi2 (a • x + b • y) ≤ C
  set z := a • x + b • y
  have hzx : z 0 = a * x 0 + b * y 0 ∧ z 1 = a * x 1 + b * y 1 ∧ z 2 = a * x 2 + b * y 2 :=
    ⟨rfl, rfl, rfl⟩
  have h1 := lensPhi2_sub_eq x z
  have h2 := lensPhi2_sub_eq y z
  have hlin : a * ((5 / 26 : ℝ) * z 0 * (x 0 - z 0) + (5 / 26 : ℝ) * z 1 * (x 1 - z 1) - (x 2 - z 2)) +
      b * ((5 / 26 : ℝ) * z 0 * (y 0 - z 0) + (5 / 26 : ℝ) * z 1 * (y 1 - z 1) - (y 2 - z 2)) = 0 := by
    rw [hzx.1, hzx.2.1, hzx.2.2]
    have ha' : a = 1 - b := by linarith
    rw [ha']; ring
  have hsq : 0 ≤ a * ((5 / 52 : ℝ) * ((x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2)) +
      b * ((5 / 52 : ℝ) * ((y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2)) := by positivity
  have hcomb : a * (lensPhi2 x - lensPhi2 z) + b * (lensPhi2 y - lensPhi2 z) ≥ 0 := by
    rw [h1, h2]; linarith
  have hC : a * lensPhi2 x + b * lensPhi2 y ≤ C := by
    have : a * lensPhi2 x + b * lensPhi2 y ≤ a * C + b * C :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    linarith [show a * C + b * C = (a + b) * C by ring, show (a + b) * C = C by rw [hab, one_mul]]
  have hmul : (a + b) * lensPhi2 z = lensPhi2 z := by rw [hab, one_mul]
  linarith

/-- All three absolute-value linear bounds (`f16` `D₄`-orbit facets) on `capPt1 t s` for `t, s ∈ [-1, 1]`. -/
lemma capPt1_linear_bounds (t s : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1) :
    |capPt1 t s 0| + (1 / 5 : ℝ) * |capPt1 t s 2| ≤ 1 ∧
    |capPt1 t s 1| + (1 / 5 : ℝ) * |capPt1 t s 2| ≤ 1 ∧
    (10 / 11 : ℝ) * (|capPt1 t s 0| + |capPt1 t s 1|) + (1 / 22 : ℝ) * |capPt1 t s 2| ≤ 1 := by
  rcases capPt1_coords t s with ⟨h0, h1, h2⟩
  rw [h0, h1, h2]
  have hat : |t| ≤ 1 := abs_le.mpr ht
  have has : |s| ≤ 1 := abs_le.mpr hs
  have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have h2pos : 0 ≤ 41 / 20 - (t ^ 2 + s ^ 2) / 40 := by nlinarith [sq_abs t, sq_abs s]
  rw [abs_of_nonneg h2pos]
  have habs0 : |(t - s / 5) / 2| ≤ |t| / 2 + |s| / 10 := by
    calc |(t - s / 5) / 2| = |t - s / 5| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (|t| + |s / 5|) / 2 := by linarith [abs_sub t (s / 5)]
      _ = |t| / 2 + |s| / 10 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; ring
  have habs1 : |(t / 5 + s) / 2| ≤ |t| / 10 + |s| / 2 := by
    calc |(t / 5 + s) / 2| = |t / 5 + s| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (|t / 5| + |s|) / 2 := by linarith [abs_add_le (t / 5) s]
      _ = |t| / 10 + |s| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; ring
  have hsum_le : |(t - s / 5) / 2| + |(t / 5 + s) / 2| ≤ max ((3 / 5 : ℝ) * |t| + (2 / 5 : ℝ) * |s|)
      ((2 / 5 : ℝ) * |t| + (3 / 5 : ℝ) * |s|) := by
    have hplus : |(t - s / 5) / 2 + (t / 5 + s) / 2| ≤ (3 / 5 : ℝ) * |t| + (2 / 5 : ℝ) * |s| := by
      have heq : (t - s / 5) / 2 + (t / 5 + s) / 2 = (3 / 5 : ℝ) * t + (2 / 5 : ℝ) * s := by ring
      rw [heq]
      calc |(3 / 5 : ℝ) * t + (2 / 5 : ℝ) * s| ≤ |(3 / 5 : ℝ) * t| + |(2 / 5 : ℝ) * s| := abs_add_le _ _
        _ = (3 / 5 : ℝ) * |t| + (2 / 5 : ℝ) * |s| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5),
                abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    have hminus : |(t - s / 5) / 2 - (t / 5 + s) / 2| ≤ (2 / 5 : ℝ) * |t| + (3 / 5 : ℝ) * |s| := by
      have heq : (t - s / 5) / 2 - (t / 5 + s) / 2 = (2 / 5 : ℝ) * t - (3 / 5 : ℝ) * s := by ring
      rw [heq]
      calc |(2 / 5 : ℝ) * t - (3 / 5 : ℝ) * s| ≤ |(2 / 5 : ℝ) * t| + |(3 / 5 : ℝ) * s| := abs_sub _ _
        _ = (2 / 5 : ℝ) * |t| + (3 / 5 : ℝ) * |s| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5),
                abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
    have h1 : |(t - s / 5) / 2| + |(t / 5 + s) / 2| ≤
        max |(t - s / 5) / 2 + (t / 5 + s) / 2| |(t - s / 5) / 2 - (t / 5 + s) / 2| := by
      rcases le_or_gt 0 ((t - s / 5) / 2) with ha | ha <;>
      rcases le_or_gt 0 ((t / 5 + s) / 2) with hb | hb
      · rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact le_max_of_le_left (by rw [abs_of_nonneg (by linarith)])
      · rw [abs_of_nonneg ha, abs_of_neg hb]; exact le_max_of_le_right (by rw [abs_of_nonneg (by linarith)]; linarith)
      · rw [abs_of_neg ha, abs_of_nonneg hb]; exact le_max_of_le_right (by rw [abs_of_neg (by linarith)]; linarith)
      · rw [abs_of_neg ha, abs_of_neg hb]; exact le_max_of_le_left (by rw [abs_of_neg (by linarith)]; linarith)
    exact h1.trans (max_le_max hplus hminus)
  refine ⟨?_, ?_, ?_⟩
  · have hkey : 0 ≤ (1 - |t|) * (99 - |t|) + (1 - |s|) * (19 - |s|) := by nlinarith [abs_nonneg t, abs_nonneg s]
    nlinarith [ht2, hs2]
  · have hkey : 0 ≤ (1 - |t|) * (19 - |t|) + (1 - |s|) * (99 - |s|) := by nlinarith [abs_nonneg t, abs_nonneg s]
    nlinarith [ht2, hs2]
  · rcases max_cases ((3 / 5 : ℝ) * |t| + (2 / 5 : ℝ) * |s|) ((2 / 5 : ℝ) * |t| + (3 / 5 : ℝ) * |s|) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at hsum_le
      have hkey : 0 ≤ (1 - |t|) * (479 - |t|) + (1 - |s|) * (319 - |s|) := by nlinarith [abs_nonneg t, abs_nonneg s]
      nlinarith [ht2, hs2]
    · rw [hm] at hsum_le
      have hkey : 0 ≤ (1 - |t|) * (319 - |t|) + (1 - |s|) * (479 - |s|) := by nlinarith [abs_nonneg t, abs_nonneg s]
      nlinarith [ht2, hs2]

lemma capPt2_linear_bounds (t s : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1) :
    |capPt2 t s 0| + (1 / 5 : ℝ) * |capPt2 t s 2| ≤ 1 ∧
    |capPt2 t s 1| + (1 / 5 : ℝ) * |capPt2 t s 2| ≤ 1 ∧
    (10 / 11 : ℝ) * (|capPt2 t s 0| + |capPt2 t s 1|) + (1 / 22 : ℝ) * |capPt2 t s 2| ≤ 1 := by
  have hb := capPt1_linear_bounds t s ht hs
  rcases capPt1_coords t s with ⟨h10, h11, h12⟩
  rcases capPt2_coords t s with ⟨h20, h21, h22⟩
  have e0 : capPt2 t s 0 = capPt1 t s 1 := h20.trans h11.symm
  have e1 : capPt2 t s 1 = capPt1 t s 0 := h21.trans h10.symm
  have e2 : |capPt2 t s 2| = |capPt1 t s 2| := by rw [h22, h12, abs_neg]
  rw [e0, e1, e2]
  exact ⟨hb.2.1, hb.1, by linarith [hb.2.2]⟩

lemma B8_linear_bounds (k : Fin 8) :
    |B8 k 0| + (1 / 5 : ℝ) * |B8 k 2| ≤ 1 ∧
    |B8 k 1| + (1 / 5 : ℝ) * |B8 k 2| ≤ 1 ∧
    (10 / 11 : ℝ) * (|B8 k 0| + |B8 k 1|) + (1 / 22 : ℝ) * |B8 k 2| ≤ 1 := by
  fin_cases k <;> simp [B8] <;> norm_num

/-- Convexity of linear half-space `∑ k, w k * x k ≤ C`. -/
lemma convex_dot_le (w : Fin 3 → ℝ) (C : ℝ) :
    Convex ℝ {x : Fin 3 → ℝ | ∑ k : Fin 3, w k * x k ≤ C} := by
  intro x hx y hy a b ha hb hab
  change ∑ k : Fin 3, w k * (a * x k + b * y k) ≤ C
  have hsplit : ∑ k : Fin 3, w k * (a * x k + b * y k) =
      a * (∑ k : Fin 3, w k * x k) + b * (∑ k : Fin 3, w k * y k) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit]
  have hle : a * (∑ k : Fin 3, w k * x k) + b * (∑ k : Fin 3, w k * y k) ≤ a * C + b * C :=
    add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  linarith [show a * C + b * C = (a + b) * C by ring, show (a + b) * C = C by rw [hab, one_mul]]

/-- Transfer of the 3 absolute-value linear bounds to the convex hull. -/
lemma convex_abs_linear_bounds :
    Convex ℝ {x : Fin 3 → ℝ |
      |x 0| + (1 / 5 : ℝ) * |x 2| ≤ 1 ∧
      |x 1| + (1 / 5 : ℝ) * |x 2| ≤ 1 ∧
      (10 / 11 : ℝ) * (|x 0| + |x 1|) + (1 / 22 : ℝ) * |x 2| ≤ 1} := by
  intro x hx y hy a b ha hb hab
  have htri : ∀ k : Fin 3, |a * x k + b * y k| ≤ a * |x k| + b * |y k| := fun k => by
    calc |a * x k + b * y k| ≤ |a * x k| + |b * y k| := abs_add_le _ _
      _ = a * |x k| + b * |y k| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine ⟨?_, ?_, ?_⟩
  · change |a * x 0 + b * y 0| + (1 / 5 : ℝ) * |a * x 2 + b * y 2| ≤ 1
    have h1 : a * (|x 0| + (1 / 5 : ℝ) * |x 2|) + b * (|y 0| + (1 / 5 : ℝ) * |y 2|) ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
    linarith [htri 0, htri 2]
  · change |a * x 1 + b * y 1| + (1 / 5 : ℝ) * |a * x 2 + b * y 2| ≤ 1
    have h1 : a * (|x 1| + (1 / 5 : ℝ) * |x 2|) + b * (|y 1| + (1 / 5 : ℝ) * |y 2|) ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
    linarith [htri 1, htri 2]
  · change (10 / 11 : ℝ) * (|a * x 0 + b * y 0| + |a * x 1 + b * y 1|) + (1 / 22 : ℝ) * |a * x 2 + b * y 2| ≤ 1
    have h1 : a * ((10 / 11 : ℝ) * (|x 0| + |x 1|) + (1 / 22 : ℝ) * |x 2|) +
        b * ((10 / 11 : ℝ) * (|y 0| + |y 1|) + (1 / 22 : ℝ) * |y 2|) ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)
    linarith [htri 0, htri 1, htri 2]

/-- The 4 curve generator maps in `ℝ³` (projections of `S₁⁺, S₁⁻, S₂⁺, S₂⁻`). -/
def s1pPt (t : ℝ) : Fin 3 → ℝ := t • u1Vec + parabF t • e2Vec
def s1mPt (s : ℝ) : Fin 3 → ℝ := s • v1Vec + parabF s • e2Vec
def s2pPt (t : ℝ) : Fin 3 → ℝ := t • u2Vec - parabF t • e2Vec
def s2mPt (s : ℝ) : Fin 3 → ℝ := s • v2Vec - parabF s • e2Vec

lemma capPt1_eq_mid (t s : ℝ) : capPt1 t s = (1 / 2 : ℝ) • (s1pPt t + s1mPt s) := by
  ext k; fin_cases k <;> simp [capPt1, s1pPt, s1mPt, u1Vec, v1Vec, e2Vec, parabF] <;> ring

lemma capPt2_eq_mid (t s : ℝ) : capPt2 t s = (1 / 2 : ℝ) • (s2pPt t + s2mPt s) := by
  ext k; fin_cases k <;> simp [capPt2, s2pPt, s2mPt, u2Vec, v2Vec, e2Vec, parabF] <;> ring

/-- Cross-midpoint `m₁₂(t, s) = (s1pPt t + s2mPt s) / 2`. -/
def crossMid12 (t s : ℝ) : Fin 3 → ℝ := (1 / 2 : ℝ) • (s1pPt t + s2mPt s)

/-- Cross-midpoint `m₂₁(t, s) = (s2pPt t + s1mPt s) / 2`. -/
def crossMid21 (t s : ℝ) : Fin 3 → ℝ := (1 / 2 : ℝ) • (s2pPt t + s1mPt s)

lemma crossMid12_coords (t s : ℝ) :
    crossMid12 t s 0 = (t + s) / 2 ∧
    crossMid12 t s 1 = (t - s) / 10 ∧
    crossMid12 t s 2 = (s ^ 2 - t ^ 2) / 40 := by
  simp only [crossMid12, s1pPt, s2mPt, u1Vec, v2Vec, e2Vec, parabF, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by ring, by ring, by ring⟩

lemma crossMid21_coords (t s : ℝ) :
    crossMid21 t s 0 = (t - s) / 10 ∧
    crossMid21 t s 1 = (t + s) / 2 ∧
    crossMid21 t s 2 = (t ^ 2 - s ^ 2) / 40 := by
  simp only [crossMid21, s2pPt, s1mPt, u2Vec, v1Vec, e2Vec, parabF, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by ring, by ring, by ring⟩

/-- Equatorial octagon `conv(B8)` contains every `(y₀, y₁, 0)` with `|y₀| ≤ 1, |y₁| ≤ 1, |y₀|+|y₁| ≤ 11/10`. -/
lemma mem_convexHull_B8_of_bounds (y0 y1 : ℝ) (h0 : |y0| ≤ 1) (h1 : |y1| ≤ 1)
    (hsum : |y0| + |y1| ≤ 11 / 10) :
    (![y0, y1, 0] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range B8) := by
  have hoct : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 → a + b ≤ 11 / 10 →
      (![a, b, 0] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range B8) := by
    intro a b hb0 hba ha1 hab
    have hB0 : B8 0 ∈ convexHull ℝ (Set.range B8) := subset_convexHull ℝ _ ⟨0, rfl⟩
    have hB1 : B8 1 ∈ convexHull ℝ (Set.range B8) := subset_convexHull ℝ _ ⟨1, rfl⟩
    have hB3 : B8 3 ∈ convexHull ℝ (Set.range B8) := subset_convexHull ℝ _ ⟨3, rfl⟩
    have hB4 : B8 4 ∈ convexHull ℝ (Set.range B8) := subset_convexHull ℝ _ ⟨4, rfl⟩
    have hzero : (![0, 0, 0] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range B8) := by
      have heq : (![0, 0, 0] : Fin 3 → ℝ) = (1 / 2 : ℝ) • B8 0 + (1 / 2 : ℝ) • B8 3 := by
        ext k; fin_cases k <;> simp [B8] <;> norm_num
      rw [heq]
      exact (convex_convexHull ℝ _) hB0 hB3 (by norm_num) (by norm_num) (by norm_num)
    by_cases hcase : 10 * b ≤ a
    · by_cases ha0 : a = 0
      · subst ha0; have hb' : b = 0 := by linarith
        subst hb'; exact hzero
      · have hapos : 0 < a := lt_of_le_of_ne (by linarith) (Ne.symm ha0)
        let α : ℝ := (1 + 10 * b / a) / 2
        let β : ℝ := (1 - 10 * b / a) / 2
        have hα : 0 ≤ α := by
          have : 0 ≤ 10 * b / a := div_nonneg (by linarith) (le_of_lt hapos)
          dsimp [α]; linarith
        have hβ : 0 ≤ β := by
          have : 10 * b / a ≤ 1 := (div_le_one hapos).mpr hcase
          dsimp [β]; linarith
        have hmid : (![1, b / a, 0] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range B8) := by
          have heq : (![1, b / a, 0] : Fin 3 → ℝ) = α • B8 0 + β • B8 1 := by
            ext k; fin_cases k <;> simp [B8, α, β] <;> ring
          rw [heq]
          exact (convex_convexHull ℝ _) hB0 hB1 hα hβ (by dsimp [α, β]; ring)
        have heq' : (![a, b, 0] : Fin 3 → ℝ) = a • ![1, b / a, 0] + (1 - a) • ![0, 0, 0] := by
          ext k; fin_cases k <;> simp [mul_div_cancel₀ _ ha0]
        rw [heq']
        exact (convex_convexHull ℝ _) hmid hzero (le_of_lt hapos) (by linarith) (by ring)
    · push Not at hcase
      have hpos : 0 < a + b := by linarith
      let s : ℝ := (10 / 11 : ℝ) * (a + b)
      have hspos : 0 < s := by dsimp [s]; positivity
      have hsle : s ≤ 1 := by dsimp [s]; linarith
      let α : ℝ := (10 * a - b) / (9 * (a + b))
      let β : ℝ := (10 * b - a) / (9 * (a + b))
      have hα : 0 ≤ α := div_nonneg (by linarith) (by linarith)
      have hβ : 0 ≤ β := div_nonneg (by linarith) (by linarith)
      have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [ne_of_gt hpos]; ring
      have hq : α • B8 0 + β • B8 4 ∈ convexHull ℝ (Set.range B8) :=
        (convex_convexHull ℝ _) hB0 hB4 hα hβ hαβ
      have heq : (![a, b, 0] : Fin 3 → ℝ) = s • (α • B8 0 + β • B8 4) + (1 - s) • ![0, 0, 0] := by
        ext k; fin_cases k <;> simp [B8, s, α, β] <;> field_simp [ne_of_gt hpos] <;> ring
      rw [heq]
      exact (convex_convexHull ℝ _) hq hzero (le_of_lt hspos) (by linarith) (by ring)
  -- Transport from the first octant using linear symmetries preserving `Set.range B8`
  have hmap_closed : ∀ (L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      (∀ k : Fin 8, ∃ k' : Fin 8, L (B8 k) = B8 k') →
      ∀ x ∈ convexHull ℝ (Set.range B8), L x ∈ convexHull ℝ (Set.range B8) := by
    intro L hL x hx
    have hmem : L x ∈ L '' convexHull ℝ (Set.range B8) := ⟨x, hx, rfl⟩
    rw [LinearMap.image_convexHull] at hmem
    refine convexHull_mono ?_ hmem
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨k', hk'⟩ := hL k
    exact ⟨k', hk'.symm⟩
  let neg0 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => ![-v 0, v 1, v 2]
      map_add' := fun u v => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun c v => by ext k; fin_cases k <;> simp }
  let neg1 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => ![v 0, -v 1, v 2]
      map_add' := fun u v => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun c v => by ext k; fin_cases k <;> simp }
  let swap01 : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => ![v 1, v 0, v 2]
      map_add' := fun u v => by ext k; fin_cases k <;> simp
      map_smul' := fun c v => by ext k; fin_cases k <;> simp }
  have hneg0 : ∀ k : Fin 8, ∃ k' : Fin 8, neg0 (B8 k) = B8 k' := by
    intro k; fin_cases k
    · exact ⟨2, by ext j; fin_cases j <;> simp [neg0, B8]⟩
    · exact ⟨3, by ext j; fin_cases j <;> simp [neg0, B8]⟩
    · exact ⟨0, by ext j; fin_cases j <;> simp [neg0, B8]⟩
    · exact ⟨1, by ext j; fin_cases j <;> simp [neg0, B8]⟩
    · exact ⟨6, by ext j; fin_cases j <;> simp [neg0, B8] <;> norm_num⟩
    · exact ⟨7, by ext j; fin_cases j <;> simp [neg0, B8] <;> norm_num⟩
    · exact ⟨4, by ext j; fin_cases j <;> simp [neg0, B8] <;> norm_num⟩
    · exact ⟨5, by ext j; fin_cases j <;> simp [neg0, B8] <;> norm_num⟩
  have hneg1 : ∀ k : Fin 8, ∃ k' : Fin 8, neg1 (B8 k) = B8 k' := by
    intro k; fin_cases k
    · exact ⟨1, by ext j; fin_cases j <;> simp [neg1, B8] <;> norm_num⟩
    · exact ⟨0, by ext j; fin_cases j <;> simp [neg1, B8] <;> norm_num⟩
    · exact ⟨3, by ext j; fin_cases j <;> simp [neg1, B8] <;> norm_num⟩
    · exact ⟨2, by ext j; fin_cases j <;> simp [neg1, B8] <;> norm_num⟩
    · exact ⟨5, by ext j; fin_cases j <;> simp [neg1, B8]⟩
    · exact ⟨4, by ext j; fin_cases j <;> simp [neg1, B8]⟩
    · exact ⟨7, by ext j; fin_cases j <;> simp [neg1, B8]⟩
    · exact ⟨6, by ext j; fin_cases j <;> simp [neg1, B8]⟩
  have hswap : ∀ k : Fin 8, ∃ k' : Fin 8, swap01 (B8 k) = B8 k' := by
    intro k; fin_cases k
    · exact ⟨4, by ext j; fin_cases j <;> simp [swap01, B8]⟩
    · exact ⟨6, by ext j; fin_cases j <;> simp [swap01, B8]⟩
    · exact ⟨5, by ext j; fin_cases j <;> simp [swap01, B8]⟩
    · exact ⟨7, by ext j; fin_cases j <;> simp [swap01, B8]⟩
    · exact ⟨0, by ext j; fin_cases j <;> simp [swap01, B8]⟩
    · exact ⟨2, by ext j; fin_cases j <;> simp [swap01, B8]⟩
    · exact ⟨1, by ext j; fin_cases j <;> simp [swap01, B8]⟩
    · exact ⟨3, by ext j; fin_cases j <;> simp [swap01, B8]⟩
  have habs_mem : (![|y0|, |y1|, 0] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range B8) := by
    rcases le_or_gt |y1| |y0| with hle | hlt
    · exact hoct |y0| |y1| (abs_nonneg _) hle h0 hsum
    · have hbase := hoct |y1| |y0| (abs_nonneg _) (le_of_lt hlt) h1 (by linarith)
      have hsw := hmap_closed swap01 hswap _ hbase
      convert hsw using 1; ext j; fin_cases j <;> simp [swap01]
  have hy0_mem : (![y0, |y1|, 0] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range B8) := by
    rcases le_or_gt 0 y0 with hy0 | hy0
    · simpa [abs_of_nonneg hy0] using habs_mem
    · have htr := hmap_closed neg0 hneg0 _ habs_mem
      convert htr using 1; ext j; fin_cases j <;> simp [neg0, abs_of_neg hy0]
  rcases le_or_gt 0 y1 with hy1 | hy1
  · simpa [abs_of_nonneg hy1] using hy0_mem
  · have htr := hmap_closed neg1 hneg1 _ hy0_mem
    convert htr using 1; ext j; fin_cases j <;> simp [neg1, abs_of_neg hy1]

/-- Exact 3-inequality bipyramid containment in `conv(S)` whenever `B8 ⊆ conv(S)` and `(0,0,±2) ∈ conv(S)`. -/
lemma bipyramid_mem_convexHull (S : Set (Fin 3 → ℝ))
    (hB : ∀ k : Fin 8, B8 k ∈ convexHull ℝ S)
    (hpz : (![0, 0, 2] : Fin 3 → ℝ) ∈ convexHull ℝ S)
    (hmz : (![0, 0, -2] : Fin 3 → ℝ) ∈ convexHull ℝ S)
    (x : Fin 3 → ℝ)
    (hx0 : |x 0| + (1 / 2 : ℝ) * |x 2| ≤ 1)
    (hx1 : |x 1| + (1 / 2 : ℝ) * |x 2| ≤ 1)
    (hx01 : |x 0| + |x 1| + (11 / 20 : ℝ) * |x 2| ≤ 11 / 10) :
    x ∈ convexHull ℝ S := by
  let lam : ℝ := |x 2| / 2
  have hlam0 : 0 ≤ lam := div_nonneg (abs_nonneg _) (by norm_num)
  have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith [abs_nonneg (x 0)]
  let pz : Fin 3 → ℝ := if 0 ≤ x 2 then ![0, 0, 2] else ![0, 0, -2]
  have hpz_mem : pz ∈ convexHull ℝ S := by dsimp [pz]; split_ifs <;> assumption
  have hlam_z : lam * pz 2 = x 2 := by
    dsimp [lam, pz]; split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h; simp [abs_of_neg h]
  by_cases h1 : lam = 1
  · have h2 : |x 2| = 2 := by dsimp [lam] at h1; linarith
    have hx00 : x 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0)])
    have hx10 : x 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 1)])
    have hxeq : x = pz := by
      ext k; fin_cases k
      · change x 0 = pz 0; simp [pz, hx00]; split_ifs <;> simp
      · change x 1 = pz 1; simp [pz, hx10]; split_ifs <;> simp
      · change x 2 = pz 2; rw [← hlam_z, h1, one_mul]
    exact hxeq ▸ hpz_mem
  · have hrem : 0 < 1 - lam := sub_pos.mpr (lt_of_le_of_ne hlam1 h1)
    let y0 : ℝ := x 0 / (1 - lam)
    let y1 : ℝ := x 1 / (1 - lam)
    have hy0 : |y0| ≤ 1 := by
      dsimp [y0]; rw [abs_div, abs_of_pos hrem, div_le_one hrem]; dsimp [lam]; linarith
    have hy1 : |y1| ≤ 1 := by
      dsimp [y1]; rw [abs_div, abs_of_pos hrem, div_le_one hrem]; dsimp [lam]; linarith
    have hy01 : |y0| + |y1| ≤ 11 / 10 := by
      dsimp [y0, y1]
      rw [abs_div, abs_div, abs_of_pos hrem, ← add_div, div_le_iff₀ hrem]
      dsimp [lam]; linarith
    have hy_B8 : (![y0, y1, 0] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range B8) :=
      mem_convexHull_B8_of_bounds y0 y1 hy0 hy1 hy01
    have hy_S : (![y0, y1, 0] : Fin 3 → ℝ) ∈ convexHull ℝ S := by
      have hsub : convexHull ℝ (Set.range B8) ⊆ convexHull ℝ S :=
        convexHull_min (by rintro _ ⟨k, rfl⟩; exact hB k) (convex_convexHull ℝ S)
      exact hsub hy_B8
    have hxeq : x = (1 - lam) • ![y0, y1, 0] + lam • pz := by
      ext k; fin_cases k
      · simp [y0, pz]; split_ifs <;> simp [mul_div_cancel₀ _ (ne_of_gt hrem)]
      · simp [y1, pz]; split_ifs <;> simp [mul_div_cancel₀ _ (ne_of_gt hrem)]
      · simp [hlam_z]
    rw [hxeq]
    exact (convex_convexHull ℝ S) hy_S hpz_mem (le_of_lt hrem) hlam0 (by ring)

lemma crossMid12_bipyramid_bounds (t s : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1) :
    |crossMid12 t s 0| + (1 / 2 : ℝ) * |crossMid12 t s 2| ≤ 1 ∧
    |crossMid12 t s 1| + (1 / 2 : ℝ) * |crossMid12 t s 2| ≤ 1 ∧
    |crossMid12 t s 0| + |crossMid12 t s 1| + (11 / 20 : ℝ) * |crossMid12 t s 2| ≤ 11 / 10 := by
  rcases crossMid12_coords t s with ⟨h0, h1, h2⟩
  rw [h0, h1, h2]
  let u : ℝ := |t + s| / 2
  let v : ℝ := |t - s| / 2
  have hu0 : 0 ≤ u := div_nonneg (abs_nonneg _) (by norm_num)
  have hv0 : 0 ≤ v := div_nonneg (abs_nonneg _) (by norm_num)
  have huv : u + v ≤ 1 := by
    dsimp [u, v]
    have hmax : |t + s| + |t - s| ≤ 2 := by
      rcases le_or_gt 0 (t + s) with h1 | h1 <;> rcases le_or_gt 0 (t - s) with h2 | h2
      · rw [abs_of_nonneg h1, abs_of_nonneg h2]; linarith
      · rw [abs_of_nonneg h1, abs_of_neg h2]; linarith
      · rw [abs_of_neg h1, abs_of_nonneg h2]; linarith
      · rw [abs_of_neg h1, abs_of_neg h2]; linarith
    linarith
  have e0 : |(t + s) / 2| = u := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have e1 : |(t - s) / 10| = v / 5 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]; dsimp [v]; ring
  have e2 : |(s ^ 2 - t ^ 2) / 40| = u * v / 10 := by
    have hf : s ^ 2 - t ^ 2 = -(t + s) * (t - s) := by ring
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 40), hf, abs_mul, abs_neg]
    dsimp [u, v]; ring
  rw [e0, e1, e2]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma crossMid21_bipyramid_bounds (t s : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1) :
    |crossMid21 t s 0| + (1 / 2 : ℝ) * |crossMid21 t s 2| ≤ 1 ∧
    |crossMid21 t s 1| + (1 / 2 : ℝ) * |crossMid21 t s 2| ≤ 1 ∧
    |crossMid21 t s 0| + |crossMid21 t s 1| + (11 / 20 : ℝ) * |crossMid21 t s 2| ≤ 11 / 10 := by
  have hb := crossMid12_bipyramid_bounds t s ht hs
  rcases crossMid12_coords t s with ⟨h10, h11, h12⟩
  rcases crossMid21_coords t s with ⟨h20, h21, h22⟩
  have e0 : crossMid21 t s 0 = crossMid12 t s 1 := h20.trans h11.symm
  have e1 : crossMid21 t s 1 = crossMid12 t s 0 := h21.trans h10.symm
  have e2 : |crossMid21 t s 2| = |crossMid12 t s 2| := by
    rw [h22, h12, show (t ^ 2 - s ^ 2) / 40 = -((s ^ 2 - t ^ 2) / 40) by ring, abs_neg]
  rw [e0, e1, e2]
  exact ⟨hb.2.1, hb.1, by linarith [hb.2.2]⟩

/-- Canonical `ε = 1/1000`-clustered Sidon grid `aprileT N hN`, `aprileS N hN` extracted from
    `exists_eps_clustered_sidon_pair`. -/
def aprileT (N : ℕ) (hN : 2 ≤ N) : Fin N → ℝ :=
  (exists_eps_clustered_sidon_pair N hN (1 / 1000) (by norm_num) (by norm_num)).choose

def aprileS (N : ℕ) (hN : 2 ≤ N) : Fin N → ℝ :=
  (exists_eps_clustered_sidon_pair N hN (1 / 1000) (by norm_num) (by norm_num)).choose_spec.choose

lemma aprileTS_spec (N : ℕ) (hN : 2 ≤ N) :
    Function.Injective (aprileT N hN) ∧ Function.Injective (aprileS N hN) ∧
    aprileT N hN ⟨0, by omega⟩ = -1 ∧ aprileT N hN ⟨1, by omega⟩ = 1 ∧
    aprileS N hN ⟨0, by omega⟩ = -1 ∧ aprileS N hN ⟨1, by omega⟩ = 1 ∧
    (∀ i, -1 ≤ aprileT N hN i ∧ aprileT N hN i ≤ 1) ∧
    (∀ j, -1 ≤ aprileS N hN j ∧ aprileS N hN j ≤ 1) ∧
    N / 4 ≤ (Finset.univ.filter (fun i : Fin N => aprileT N hN i ≤ -1 + 1 / 1000)).card ∧
    N / 4 ≤ (Finset.univ.filter (fun i : Fin N => 1 - 1 / 1000 ≤ aprileT N hN i)).card ∧
    N / 4 ≤ (Finset.univ.filter (fun j : Fin N => aprileS N hN j ≤ -1 + 1 / 1000)).card ∧
    N / 4 ≤ (Finset.univ.filter (fun j : Fin N => 1 - 1 / 1000 ≤ aprileS N hN j)).card ∧
    IsSidonSet (Finset.univ.image (aprileT N hN)) ∧
    IsSidonSet (Finset.univ.image (aprileS N hN)) ∧
    (∀ (i0 j0 i1 j1 i2 j2 i3 j3 : Fin N),
      (i0, j0) ≠ (i1, j1) → (i0, j0) ≠ (i2, j2) → (i0, j0) ≠ (i3, j3) →
      (i1, j1) ≠ (i2, j2) → (i1, j1) ≠ (i3, j3) → (i2, j2) ≠ (i3, j3) →
      (det4 (capPt1 (aprileT N hN i0) (aprileS N hN j0))
            (capPt1 (aprileT N hN i1) (aprileS N hN j1))
            (capPt1 (aprileT N hN i2) (aprileS N hN j2))
            (capPt1 (aprileT N hN i3) (aprileS N hN j3)) = 0 ∨
       det4 (capPt2 (aprileT N hN i0) (aprileS N hN j0))
            (capPt2 (aprileT N hN i1) (aprileS N hN j1))
            (capPt2 (aprileT N hN i2) (aprileS N hN j2))
            (capPt2 (aprileT N hN i3) (aprileS N hN j3)) = 0) →
      (i0 = i1 ∧ i0 = i2 ∧ i0 = i3) ∨
      (j0 = j1 ∧ j0 = j2 ∧ j0 = j3) ∨
      (({i0, i1, i2, i3} : Finset (Fin N)).card = 2 ∧
       ({j0, j1, j2, j3} : Finset (Fin N)).card = 2)) :=
  (exists_eps_clustered_sidon_pair N hN (1 / 1000) (by norm_num) (by norm_num)).choose_spec.choose_spec

/-- Canonical equivalence indexing the `2 * N² + 8` polar vertices `V(P_N°) = B8 ⊔ P₁° ⊔ P₂°`. -/
def polarIdx (N : ℕ) : Fin (2 * N ^ 2 + 8) ≃ Fin 8 ⊕ ((Fin N × Fin N) ⊕ (Fin N × Fin N)) :=
  (finCongr (by ring : 2 * N ^ 2 + 8 = 8 + (N * N + N * N))).trans
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _)
        (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm))))

/-- The `2 * N² + 8` facet normals (polar vertices `V(P_N°)`) of `aprilePolytope N`. -/
def aprilePolarRows (N : ℕ) (hN : 2 ≤ N) : Fin (2 * N ^ 2 + 8) → Fin 3 → ℝ :=
  fun r =>
    match polarIdx N r with
    | Sum.inl k => B8 k
    | Sum.inr (Sum.inl (i, j)) => capPt1 (aprileT N hN i) (aprileS N hN j)
    | Sum.inr (Sum.inr (i, j)) => capPt2 (aprileT N hN i) (aprileS N hN j)

lemma aprilePolarRows_B8 (N : ℕ) (hN : 2 ≤ N) (k : Fin 8) :
    aprilePolarRows N hN ((polarIdx N).symm (Sum.inl k)) = B8 k := by
  simp [aprilePolarRows]

lemma aprilePolarRows_cap1 (N : ℕ) (hN : 2 ≤ N) (i j : Fin N) :
    aprilePolarRows N hN ((polarIdx N).symm (Sum.inr (Sum.inl (i, j)))) =
      capPt1 (aprileT N hN i) (aprileS N hN j) := by
  simp [aprilePolarRows]

lemma aprilePolarRows_cap2 (N : ℕ) (hN : 2 ≤ N) (i j : Fin N) :
    aprilePolarRows N hN ((polarIdx N).symm (Sum.inr (Sum.inr (i, j)))) =
      capPt2 (aprileT N hN i) (aprileS N hN j) := by
  simp [aprilePolarRows]

lemma capPt1_injective_coords {t1 s1 t2 s2 : ℝ} (h : capPt1 t1 s1 = capPt1 t2 s2) :
    t1 = t2 ∧ s1 = s2 := by
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  rcases capPt1_coords t1 s1 with ⟨a0, a1, _⟩
  rcases capPt1_coords t2 s2 with ⟨b0, b1, _⟩
  rw [a0, b0] at h0; rw [a1, b1] at h1
  exact ⟨by linarith, by linarith⟩

lemma capPt2_injective_coords {t1 s1 t2 s2 : ℝ} (h : capPt2 t1 s1 = capPt2 t2 s2) :
    t1 = t2 ∧ s1 = s2 := by
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  rcases capPt2_coords t1 s1 with ⟨a0, a1, _⟩
  rcases capPt2_coords t2 s2 with ⟨b0, b1, _⟩
  rw [a0, b0] at h0; rw [a1, b1] at h1
  exact ⟨by linarith, by linarith⟩

lemma B8_injective : Function.Injective B8 := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | (
    exfalso
    have h0 := congr_fun hab 0; have h1 := congr_fun hab 1
    simp [B8] at h0 h1 <;> linarith)

lemma aprilePolarRows_injective (N : ℕ) (hN : 2 ≤ N) :
    Function.Injective (aprilePolarRows N hN) := by
  have hspec := aprileTS_spec N hN
  intro r1 r2 hr
  apply (polarIdx N).injective
  have h1 : ∀ t s, -1 ≤ t ∧ t ≤ 1 → -1 ≤ s ∧ s ≤ 1 → 2 ≤ capPt1 t s 2 := fun t s ht hs => by
    rw [(capPt1_coords t s).2.2]; nlinarith
  have h2 : ∀ t s, -1 ≤ t ∧ t ≤ 1 → -1 ≤ s ∧ s ≤ 1 → capPt2 t s 2 ≤ -2 := fun t s ht hs => by
    rw [(capPt2_coords t s).2.2]; nlinarith
  have hB2 : ∀ k : Fin 8, B8 k 2 = 0 := fun k => by fin_cases k <;> simp [B8]
  unfold aprilePolarRows at hr
  rcases e1 : polarIdx N r1 with k1 | ⟨⟨i1, j1⟩ | ⟨i1, j1⟩⟩ <;>
  rcases e2 : polarIdx N r2 with k2 | ⟨⟨i2, j2⟩ | ⟨i2, j2⟩⟩ <;>
  (rw [e1, e2] at hr; dsimp only at hr)
  · exact congr_arg Sum.inl (B8_injective hr)
  · exfalso; have hz := congr_fun hr 2; rw [hB2] at hz
    linarith [h1 _ _ (hspec.2.2.2.2.2.2.1 i2) (hspec.2.2.2.2.2.2.2.1 j2)]
  · exfalso; have hz := congr_fun hr 2; rw [hB2] at hz
    linarith [h2 _ _ (hspec.2.2.2.2.2.2.1 i2) (hspec.2.2.2.2.2.2.2.1 j2)]
  · exfalso; have hz := congr_fun hr 2; rw [hB2] at hz
    linarith [h1 _ _ (hspec.2.2.2.2.2.2.1 i1) (hspec.2.2.2.2.2.2.2.1 j1)]
  · obtain ⟨ht, hs⟩ := capPt1_injective_coords hr
    exact congr_arg (Sum.inr ∘ Sum.inl) (Prod.ext (hspec.1 ht) (hspec.2.1 hs))
  · exfalso; have hz := congr_fun hr 2
    linarith [h1 _ _ (hspec.2.2.2.2.2.2.1 i1) (hspec.2.2.2.2.2.2.2.1 j1),
              h2 _ _ (hspec.2.2.2.2.2.2.1 i2) (hspec.2.2.2.2.2.2.2.1 j2)]
  · exfalso; have hz := congr_fun hr 2; rw [hB2] at hz
    linarith [h2 _ _ (hspec.2.2.2.2.2.2.1 i1) (hspec.2.2.2.2.2.2.2.1 j1)]
  · exfalso; have hz := congr_fun hr 2
    linarith [h2 _ _ (hspec.2.2.2.2.2.2.1 i1) (hspec.2.2.2.2.2.2.2.1 j1),
              h1 _ _ (hspec.2.2.2.2.2.2.1 i2) (hspec.2.2.2.2.2.2.2.1 j2)]
  · obtain ⟨ht, hs⟩ := capPt2_injective_coords hr
    exact congr_arg (Sum.inr ∘ Sum.inr) (Prod.ext (hspec.1 ht) (hspec.2.1 hs))

/-- Every point in `conv(P_N°)` satisfies `Φ₁ ≤ 41/20`, `Φ₂ ≤ 41/20`, and all 3 `f16` linear bounds. -/
lemma mem_convexHull_polar_bounds (N : ℕ) (hN : 2 ≤ N) {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range (aprilePolarRows N hN))) :
    lensPhi1 x ≤ 41 / 20 ∧ lensPhi2 x ≤ 41 / 20 ∧
    |x 0| + (1 / 5 : ℝ) * |x 2| ≤ 1 ∧
    |x 1| + (1 / 5 : ℝ) * |x 2| ≤ 1 ∧
    (10 / 11 : ℝ) * (|x 0| + |x 1|) + (1 / 22 : ℝ) * |x 2| ≤ 1 := by
  have hspec := aprileTS_spec N hN
  have hPhi1 : x ∈ {y : Fin 3 → ℝ | lensPhi1 y ≤ 41 / 20} := by
    refine convexHull_min ?_ (convex_lensPhi1_le (41 / 20)) hx
    rintro _ ⟨r, rfl⟩
    unfold aprilePolarRows
    rcases polarIdx N r with k | ⟨⟨i, j⟩ | ⟨i, j⟩⟩ <;> dsimp only
    · change lensPhi1 (B8 k) ≤ 41 / 20; rw [lensPhi1_B8]; norm_num
    · change lensPhi1 (capPt1 (aprileT N hN i) (aprileS N hN j)) ≤ 41 / 20; rw [lensPhi1_capPt1]
    · exact le_of_lt (lensPhi1_capPt2_lt _ _ (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j))
  have hPhi2 : x ∈ {y : Fin 3 → ℝ | lensPhi2 y ≤ 41 / 20} := by
    refine convexHull_min ?_ (convex_lensPhi2_le (41 / 20)) hx
    rintro _ ⟨r, rfl⟩
    unfold aprilePolarRows
    rcases polarIdx N r with k | ⟨⟨i, j⟩ | ⟨i, j⟩⟩ <;> dsimp only
    · change lensPhi2 (B8 k) ≤ 41 / 20; rw [lensPhi2_B8]; norm_num
    · exact le_of_lt (lensPhi2_capPt1_lt _ _ (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j))
    · change lensPhi2 (capPt2 (aprileT N hN i) (aprileS N hN j)) ≤ 41 / 20; rw [lensPhi2_capPt2]
  have hlin : x ∈ {y : Fin 3 → ℝ |
      |y 0| + (1 / 5 : ℝ) * |y 2| ≤ 1 ∧
      |y 1| + (1 / 5 : ℝ) * |y 2| ≤ 1 ∧
      (10 / 11 : ℝ) * (|y 0| + |y 1|) + (1 / 22 : ℝ) * |y 2| ≤ 1} := by
    refine convexHull_min ?_ convex_abs_linear_bounds hx
    rintro _ ⟨r, rfl⟩
    unfold aprilePolarRows
    rcases polarIdx N r with k | ⟨⟨i, j⟩ | ⟨i, j⟩⟩
    · exact B8_linear_bounds k
    · exact capPt1_linear_bounds _ _ (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j)
    · exact capPt2_linear_bounds _ _ (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j)
  exact ⟨hPhi1, hPhi2, hlin⟩

/-- `(0, 0, ±2)` and all cross-midpoints `M₁₂ ∪ M₂₁` lie in `conv(P_N°)`. -/
lemma crossMid_mem_convexHull_polar (N : ℕ) (hN : 2 ≤ N) :
    (![0, 0, 2] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) ∧
    (![0, 0, -2] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) ∧
    (∀ i j : Fin N, crossMid12 (aprileT N hN i) (aprileS N hN j) ∈
      convexHull ℝ (Set.range (aprilePolarRows N hN))) ∧
    (∀ i j : Fin N, crossMid21 (aprileT N hN i) (aprileS N hN j) ∈
      convexHull ℝ (Set.range (aprilePolarRows N hN))) := by
  have hspec := aprileTS_spec N hN
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hB : ∀ k : Fin 8, B8 k ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) := fun k =>
    subset_convexHull ℝ _ ⟨(polarIdx N).symm (Sum.inl k), aprilePolarRows_B8 N hN k⟩
  have hc1_00 : capPt1 (-1) (-1) ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) := by
    have h := subset_convexHull ℝ (Set.range (aprilePolarRows N hN))
      ⟨(polarIdx N).symm (Sum.inr (Sum.inl (i0, i0))), aprilePolarRows_cap1 N hN i0 i0⟩
    simpa only [i0, hspec.2.2.1, hspec.2.2.2.2.1] using h
  have hc1_11 : capPt1 1 1 ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) := by
    have h := subset_convexHull ℝ (Set.range (aprilePolarRows N hN))
      ⟨(polarIdx N).symm (Sum.inr (Sum.inl (i1, i1))), aprilePolarRows_cap1 N hN i1 i1⟩
    simpa only [i1, hspec.2.2.2.1, hspec.2.2.2.2.2.1] using h
  have hc2_00 : capPt2 (-1) (-1) ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) := by
    have h := subset_convexHull ℝ (Set.range (aprilePolarRows N hN))
      ⟨(polarIdx N).symm (Sum.inr (Sum.inr (i0, i0))), aprilePolarRows_cap2 N hN i0 i0⟩
    simpa only [i0, hspec.2.2.1, hspec.2.2.2.2.1] using h
  have hc2_11 : capPt2 1 1 ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) := by
    have h := subset_convexHull ℝ (Set.range (aprilePolarRows N hN))
      ⟨(polarIdx N).symm (Sum.inr (Sum.inr (i1, i1))), aprilePolarRows_cap2 N hN i1 i1⟩
    simpa only [i1, hspec.2.2.2.1, hspec.2.2.2.2.2.1] using h
  have hpz : (![0, 0, 2] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) := by
    have heq : (![0, 0, 2] : Fin 3 → ℝ) = (1 / 2 : ℝ) • capPt1 (-1) (-1) + (1 / 2 : ℝ) • capPt1 1 1 := by
      ext k; fin_cases k <;> simp [capPt1, u1Vec, v1Vec, e2Vec, parabF] <;> norm_num
    rw [heq]
    exact (convex_convexHull ℝ _) hc1_00 hc1_11 (by norm_num) (by norm_num) (by norm_num)
  have hmz : (![0, 0, -2] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) := by
    have heq : (![0, 0, -2] : Fin 3 → ℝ) = (1 / 2 : ℝ) • capPt2 (-1) (-1) + (1 / 2 : ℝ) • capPt2 1 1 := by
      ext k; fin_cases k <;> simp [capPt2, u2Vec, v2Vec, e2Vec, parabF] <;> norm_num
    rw [heq]
    exact (convex_convexHull ℝ _) hc2_00 hc2_11 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hpz, hmz, fun i j => ?_, fun i j => ?_⟩
  · have hb := crossMid12_bipyramid_bounds (aprileT N hN i) (aprileS N hN j)
      (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j)
    exact bipyramid_mem_convexHull _ hB hpz hmz _ hb.1 hb.2.1 hb.2.2
  · have hb := crossMid21_bipyramid_bounds (aprileT N hN i) (aprileS N hN j)
      (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j)
    exact bipyramid_mem_convexHull _ hB hpz hmz _ hb.1 hb.2.1 hb.2.2

/-- Supporting normal vectors `D₄` images of `(42/11, 20/11, 0)` for the 8 octagon vertices `B8`. -/
def wB8 : Fin 8 → Fin 3 → ℝ :=
  ![ ![42/11, 20/11, 0], ![42/11, -20/11, 0], ![-42/11, 20/11, 0], ![-42/11, -20/11, 0],
     ![20/11, 42/11, 0], ![20/11, -42/11, 0], ![-20/11, 42/11, 0], ![-20/11, -42/11, 0] ]

lemma wB8_dot_self (k0 : Fin 8) : ∑ k : Fin 3, wB8 k0 k * B8 k0 k = 4 := by
  fin_cases k0 <;> (simp [Fin.sum_univ_three, wB8, B8]; norm_num)

lemma wB8_dot_other_lt (k0 k1 : Fin 8) (hne : k1 ≠ k0) :
    ∑ k : Fin 3, wB8 k0 k * B8 k1 k < 4 := by
  fin_cases k0 <;> fin_cases k1 <;> first | exact absurd rfl hne | (
    simp [Fin.sum_univ_three, wB8, B8]; norm_num)

lemma wB8_dot_capPt1_lt (k0 : Fin 8) (t s : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1) :
    ∑ k : Fin 3, wB8 k0 k * capPt1 t s k < 4 := by
  rcases capPt1_coords t s with ⟨c0, c1, c2⟩
  have ht1 : -1 ≤ t := ht.1; have ht2 : t ≤ 1 := ht.2
  have hs1 : -1 ≤ s := hs.1; have hs2 : s ≤ 1 := hs.2
  fin_cases k0 <;> (simp [Fin.sum_univ_three, wB8, c0, c1, c2]; linarith)

lemma wB8_dot_capPt2_lt (k0 : Fin 8) (t s : ℝ) (ht : -1 ≤ t ∧ t ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1) :
    ∑ k : Fin 3, wB8 k0 k * capPt2 t s k < 4 := by
  rcases capPt2_coords t s with ⟨c0, c1, c2⟩
  have ht1 : -1 ≤ t := ht.1; have ht2 : t ≤ 1 := ht.2
  have hs1 : -1 ≤ s := hs.1; have hs2 : s ≤ 1 := hs.2
  fin_cases k0 <;> (simp [Fin.sum_univ_three, wB8, c0, c1, c2]; linarith)

/-- Strict supporting hyperplanes for ALL `2 * N² + 8` vertices of `P_N°` (`∀ N ≥ 2`). -/
theorem aprilePolarRows_strict_support :
    ∀ (N : ℕ) (hN : 2 ≤ N) (r : Fin (2 * N ^ 2 + 8)),
      ∃ w : Fin 3 → ℝ,
        ∀ q ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)),
          q ≠ aprilePolarRows N hN r →
          ∑ k : Fin 3, w k * q k < ∑ k : Fin 3, w k * aprilePolarRows N hN r k := by
  intro N hN r
  have hspec := aprileTS_spec N hN
  set p := aprilePolarRows N hN r
  have hp_def : p = aprilePolarRows N hN r := rfl
  rcases hr : polarIdx N r with k0 | ⟨⟨i0, j0⟩ | ⟨i0, j0⟩⟩
  · -- Octagon vertex `B8 k0`: D₄ image of `w_B = (42/11, 20/11, 0)`
    refine ⟨wB8 k0, fun q hq hqne => ?_⟩
    have hpB : p = B8 k0 := by dsimp [p, aprilePolarRows]; rw [hr]
    rw [hpB] at hqne ⊢
    rw [wB8_dot_self k0]
    have hother_lt : ∀ r' : Fin (2 * N ^ 2 + 8), r' ≠ r →
        ∑ k : Fin 3, wB8 k0 k * aprilePolarRows N hN r' k < 4 := by
      intro r' hr'
      unfold aprilePolarRows
      rcases hr'eq : polarIdx N r' with k1 | ⟨⟨i1, j1⟩ | ⟨i1, j1⟩⟩ <;> dsimp only
      · exact wB8_dot_other_lt k0 k1 (fun h => hr' ((polarIdx N).injective (by rw [hr'eq, hr, h])))
      · exact wB8_dot_capPt1_lt k0 _ _ (hspec.2.2.2.2.2.2.1 i1) (hspec.2.2.2.2.2.2.2.1 j1)
      · exact wB8_dot_capPt2_lt k0 _ _ (hspec.2.2.2.2.2.2.1 i1) (hspec.2.2.2.2.2.2.2.1 j1)
    rw [convexHull_range_eq_exists_affineCombination] at hq
    rcases hq with ⟨s, c, hc0, hc1, rfl⟩
    rw [Finset.affineCombination_eq_linear_combination s _ c hc1] at hqne ⊢
    have hex_ne : ∃ r' ∈ s, r' ≠ r ∧ 0 < c r' := by
      by_contra hall; push Not at hall
      have hcr : c r = 1 := by
        rw [← hc1, Finset.sum_eq_single r]
        · intro r' hr' hne; exact le_antisymm (hall r' hr' hne) (hc0 r' hr')
        · intro hr_nmem
          have h0 : ∑ r' ∈ s, c r' = 0 := Finset.sum_eq_zero fun r' hr' =>
            le_antisymm (hall r' hr' (fun h => hr_nmem (h ▸ hr'))) (hc0 r' hr')
          linarith
      apply hqne; rw [← hpB]; ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [hcr, one_mul]
      · intro r' hr' hne; rw [le_antisymm (hall r' hr' hne) (hc0 r' hr'), zero_mul]
      · intro hr_nmem
        have h0 : ∑ r' ∈ s, c r' = 0 := Finset.sum_eq_zero fun r' hr' =>
          le_antisymm (hall r' hr' (fun h => hr_nmem (h ▸ hr'))) (hc0 r' hr')
        linarith
    have hdot : ∑ k : Fin 3, wB8 k0 k * (∑ r' ∈ s, c r' • aprilePolarRows N hN r') k =
        ∑ r' ∈ s, c r' * (∑ k : Fin 3, wB8 k0 k * aprilePolarRows N hN r' k) := by
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hdot]
    have hlt_sum : ∑ r' ∈ s, c r' * (∑ k : Fin 3, wB8 k0 k * aprilePolarRows N hN r' k) <
        ∑ r' ∈ s, c r' * 4 := by
      refine Finset.sum_lt_sum (fun r' hr' => ?_) ?_
      · by_cases heq : r' = r
        · subst heq; rw [← hp_def, hpB, wB8_dot_self k0]
        · exact mul_le_mul_of_nonneg_left (le_of_lt (hother_lt r' heq)) (hc0 r' hr')
      · obtain ⟨r', hr', hne, hcpos⟩ := hex_ne
        exact ⟨r', hr', mul_lt_mul_of_pos_left (hother_lt r' hne) hcpos⟩
    rw [← Finset.sum_mul, hc1, one_mul] at hlt_sum
    exact hlt_sum
  · -- Upper cap vertex `capPt1`: gradient `w = ((5/26) p₀, (5/26) p₁, 1)` of `lensPhi1`
    refine ⟨![(5 / 26 : ℝ) * p 0, (5 / 26 : ℝ) * p 1, 1], fun q hq hqne => ?_⟩
    have hp1 : lensPhi1 p = 41 / 20 := by
      dsimp [p, aprilePolarRows]; rw [hr]; exact lensPhi1_capPt1 _ _
    have hq1 : lensPhi1 q ≤ 41 / 20 := (mem_convexHull_polar_bounds N hN hq).1
    have hsub := lensPhi1_sub_eq q p
    have hdot_diff :
        (∑ k : Fin 3, (![(5 / 26 : ℝ) * p 0, (5 / 26 : ℝ) * p 1, 1] : Fin 3 → ℝ) k * q k) -
        (∑ k : Fin 3, (![(5 / 26 : ℝ) * p 0, (5 / 26 : ℝ) * p 1, 1] : Fin 3 → ℝ) k * p k) =
        (lensPhi1 q - lensPhi1 p) - (5 / 52 : ℝ) * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    by_cases hxy : q 0 = p 0 ∧ q 1 = p 1
    · have hz_ne : q 2 ≠ p 2 := fun hz => hqne (by ext k; fin_cases k; exact hxy.1; exact hxy.2; exact hz)
      have hz_lt : q 2 < p 2 := by
        have hle : q 2 ≤ p 2 := by unfold lensPhi1 at hq1 hp1; rw [hxy.1, hxy.2] at hq1; linarith
        exact lt_of_le_of_ne hle hz_ne
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hxy.1, hxy.2]
      linarith
    · have hsq_pos : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
        by_contra hle; push Not at hle
        exact hxy ⟨by nlinarith, by nlinarith⟩
      linarith
  · -- Lower cap vertex `capPt2`: gradient `w = ((5/26) p₀, (5/26) p₁, -1)` of `lensPhi2`
    refine ⟨![(5 / 26 : ℝ) * p 0, (5 / 26 : ℝ) * p 1, -1], fun q hq hqne => ?_⟩
    have hp2 : lensPhi2 p = 41 / 20 := by
      dsimp [p, aprilePolarRows]; rw [hr]; exact lensPhi2_capPt2 _ _
    have hq2 : lensPhi2 q ≤ 41 / 20 := (mem_convexHull_polar_bounds N hN hq).2.1
    have hsub := lensPhi2_sub_eq q p
    have hdot_diff :
        (∑ k : Fin 3, (![(5 / 26 : ℝ) * p 0, (5 / 26 : ℝ) * p 1, -1] : Fin 3 → ℝ) k * q k) -
        (∑ k : Fin 3, (![(5 / 26 : ℝ) * p 0, (5 / 26 : ℝ) * p 1, -1] : Fin 3 → ℝ) k * p k) =
        (lensPhi2 q - lensPhi2 p) - (5 / 52 : ℝ) * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    by_cases hxy : q 0 = p 0 ∧ q 1 = p 1
    · have hz_ne : q 2 ≠ p 2 := fun hz => hqne (by ext k; fin_cases k; exact hxy.1; exact hxy.2; exact hz)
      have hz_gt : p 2 < q 2 := by
        have hle : p 2 ≤ q 2 := by unfold lensPhi2 at hq2 hp2; rw [hxy.1, hxy.2] at hq2; linarith
        exact lt_of_le_of_ne hle hz_ne.symm
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hxy.1, hxy.2]
      linarith
    · have hsq_pos : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
        by_contra hle; push Not at hle
        exact hxy ⟨by nlinarith, by nlinarith⟩
      linarith

/-- Consequence of strict supporting hyperplanes: if a vertex `p_r ∈ V(P_N°)` is a convex
    combination of points in `conv(P_N°)`, every point with strictly positive weight equals `p_r`. -/
lemma aprilePolarRows_extreme_comb (N : ℕ) (hN : 2 ≤ N) (r : Fin (2 * N ^ 2 + 8))
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (q : ι → Fin 3 → ℝ)
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∑ i ∈ s, c i = 1)
    (hq : ∀ i ∈ s, q i ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)))
    (heq : ∑ i ∈ s, c i • q i = aprilePolarRows N hN r) :
    ∀ i ∈ s, 0 < c i → q i = aprilePolarRows N hN r := by
  obtain ⟨w, hw⟩ := aprilePolarRows_strict_support N hN r
  intro i hi hci
  by_contra hne
  have hlt : ∑ j ∈ s, c j * (∑ k : Fin 3, w k * q j k) <
      ∑ j ∈ s, c j * (∑ k : Fin 3, w k * aprilePolarRows N hN r k) := by
    refine Finset.sum_lt_sum (fun j hj => ?_) ⟨i, hi, mul_lt_mul_of_pos_left (hw (q i) (hq i hi) hne) hci⟩
    by_cases hjeq : q j = aprilePolarRows N hN r
    · rw [hjeq]
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hw (q j) (hq j hj) hjeq)) (hc0 j hj)
  have hlhs : ∑ j ∈ s, c j * (∑ k : Fin 3, w k * q j k) =
      ∑ k : Fin 3, w k * aprilePolarRows N hN r k := by
    rw [← heq]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hlhs, ← Finset.sum_mul, hc1, one_mul] at hlt
  exact lt_irrefl _ hlt

end LensAndPolytope

end

end AprileXd
