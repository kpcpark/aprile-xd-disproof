import AprileXd.Bootstrap

/-!
# AprileXd.Disproof: Free-`z` Projective Rigidity, Continuous `D₄` `B₈`-Exclusion,
  `-a` Kernel Pullback Contradiction, Theorem 3 & Theorem 4 Linear Gap

## Module Scope (`AprileXd`)
1. **Step 3.6:** `free_z_projective_rigidity` (`ℓ₁.h = ℓ₂.h`, `ℓ₁.k = ℓ₂.k`, `ℓ₁.c0 = ℓ₂.c0`)
   and `B8_row_exclusion` (exact `2/55` continuous `D₄`-orbit separation across all 16 cases).
2. **Step 3.7:** `step37_no_nullity_le_one` (`z̃⁽ᶜ⁾ = +1` on `A_c*`, `-a` on `B_c*`, `0` elsewhere;
   pullback `z⁽ᶜ⁾ = Λ *ᵥ z̃⁽ᶜ⁾ ∈ ker(T₁)` contradicting `dim ker T₁ = 1`).
3. **Theorems 3 & 4:** `theorem3_aprile_disproof` (`P₀ = P_{10⁶}`, `xd_extra = 1 < 2 ≤ γ_Aprile`
   for all `k ∈ [4_000_008, 4_000_508]`), `theorem4_global_affine_minorant`, and
   `theorem4_linear_gap` (`γ_Aprile - xd_extra ≥ (500 / 4_000_508) t > 10⁻⁴ t` for all `t ≥ 1`).
-/

namespace AprileXd

open Finset Matrix

noncomputable section

/-! ## Section 1: Step 3.6 — Free-`z` Projective Rigidity & Continuous `D₄` `B₈`-Exclusion -/

section Step36RigidityB8

/-- **Step 3.6A (`free_z_projective_rigidity`):**
    When both maximal curves `ℓ1` (side `true`) and `ℓ2` (side `false`) have matching orientations
    and realize both endpoints `{-1, 1}` on `A` and `B'`, projective containment inside `conv(P_N°)`
    forces `ℓ1.h = ℓ2.h`, `ℓ1.k = ℓ2.k`, and `ℓ1.c0 = ℓ2.c0`. -/
lemma free_z_projective_rigidity {N : ℕ} {hN : 2 ≤ N} {r' : ℕ}
    (D : NormalizedLiftData N hN r') {ℓ1 ℓ2 : LockedCurve}
    (hs1 : ℓ1.side = true) (hs2 : ℓ2.side = false) (hori : ℓ1.ori = ℓ2.ori)
    (hA1m : (-1 : ℝ) ∈ paramA D ℓ1) (hA1p : (1 : ℝ) ∈ paramA D ℓ1)
    (hB1m : (-1 : ℝ) ∈ paramB D ℓ1) (hB1p : (1 : ℝ) ∈ paramB D ℓ1)
    (hA2m : (-1 : ℝ) ∈ paramA D ℓ2) (hA2p : (1 : ℝ) ∈ paramA D ℓ2)
    (hB2m : (-1 : ℝ) ∈ paramB D ℓ2) (hB2p : (1 : ℝ) ∈ paramB D ℓ2) :
    ℓ1.h = ℓ2.h ∧ ℓ1.k = ℓ2.k ∧ ℓ1.c0 = ℓ2.c0 := by
  have hbd : ∀ (ℓa ℓb : LockedCurve) (x y : ℝ), x ∈ paramA D ℓa → y ∈ paramB D ℓb →
      |crossMid4 (lockedA ℓa x) (lockedB ℓb y) 0| + (1 / 5 : ℝ) * |crossMid4 (lockedA ℓa x) (lockedB ℓb y) 2| ≤ 1 ∧
      |crossMid4 (lockedA ℓa x) (lockedB ℓb y) 1| + (1 / 5 : ℝ) * |crossMid4 (lockedA ℓa x) (lockedB ℓb y) 2| ≤ 1 := by
    intro ℓa ℓb x y hx hy
    have ha := Finset.mem_filter.mp (D.hA_def ▸ (Finset.mem_filter.mp hx).2)
    have hb := Finset.mem_filter.mp (D.hB'_def ▸ (Finset.mem_filter.mp hy).2)
    have h := mem_convexHull_polar_bounds N hN (D.hcross_mem _ ha.1 _ hb.1 ha.2 hb.2)
    exact ⟨h.2.2.1, h.2.2.2.1⟩
  let W0 : ℝ := (ℓ2.k * (ℓ1.h + ℓ1.k)) / (ℓ1.k * (ℓ1.h + ℓ2.k))
  let U0 : ℝ := (ℓ1.h * (ℓ2.h + ℓ2.k)) / (ℓ2.h * (ℓ1.h + ℓ2.k))
  let W1 : ℝ := (ℓ1.k * (ℓ2.h + ℓ2.k)) / (ℓ2.k * (ℓ2.h + ℓ1.k))
  let U1 : ℝ := (ℓ2.h * (ℓ1.h + ℓ1.k)) / (ℓ1.h * (ℓ2.h + ℓ1.k))
  let c12 : Fin 3 := if ℓ1.ori then 0 else 1
  let c21 : Fin 3 := if ℓ1.ori then 1 else 0
  let p12p := crossMid4 (lockedA ℓ1 1) (lockedB ℓ2 1)
  let p12m := crossMid4 (lockedA ℓ1 (-1)) (lockedB ℓ2 (-1))
  let p21p := crossMid4 (lockedA ℓ2 1) (lockedB ℓ1 1)
  let p21m := crossMid4 (lockedA ℓ2 (-1)) (lockedB ℓ1 (-1))
  have h12p := hbd ℓ1 ℓ2 1 1 hA1p hB2p
  have h12m := hbd ℓ1 ℓ2 (-1) (-1) hA1m hB2m
  have h21p := hbd ℓ2 ℓ1 1 1 hA2p hB1p
  have h21m := hbd ℓ2 ℓ1 (-1) (-1) hA2m hB1m
  have hc12p : |p12p c12| + (1 / 5 : ℝ) * |p12p 2| ≤ 1 := by
    dsimp [c12, p12p]; cases ℓ1.ori; exact h12p.2; exact h12p.1
  have hc12m : |p12m c12| + (1 / 5 : ℝ) * |p12m 2| ≤ 1 := by
    dsimp [c12, p12m]; cases ℓ1.ori; exact h12m.2; exact h12m.1
  have hc21p : |p21p c21| + (1 / 5 : ℝ) * |p21p 2| ≤ 1 := by
    dsimp [c21, p21p]; cases ℓ1.ori; exact h21p.1; exact h21p.2
  have hc21m : |p21m c21| + (1 / 5 : ℝ) * |p21m 2| ≤ 1 := by
    dsimp [c21, p21m]; cases ℓ1.ori; exact h21m.1; exact h21m.2
  have hd12 : p12p c12 - p12m c12 = W0 + U0 := by
    dsimp only [p12p, p12m]
    rw [crossMid4_locked_pair ℓ1 ℓ2 1 1 c12, crossMid4_locked_pair ℓ1 ℓ2 (-1) (-1) c12]
    cases ho : ℓ1.ori <;>
      (have ho2 : ℓ2.ori = _ := hori.symm.trans ho
       simp only [c12, hs1, hs2, ho, ho2, curveA, curveB, s1pPt, s1mPt, s2pPt, s2mPt, u1Vec, v1Vec, u2Vec, v2Vec,
         e2Vec, parabF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
       dsimp only [W0, U0]; ring)
  have hd21 : p21p c21 - p21m c21 = W1 + U1 := by
    dsimp only [p21p, p21m]
    rw [crossMid4_locked_pair ℓ2 ℓ1 1 1 c21, crossMid4_locked_pair ℓ2 ℓ1 (-1) (-1) c21]
    cases ho : ℓ1.ori <;>
      (have ho2 : ℓ2.ori = _ := hori.symm.trans ho
       simp only [c21, hs1, hs2, ho, ho2, curveA, curveB, s1pPt, s1mPt, s2pPt, s2mPt, u1Vec, v1Vec, u2Vec, v2Vec,
         e2Vec, parabF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
       dsimp only [W1, U1]; ring)
  have h12_le : (W0 + U0) / 2 ≤ 1 := by
    have h1 := le_abs_self (p12p c12); have h2 := neg_le_abs (p12m c12)
    have h3 := abs_nonneg (p12p 2); have h4 := abs_nonneg (p12m 2)
    linarith only [hd12, hc12p, hc12m, h1, h2, h3, h4]
  have h21_le : (W1 + U1) / 2 ≤ 1 := by
    have h1 := le_abs_self (p21p c21); have h2 := neg_le_abs (p21m c21)
    have h3 := abs_nonneg (p21p 2); have h4 := abs_nonneg (p21m 2)
    linarith only [hd21, hc21p, hc21m, h1, h2, h3, h4]
  have hW0_pos : 0 < (W0 + U0) / 2 := by
    dsimp only [W0, U0]
    have := div_pos (mul_pos ℓ2.hk (add_pos ℓ1.hh ℓ1.hk)) (mul_pos ℓ1.hk (add_pos ℓ1.hh ℓ2.hk))
    have := div_pos (mul_pos ℓ1.hh (add_pos ℓ2.hh ℓ2.hk)) (mul_pos ℓ2.hh (add_pos ℓ1.hh ℓ2.hk))
    linarith
  have hW1_pos : 0 < (W1 + U1) / 2 := by
    dsimp only [W1, U1]
    have := div_pos (mul_pos ℓ1.hk (add_pos ℓ2.hh ℓ2.hk)) (mul_pos ℓ2.hk (add_pos ℓ2.hh ℓ1.hk))
    have := div_pos (mul_pos ℓ2.hh (add_pos ℓ1.hh ℓ1.hk)) (mul_pos ℓ1.hh (add_pos ℓ2.hh ℓ1.hk))
    linarith
  have hamgm := cross_weight_amgm ℓ1.hh ℓ1.hk ℓ2.hh ℓ2.hk
  have h12_eq : (W0 + U0) / 2 = 1 := by nlinarith only [h12_le, h21_le, hW0_pos, hW1_pos, hamgm.2]
  have h21_eq : (W1 + U1) / 2 = 1 := by nlinarith only [h12_le, h21_le, hW0_pos, hW1_pos, hamgm.2]
  have hamgm_zero : ℓ2.h * ℓ1.k * (ℓ1.h + ℓ2.k) - ℓ1.h * ℓ2.k * (ℓ2.h + ℓ1.k) = 0 := by
    have hq : (ℓ2.h * ℓ1.k * (ℓ1.h + ℓ2.k) - ℓ1.h * ℓ2.k * (ℓ2.h + ℓ1.k)) ^ 2 /
        (4 * ℓ1.h * ℓ1.k * ℓ2.h * ℓ2.k * (ℓ1.h + ℓ2.k) * (ℓ2.h + ℓ1.k)) = 0 := by
      have hprod : ((W0 + U0) / 2) * ((W1 + U1) / 2) - 1 = 0 := by rw [h12_eq, h21_eq]; norm_num
      exact hamgm.1.symm.trans hprod
    have hden_pos : 0 < 4 * ℓ1.h * ℓ1.k * ℓ2.h * ℓ2.k * (ℓ1.h + ℓ2.k) * (ℓ2.h + ℓ1.k) := by
      have h1 := ℓ1.hh; have h2 := ℓ1.hk; have h3 := ℓ2.hh; have h4 := ℓ2.hk; positivity
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hq).resolve_right (ne_of_gt hden_pos))
  -- Exact endpoint saturation: `p12p c12 = 1, p12m c12 = -1, p12p 2 = 0` and same for `p21`
  have hp12_sat : p12p c12 + p12m c12 = 0 ∧ p12p 2 = 0 := by
    have h1 := le_abs_self (p12p c12); have h2 := neg_le_abs (p12m c12)
    have h3 := abs_nonneg (p12p 2); have h4 := abs_nonneg (p12m 2)
    have h5 := neg_le_abs (p12p c12); have h6 := le_abs_self (p12m c12)
    have hsum : p12p c12 - p12m c12 = 2 := by linarith only [hd12, h12_eq]
    have h2z : |p12p 2| = 0 := by linarith only [hc12p, hc12m, h1, h2, h3, h4, hsum]
    have h1e : p12p c12 = 1 := by linarith only [hc12p, hc12m, h1, h2, h3, h4, hsum]
    have h1m : p12m c12 = -1 := by linarith only [h1e, hsum]
    exact ⟨by linarith only [h1e, h1m], abs_eq_zero.mp h2z⟩
  have hp21_sat : p21p c21 + p21m c21 = 0 ∧ p21p 2 = 0 := by
    have h1 := le_abs_self (p21p c21); have h2 := neg_le_abs (p21m c21)
    have h3 := abs_nonneg (p21p 2); have h4 := abs_nonneg (p21m 2)
    have hsum : p21p c21 - p21m c21 = 2 := by linarith only [hd21, h21_eq]
    have h2z : |p21p 2| = 0 := by linarith only [hc21p, hc21m, h1, h2, h3, h4, hsum]
    have h1e : p21p c21 = 1 := by linarith only [hc21p, hc21m, h1, h2, h3, h4, hsum]
    have h1m : p21m c21 = -1 := by linarith only [h1e, hsum]
    exact ⟨by linarith only [h1e, h1m], abs_eq_zero.mp h2z⟩
  -- From `p12p 2 = 0` and `p21p 2 = 0`, eliminate `Δ2` to get `Δ2 = 0`, `U0 = W0`, `h1 = h2`, `k1 = k2`!
  let Δ2 : ℝ := ℓ1.c0 2 - (ℓ1.h / ℓ2.h) * ℓ2.c0 2
  have heqA : (ℓ2.k / (ℓ1.h + ℓ2.k)) * Δ2 = U0 - W0 := by
    have h := hp12_sat.2
    dsimp only [p12p] at h
    rw [crossMid4_locked_pair ℓ1 ℓ2 1 1 2] at h
    cases ho : ℓ1.ori <;>
      (have ho2 : ℓ2.ori = _ := hori.symm.trans ho
       simp only [hs1, hs2, ho, ho2, curveA, curveB, s1pPt, s1mPt, s2pPt, s2mPt, u1Vec, v1Vec, u2Vec, v2Vec,
         e2Vec, parabF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte] at h
       dsimp only [Δ2, W0, U0] at h ⊢; linarith)
  have heqB : (ℓ1.k * ℓ2.h / (ℓ1.h * (ℓ2.h + ℓ1.k))) * Δ2 = U1 - W1 := by
    have h := hp21_sat.2
    dsimp only [p21p] at h
    rw [crossMid4_locked_pair ℓ2 ℓ1 1 1 2] at h
    have hh1 : ℓ1.h ≠ 0 := ne_of_gt ℓ1.hh
    have hh2 : ℓ2.h ≠ 0 := ne_of_gt ℓ2.hh
    have hd21' : ℓ2.h + ℓ1.k ≠ 0 := ne_of_gt (add_pos ℓ2.hh ℓ1.hk)
    have hrel : (ℓ1.k / (ℓ2.h + ℓ1.k)) * (ℓ2.c0 2 - (ℓ2.h / ℓ1.h) * ℓ1.c0 2) =
        -(ℓ1.k * ℓ2.h / (ℓ1.h * (ℓ2.h + ℓ1.k))) * Δ2 := by
      dsimp only [Δ2]; field_simp [hh1, hh2, hd21']; ring
    cases ho : ℓ1.ori <;>
      (have ho2 : ℓ2.ori = _ := hori.symm.trans ho
       simp only [hs1, hs2, ho, ho2, curveA, curveB, s1pPt, s1mPt, s2pPt, s2mPt, u1Vec, v1Vec, u2Vec, v2Vec,
         e2Vec, parabF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte] at h
       rw [hrel] at h; dsimp only [W1, U1] at h ⊢; linarith)
  have hΔ2 : Δ2 = 0 := by
    have hh1 : ℓ1.h ≠ 0 := ne_of_gt ℓ1.hh; have hk1 : ℓ1.k ≠ 0 := ne_of_gt ℓ1.hk
    have hh2 : ℓ2.h ≠ 0 := ne_of_gt ℓ2.hh; have hk2 : ℓ2.k ≠ 0 := ne_of_gt ℓ2.hk
    have h12' : ℓ1.h + ℓ2.k ≠ 0 := ne_of_gt (add_pos ℓ1.hh ℓ2.hk)
    have h21' : ℓ2.h + ℓ1.k ≠ 0 := ne_of_gt (add_pos ℓ2.hh ℓ1.hk)
    have hopp : ℓ2.h * ℓ1.k * (ℓ1.h + ℓ2.k) * (U0 - W0) + ℓ1.h * ℓ2.k * (ℓ2.h + ℓ1.k) * (U1 - W1) = 0 := by
      dsimp only [W0, U0, W1, U1]; field_simp [hh1, hk1, hh2, hk2, h12', h21']; ring
    have hmulA : ℓ2.h * ℓ1.k * (ℓ1.h + ℓ2.k) * (U0 - W0) = ℓ2.h * ℓ1.k * ℓ2.k * Δ2 := by
      rw [← heqA]; field_simp [h12']
    have hmulB : ℓ1.h * ℓ2.k * (ℓ2.h + ℓ1.k) * (U1 - W1) = ℓ2.h * ℓ1.k * ℓ2.k * Δ2 := by
      rw [← heqB]; field_simp [hh1, h21']
    have h2eq : (2 * ℓ2.h * ℓ1.k * ℓ2.k) * Δ2 = 0 := by linarith only [hopp, hmulA, hmulB]
    have hpos : 0 < 2 * ℓ2.h * ℓ1.k * ℓ2.k := by
      have := ℓ2.hh; have := ℓ1.hk; have := ℓ2.hk; positivity
    exact (mul_eq_zero.mp h2eq).resolve_left (ne_of_gt hpos)
  have hU0W0 : ℓ1.h * ℓ2.h * (ℓ1.k - ℓ2.k) + ℓ1.k * ℓ2.k * (ℓ1.h - ℓ2.h) = 0 := by
    have h0 : U0 - W0 = 0 := by rw [← heqA, hΔ2, mul_zero]
    have hh2 : ℓ2.h ≠ 0 := ne_of_gt ℓ2.hh; have hk1 : ℓ1.k ≠ 0 := ne_of_gt ℓ1.hk
    have h12' : ℓ1.h + ℓ2.k ≠ 0 := ne_of_gt (add_pos ℓ1.hh ℓ2.hk)
    dsimp only [W0, U0] at h0
    have hnum : (ℓ1.h * ℓ2.h * (ℓ1.k - ℓ2.k) + ℓ1.k * ℓ2.k * (ℓ1.h - ℓ2.h)) / (ℓ2.h * ℓ1.k * (ℓ1.h + ℓ2.k)) = 0 := by
      rw [← h0]; field_simp [hh2, hk1, h12']; ring
    exact (div_eq_zero_iff.mp hnum).resolve_right (mul_ne_zero (mul_ne_zero hh2 hk1) h12')
  have hhk : ℓ1.h = ℓ2.h ∧ ℓ1.k = ℓ2.k := by
    have hsub : ℓ1.h * ℓ2.h * (ℓ1.k - ℓ2.k) - ℓ1.k * ℓ2.k * (ℓ1.h - ℓ2.h) = 0 := by linarith only [hamgm_zero]
    have hk_eq : ℓ1.k = ℓ2.k := by
      have h : (2 * ℓ1.h * ℓ2.h) * (ℓ1.k - ℓ2.k) = 0 := by linarith only [hU0W0, hsub]
      have hp : 0 < 2 * ℓ1.h * ℓ2.h := by have := ℓ1.hh; have := ℓ2.hh; positivity
      linarith [(mul_eq_zero.mp h).resolve_left (ne_of_gt hp)]
    have hh_eq : ℓ1.h = ℓ2.h := by
      have h : (2 * ℓ1.k * ℓ2.k) * (ℓ1.h - ℓ2.h) = 0 := by linarith only [hU0W0, hsub]
      have hp : 0 < 2 * ℓ1.k * ℓ2.k := by have := ℓ1.hk; have := ℓ2.hk; positivity
      linarith [(mul_eq_zero.mp h).resolve_left (ne_of_gt hp)]
    exact ⟨hh_eq, hk_eq⟩
  have hc0_eq : ℓ1.c0 = ℓ2.c0 := by
    have hh_div : ℓ1.h / ℓ2.h = 1 := by rw [hhk.1]; exact div_self (ne_of_gt ℓ2.hh)
    have hh_div' : ℓ2.h / ℓ1.h = 1 := by rw [hhk.1]; exact div_self (ne_of_gt ℓ2.hh)
    have hc12_eq : ℓ1.c0 c12 = ℓ2.c0 c12 := by
      have h := hp12_sat.1
      dsimp only [p12p, p12m] at h
      rw [crossMid4_locked_pair ℓ1 ℓ2 1 1 c12, crossMid4_locked_pair ℓ1 ℓ2 (-1) (-1) c12] at h
      have hpos : 0 < 2 * (ℓ2.k / (ℓ1.h + ℓ2.k)) := by
        have := ℓ2.hk; have := add_pos ℓ1.hh ℓ2.hk; positivity
      have hlin : 2 * (ℓ2.k / (ℓ1.h + ℓ2.k)) * (ℓ1.c0 c12 - (ℓ1.h / ℓ2.h) * ℓ2.c0 c12) = 0 := by
        cases ho : ℓ1.ori <;>
          (have ho2 : ℓ2.ori = _ := hori.symm.trans ho
           simp only [c12, hs1, hs2, ho, ho2, curveA, curveB, s1pPt, s1mPt, s2pPt, s2mPt, u1Vec, v1Vec, u2Vec, v2Vec,
             e2Vec, parabF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte] at h ⊢
           linarith)
      have hz := (mul_eq_zero.mp hlin).resolve_left (ne_of_gt hpos)
      rw [hh_div, one_mul] at hz; linarith
    have hc21_eq : ℓ1.c0 c21 = ℓ2.c0 c21 := by
      have h := hp21_sat.1
      dsimp only [p21p, p21m] at h
      rw [crossMid4_locked_pair ℓ2 ℓ1 1 1 c21, crossMid4_locked_pair ℓ2 ℓ1 (-1) (-1) c21] at h
      have hpos : 0 < 2 * (ℓ1.k / (ℓ2.h + ℓ1.k)) := by
        have := ℓ1.hk; have := add_pos ℓ2.hh ℓ1.hk; positivity
      have hlin : 2 * (ℓ1.k / (ℓ2.h + ℓ1.k)) * (ℓ2.c0 c21 - (ℓ2.h / ℓ1.h) * ℓ1.c0 c21) = 0 := by
        cases ho : ℓ1.ori <;>
          (have ho2 : ℓ2.ori = _ := hori.symm.trans ho
           simp only [c21, hs1, hs2, ho, ho2, curveA, curveB, s1pPt, s1mPt, s2pPt, s2mPt, u1Vec, v1Vec, u2Vec, v2Vec,
             e2Vec, parabF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte] at h ⊢
           linarith)
      have hz := (mul_eq_zero.mp hlin).resolve_left (ne_of_gt hpos)
      rw [hh_div', one_mul] at hz; linarith
    have hc2_eq : ℓ1.c0 2 = ℓ2.c0 2 := by dsimp [Δ2] at hΔ2; rw [hh_div, one_mul] at hΔ2; linarith
    ext j; fin_cases j
    · cases ho : ℓ1.ori <;> simp only [c12, c21, ho, Bool.false_eq_true, ↓reduceIte] at hc12_eq hc21_eq
      · exact hc21_eq
      · exact hc12_eq
    · cases ho : ℓ1.ori <;> simp only [c12, c21, ho, Bool.false_eq_true, ↓reduceIte] at hc12_eq hc21_eq
      · exact hc12_eq
      · exact hc21_eq
    · exact hc2_eq
  exact ⟨hhk.1, hhk.2, hc0_eq⟩

/-- Every facet normal of the 16-facet `f16` outer polytope satisfies `⟨v, x⟩ ≤ 1` on `conv(P_N°)`. -/
private lemma f16_dot_le_one {N : ℕ} {hN : 2 ≤ N} {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range (aprilePolarRows N hN))) :
    (∀ s0 s2 : ℝ, (s0 = 1 ∨ s0 = -1) → (s2 = 1 ∨ s2 = -1) →
      s0 * x 0 + (s2 / 5) * x 2 ≤ 1) ∧
    (∀ s1 s2 : ℝ, (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      s1 * x 1 + (s2 / 5) * x 2 ≤ 1) ∧
    (∀ s0 s1 s2 : ℝ, (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      (s0 * 10 / 11) * x 0 + (s1 * 10 / 11) * x 1 + (s2 / 22) * x 2 ≤ 1) := by
  have hb := mem_convexHull_polar_bounds N hN hx
  have h0p := le_abs_self (x 0); have h0n := neg_le_abs (x 0)
  have h1p := le_abs_self (x 1); have h1n := neg_le_abs (x 1)
  have h2p := le_abs_self (x 2); have h2n := neg_le_abs (x 2)
  refine ⟨fun s0 s2 h0 h2 => ?_, fun s1 s2 h1 h2 => ?_, fun s0 s1 s2 h0 h1 h2 => ?_⟩
  · rcases h0 with rfl | rfl <;> rcases h2 with rfl | rfl <;> linarith only [hb.2.2.1, h0p, h0n, h2p, h2n]
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> linarith only [hb.2.2.2.1, h1p, h1n, h2p, h2n]
  · rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      linarith only [hb.2.2.2.2, h0p, h0n, h1p, h1n, h2p, h2n]

/-- Pure continuous `D₄` `B₈`-exclusion across all 16 `(B₈ × {s1p/s2p, s1m/s2m})` cases
    (matching the exact `f16` witness table verified in `aprile_xd_verify.py`). -/
private lemma b8_exclusion_pure {N : ℕ} {hN : 2 ≤ N} (k : Fin 8) (isPlus : Bool)
    (onCap1 : Bool) {t0 : ℝ} (ht0 : -1 ≤ t0 ∧ t0 ≤ 1)
    (hdom : ∀ v : Fin 3 → ℝ,
      (∀ x ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)), ∑ j : Fin 3, v j * x j ≤ 1) →
      (∑ j : Fin 3, v j * B8 k j = 1) →
      ∀ (cap1 : Bool) (t : ℝ), (t = -1 ∨ t = 1) →
        ∑ j : Fin 3, v j * (if cap1 then (if isPlus then s1pPt t else s1mPt t)
                            else (if isPlus then s2pPt t else s2mPt t)) j ≤
        ∑ j : Fin 3, v j * (if onCap1 then (if isPlus then s1pPt t0 else s1mPt t0)
                            else (if isPlus then s2pPt t0 else s2mPt t0)) j) :
    False := by
  -- Single 15-line witness killer: given `vA, vB` bounded on `conv(P_N°)` and tight at `B8 k`,
  -- positive weights `cA, cB` cancelling the `x₂`-coordinate (`cA * vA 2 + cB * vB 2 = 0`),
  -- and endpoints `(c1A, tA)`, `(c1B, tB)` whose combined score strictly exceeds `max_{cap} |⟨vC, dir⟩|`.
  have kill : ∀ (vA vB : Fin 3 → ℝ) (cA cB : ℝ) (capA : Bool) (tA : ℝ) (capB : Bool) (tB : ℝ),
      0 < cA → 0 < cB → cA * vA 2 + cB * vB 2 = 0 →
      (∀ x ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)), ∑ j : Fin 3, vA j * x j ≤ 1) →
      (∀ x ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)), ∑ j : Fin 3, vB j * x j ≤ 1) →
      ∑ j : Fin 3, vA j * B8 k j = 1 → ∑ j : Fin 3, vB j * B8 k j = 1 →
      (tA = -1 ∨ tA = 1) → (tB = -1 ∨ tB = 1) →
      let qA := if capA then (if isPlus then s1pPt tA else s1mPt tA) else (if isPlus then s2pPt tA else s2mPt tA)
      let qB := if capB then (if isPlus then s1pPt tB else s1mPt tB) else (if isPlus then s2pPt tB else s2mPt tB)
      let dir1 := if isPlus then u1Vec else v1Vec
      let dir2 := if isPlus then u2Vec else v2Vec
      let s1 := cA * (vA 0 * dir1 0 + vA 1 * dir1 1) + cB * (vB 0 * dir1 0 + vB 1 * dir1 1)
      let s2 := cA * (vA 0 * dir2 0 + vA 1 * dir2 1) + cB * (vB 0 * dir2 0 + vB 1 * dir2 1)
      |s1| < cA * (∑ j : Fin 3, vA j * qA j) + cB * (∑ j : Fin 3, vB j * qB j) →
      |s2| < cA * (∑ j : Fin 3, vA j * qA j) + cB * (∑ j : Fin 3, vB j * qB j) →
      False := by
    intro vA vB cA cB capA tA capB tB hcA hcB hcancel hvA_le hvB_le hvA_t hvB_t htA htB
      qA qB dir1 dir2 s1 s2 hlt1 hlt2
    have hA := hdom vA hvA_le hvA_t capA tA htA
    have hB := hdom vB hvB_le hvB_t capB tB htB
    set p0 := if onCap1 then (if isPlus then s1pPt t0 else s1mPt t0) else (if isPlus then s2pPt t0 else s2mPt t0)
    have hcomb_ge : cA * (∑ j : Fin 3, vA j * qA j) + cB * (∑ j : Fin 3, vB j * qB j) ≤
        cA * (∑ j : Fin 3, vA j * p0 j) + cB * (∑ j : Fin 3, vB j * p0 j) := by
      nlinarith only [hcA, hcB, hA, hB]
    have hlin_p0 : cA * (∑ j : Fin 3, vA j * p0 j) + cB * (∑ j : Fin 3, vB j * p0 j) =
        if onCap1 then t0 * s1 else t0 * s2 := by
      cases hon : onCap1
      · cases hp : isPlus <;> (
          simp only [p0, hon, hp, dir1, dir2, s1, s2, Fin.sum_univ_three, s1pPt, s1mPt, s2pPt, s2mPt,
            u1Vec, v1Vec, u2Vec, v2Vec, e2Vec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
          linear_combination (-parabF t0) * hcancel)
      · cases hp : isPlus <;> (
          simp only [p0, hon, hp, dir1, dir2, s1, s2, Fin.sum_univ_three, s1pPt, s1mPt, s2pPt, s2mPt,
            u1Vec, v1Vec, u2Vec, v2Vec, e2Vec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
          linear_combination (parabF t0) * hcancel)
    rw [hlin_p0] at hcomb_ge
    cases onCap1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcomb_ge
      have habs : t0 * s2 ≤ |s2| := by
        rcases le_or_gt 0 s2 with hs | hs
        · rw [abs_of_nonneg hs]; nlinarith only [ht0.2, hs]
        · rw [abs_of_neg hs]; nlinarith only [ht0.1, hs]
      linarith only [hcomb_ge, habs, hlt2]
    · simp only [↓reduceIte] at hcomb_ge
      have habs : t0 * s1 ≤ |s1| := by
        rcases le_or_gt 0 s1 with hs | hs
        · rw [abs_of_nonneg hs]; nlinarith only [ht0.2, hs]
        · rw [abs_of_neg hs]; nlinarith only [ht0.1, hs]
      linarith only [hcomb_ge, habs, hlt1]
  have hf_x : ∀ (s0 s2 : ℝ), (s0 = 1 ∨ s0 = -1) → (s2 = 1 ∨ s2 = -1) →
      ∀ x ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)), ∑ j : Fin 3, (![s0, 0, s2 / 5] : Fin 3 → ℝ) j * x j ≤ 1 := by
    intro s0 s2 h0 h2 x hx
    simpa [Fin.sum_univ_three] using (f16_dot_le_one hx).1 s0 s2 h0 h2
  have hf_y : ∀ (s1 s2 : ℝ), (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      ∀ x ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)), ∑ j : Fin 3, (![0, s1, s2 / 5] : Fin 3 → ℝ) j * x j ≤ 1 := by
    intro s1 s2 h1 h2 x hx
    simpa [Fin.sum_univ_three] using (f16_dot_le_one hx).2.1 s1 s2 h1 h2
  have hf_d : ∀ (s0 s1 s2 : ℝ), (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      ∀ x ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)),
        ∑ j : Fin 3, (![s0 * 10 / 11, s1 * 10 / 11, s2 / 22] : Fin 3 → ℝ) j * x j ≤ 1 := by
    intro s0 s1 s2 h0 h1 h2 x hx
    simpa [Fin.sum_univ_three] using (f16_dot_le_one hx).2.2 s0 s1 s2 h0 h1 h2
  fin_cases k <;> cases isPlus
  · -- k=0, isPlus=false (`ALT_B`: s1m, s2m)
    exact kill ![1 * 10 / 11, 1 * 10 / 11, (-1) / 22] ![1 * 10 / 11, 1 * 10 / 11, 1 / 22] (1 / 22) (1 / 22) false 1 true 1
      (by norm_num) (by norm_num) (by norm_num)
      (hf_d 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)) (hf_d 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
      (by simp [Fin.sum_univ_three, B8]; norm_num) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inr rfl) (Or.inr rfl)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
  · -- k=0, isPlus=true (`ALT_A`: s1p, s2p)
    exact kill ![1 * 10 / 11, 1 * 10 / 11, (-1) / 22] ![1 * 10 / 11, 1 * 10 / 11, 1 / 22] (1 / 22) (1 / 22) false 1 true 1
      (by norm_num) (by norm_num) (by norm_num)
      (hf_d 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)) (hf_d 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
      (by simp [Fin.sum_univ_three, B8]; norm_num) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inr rfl) (Or.inr rfl)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
  · -- k=1, isPlus=false
    exact kill ![1 * 10 / 11, (-1) * 10 / 11, (-1) / 22] ![1 * 10 / 11, (-1) * 10 / 11, 1 / 22] (1 / 22) (1 / 22) false 1 true (-1)
      (by norm_num) (by norm_num) (by norm_num)
      (hf_d 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)) (hf_d 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl))
      (by simp [Fin.sum_univ_three, B8]; norm_num) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inr rfl) (Or.inl rfl)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
  · -- k=1, isPlus=true
    exact kill ![1 * 10 / 11, (-1) * 10 / 11, (-1) / 22] ![1 * 10 / 11, (-1) * 10 / 11, 1 / 22] (1 / 22) (1 / 22) false (-1) true 1
      (by norm_num) (by norm_num) (by norm_num)
      (hf_d 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)) (hf_d 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl))
      (by simp [Fin.sum_univ_three, B8]; norm_num) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inl rfl) (Or.inr rfl)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
  · -- k=2, isPlus=false
    exact kill ![-1, 0, (-1) / 5] ![(-1) * 10 / 11, 1 * 10 / 11, 1 / 22] (1 / 22) (1 / 5) false (-1) true 1
      (by norm_num) (by norm_num) (by norm_num)
      (hf_x (-1) (-1) (Or.inr rfl) (Or.inr rfl)) (hf_d (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl))
      (by simp [Fin.sum_univ_three, B8]) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inl rfl) (Or.inr rfl)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
  · -- k=2, isPlus=true
    exact kill ![-1, 0, 1 / 5] ![(-1) * 10 / 11, 1 * 10 / 11, (-1) / 22] (1 / 22) (1 / 5) true (-1) false 1
      (by norm_num) (by norm_num) (by norm_num)
      (hf_x (-1) 1 (Or.inr rfl) (Or.inl rfl)) (hf_d (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl))
      (by simp [Fin.sum_univ_three, B8]) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inl rfl) (Or.inr rfl)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
  · -- k=3, isPlus=false
    exact kill ![-1, 0, (-1) / 5] ![(-1) * 10 / 11, (-1) * 10 / 11, 1 / 22] (1 / 22) (1 / 5) false (-1) true (-1)
      (by norm_num) (by norm_num) (by norm_num)
      (hf_x (-1) (-1) (Or.inr rfl) (Or.inr rfl)) (hf_d (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl))
      (by simp [Fin.sum_univ_three, B8]) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inl rfl) (Or.inl rfl)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
  · -- k=3, isPlus=true
    exact kill ![-1, 0, 1 / 5] ![(-1) * 10 / 11, (-1) * 10 / 11, (-1) / 22] (1 / 22) (1 / 5) true (-1) false (-1)
      (by norm_num) (by norm_num) (by norm_num)
      (hf_x (-1) 1 (Or.inr rfl) (Or.inl rfl)) (hf_d (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl))
      (by simp [Fin.sum_univ_three, B8]) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inl rfl) (Or.inl rfl)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
  · -- k=4, isPlus=false
    exact kill ![0, 1, 1 / 5] ![1 * 10 / 11, 1 * 10 / 11, (-1) / 22] (1 / 22) (1 / 5) true 1 false 1
      (by norm_num) (by norm_num) (by norm_num)
      (hf_y 1 1 (Or.inl rfl) (Or.inl rfl)) (hf_d 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl))
      (by simp [Fin.sum_univ_three, B8]) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inr rfl) (Or.inr rfl)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
  · -- k=4, isPlus=true
    exact kill ![0, 1, (-1) / 5] ![1 * 10 / 11, 1 * 10 / 11, 1 / 22] (1 / 22) (1 / 5) false 1 true 1
      (by norm_num) (by norm_num) (by norm_num)
      (hf_y 1 (-1) (Or.inl rfl) (Or.inr rfl)) (hf_d 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
      (by simp [Fin.sum_univ_three, B8]) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inr rfl) (Or.inr rfl)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
  · -- k=5, isPlus=false
    exact kill ![0, -1, 1 / 5] ![1 * 10 / 11, (-1) * 10 / 11, (-1) / 22] (1 / 22) (1 / 5) true (-1) false 1
      (by norm_num) (by norm_num) (by norm_num)
      (hf_y (-1) 1 (Or.inr rfl) (Or.inl rfl)) (hf_d 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl))
      (by simp [Fin.sum_univ_three, B8]) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inl rfl) (Or.inr rfl)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
  · -- k=5, isPlus=true
    exact kill ![0, -1, (-1) / 5] ![1 * 10 / 11, (-1) * 10 / 11, 1 / 22] (1 / 22) (1 / 5) false (-1) true 1
      (by norm_num) (by norm_num) (by norm_num)
      (hf_y (-1) (-1) (Or.inr rfl) (Or.inr rfl)) (hf_d 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl))
      (by simp [Fin.sum_univ_three, B8]) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inl rfl) (Or.inr rfl)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
  · -- k=6, isPlus=false
    exact kill ![(-1) * 10 / 11, 1 * 10 / 11, (-1) / 22] ![(-1) * 10 / 11, 1 * 10 / 11, 1 / 22] (1 / 22) (1 / 22) false (-1) true 1
      (by norm_num) (by norm_num) (by norm_num)
      (hf_d (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)) (hf_d (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl))
      (by simp [Fin.sum_univ_three, B8]; norm_num) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inl rfl) (Or.inr rfl)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
  · -- k=6, isPlus=true
    exact kill ![(-1) * 10 / 11, 1 * 10 / 11, (-1) / 22] ![(-1) * 10 / 11, 1 * 10 / 11, 1 / 22] (1 / 22) (1 / 22) false 1 true (-1)
      (by norm_num) (by norm_num) (by norm_num)
      (hf_d (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)) (hf_d (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl))
      (by simp [Fin.sum_univ_three, B8]; norm_num) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inr rfl) (Or.inl rfl)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
  · -- k=7, isPlus=false
    exact kill ![(-1) * 10 / 11, (-1) * 10 / 11, (-1) / 22] ![(-1) * 10 / 11, (-1) * 10 / 11, 1 / 22] (1 / 22) (1 / 22) false (-1) true (-1)
      (by norm_num) (by norm_num) (by norm_num)
      (hf_d (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)) (hf_d (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl))
      (by simp [Fin.sum_univ_three, B8]; norm_num) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inl rfl) (Or.inl rfl)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF]; norm_num)
  · -- k=7, isPlus=true
    exact kill ![(-1) * 10 / 11, (-1) * 10 / 11, (-1) / 22] ![(-1) * 10 / 11, (-1) * 10 / 11, 1 / 22] (1 / 22) (1 / 22) false (-1) true (-1)
      (by norm_num) (by norm_num) (by norm_num)
      (hf_d (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)) (hf_d (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl))
      (by simp [Fin.sum_univ_three, B8]; norm_num) (by simp [Fin.sum_univ_three, B8]; norm_num)
      (Or.inl rfl) (Or.inl rfl)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)
      (by simp [Fin.sum_univ_three, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF]; norm_num)

/-- **Step 3.6B (`B8_row_exclusion`):**
    No vertex on `A₁* ∪ A₂* ∪ B₁* ∪ B₂*` can have positive weight in any `B₈` row of `D.Ttilde`
    (valid uniformly for every `a = k / h > 0`). -/
lemma B8_row_exclusion {N : ℕ} {hN : 2 ≤ N} {r' : ℕ}
    (D : NormalizedLiftData N hN r') {ℓ1 ℓ2 : LockedCurve}
    (hs1 : ℓ1.side = true) (hs2 : ℓ2.side = false) (hori : ℓ1.ori = ℓ2.ori)
    (hh : ℓ1.h = ℓ2.h) (hk : ℓ1.k = ℓ2.k) (hc0 : ℓ1.c0 = ℓ2.c0)
    (hA1m : (-1 : ℝ) ∈ paramA D ℓ1) (hA1p : (1 : ℝ) ∈ paramA D ℓ1)
    (hB1m : (-1 : ℝ) ∈ paramB D ℓ1) (hB1p : (1 : ℝ) ∈ paramB D ℓ1)
    (hA2m : (-1 : ℝ) ∈ paramA D ℓ2) (hA2p : (1 : ℝ) ∈ paramA D ℓ2)
    (hB2m : (-1 : ℝ) ∈ paramB D ℓ2) (hB2p : (1 : ℝ) ∈ paramB D ℓ2)
    (k : Fin 8) (u : D.E)
    (hu : u.1 ∈ Aset D ℓ1 ∨ u.1 ∈ Aset D ℓ2 ∨ u.1 ∈ Bset D ℓ1 ∨ u.1 ∈ Bset D ℓ2) :
    D.Ttilde ((polarIdx N).symm (Sum.inl k)) u = 0 := by
  have hspec := aprileTS_spec N hN
  have hparamA_bd : ∀ ℓ x, x ∈ paramA D ℓ → -1 ≤ x ∧ x ≤ 1 := fun ℓ x hx => by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨i, _, rfl⟩
    cases ℓ.ori <;> simp [hspec.2.2.2.2.2.2.1 i, hspec.2.2.2.2.2.2.2.1 i]
  have hparamB_bd : ∀ ℓ y, y ∈ paramB D ℓ → -1 ≤ y ∧ y ≤ 1 := fun ℓ y hy => by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨j, _, rfl⟩
    cases ℓ.ori <;> simp [hspec.2.2.2.2.2.2.1 j, hspec.2.2.2.2.2.2.2.1 j]
  set rB := (polarIdx N).symm (Sum.inl k)
  have hrB : aprilePolarRows N hN rB = B8 k := aprilePolarRows_B8 N hN k
  by_contra hne
  have hpos : 0 < D.Ttilde rB u := lt_of_le_of_ne (D.hTtilde_nonneg rB u) (Ne.symm hne)
  -- Helper for `A`-side vertices (`u ∈ Aset D ℓ1 ∪ Aset D ℓ2`)
  have hkillA : ∀ (onCap1 : Bool) (t0 : ℝ), -1 ≤ t0 ∧ t0 ≤ 1 →
      u.1 = lockedA (if onCap1 then ℓ1 else ℓ2) t0 → False := by
    intro onCap1 t0 ht0 hu_eq
    have hu3 : 0 < u.1 3 := by rw [hu_eq, lockedA_three]; cases onCap1; exact ℓ2.hh; exact ℓ1.hh
    obtain ⟨w, hw3, _, hcross⟩ := D.hrow_pos_partner_A rB u hu3 hpos
    rw [hrB] at hcross
    have hu3_eq : u.1 3 = ℓ1.h := by rw [hu_eq, lockedA_three]; cases onCap1; exact hh.symm; rfl
    let lam : ℝ := ((-w.1 3) / (ℓ1.h - w.1 3)) * ((ℓ1.h + ℓ1.k) / (2 * ℓ1.k))
    have hlam_pos : 0 < lam := by
      have hden : 0 < ℓ1.h - w.1 3 := by linarith [ℓ1.hh]
      have hnum : 0 < -w.1 3 := by linarith
      have hk1 : 0 < ℓ1.k := ℓ1.hk
      have hhk : 0 < ℓ1.h + ℓ1.k := add_pos ℓ1.hh ℓ1.hk
      positivity
    refine b8_exclusion_pure (N := N) (hN := hN) k ℓ1.ori onCap1 ht0 fun v hv_le hv_t cap1 t ht => ?_
    let ℓq := if cap1 then ℓ1 else ℓ2
    have hqt : t ∈ paramA D ℓq := by
      cases cap1 <;> rcases ht with rfl | rfl <;> assumption
    have hqA : lockedA ℓq t ∈ D.A := (Finset.mem_filter.mp hqt).2
    have hqA' : lockedA ℓq t ∈ D.E.filter (fun u => 0 < u 3) := D.hA_def ▸ hqA
    have hqE : lockedA ℓq t ∈ D.E := (Finset.mem_filter.mp hqA').1
    have hq3 : 0 < lockedA ℓq t 3 := (Finset.mem_filter.mp hqA').2
    have hmem : crossMid4 (lockedA ℓq t) w.1 ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) :=
      D.hcross_mem _ hqE _ w.2 hq3 hw3
    have hshift : ∀ j : Fin 3, crossMid4 (lockedA ℓq t) w.1 j =
        B8 k j + lam * ((if cap1 then (if ℓ1.ori then s1pPt t else s1mPt t)
                         else (if ℓ1.ori then s2pPt t else s2mPt t)) j -
                        (if onCap1 then (if ℓ1.ori then s1pPt t0 else s1mPt t0)
                         else (if ℓ1.ori then s2pPt t0 else s2mPt t0)) j) := by
      intro j
      rw [← hcross, hu_eq]
      have hden : ℓ1.h - w.1 3 ≠ 0 := by linarith [ℓ1.hh]
      have hk1 : ℓ1.k ≠ 0 := ne_of_gt ℓ1.hk
      have hq_c : lockedA ℓq t j.castSucc = ℓ1.c0 j + ((ℓ1.h + ℓ1.k) / (2 * ℓ1.k)) *
          (if cap1 then (if ℓ1.ori then s1pPt t else s1mPt t) else (if ℓ1.ori then s2pPt t else s2mPt t)) j := by
        rw [lockedA_castSucc]; cases cap1 <;> simp [ℓq, hs1, hs2, hori, hh, hk, hc0, curveA]
      have hu_c : lockedA (if onCap1 then ℓ1 else ℓ2) t0 j.castSucc = ℓ1.c0 j + ((ℓ1.h + ℓ1.k) / (2 * ℓ1.k)) *
          (if onCap1 then (if ℓ1.ori then s1pPt t0 else s1mPt t0) else (if ℓ1.ori then s2pPt t0 else s2mPt t0)) j := by
        rw [lockedA_castSucc]; cases onCap1 <;> simp [hs1, hs2, hori, hh, hk, hc0, curveA]
      have hq_3 : lockedA ℓq t 3 = ℓ1.h := by rw [lockedA_three]; cases cap1; exact hh.symm; rfl
      have hu_3 : lockedA (if onCap1 then ℓ1 else ℓ2) t0 3 = ℓ1.h := by
        rw [lockedA_three]; cases onCap1; exact hh.symm; rfl
      simp only [crossMid4, hq_c, hu_c, hq_3, hu_3, lam]
      field_simp [hden, hk1]; ring
    have hle1 := hv_le _ hmem
    simp_rw [hshift, mul_add, Finset.sum_add_distrib, hv_t] at hle1
    have hmul_le : lam * (∑ j : Fin 3, v j * (if cap1 then (if ℓ1.ori then s1pPt t else s1mPt t)
        else (if ℓ1.ori then s2pPt t else s2mPt t)) j -
      ∑ j : Fin 3, v j * (if onCap1 then (if ℓ1.ori then s1pPt t0 else s1mPt t0)
        else (if ℓ1.ori then s2pPt t0 else s2mPt t0)) j) ≤ 0 := by
      have : ∑ j : Fin 3, v j * (lam * ((if cap1 then (if ℓ1.ori then s1pPt t else s1mPt t)
          else (if ℓ1.ori then s2pPt t else s2mPt t)) j -
        (if onCap1 then (if ℓ1.ori then s1pPt t0 else s1mPt t0)
          else (if ℓ1.ori then s2pPt t0 else s2mPt t0)) j)) =
        lam * (∑ j : Fin 3, v j * (if cap1 then (if ℓ1.ori then s1pPt t else s1mPt t)
          else (if ℓ1.ori then s2pPt t else s2mPt t)) j -
        ∑ j : Fin 3, v j * (if onCap1 then (if ℓ1.ori then s1pPt t0 else s1mPt t0)
          else (if ℓ1.ori then s2pPt t0 else s2mPt t0)) j) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    nlinarith only [hlam_pos, hmul_le]
  -- Helper for `B`-side vertices (`u ∈ Bset D ℓ1 ∪ Bset D ℓ2`)
  have hkillB : ∀ (onCap1 : Bool) (t0 : ℝ), -1 ≤ t0 ∧ t0 ≤ 1 →
      u.1 = lockedB (if onCap1 then ℓ1 else ℓ2) t0 → False := by
    intro onCap1 t0 ht0 hu_eq
    have hu3 : u.1 3 < 0 := by cases onCap1 <;> simp [hu_eq, lockedB_three] <;> linarith [ℓ1.hk, ℓ2.hk]
    obtain ⟨w, hw3, _, hcross⟩ := D.hrow_pos_partner_B rB u hu3 hpos
    rw [hrB] at hcross
    let lam : ℝ := (w.1 3 / (w.1 3 + ℓ1.k)) * ((ℓ1.h + ℓ1.k) / (2 * ℓ1.h))
    have hlam_pos : 0 < lam := by
      have hden : 0 < w.1 3 + ℓ1.k := add_pos hw3 ℓ1.hk
      have hh1 : 0 < ℓ1.h := ℓ1.hh
      have hhk : 0 < ℓ1.h + ℓ1.k := add_pos ℓ1.hh ℓ1.hk
      positivity
    refine b8_exclusion_pure (N := N) (hN := hN) k (!ℓ1.ori) onCap1 ht0 fun v hv_le hv_t cap1 t ht => ?_
    let ℓq := if cap1 then ℓ1 else ℓ2
    have hqt : t ∈ paramB D ℓq := by
      cases cap1 <;> rcases ht with rfl | rfl <;> assumption
    have hqB : lockedB ℓq t ∈ D.B' := (Finset.mem_filter.mp hqt).2
    have hqB' : lockedB ℓq t ∈ D.E.filter (fun u => u 3 < 0) := D.hB'_def ▸ hqB
    have hqE : lockedB ℓq t ∈ D.E := (Finset.mem_filter.mp hqB').1
    have hq3 : lockedB ℓq t 3 < 0 := (Finset.mem_filter.mp hqB').2
    have hmem : crossMid4 w.1 (lockedB ℓq t) ∈ convexHull ℝ (Set.range (aprilePolarRows N hN)) :=
      D.hcross_mem _ w.2 _ hqE hw3 hq3
    have hshift : ∀ j : Fin 3, crossMid4 w.1 (lockedB ℓq t) j =
        B8 k j + lam * ((if cap1 then (if !ℓ1.ori then s1pPt t else s1mPt t)
                         else (if !ℓ1.ori then s2pPt t else s2mPt t)) j -
                        (if onCap1 then (if !ℓ1.ori then s1pPt t0 else s1mPt t0)
                         else (if !ℓ1.ori then s2pPt t0 else s2mPt t0)) j) := by
      intro j
      rw [← hcross, hu_eq]
      have hden : w.1 3 + ℓ1.k ≠ 0 := ne_of_gt (add_pos hw3 ℓ1.hk)
      have hh1 : ℓ1.h ≠ 0 := ne_of_gt ℓ1.hh
      have hq_c : lockedB ℓq t j.castSucc = -(ℓ1.k / ℓ1.h) * ℓ1.c0 j + ((ℓ1.h + ℓ1.k) / (2 * ℓ1.h)) *
          (if cap1 then (if !ℓ1.ori then s1pPt t else s1mPt t) else (if !ℓ1.ori then s2pPt t else s2mPt t)) j := by
        rw [lockedB_castSucc]; cases cap1 <;> cases ho : ℓ1.ori <;>
          (have ho2 : ℓ2.ori = _ := hori.symm.trans ho
           simp [ℓq, hs1, hs2, ho, ho2, hh, hk, hc0, curveB])
      have hu_c : lockedB (if onCap1 then ℓ1 else ℓ2) t0 j.castSucc = -(ℓ1.k / ℓ1.h) * ℓ1.c0 j + ((ℓ1.h + ℓ1.k) / (2 * ℓ1.h)) *
          (if onCap1 then (if !ℓ1.ori then s1pPt t0 else s1mPt t0) else (if !ℓ1.ori then s2pPt t0 else s2mPt t0)) j := by
        rw [lockedB_castSucc]; cases onCap1 <;> cases ho : ℓ1.ori <;>
          (have ho2 : ℓ2.ori = _ := hori.symm.trans ho
           simp [hs1, hs2, ho, ho2, hh, hk, hc0, curveB])
      have hq_3 : lockedB ℓq t 3 = -ℓ1.k := by cases cap1 <;> simp [ℓq, lockedB_three, hk]
      have hu_3 : lockedB (if onCap1 then ℓ1 else ℓ2) t0 3 = -ℓ1.k := by
        cases onCap1 <;> simp [lockedB_three, hk]
      have hden' : w.1 3 - -ℓ1.k = w.1 3 + ℓ1.k := by ring
      simp only [crossMid4, hq_c, hu_c, hq_3, hu_3, neg_neg, hden', lam]
      field_simp [hden, hh1]; ring
    have hle1 := hv_le _ hmem
    simp_rw [hshift, mul_add, Finset.sum_add_distrib, hv_t] at hle1
    have hmul_le : lam * (∑ j : Fin 3, v j * (if cap1 then (if !ℓ1.ori then s1pPt t else s1mPt t)
        else (if !ℓ1.ori then s2pPt t else s2mPt t)) j -
      ∑ j : Fin 3, v j * (if onCap1 then (if !ℓ1.ori then s1pPt t0 else s1mPt t0)
        else (if !ℓ1.ori then s2pPt t0 else s2mPt t0)) j) ≤ 0 := by
      have : ∑ j : Fin 3, v j * (lam * ((if cap1 then (if !ℓ1.ori then s1pPt t else s1mPt t)
          else (if !ℓ1.ori then s2pPt t else s2mPt t)) j -
        (if onCap1 then (if !ℓ1.ori then s1pPt t0 else s1mPt t0)
          else (if !ℓ1.ori then s2pPt t0 else s2mPt t0)) j)) =
        lam * (∑ j : Fin 3, v j * (if cap1 then (if !ℓ1.ori then s1pPt t else s1mPt t)
          else (if !ℓ1.ori then s2pPt t else s2mPt t)) j -
        ∑ j : Fin 3, v j * (if onCap1 then (if !ℓ1.ori then s1pPt t0 else s1mPt t0)
          else (if !ℓ1.ori then s2pPt t0 else s2mPt t0)) j) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    nlinarith only [hlam_pos, hmul_le]
  rcases hu with h | h | h | h
  · rcases Finset.mem_image.mp h with ⟨t0, ht0, heq⟩; exact hkillA true t0 (hparamA_bd ℓ1 t0 ht0) heq.symm
  · rcases Finset.mem_image.mp h with ⟨t0, ht0, heq⟩; exact hkillA false t0 (hparamA_bd ℓ2 t0 ht0) heq.symm
  · rcases Finset.mem_image.mp h with ⟨t0, ht0, heq⟩; exact hkillB true t0 (hparamB_bd ℓ1 t0 ht0) heq.symm
  · rcases Finset.mem_image.mp h with ⟨t0, ht0, heq⟩; exact hkillB false t0 (hparamB_bd ℓ2 t0 ht0) heq.symm

end Step36RigidityB8

/-! ## Section 2: Step 3.7 — Exact `-a` Kernel Pullback Contradiction -/

section Step37KernelPullback

/-- **Step 3.7 Main Contradiction (`step37_no_nullity_le_one` — exact `-a` kernel weights):**
    At `N = 1_000_000` and `r' ≤ 4_000_508`, no `NormalizedLiftData N hN r'` (i.e., no
    nonnegative factorization with `r' - rank(T') ≤ 1`) can exist.
    Constructs `z̃⁽ᶜ⁾ = +1` on `A_c*`, **`-a`** (`-(k/h)`, NOT `-1/a`) on `B_c*`, `0` elsewhere,
    verifies `T̃ *ᵥ z̃⁽ᶜ⁾ = 0`, pulls back `z⁽ᶜ⁾ = Λ *ᵥ z̃⁽ᶜ⁾ ∈ ker(T₁)`, and exhibits
    `2 ≤ finrank (ker T₁) = 1`. -/
theorem step37_no_nullity_le_one {N : ℕ} {hN : 2 ≤ N} {r' : ℕ}
    (D : NormalizedLiftData N hN r')
    (hN_eq : N = 1_000_000) (hr' : r' ≤ 4_000_508) : False := by
  classical
  obtain ⟨ℓ1, ℓ2, hs1, hs2, hori, hdisjA, hdisjB, hallA1, hallB1, hallA2, hallB2⟩ :=
    step35_bootstrap_m_zero D hN_eq hr'
  have hspec := aprileTS_spec N hN
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hA1m : (-1 : ℝ) ∈ paramA D ℓ1 := by
    have h := hallA1 i0; cases ho : ℓ1.ori <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
    · rwa [hspec.2.2.2.2.1] at h
    · rwa [hspec.2.2.1] at h
  have hA1p : (1 : ℝ) ∈ paramA D ℓ1 := by
    have h := hallA1 i1; cases ho : ℓ1.ori <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
    · rwa [hspec.2.2.2.2.2.1] at h
    · rwa [hspec.2.2.2.1] at h
  have hB1m : (-1 : ℝ) ∈ paramB D ℓ1 := by
    have h := hallB1 i0; cases ho : ℓ1.ori <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
    · rwa [hspec.2.2.1] at h
    · rwa [hspec.2.2.2.2.1] at h
  have hB1p : (1 : ℝ) ∈ paramB D ℓ1 := by
    have h := hallB1 i1; cases ho : ℓ1.ori <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
    · rwa [hspec.2.2.2.1] at h
    · rwa [hspec.2.2.2.2.2.1] at h
  have hA2m : (-1 : ℝ) ∈ paramA D ℓ2 := by
    have h := hallA2 i0; cases ho : ℓ2.ori <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
    · rwa [hspec.2.2.2.2.1] at h
    · rwa [hspec.2.2.1] at h
  have hA2p : (1 : ℝ) ∈ paramA D ℓ2 := by
    have h := hallA2 i1; cases ho : ℓ2.ori <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
    · rwa [hspec.2.2.2.2.2.1] at h
    · rwa [hspec.2.2.2.1] at h
  have hB2m : (-1 : ℝ) ∈ paramB D ℓ2 := by
    have h := hallB2 i0; cases ho : ℓ2.ori <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
    · rwa [hspec.2.2.1] at h
    · rwa [hspec.2.2.2.2.1] at h
  have hB2p : (1 : ℝ) ∈ paramB D ℓ2 := by
    have h := hallB2 i1; cases ho : ℓ2.ori <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
    · rwa [hspec.2.2.2.1] at h
    · rwa [hspec.2.2.2.2.2.1] at h
  obtain ⟨hh, hk, hc0⟩ := free_z_projective_rigidity D hs1 hs2 hori
    hA1m hA1p hB1m hB1p hA2m hA2p hB2m hB2p
  -- Exact weight `-a` where `a = k / h > 0`
  let a_ratio : ℝ := ℓ1.k / ℓ1.h
  let zt1 : D.E → ℝ := fun u => if u.1 ∈ Aset D ℓ1 then 1 else if u.1 ∈ Bset D ℓ1 then -a_ratio else 0
  let zt2 : D.E → ℝ := fun u => if u.1 ∈ Aset D ℓ2 then 1 else if u.1 ∈ Bset D ℓ2 then -a_ratio else 0
  have hdisjAB : ∀ ℓa ℓb : LockedCurve, Disjoint (Aset D ℓa) (Bset D ℓb) := fun ℓa ℓb =>
    Finset.disjoint_left.mpr fun v h1 h2 => by
      have ha : v ∈ D.A := Aset_subset_A D ℓa h1
      have hb : v ∈ D.B' := Bset_subset_B' D ℓb h2
      rw [D.hA_def] at ha; rw [D.hB'_def] at hb
      linarith [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  -- Helper: any cap point covered by `(a_pt, b_pt) ∈ A × B'` cannot lie in `D.V0` (by `D.hE_extreme`)
  have hnotV0 : ∀ (a_pt b_pt : Fin 4 → ℝ), a_pt ∈ D.A → b_pt ∈ D.B' →
      let p := crossMid4 a_pt b_pt
      (![p 0, p 1, p 2, 0] : Fin 4 → ℝ) ∉ D.V0 := by
    intro a_pt b_pt ha hb p hv0
    rw [D.hA_def] at ha; rw [D.hB'_def] at hb; rw [D.hV0_def] at hv0
    have haE := (Finset.mem_filter.mp ha).1; have ha3 := (Finset.mem_filter.mp ha).2
    have hbE := (Finset.mem_filter.mp hb).1; have hb3 := (Finset.mem_filter.mp hb).2
    have hvE := (Finset.mem_filter.mp hv0).1
    have hden : 0 < a_pt 3 - b_pt 3 := by linarith
    have hseg : (![p 0, p 1, p 2, 0] : Fin 4 → ℝ) ∈ openSegment ℝ a_pt b_pt := by
      refine ⟨(-b_pt 3) / (a_pt 3 - b_pt 3), a_pt 3 / (a_pt 3 - b_pt 3),
        div_pos (by linarith) hden, div_pos ha3 hden, by field_simp [ne_of_gt hden]; ring, ?_⟩
      exact (crossMid4_lifted_eq a_pt b_pt ha3 hb3).symm
    have hext := (D.hE_extreme _ hvE).2 (subset_convexHull ℝ _ haE) (subset_convexHull ℝ _ hbE) hseg
    have h3 := congr_fun hext 3; simp at h3; linarith
  -- Verify `D.Ttilde *ᵥ zt1 = 0` and `D.Ttilde *ᵥ zt2 = 0` row by row
  have hTzt : D.Ttilde *ᵥ zt1 = 0 ∧ D.Ttilde *ᵥ zt2 = 0 := by
    have hrow : ∀ r : Fin (2 * N ^ 2 + 8),
        (∑ u : D.E, D.Ttilde r u * zt1 u = 0) ∧ (∑ u : D.E, D.Ttilde r u * zt2 u = 0) := by
      intro r
      have hr_eq : r = (polarIdx N).symm (polarIdx N r) := (Equiv.symm_apply_apply _ _).symm
      rcases hidx : polarIdx N r with k | ⟨⟨i, j⟩ | ⟨i, j⟩⟩
      · -- `B8` row: `B8_row_exclusion` kills every nonzero entry of `zt1` and `zt2`
        rw [hidx] at hr_eq; subst hr_eq
        constructor <;> refine Finset.sum_eq_zero fun u _ => ?_
        · by_cases h1 : u.1 ∈ Aset D ℓ1
          · rw [B8_row_exclusion D hs1 hs2 hori hh hk hc0 hA1m hA1p hB1m hB1p hA2m hA2p hB2m hB2p k u (Or.inl h1), zero_mul]
          · by_cases h2 : u.1 ∈ Bset D ℓ1
            · rw [B8_row_exclusion D hs1 hs2 hori hh hk hc0 hA1m hA1p hB1m hB1p hA2m hA2p hB2m hB2p k u (Or.inr (Or.inr (Or.inl h2))), zero_mul]
            · simp [zt1, h1, h2]
        · by_cases h1 : u.1 ∈ Aset D ℓ2
          · rw [B8_row_exclusion D hs1 hs2 hori hh hk hc0 hA1m hA1p hB1m hB1p hA2m hA2p hB2m hB2p k u (Or.inr (Or.inl h1)), zero_mul]
          · by_cases h2 : u.1 ∈ Bset D ℓ2
            · rw [B8_row_exclusion D hs1 hs2 hori hh hk hc0 hA1m hA1p hB1m hB1p hA2m hA2p hB2m hB2p k u (Or.inr (Or.inr (Or.inr h2))), zero_mul]
            · simp [zt2, h1, h2]
      · -- `P₁°` cap row: unique support `{a_pt, b_pt} ⊆ A₁* × B₁*`!
        rw [hidx] at hr_eq; subst hr_eq
        let x := if ℓ1.ori then aprileT N hN i else aprileS N hN j
        let y := if ℓ1.ori then aprileS N hN j else aprileT N hN i
        have hx : x ∈ paramA D ℓ1 := by
          dsimp [x]; cases ho : ℓ1.ori
          · simpa [ho] using hallA1 j
          · simpa [ho] using hallA1 i
        have hy : y ∈ paramB D ℓ1 := by
          dsimp [y]; cases ho : ℓ1.ori
          · simpa [ho] using hallB1 i
          · simpa [ho] using hallB1 j
        let a_pt := lockedA ℓ1 x; let b_pt := lockedB ℓ1 y
        have ha_mem : a_pt ∈ Aset D ℓ1 := Finset.mem_image_of_mem _ hx
        have hb_mem : b_pt ∈ Bset D ℓ1 := Finset.mem_image_of_mem _ hy
        have haA : a_pt ∈ D.A := Aset_subset_A D ℓ1 ha_mem
        have hbB : b_pt ∈ D.B' := Bset_subset_B' D ℓ1 hb_mem
        have hcross : crossMid4 a_pt b_pt = aprilePolarRows N hN ((polarIdx N).symm (Sum.inr (Sum.inl (i, j)))) := by
          rw [aprilePolarRows_cap1, crossMid4_locked, hs1]
          cases ho : ℓ1.ori <;> simp [x, y, ho, capPt]
        have hsupp := D.hrow_support _ a_pt b_pt (by rw [← hcross]; exact hnotV0 a_pt b_pt haA hbB) haA hbB hcross
        have haE : a_pt ∈ D.E := by have h := haA; rw [D.hA_def] at h; exact (Finset.mem_filter.mp h).1
        have hbE : b_pt ∈ D.E := by have h := hbB; rw [D.hB'_def] at h; exact (Finset.mem_filter.mp h).1
        let ua : D.E := ⟨a_pt, haE⟩; let ub : D.E := ⟨b_pt, hbE⟩
        have huab : ua ≠ ub := fun h => by
          have h3 := congr_fun (congr_arg Subtype.val h) 3
          dsimp [ua, ub, a_pt, b_pt] at h3; rw [lockedA_three, lockedB_three] at h3; linarith [ℓ1.hh, ℓ1.hk]
        have hsum_pair : ∀ f : D.E → ℝ,
            ∑ u : D.E, D.Ttilde ((polarIdx N).symm (Sum.inr (Sum.inl (i, j)))) u * f u =
              D.Ttilde ((polarIdx N).symm (Sum.inr (Sum.inl (i, j)))) ua * f ua +
              D.Ttilde ((polarIdx N).symm (Sum.inr (Sum.inl (i, j)))) ub * f ub := fun f => by
          have hpair := Finset.sum_pair (f := fun u : D.E =>
            D.Ttilde ((polarIdx N).symm (Sum.inr (Sum.inl (i, j)))) u * f u) huab
          rw [← hpair]; symm
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          rw [hsupp.2.2 u (fun h => hu.1 (Subtype.ext h)) (fun h => hu.2 (Subtype.ext h)), zero_mul]
        constructor
        · rw [hsum_pair zt1, hsupp.1 ua rfl, hsupp.2.1 ub rfl]
          have hza : zt1 ua = 1 := by dsimp [zt1, ua]; exact if_pos ha_mem
          have hzb : zt1 ub = -a_ratio := by
            have hnotA : b_pt ∉ Aset D ℓ1 := Finset.disjoint_right.mp (hdisjAB ℓ1 ℓ1) hb_mem
            dsimp [zt1, ub]; rw [if_neg hnotA, if_pos hb_mem]
          rw [hza, hzb]; dsimp only [a_pt, b_pt, a_ratio]
          rw [lockedA_three, lockedB_three]
          have hh1 : ℓ1.h ≠ 0 := ne_of_gt ℓ1.hh
          have hden : ℓ1.h - -ℓ1.k ≠ 0 := by linarith [ℓ1.hh, ℓ1.hk]
          field_simp [hh1, hden]; ring
        · rw [hsum_pair zt2]
          have hza : zt2 ua = 0 := by
            have h1 : a_pt ∉ Aset D ℓ2 := Finset.disjoint_left.mp hdisjA ha_mem
            have h2 : a_pt ∉ Bset D ℓ2 := Finset.disjoint_left.mp (hdisjAB ℓ1 ℓ2) ha_mem
            dsimp [zt2, ua]; rw [if_neg h1, if_neg h2]
          have hzb : zt2 ub = 0 := by
            have h1 : b_pt ∉ Aset D ℓ2 := Finset.disjoint_right.mp (hdisjAB ℓ2 ℓ1) hb_mem
            have h2 : b_pt ∉ Bset D ℓ2 := Finset.disjoint_left.mp hdisjB hb_mem
            dsimp [zt2, ub]; rw [if_neg h1, if_neg h2]
          rw [hza, hzb]; ring
      · -- `P₂°` cap row: unique support `{a_pt, b_pt} ⊆ A₂* × B₂*`!
        rw [hidx] at hr_eq; subst hr_eq
        let x := if ℓ2.ori then aprileT N hN i else aprileS N hN j
        let y := if ℓ2.ori then aprileS N hN j else aprileT N hN i
        have hx : x ∈ paramA D ℓ2 := by
          dsimp [x]; cases ho : ℓ2.ori
          · simpa [ho] using hallA2 j
          · simpa [ho] using hallA2 i
        have hy : y ∈ paramB D ℓ2 := by
          dsimp [y]; cases ho : ℓ2.ori
          · simpa [ho] using hallB2 i
          · simpa [ho] using hallB2 j
        let a_pt := lockedA ℓ2 x; let b_pt := lockedB ℓ2 y
        have ha_mem : a_pt ∈ Aset D ℓ2 := Finset.mem_image_of_mem _ hx
        have hb_mem : b_pt ∈ Bset D ℓ2 := Finset.mem_image_of_mem _ hy
        have haA : a_pt ∈ D.A := Aset_subset_A D ℓ2 ha_mem
        have hbB : b_pt ∈ D.B' := Bset_subset_B' D ℓ2 hb_mem
        have hcross : crossMid4 a_pt b_pt = aprilePolarRows N hN ((polarIdx N).symm (Sum.inr (Sum.inr (i, j)))) := by
          rw [aprilePolarRows_cap2, crossMid4_locked, hs2]
          cases ho : ℓ2.ori <;> simp [x, y, ho, capPt]
        have hsupp := D.hrow_support _ a_pt b_pt (by rw [← hcross]; exact hnotV0 a_pt b_pt haA hbB) haA hbB hcross
        have haE : a_pt ∈ D.E := by have h := haA; rw [D.hA_def] at h; exact (Finset.mem_filter.mp h).1
        have hbE : b_pt ∈ D.E := by have h := hbB; rw [D.hB'_def] at h; exact (Finset.mem_filter.mp h).1
        let ua : D.E := ⟨a_pt, haE⟩; let ub : D.E := ⟨b_pt, hbE⟩
        have huab : ua ≠ ub := fun h => by
          have h3 := congr_fun (congr_arg Subtype.val h) 3
          dsimp [ua, ub, a_pt, b_pt] at h3; rw [lockedA_three, lockedB_three] at h3; linarith [ℓ2.hh, ℓ2.hk]
        have hsum_pair : ∀ f : D.E → ℝ,
            ∑ u : D.E, D.Ttilde ((polarIdx N).symm (Sum.inr (Sum.inr (i, j)))) u * f u =
              D.Ttilde ((polarIdx N).symm (Sum.inr (Sum.inr (i, j)))) ua * f ua +
              D.Ttilde ((polarIdx N).symm (Sum.inr (Sum.inr (i, j)))) ub * f ub := fun f => by
          have hpair := Finset.sum_pair (f := fun u : D.E =>
            D.Ttilde ((polarIdx N).symm (Sum.inr (Sum.inr (i, j)))) u * f u) huab
          rw [← hpair]; symm
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          rw [hsupp.2.2 u (fun h => hu.1 (Subtype.ext h)) (fun h => hu.2 (Subtype.ext h)), zero_mul]
        constructor
        · rw [hsum_pair zt1]
          have hza : zt1 ua = 0 := by
            have h1 : a_pt ∉ Aset D ℓ1 := Finset.disjoint_right.mp hdisjA ha_mem
            have h2 : a_pt ∉ Bset D ℓ1 := Finset.disjoint_left.mp (hdisjAB ℓ2 ℓ1) ha_mem
            dsimp [zt1, ua]; rw [if_neg h1, if_neg h2]
          have hzb : zt1 ub = 0 := by
            have h1 : b_pt ∉ Aset D ℓ1 := Finset.disjoint_right.mp (hdisjAB ℓ1 ℓ2) hb_mem
            have h2 : b_pt ∉ Bset D ℓ1 := Finset.disjoint_right.mp hdisjB hb_mem
            dsimp [zt1, ub]; rw [if_neg h1, if_neg h2]
          rw [hza, hzb]; ring
        · rw [hsum_pair zt2, hsupp.1 ua rfl, hsupp.2.1 ub rfl]
          have hza : zt2 ua = 1 := by dsimp [zt2, ua]; exact if_pos ha_mem
          have hzb : zt2 ub = -a_ratio := by
            have hnotA : b_pt ∉ Aset D ℓ2 := Finset.disjoint_right.mp (hdisjAB ℓ2 ℓ2) hb_mem
            dsimp [zt2, ub]; rw [if_neg hnotA, if_pos hb_mem]
          rw [hza, hzb]; dsimp only [a_pt, b_pt, a_ratio]
          rw [lockedA_three, lockedB_three, hh, hk]
          have hh2 : ℓ2.h ≠ 0 := ne_of_gt ℓ2.hh
          have hden : ℓ2.h - -ℓ2.k ≠ 0 := by linarith [ℓ2.hh, ℓ2.hk]
          field_simp [hh2, hden]; ring
    exact ⟨funext fun r => (hrow r).1, funext fun r => (hrow r).2⟩
  -- Pull back `z1 = Λ *ᵥ zt1`, `z2 = Λ *ᵥ zt2 ∈ ker(T₁)` and extract `I₂` via `D.hΛ_exact`!
  let z1 : Fin D.r₁ → ℝ := D.Λ *ᵥ zt1
  let z2 : Fin D.r₁ → ℝ := D.Λ *ᵥ zt2
  have hz1_ker : z1 ∈ LinearMap.ker D.T₁.mulVecLin := by
    rw [LinearMap.mem_ker]; change D.T₁ *ᵥ (D.Λ *ᵥ zt1) = 0
    rw [Matrix.mulVec_mulVec, ← D.hTtilde_eq]; exact hTzt.1
  have hz2_ker : z2 ∈ LinearMap.ker D.T₁.mulVecLin := by
    rw [LinearMap.mem_ker]; change D.T₁ *ᵥ (D.Λ *ᵥ zt2) = 0
    rw [Matrix.mulVec_mulVec, ← D.hTtilde_eq]; exact hTzt.2
  have hu1_mem : lockedA ℓ1 (-1) ∈ Aset D ℓ1 := Finset.mem_image_of_mem _ hA1m
  have hu2_mem : lockedA ℓ2 (-1) ∈ Aset D ℓ2 := Finset.mem_image_of_mem _ hA2m
  have hu1E : lockedA ℓ1 (-1) ∈ D.E := by
    have h := Aset_subset_A D ℓ1 hu1_mem; rw [D.hA_def] at h; exact (Finset.mem_filter.mp h).1
  have hu2E : lockedA ℓ2 (-1) ∈ D.E := by
    have h := Aset_subset_A D ℓ2 hu2_mem; rw [D.hA_def] at h; exact (Finset.mem_filter.mp h).1
  let u1 : D.E := ⟨lockedA ℓ1 (-1), hu1E⟩
  let u2 : D.E := ⟨lockedA ℓ2 (-1), hu2E⟩
  obtain ⟨l1, hl1⟩ := D.hΛ_exact u1
  obtain ⟨l2, hl2⟩ := D.hΛ_exact u2
  have hz1_l1 : z1 l1 = 1 := by
    change ∑ u' : D.E, D.Λ l1 u' * zt1 u' = 1
    simp only [hl1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp [zt1, u1]; exact if_pos hu1_mem
  have hz2_l1 : z2 l1 = 0 := by
    change ∑ u' : D.E, D.Λ l1 u' * zt2 u' = 0
    simp only [hl1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1 : lockedA ℓ1 (-1) ∉ Aset D ℓ2 := Finset.disjoint_left.mp hdisjA hu1_mem
    have h2 : lockedA ℓ1 (-1) ∉ Bset D ℓ2 := Finset.disjoint_left.mp (hdisjAB ℓ1 ℓ2) hu1_mem
    dsimp [zt2, u1]; rw [if_neg h1, if_neg h2]
  have hz1_l2 : z1 l2 = 0 := by
    change ∑ u' : D.E, D.Λ l2 u' * zt1 u' = 0
    simp only [hl2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1 : lockedA ℓ2 (-1) ∉ Aset D ℓ1 := Finset.disjoint_right.mp hdisjA hu2_mem
    have h2 : lockedA ℓ2 (-1) ∉ Bset D ℓ1 := Finset.disjoint_left.mp (hdisjAB ℓ2 ℓ1) hu2_mem
    dsimp [zt1, u2]; rw [if_neg h1, if_neg h2]
  have hz2_l2 : z2 l2 = 1 := by
    change ∑ u' : D.E, D.Λ l2 u' * zt2 u' = 1
    simp only [hl2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp [zt2, u2]; exact if_pos hu2_mem
  let v : Fin 2 → LinearMap.ker D.T₁.mulVecLin := ![⟨z1, hz1_ker⟩, ⟨z2, hz2_ker⟩]
  have hLI : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 := congr_fun (congr_arg Subtype.val hc) l1
    have h2 := congr_fun (congr_arg Subtype.val hc) l2
    simp [Fin.sum_univ_two, v, hz1_l1, hz2_l1, hz1_l2, hz2_l2] at h1 h2
    intro idx; fin_cases idx
    · exact h1
    · exact h2
  have hcard_le : 2 ≤ Module.finrank ℝ (LinearMap.ker D.T₁.mulVecLin) := by
    have h := hLI.fintype_card_le_finrank
    simpa using h
  have := D.hker_dim; omega

end Step37KernelPullback

/-! ## Section 3: Theorem 3 (Explicit 3D Counterexample) & Theorem 4 (Linear Gap `> 10⁻⁴ t`) -/

section Theorems3And4

/-- Opaque definition of `N₀ = 1_000_000` to keep `Fin (2 * N₀² + 8)` fast during elaboration. -/
def aprileN0 : ℕ := 1_000_000

lemma aprileN0_eq : aprileN0 = 1_000_000 := rfl

lemma aprileN0_ge_two : 2 ≤ aprileN0 := by unfold aprileN0; omega

/-- The explicit 3-polytope `P₀ := P_{10⁶}` refuting Aprile's `xd(P, k)` Conjecture. -/
noncomputable def aprileCounterexampleP0 :
    PolytopeRep 3 (2 * aprileN0 ^ 2 + 8) (aprileVertCount aprileN0 aprileN0_ge_two) :=
  aprilePolytope aprileN0 aprileN0_ge_two

/-- **Theorem 3 (Explicit 3D Counterexample to Manuel Aprile's Cargèse 2022 `xd(P, k)` Conjecture):**
    For `P₀ = aprileCounterexampleP0` (`N₀ = 1_000_000`, `s = 500`, `4N₀ + 8 = 4_000_008`,
    `r_max = 4_000_508`):
    1. Every nonnegative factorization `S(P₀) = T' U'` of size `r' ≤ 4_000_508` satisfies
       `2 ≤ r' - rank(T')`.
    2. `xdExtra P₀ 4_000_008 = 1` (and `xdExtra P₀ k = 1` for all `k ∈ [4_000_008, 4_000_508]`).
    3. For every `k` with `4_000_008 ≤ k ≤ 4_000_508` (so `k ≤ m(P₀) = 2 N₀² + 8`),
       `xdExtra P₀ k < gammaAprile (slackMatrix P₀) k` (and `gammaAprile` coincides with the
       exact size-`k` padding definition by `gammaAprile_padding_eq`). -/
theorem theorem3_aprile_disproof :
    (∀ (r' : ℕ) (F : NonnegFact (slackMatrix aprileCounterexampleP0) r'),
      r' ≤ 4_000_508 → 2 ≤ r' - F.T.rank) ∧
    xdExtra aprileCounterexampleP0 4_000_008 = 1 ∧
    (∀ k : ℕ, 4_000_008 ≤ k → k ≤ 4_000_508 →
      xdExtra aprileCounterexampleP0 k < gammaAprile (slackMatrix aprileCounterexampleP0) k) := by
  have hN_eq : aprileN0 = 1_000_000 := aprileN0_eq
  have h1 : ∀ (r' : ℕ) (F : NonnegFact (slackMatrix aprileCounterexampleP0) r'),
      r' ≤ 4_000_508 → 2 ≤ r' - F.T.rank := by
    intro r' F hr'
    by_contra hlt
    have hnull : r' - F.T.rank ≤ 1 := by omega
    have hr'_lt : r' < 2 * aprileN0 ^ 2 + 8 := by rw [hN_eq]; omega
    obtain ⟨D⟩ := step32_normalized_lift_and_graphs aprileN0 aprileN0_ge_two F hr'_lt hnull
    exact step37_no_nullity_le_one D hN_eq hr'
  have hxd_le : ∀ k : ℕ, 4_000_008 ≤ k → xdExtra aprileCounterexampleP0 k ≤ 1 := by
    intro k hk
    obtain ⟨r₀, hr₀, F₀, hkd₀⟩ := aprilePolytope_exists_fact_le_one aprileN0 aprileN0_ge_two
    have hr₀' : r₀ ≤ k := by rw [hN_eq] at hr₀; omega
    rw [theorem1_xd_extra_eq aprileCounterexampleP0 k
      (aprilePolytope_hasStrictInterior aprileN0 aprileN0_ge_two) (by omega)]
    have hmem : kerInterColDim F₀.T F₀.U ∈
        {dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix aprileCounterexampleP0) r),
          r ≤ k ∧ dim = kerInterColDim F.T F.U} :=
      ⟨r₀, F₀, hr₀', rfl⟩
    exact (Nat.sInf_le hmem).trans hkd₀
  have hxd_ge : ∀ k : ℕ, 4_000_008 ≤ k → k ≤ 4_000_508 → 1 ≤ xdExtra aprileCounterexampleP0 k := by
    intro k hk1 hk2
    rw [theorem1_xd_extra_eq aprileCounterexampleP0 k
      (aprilePolytope_hasStrictInterior aprileN0 aprileN0_ge_two) (by omega)]
    obtain ⟨r₀, hr₀, F₀, _⟩ := aprilePolytope_exists_fact_le_one aprileN0 aprileN0_ge_two
    have hne : ({dim : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix aprileCounterexampleP0) r),
        r ≤ k ∧ dim = kerInterColDim F.T F.U}).Nonempty :=
      ⟨kerInterColDim F₀.T F₀.U, r₀, F₀, by rw [hN_eq] at hr₀; omega, rfl⟩
    obtain ⟨r, F, hrk, hdim⟩ := Nat.sInf_mem hne
    rw [hdim]
    by_contra h0
    have hz : kerInterColDim F.T F.U = 0 := by omega
    have hge := rank_four_implies_r_ge_m aprileN0 aprileN0_ge_two F hz
    rw [hN_eq] at hge; omega
  refine ⟨h1, le_antisymm (hxd_le 4_000_008 le_rfl) (hxd_ge 4_000_008 le_rfl (by omega)), fun k hk1 hk2 => ?_⟩
  have hle1 : xdExtra aprileCounterexampleP0 k ≤ 1 := hxd_le k hk1
  have hge2 : 2 ≤ gammaAprile (slackMatrix aprileCounterexampleP0) k := by
    unfold gammaAprile
    obtain ⟨r₀, hr₀, F₀, _⟩ := aprilePolytope_exists_fact_le_one aprileN0 aprileN0_ge_two
    have hne : ({d : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix aprileCounterexampleP0) r),
        r ≤ k ∧ d = r - F.T.rank}).Nonempty :=
      ⟨r₀ - F₀.T.rank, r₀, F₀, by rw [hN_eq] at hr₀; omega, rfl⟩
    obtain ⟨r, F, hrk, hdim⟩ := Nat.sInf_mem hne
    rw [hdim]
    exact h1 r F (by omega)
  omega

/-- **Theorem 4A (Global Affine Minorant on `P₀`):**
    For EVERY nonnegative factorization `S(P₀) = T U` of arbitrary size `r : ℕ` (three regimes:
    `r ≤ 4_000_508`, `4_000_508 < r < 2 N₀² + 8`, and `r ≥ 2 N₀² + 8`):
    `2 - r / 4_000_508 ≤ r - rank(T)`. -/
theorem theorem4_global_affine_minorant :
    ∀ (r : ℕ) (F : NonnegFact (slackMatrix aprileCounterexampleP0) r),
      (2 : ℝ) - (r : ℝ) / (4_000_508 : ℝ) ≤ ((r - F.T.rank : ℕ) : ℝ) := by
  intro r F
  by_cases hr1 : r ≤ 4_000_508
  · have h2 : (2 : ℝ) ≤ ((r - F.T.rank : ℕ) : ℝ) := by
      exact_mod_cast theorem3_aprile_disproof.1 r F hr1
    have hrnn : (0 : ℝ) ≤ (r : ℝ) / (4_000_508 : ℝ) := by positivity
    linarith
  · by_cases hr2 : r < 2 * aprileN0 ^ 2 + 8
    · have h1 : (1 : ℝ) ≤ ((r - F.T.rank : ℕ) : ℝ) := by
        exact_mod_cast aprilePolytope_nullity_ge_one aprileN0 aprileN0_ge_two F hr2
      have hrgt : (4_000_508 : ℝ) < (r : ℝ) := by exact_mod_cast (show 4_000_508 < r by omega)
      have hdiv : (1 : ℝ) < (r : ℝ) / (4_000_508 : ℝ) := (one_lt_div (by norm_num)).mpr hrgt
      linarith
    · have hnn : (0 : ℝ) ≤ ((r - F.T.rank : ℕ) : ℝ) := Nat.cast_nonneg _
      have hge : 2 * 4_000_508 ≤ r := by rw [aprileN0_eq] at hr2; omega
      have hgeR : (2 * 4_000_508 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hge
      have hdiv : (2 : ℝ) ≤ (r : ℝ) / (4_000_508 : ℝ) :=
        (le_div_iff₀ (by norm_num)).mpr (by linarith)
      linarith

/-- **Theorem 4B (Linear Gap `γ_Aprile(S(P_t), k_t) - xd_extra(P_t, k_t) > 10⁻⁴ t` for ALL `t ≥ 1`):**
    For every `t ≥ 1`, letting `P_t := P₀^{*t}` be the `t`-fold free join of `P₀ = P_{10⁶}`
    (dimension `4t - 1`) and `k_t := t * 4_000_008`:
    1. `xdExtra P_t k_t ≤ t`.
    2. `(500 / 4_000_508 : ℝ) * (t : ℝ) ≤ (gammaAprile (slackMatrix P_t) k_t : ℝ) - (xdExtra P_t k_t : ℝ)`.
    3. `(1 / 10_000 : ℝ) * (t : ℝ) < (gammaAprile (slackMatrix P_t) k_t : ℝ) - (xdExtra P_t k_t : ℝ)`.
    4. `k_t ≤ t * (2 * aprileN0 ^ 2 + 8)` (so `gammaAprile` coincides with the exact size-`k_t`
       padding definition by `gammaAprile_padding_eq`). -/
theorem theorem4_linear_gap :
    ∀ (t : ℕ) (ht : 1 ≤ t),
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
      k_t ≤ t * (2 * aprileN0 ^ 2 + 8) := by
  intro t ht
  dsimp only
  set P_t := freeJoinPolytope t ht aprileCounterexampleP0
    (aprilePolytope_b_eq_one aprileN0 aprileN0_ge_two)
    (aprilePolytope_zero_int aprileN0 aprileN0_ge_two)
    (aprilePolytope_zero_pos_comb aprileN0 aprileN0_ge_two)
  set k_t := t * 4_000_008
  obtain ⟨r₀, hr₀, F₀, _⟩ := aprilePolytope_exists_fact_le_one aprileN0 aprileN0_ge_two
  have hr₀_le : r₀ ≤ 4_000_008 := by rw [aprileN0_eq] at hr₀; omega
  have hxd_t : xdExtra P_t k_t ≤ t := by
    have hsub := xdExtra_freeJoin_le t ht (k₀ := 4_000_008) (by omega) aprileCounterexampleP0
      (aprilePolytope_b_eq_one aprileN0 aprileN0_ge_two)
      (aprilePolytope_zero_int aprileN0 aprileN0_ge_two)
      (aprilePolytope_zero_pos_comb aprileN0 aprileN0_ge_two)
      ⟨r₀, hr₀_le, ⟨F₀⟩⟩
    rw [theorem3_aprile_disproof.2.1, mul_one] at hsub
    exact hsub
  have hS_eq : slackMatrix P_t = blockDiag t (slackMatrix aprileCounterexampleP0) :=
    slackMatrix_freeJoin_eq_blockDiag t ht aprileCounterexampleP0
      (aprilePolytope_b_eq_one aprileN0 aprileN0_ge_two)
      (aprilePolytope_zero_int aprileN0 aprileN0_ge_two)
      (aprilePolytope_zero_pos_comb aprileN0 aprileN0_ge_two)
  let F_blk : NonnegFact (slackMatrix P_t) (t * r₀) :=
    { T := blockDiag t F₀.T
      U := blockDiag t F₀.U
      T_nonneg := blockDiag_nonneg t F₀.T_nonneg
      U_nonneg := blockDiag_nonneg t F₀.U_nonneg
      mul_eq := by rw [blockDiag_mul, F₀.mul_eq]; exact hS_eq.symm }
  have hne : ({d : ℕ | ∃ (r : ℕ) (F : NonnegFact (slackMatrix P_t) r),
      r ≤ k_t ∧ d = r - F.T.rank}).Nonempty :=
    ⟨t * r₀ - F_blk.T.rank, t * r₀, F_blk, Nat.mul_le_mul_left t hr₀_le, rfl⟩
  obtain ⟨r, F, hr_le, hgam_eq⟩ := Nat.sInf_mem hne
  have hgam_val : gammaAprile (slackMatrix P_t) k_t = r - F.T.rank := hgam_eq
  let F_bd : NonnegFact (blockDiag t (slackMatrix aprileCounterexampleP0)) r :=
    { T := F.T
      U := F.U
      T_nonneg := F.T_nonneg
      U_nonneg := F.U_nonneg
      mul_eq := F.mul_eq.trans hS_eq }
  obtain ⟨r_a, F_a, hsum_r, hsum_null⟩ :=
    blockDiag_factorization_decompose ht (slackMatrix aprileCounterexampleP0) F_bd
  have hsum_aff : ∑ a : Fin t, ((2 : ℝ) - (r_a a : ℝ) / (4_000_508 : ℝ)) ≤
      ∑ a : Fin t, ((r_a a - (F_a a).T.rank : ℕ) : ℝ) :=
    Finset.sum_le_sum fun a _ => theorem4_global_affine_minorant (r_a a) (F_a a)
  have hlhs : ∑ a : Fin t, ((2 : ℝ) - (r_a a : ℝ) / (4_000_508 : ℝ)) =
      2 * (t : ℝ) - ((∑ a : Fin t, r_a a : ℕ) : ℝ) / (4_000_508 : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, ← Nat.cast_sum]; ring
  have hsum_r_le : ((∑ a : Fin t, r_a a : ℕ) : ℝ) ≤ (t : ℝ) * (4_000_008 : ℝ) := by
    have hnat : ∑ a : Fin t, r_a a ≤ t * 4_000_008 := hsum_r.trans hr_le
    exact_mod_cast hnat
  have hsum_null_le : (∑ a : Fin t, ((r_a a - (F_a a).T.rank : ℕ) : ℝ)) ≤
      ((r - F.T.rank : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hsum_null
  have hgam_lb : 2 * (t : ℝ) - ((t : ℝ) * (4_000_008 : ℝ)) / (4_000_508 : ℝ) ≤
      (gammaAprile (slackMatrix P_t) k_t : ℝ) := by
    rw [hgam_val]
    have hdiv_le : ((∑ a : Fin t, r_a a : ℕ) : ℝ) / (4_000_508 : ℝ) ≤
        ((t : ℝ) * (4_000_008 : ℝ)) / (4_000_508 : ℝ) :=
      div_le_div_of_nonneg_right hsum_r_le (by norm_num)
    linarith [hlhs, hsum_aff, hsum_null_le]
  have hxd_R : (xdExtra P_t k_t : ℝ) ≤ (t : ℝ) := by exact_mod_cast hxd_t
  have hgap : (500 / 4_000_508 : ℝ) * (t : ℝ) ≤
      (gammaAprile (slackMatrix P_t) k_t : ℝ) - (xdExtra P_t k_t : ℝ) := by
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap_strict : (1 / 10_000 : ℝ) * (t : ℝ) <
      (gammaAprile (slackMatrix P_t) k_t : ℝ) - (xdExtra P_t k_t : ℝ) := by
    nlinarith only [hgap, ht_pos]
  have hkm : k_t ≤ t * (2 * aprileN0 ^ 2 + 8) :=
    Nat.mul_le_mul_left t (by rw [aprileN0_eq]; omega)
  exact ⟨hxd_t, hgap, hgap_strict, hkm⟩

end Theorems3And4

end

end AprileXd
