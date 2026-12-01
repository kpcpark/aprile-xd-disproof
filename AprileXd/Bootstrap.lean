import AprileXd.Rigidity

/-!
# AprileXd.Bootstrap: Two-Sided Lens Disjointness, KST/AM-GM Bounds,
  and Bootstrap `m = 0` Rigidity (Steps 3.4–3.5)

## Module Scope (`AprileXd`)
1. **Step 3.4 (Two-Sided Lens Disjointness, KST, Polynomial AM-GM & Maximal Curves):**
   `two_sided_lens_disjoint`, zero-`rpow` `kst_k33_free_bound`, polynomial AM-GM
   `108(a+b)^5 ≥ 3125 a³ b²`, and `step34_maximal_curves` at `N₀ = 1_000_000, s = 500`
   yielding maximal curves `ℓ₁*, ℓ₂*` with interior counts `m_c° + n_c° ≥ 1_838_324`
   and parameter counts `≥ 838_328` (missing count `≤ 161_672 < N₀ / 4`).
2. **Step 3.5 (Orientation Locking, Zero Cross-Edges, `R`-Degree `≤ 2`, Bootstrap `m = 0`):**
   `step35_sign_and_cross_x2`, `R_deg_le_two_A`, `R_deg_le_two_B`, and `step35_bootstrap_m_zero`.
-/

namespace AprileXd

open Finset Matrix

noncomputable section

/-! ## Section 1: Step 3.4 — Two-Sided Lens Disjointness, KST, Polynomial AM-GM & Interior Curve Counts `S_c°/M_c°` -/

section Step34LensKST

/-- Parameter set `paramA D ℓ ⊆ T_N` (or `S_N`) realized in `D.A` on curve `ℓ`. -/
noncomputable def paramA {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r')
    (ℓ : LockedCurve) : Finset ℝ := by
  classical
  exact (Finset.univ.image (if ℓ.ori then aprileT N hN else aprileS N hN)).filter
    (fun x => lockedA ℓ x ∈ D.A)

/-- Parameter set `paramB D ℓ ⊆ S_N` (or `T_N`) realized in `D.B'` on curve `ℓ`. -/
noncomputable def paramB {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r')
    (ℓ : LockedCurve) : Finset ℝ := by
  classical
  exact (Finset.univ.image (if ℓ.ori then aprileS N hN else aprileT N hN)).filter
    (fun y => lockedB ℓ y ∈ D.B')

/-- Interior of a finite real set: remove the global minimum and maximum (when nonempty). -/
noncomputable def interiorFinset (S : Finset ℝ) : Finset ℝ := by
  classical
  exact S.filter fun x => (∃ xlo ∈ S, xlo < x) ∧ (∃ xhi ∈ S, x < xhi)

lemma interiorFinset_subset (S : Finset ℝ) : interiorFinset S ⊆ S :=
  Finset.filter_subset _ _

lemma card_interiorFinset_add_two_ge (S : Finset ℝ) : S.card ≤ (interiorFinset S).card + 2 := by
  classical
  by_cases hne : S.Nonempty
  · let xlo := S.min' hne
    let xhi := S.max' hne
    have hsub : S ⊆ interiorFinset S ∪ {xlo, xhi} := by
      intro x hx
      by_cases h1 : x = xlo
      · exact Finset.mem_union_right _ (by simp [h1])
      · by_cases h2 : x = xhi
        · exact Finset.mem_union_right _ (by simp [h2])
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩)
          · exact ⟨xlo, Finset.min'_mem S hne, lt_of_le_of_ne (Finset.min'_le S x hx) (Ne.symm h1)⟩
          · exact ⟨xhi, Finset.max'_mem S hne, lt_of_le_of_ne (Finset.le_max' S x hx) h2⟩
    have hle := Finset.card_le_card hsub
    have hu := Finset.card_union_le (interiorFinset S) {xlo, xhi}
    have h2 : ({xlo, xhi} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; simp

lemma card_interiorFinset_add_two_le (S : Finset ℝ) (h2 : 2 ≤ S.card) :
    (interiorFinset S).card + 2 ≤ S.card := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let xlo := S.min' hne
  let xhi := S.max' hne
  have hlt : xlo < xhi := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hu1 := Finset.min'_le S u hu
    have hu2 := Finset.le_max' S u hu
    have hv1 := Finset.min'_le S v hv
    have hv2 := Finset.le_max' S v hv
    rcases lt_or_gt_of_ne huv with h | h <;> linarith
  have hsub : interiorFinset S ∪ {xlo, xhi} ⊆ S := by
    refine Finset.union_subset (interiorFinset_subset _) ?_
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.min'_mem S hne
    · exact Finset.max'_mem S hne
  have hdisj : Disjoint (interiorFinset S) {xlo, xhi} := by
    rw [Finset.disjoint_right]
    intro x hx hmem
    rcases Finset.mem_filter.mp hmem with ⟨_, ⟨a, ha, ha_lt⟩, ⟨b, hb, hb_gt⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · linarith [Finset.min'_le S a ha]
    · linarith [Finset.le_max' S b hb]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (ne_of_lt hlt)] at hcard
  exact hcard

/-- Full and interior curve vertex sets `A_ℓ, B_ℓ, A_ℓ°, B_ℓ°`. -/
noncomputable def Aset {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r')
    (ℓ : LockedCurve) : Finset (Fin 4 → ℝ) := (paramA D ℓ).image (lockedA ℓ)

noncomputable def Bset {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r')
    (ℓ : LockedCurve) : Finset (Fin 4 → ℝ) := (paramB D ℓ).image (lockedB ℓ)

noncomputable def Aint {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r')
    (ℓ : LockedCurve) : Finset (Fin 4 → ℝ) := (interiorFinset (paramA D ℓ)).image (lockedA ℓ)

noncomputable def Bint {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r')
    (ℓ : LockedCurve) : Finset (Fin 4 → ℝ) := (interiorFinset (paramB D ℓ)).image (lockedB ℓ)

lemma Aset_subset_A {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r') (ℓ : LockedCurve) :
    Aset D ℓ ⊆ D.A := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  exact (Finset.mem_filter.mp hx).2

lemma Bset_subset_B' {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r') (ℓ : LockedCurve) :
    Bset D ℓ ⊆ D.B' := by
  intro b hb
  rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
  exact (Finset.mem_filter.mp hy).2

lemma Aint_subset_Aset {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r') (ℓ : LockedCurve) :
    Aint D ℓ ⊆ Aset D ℓ := Finset.image_subset_image (interiorFinset_subset _)

lemma Bint_subset_Bset {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r') (ℓ : LockedCurve) :
    Bint D ℓ ⊆ Bset D ℓ := Finset.image_subset_image (interiorFinset_subset _)

lemma card_Aset_eq {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r') (ℓ : LockedCurve) :
    (Aset D ℓ).card = (paramA D ℓ).card :=
  Finset.card_image_of_injective _ (lockedA_injective ℓ)

lemma card_Bset_eq {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r') (ℓ : LockedCurve) :
    (Bset D ℓ).card = (paramB D ℓ).card :=
  Finset.card_image_of_injective _ (lockedB_injective ℓ)

lemma card_Aint_eq {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r') (ℓ : LockedCurve) :
    (Aint D ℓ).card = (interiorFinset (paramA D ℓ)).card :=
  Finset.card_image_of_injective _ (lockedA_injective ℓ)

lemma card_Bint_eq {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r') (ℓ : LockedCurve) :
    (Bint D ℓ).card = (interiorFinset (paramB D ℓ)).card :=
  Finset.card_image_of_injective _ (lockedB_injective ℓ)

/-- Quadratic maximum principle on three ordered points `xlo < x0 < xhi`:
    if `A2 (x - x0)² + A1 (x - x0) ≤ 0` at `x = xlo` and `x = xhi`, then `A2 ≤ 0`;
    and if `A2 = 0`, then `A1 = 0`. -/
lemma quad_local_max_coeff {A2 A1 xlo x0 xhi : ℝ} (hlo : xlo < x0) (hhi : x0 < xhi)
    (hle_lo : A2 * (xlo - x0) ^ 2 + A1 * (xlo - x0) ≤ 0)
    (hle_hi : A2 * (xhi - x0) ^ 2 + A1 * (xhi - x0) ≤ 0) :
    A2 ≤ 0 ∧ (A2 = 0 → A1 = 0) := by
  have hd1 : 0 < x0 - xlo := by linarith
  have hd2 : 0 < xhi - x0 := by linarith
  have hd3 : 0 < xhi - xlo := by linarith
  have hcomb : A2 * (x0 - xlo) * (xhi - x0) * (xhi - xlo) ≤ 0 := by nlinarith
  have hpos : 0 < (x0 - xlo) * (xhi - x0) * (xhi - xlo) := by positivity
  have hA2 : A2 ≤ 0 := by nlinarith
  refine ⟨hA2, fun h0 => ?_⟩
  rw [h0, zero_mul, zero_add] at hle_lo hle_hi
  have h1 : 0 ≤ A1 := by nlinarith
  have h2 : A1 ≤ 0 := by nlinarith
  linarith

/-- Exact quadratic expansion of `lensPhi ℓ2.side (crossMid4 (lockedA ℓ1 x) (lockedB ℓ2 y2)) - 41/20`
    around a shared `A`-vertex `lockedA ℓ1 x0 = lockedA ℓ2 x0'` on the same cap side. -/
lemma lensPhi_crossMid_lockedA_quad (ℓ1 ℓ2 : LockedCurve)
    (x0 x0' y2 x : ℝ) (hshare : lockedA ℓ1 x0 = lockedA ℓ2 x0') (hside : ℓ1.side = ℓ2.side) :
    let ρ := (ℓ2.k * (ℓ1.h + ℓ1.k)) / (ℓ1.k * (ℓ1.h + ℓ2.k))
    let A2 := ρ * (ρ - 1) / 40
    let A1 := if ℓ1.ori = ℓ2.ori then (x0' - x0) * ρ / 20 else (y2 - x0) * ρ / 20
    lensPhi ℓ2.side (crossMid4 (lockedA ℓ1 x) (lockedB ℓ2 y2)) - 41 / 20 =
      A2 * (x - x0) ^ 2 + A1 * (x - x0) := by
  intro ρ A2 A1
  let m0 := crossMid4 (lockedA ℓ1 x0) (lockedB ℓ2 y2)
  have hm0_eq : m0 = if ℓ2.ori then capPt ℓ2.side x0' y2 else capPt ℓ2.side y2 x0' := by
    dsimp [m0]; rw [hshare, crossMid4_locked]
  have hsum : ∀ k : Fin 3, crossMid4 (lockedA ℓ1 x) (lockedB ℓ2 y2) k =
      m0 k + (ρ / 2) * (curveA ℓ1.side ℓ1.ori x k - curveA ℓ1.side ℓ1.ori x0 k) := by
    intro k
    have hk1 : ℓ1.k ≠ 0 := ne_of_gt ℓ1.hk
    have hd : ℓ1.h + ℓ2.k ≠ 0 := ne_of_gt (add_pos ℓ1.hh ℓ2.hk)
    have hden : ℓ1.h - -ℓ2.k = ℓ1.h + ℓ2.k := by ring
    simp only [m0, crossMid4, lockedA_castSucc, lockedB_castSucc, lockedA_three, lockedB_three, ρ,
      neg_neg, hden]
    field_simp [hk1, hd]; ring
  cases h1 : ℓ1.side <;> cases h2 : ℓ2.side <;> cases ho1 : ℓ1.ori <;> cases ho2 : ℓ2.ori
  all_goals try (rw [h1, h2] at hside; cases hside)
  all_goals
    simp only [A2, A1, h1, h2, ho1, ho2, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, lensPhi, lensPhi1, lensPhi2]
    rw [hsum 0, hsum 1, hsum 2, hm0_eq]
    simp only [h1, h2, ho1, ho2, ↓reduceIte, Bool.false_eq_true, capPt, curveA,
      s1pPt, s1mPt, s2pPt, s2mPt, capPt1, capPt2, u1Vec, v1Vec, u2Vec, v2Vec, e2Vec, parabF,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Opposite-side quadratic expansion for `lockedA ℓ1 x` vs `lockedB ℓ2 y2`:
    leading `(x - x0)²` coefficient is strictly positive `ρ (ρ + 1) / 40`. -/
lemma lensPhi_crossMid_lockedA_opp_quad (ℓ1 ℓ2 : LockedCurve) (hside : ℓ1.side ≠ ℓ2.side)
    (x0 x0' y2 : ℝ) (hshare : lockedA ℓ1 x0 = lockedA ℓ2 x0') :
    let ρ := (ℓ2.k * (ℓ1.h + ℓ1.k)) / (ℓ1.k * (ℓ1.h + ℓ2.k))
    ∃ A1 : ℝ, ∀ x : ℝ,
      lensPhi ℓ2.side (crossMid4 (lockedA ℓ1 x) (lockedB ℓ2 y2)) - 41 / 20 =
        (ρ * (ρ + 1) / 40) * (x - x0) ^ 2 + A1 * (x - x0) := by
  intro ρ
  let m0 := crossMid4 (lockedA ℓ1 x0) (lockedB ℓ2 y2)
  have hm0_eq : m0 = if ℓ2.ori then capPt ℓ2.side x0' y2 else capPt ℓ2.side y2 x0' := by
    dsimp [m0]; rw [hshare, crossMid4_locked]
  have hsum : ∀ x : ℝ, ∀ k : Fin 3, crossMid4 (lockedA ℓ1 x) (lockedB ℓ2 y2) k =
      m0 k + (ρ / 2) * (curveA ℓ1.side ℓ1.ori x k - curveA ℓ1.side ℓ1.ori x0 k) := by
    intro x k
    have hk1 : ℓ1.k ≠ 0 := ne_of_gt ℓ1.hk
    have hd : ℓ1.h + ℓ2.k ≠ 0 := ne_of_gt (add_pos ℓ1.hh ℓ2.hk)
    have hden : ℓ1.h - -ℓ2.k = ℓ1.h + ℓ2.k := by ring
    simp only [m0, crossMid4, lockedA_castSucc, lockedB_castSucc, lockedA_three, lockedB_three, ρ,
      neg_neg, hden]
    field_simp [hk1, hd]; ring
  have hlin : ∀ (dx0 dx1 dx2 : ℝ),
      (∀ x, curveA ℓ1.side ℓ1.ori x 0 - curveA ℓ1.side ℓ1.ori x0 0 = dx0 * (x - x0)) →
      (∀ x, curveA ℓ1.side ℓ1.ori x 1 - curveA ℓ1.side ℓ1.ori x0 1 = dx1 * (x - x0)) →
      (∀ x, curveA ℓ1.side ℓ1.ori x 2 - curveA ℓ1.side ℓ1.ori x0 2 = dx2 * (x ^ 2 - x0 ^ 2)) →
      dx0 ^ 2 + dx1 ^ 2 = 26 / 25 →
      (if ℓ2.side then dx2 else -dx2) = 1 / 20 →
      ∃ A1 : ℝ, ∀ x : ℝ,
        lensPhi ℓ2.side (crossMid4 (lockedA ℓ1 x) (lockedB ℓ2 y2)) - 41 / 20 =
          (ρ * (ρ + 1) / 40) * (x - x0) ^ 2 + A1 * (x - x0) := by
    intro dx0 dx1 dx2 h0 h1 h2 hnorm hdz
    have hm0_phi : lensPhi ℓ2.side m0 = 41 / 20 := by
      rw [hm0_eq]; cases ℓ2.ori <;> simp [lensPhi_capPt]
    refine ⟨(5 / 26 : ℝ) * m0 0 * (ρ / 2 * dx0) + (5 / 26 : ℝ) * m0 1 * (ρ / 2 * dx1) + ρ * x0 / 20, fun x => ?_⟩
    rw [← hm0_phi]
    cases h2s : ℓ2.side
    · simp only [h2s, Bool.false_eq_true, ↓reduceIte] at hdz ⊢
      have hdx2 : dx2 = -(1 / 20) := by linarith
      simp only [lensPhi, Bool.false_eq_true, ↓reduceIte]
      rw [lensPhi2_sub_eq, hsum x 0, hsum x 1, hsum x 2]
      simp only [add_sub_cancel_left, h0 x, h1 x, h2 x]
      have hq : (ρ / 2 * (dx0 * (x - x0))) ^ 2 + (ρ / 2 * (dx1 * (x - x0))) ^ 2 =
          (ρ / 2) ^ 2 * (x - x0) ^ 2 * (dx0 ^ 2 + dx1 ^ 2) := by ring
      rw [hq, hnorm, hdx2]; ring
    · simp only [h2s, ↓reduceIte] at hdz ⊢
      simp only [lensPhi, ↓reduceIte]
      rw [lensPhi1_sub_eq, hsum x 0, hsum x 1, hsum x 2]
      simp only [add_sub_cancel_left, h0 x, h1 x, h2 x]
      have hq : (ρ / 2 * (dx0 * (x - x0))) ^ 2 + (ρ / 2 * (dx1 * (x - x0))) ^ 2 =
          (ρ / 2) ^ 2 * (x - x0) ^ 2 * (dx0 ^ 2 + dx1 ^ 2) := by ring
      rw [hq, hnorm, hdz]; ring
  cases h1 : ℓ1.side <;> cases h2 : ℓ2.side <;> cases ho1 : ℓ1.ori
  all_goals try (rw [h1, h2] at hside; exact absurd rfl hside)
  · rw [← h2]; exact hlin 1 (-1 / 5) (1 / 20)
      (fun x => by simp only [h1, ho1, curveA, s2mPt, v2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (fun x => by simp only [h1, ho1, curveA, s2mPt, v2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (fun x => by simp only [h1, ho1, curveA, s2mPt, v2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (by norm_num) (by simp [h2])
  · rw [← h2]; exact hlin (1 / 5) 1 (1 / 20)
      (fun x => by simp only [h1, ho1, curveA, s2pPt, u2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (fun x => by simp only [h1, ho1, curveA, s2pPt, u2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (fun x => by simp only [h1, ho1, curveA, s2pPt, u2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (by norm_num) (by simp [h2])
  · rw [← h2]; exact hlin (-1 / 5) 1 (-1 / 20)
      (fun x => by simp only [h1, ho1, curveA, s1mPt, v1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (fun x => by simp only [h1, ho1, curveA, s1mPt, v1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (fun x => by simp only [h1, ho1, curveA, s1mPt, v1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (by norm_num) (by simp [h2]; norm_num)
  · rw [← h2]; exact hlin 1 (1 / 5) (-1 / 20)
      (fun x => by simp only [h1, ho1, curveA, s1pPt, u1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]; ring)
      (fun x => by simp only [h1, ho1, curveA, s1pPt, u1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]; ring)
      (fun x => by simp only [h1, ho1, curveA, s1pPt, u1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]; ring)
      (by norm_num) (by simp [h2]; norm_num)

/-- Symmetric same-side quadratic expansion for `lockedB ℓ1 y` paired with `lockedA ℓ2 x2`. -/
lemma lensPhi_crossMid_lockedB_quad (ℓ1 ℓ2 : LockedCurve)
    (y0 y0' x2 y : ℝ) (hshare : lockedB ℓ1 y0 = lockedB ℓ2 y0') (hside : ℓ1.side = ℓ2.side) :
    let ρ := (ℓ2.h * (ℓ1.h + ℓ1.k)) / (ℓ1.h * (ℓ2.h + ℓ1.k))
    let A2 := ρ * (ρ - 1) / 40
    let A1 := if ℓ1.ori = ℓ2.ori then (y0' - y0) * ρ / 20 else (x2 - y0) * ρ / 20
    lensPhi ℓ2.side (crossMid4 (lockedA ℓ2 x2) (lockedB ℓ1 y)) - 41 / 20 =
      A2 * (y - y0) ^ 2 + A1 * (y - y0) := by
  intro ρ A2 A1
  let m0 := crossMid4 (lockedA ℓ2 x2) (lockedB ℓ1 y0)
  have hm0_eq : m0 = if ℓ2.ori then capPt ℓ2.side x2 y0' else capPt ℓ2.side y0' x2 := by
    dsimp [m0]; rw [hshare, crossMid4_locked]
  have hsum : ∀ k : Fin 3, crossMid4 (lockedA ℓ2 x2) (lockedB ℓ1 y) k =
      m0 k + (ρ / 2) * (curveB ℓ1.side ℓ1.ori y k - curveB ℓ1.side ℓ1.ori y0 k) := by
    intro k
    have hh1 : ℓ1.h ≠ 0 := ne_of_gt ℓ1.hh
    have hd : ℓ2.h + ℓ1.k ≠ 0 := ne_of_gt (add_pos ℓ2.hh ℓ1.hk)
    have hden : ℓ2.h - -ℓ1.k = ℓ2.h + ℓ1.k := by ring
    simp only [m0, crossMid4, lockedA_castSucc, lockedB_castSucc, lockedA_three, lockedB_three, ρ,
      neg_neg, hden]
    field_simp [hh1, hd]; ring
  cases h1 : ℓ1.side <;> cases h2 : ℓ2.side <;> cases ho1 : ℓ1.ori <;> cases ho2 : ℓ2.ori
  all_goals try (rw [h1, h2] at hside; cases hside)
  all_goals
    simp only [A2, A1, h1, h2, ho1, ho2, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, lensPhi, lensPhi1, lensPhi2]
    rw [hsum 0, hsum 1, hsum 2, hm0_eq]
    simp only [h1, h2, ho1, ho2, ↓reduceIte, Bool.false_eq_true, capPt, curveB,
      s1pPt, s1mPt, s2pPt, s2mPt, capPt1, capPt2, u1Vec, v1Vec, u2Vec, v2Vec, e2Vec, parabF,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Symmetric opposite-side quadratic expansion for `lockedB ℓ1 y` paired with `lockedA ℓ2 x2`. -/
lemma lensPhi_crossMid_lockedB_opp_quad (ℓ1 ℓ2 : LockedCurve) (hside : ℓ1.side ≠ ℓ2.side)
    (y0 y0' x2 : ℝ) (hshare : lockedB ℓ1 y0 = lockedB ℓ2 y0') :
    let ρ := (ℓ2.h * (ℓ1.h + ℓ1.k)) / (ℓ1.h * (ℓ2.h + ℓ1.k))
    ∃ A1 : ℝ, ∀ y : ℝ,
      lensPhi ℓ2.side (crossMid4 (lockedA ℓ2 x2) (lockedB ℓ1 y)) - 41 / 20 =
        (ρ * (ρ + 1) / 40) * (y - y0) ^ 2 + A1 * (y - y0) := by
  intro ρ
  let m0 := crossMid4 (lockedA ℓ2 x2) (lockedB ℓ1 y0)
  have hm0_eq : m0 = if ℓ2.ori then capPt ℓ2.side x2 y0' else capPt ℓ2.side y0' x2 := by
    dsimp [m0]; rw [hshare, crossMid4_locked]
  have hsum : ∀ y : ℝ, ∀ k : Fin 3, crossMid4 (lockedA ℓ2 x2) (lockedB ℓ1 y) k =
      m0 k + (ρ / 2) * (curveB ℓ1.side ℓ1.ori y k - curveB ℓ1.side ℓ1.ori y0 k) := by
    intro y k
    have hh1 : ℓ1.h ≠ 0 := ne_of_gt ℓ1.hh
    have hd : ℓ2.h + ℓ1.k ≠ 0 := ne_of_gt (add_pos ℓ2.hh ℓ1.hk)
    have hden : ℓ2.h - -ℓ1.k = ℓ2.h + ℓ1.k := by ring
    simp only [m0, crossMid4, lockedA_castSucc, lockedB_castSucc, lockedA_three, lockedB_three, ρ,
      neg_neg, hden]
    field_simp [hh1, hd]; ring
  have hlin : ∀ (dx0 dx1 dx2 : ℝ),
      (∀ y, curveB ℓ1.side ℓ1.ori y 0 - curveB ℓ1.side ℓ1.ori y0 0 = dx0 * (y - y0)) →
      (∀ y, curveB ℓ1.side ℓ1.ori y 1 - curveB ℓ1.side ℓ1.ori y0 1 = dx1 * (y - y0)) →
      (∀ y, curveB ℓ1.side ℓ1.ori y 2 - curveB ℓ1.side ℓ1.ori y0 2 = dx2 * (y ^ 2 - y0 ^ 2)) →
      dx0 ^ 2 + dx1 ^ 2 = 26 / 25 →
      (if ℓ2.side then dx2 else -dx2) = 1 / 20 →
      ∃ A1 : ℝ, ∀ y : ℝ,
        lensPhi ℓ2.side (crossMid4 (lockedA ℓ2 x2) (lockedB ℓ1 y)) - 41 / 20 =
          (ρ * (ρ + 1) / 40) * (y - y0) ^ 2 + A1 * (y - y0) := by
    intro dx0 dx1 dx2 h0 h1 h2 hnorm hdz
    have hm0_phi : lensPhi ℓ2.side m0 = 41 / 20 := by
      rw [hm0_eq]; cases ℓ2.ori <;> simp [lensPhi_capPt]
    refine ⟨(5 / 26 : ℝ) * m0 0 * (ρ / 2 * dx0) + (5 / 26 : ℝ) * m0 1 * (ρ / 2 * dx1) + ρ * y0 / 20, fun y => ?_⟩
    rw [← hm0_phi]
    cases h2s : ℓ2.side
    · simp only [h2s, Bool.false_eq_true, ↓reduceIte] at hdz ⊢
      have hdx2 : dx2 = -(1 / 20) := by linarith
      simp only [lensPhi, Bool.false_eq_true, ↓reduceIte]
      rw [lensPhi2_sub_eq, hsum y 0, hsum y 1, hsum y 2]
      simp only [add_sub_cancel_left, h0 y, h1 y, h2 y]
      have hq : (ρ / 2 * (dx0 * (y - y0))) ^ 2 + (ρ / 2 * (dx1 * (y - y0))) ^ 2 =
          (ρ / 2) ^ 2 * (y - y0) ^ 2 * (dx0 ^ 2 + dx1 ^ 2) := by ring
      rw [hq, hnorm, hdx2]; ring
    · simp only [h2s, ↓reduceIte] at hdz ⊢
      simp only [lensPhi, ↓reduceIte]
      rw [lensPhi1_sub_eq, hsum y 0, hsum y 1, hsum y 2]
      simp only [add_sub_cancel_left, h0 y, h1 y, h2 y]
      have hq : (ρ / 2 * (dx0 * (y - y0))) ^ 2 + (ρ / 2 * (dx1 * (y - y0))) ^ 2 =
          (ρ / 2) ^ 2 * (y - y0) ^ 2 * (dx0 ^ 2 + dx1 ^ 2) := by ring
      rw [hq, hnorm, hdz]; ring
  cases h1 : ℓ1.side <;> cases h2 : ℓ2.side <;> cases ho1 : ℓ1.ori
  all_goals try (rw [h1, h2] at hside; exact absurd rfl hside)
  · rw [← h2]; exact hlin (1 / 5) 1 (1 / 20)
      (fun y => by simp only [h1, ho1, curveB, s2pPt, u2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (fun y => by simp only [h1, ho1, curveB, s2pPt, u2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (fun y => by simp only [h1, ho1, curveB, s2pPt, u2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (by norm_num) (by simp [h2])
  · rw [← h2]; exact hlin 1 (-1 / 5) (1 / 20)
      (fun y => by simp only [h1, ho1, curveB, s2mPt, v2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (fun y => by simp only [h1, ho1, curveB, s2mPt, v2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (fun y => by simp only [h1, ho1, curveB, s2mPt, v2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (by norm_num) (by simp [h2])
  · rw [← h2]; exact hlin 1 (1 / 5) (-1 / 20)
      (fun y => by simp only [h1, ho1, curveB, s1pPt, u1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (fun y => by simp only [h1, ho1, curveB, s1pPt, u1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (fun y => by simp only [h1, ho1, curveB, s1pPt, u1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
      (by norm_num) (by simp [h2]; norm_num)
  · rw [← h2]; exact hlin (-1 / 5) 1 (-1 / 20)
      (fun y => by simp only [h1, ho1, curveB, s1mPt, v1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]; ring)
      (fun y => by simp only [h1, ho1, curveB, s1mPt, v1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]; ring)
      (fun y => by simp only [h1, ho1, curveB, s1mPt, v1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte]; ring)
      (by norm_num) (by simp [h2]; norm_num)

/-- **Two-Sided Lens Disjointness (`two_sided_lens_disjoint`):**
    For any two locked curves `ℓ1, ℓ2` each having `≥ 2` points on both sides:
    - If `ℓ1.side ≠ ℓ2.side`: `Aint D ℓ1` is disjoint from `Aset D ℓ2`, and `Bint D ℓ1` is disjoint from `Bset D ℓ2`.
    - If `ℓ1 ≠ ℓ2`: `Aint D ℓ1` is disjoint from `Aint D ℓ2`, and `Bint D ℓ1` is disjoint from `Bint D ℓ2`. -/
theorem two_sided_lens_disjoint {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r')
    {ℓ1 ℓ2 : LockedCurve}
    (hA1 : 2 ≤ (paramA D ℓ1).card) (hB1 : 2 ≤ (paramB D ℓ1).card)
    (hA2 : 2 ≤ (paramA D ℓ2).card) (hB2 : 2 ≤ (paramB D ℓ2).card) :
    (ℓ1.side ≠ ℓ2.side → Disjoint (Aint D ℓ1) (Aset D ℓ2) ∧ Disjoint (Bint D ℓ1) (Bset D ℓ2)) ∧
    (ℓ1 ≠ ℓ2 → Disjoint (Aint D ℓ1) (Aint D ℓ2) ∧ Disjoint (Bint D ℓ1) (Bint D ℓ2)) := by
  have hcross_phi : ∀ (c : Bool) (ℓa ℓb : LockedCurve) (x y : ℝ),
      x ∈ paramA D ℓa → y ∈ paramB D ℓb →
      lensPhi c (crossMid4 (lockedA ℓa x) (lockedB ℓb y)) ≤ 41 / 20 := by
    intro c ℓa ℓb x y hx hy
    have haA : lockedA ℓa x ∈ D.A := (Finset.mem_filter.mp hx).2
    have hbB : lockedB ℓb y ∈ D.B' := (Finset.mem_filter.mp hy).2
    have haE := (Finset.mem_filter.mp (D.hA_def ▸ haA)).1
    have ha3 := (Finset.mem_filter.mp (D.hA_def ▸ haA)).2
    have hbE := (Finset.mem_filter.mp (D.hB'_def ▸ hbB)).1
    have hb3 := (Finset.mem_filter.mp (D.hB'_def ▸ hbB)).2
    exact lensPhi_le_of_mem_convexHull N hN c (D.hcross_mem _ haE _ hbE ha3 hb3)
  have hopp_A : ∀ (ℓa ℓb : LockedCurve), 2 ≤ (paramB D ℓb).card → ℓa.side ≠ ℓb.side →
      Disjoint (Aint D ℓa) (Aset D ℓb) := by
    intro ℓa ℓb hBb hne
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha1 with ⟨x0, hx0_int, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨x0', hx0', hshare⟩
    rcases Finset.mem_filter.mp hx0_int with ⟨_, ⟨xlo, hxlo, hlo⟩, ⟨xhi, hxhi, hhi⟩⟩
    obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by omega : 0 < (paramB D ℓb).card)
    obtain ⟨A1, hquad⟩ := lensPhi_crossMid_lockedA_opp_quad ℓa ℓb hne x0 x0' y2 hshare.symm
    have hle_lo : ((ℓb.k * (ℓa.h + ℓa.k)) / (ℓa.k * (ℓa.h + ℓb.k)) *
        ((ℓb.k * (ℓa.h + ℓa.k)) / (ℓa.k * (ℓa.h + ℓb.k)) + 1) / 40) * (xlo - x0) ^ 2 +
        A1 * (xlo - x0) ≤ 0 := by
      rw [← hquad xlo]; linarith [hcross_phi ℓb.side ℓa ℓb xlo y2 hxlo hy2]
    have hle_hi : ((ℓb.k * (ℓa.h + ℓa.k)) / (ℓa.k * (ℓa.h + ℓb.k)) *
        ((ℓb.k * (ℓa.h + ℓa.k)) / (ℓa.k * (ℓa.h + ℓb.k)) + 1) / 40) * (xhi - x0) ^ 2 +
        A1 * (xhi - x0) ≤ 0 := by
      rw [← hquad xhi]; linarith [hcross_phi ℓb.side ℓa ℓb xhi y2 hxhi hy2]
    have hA2_le := (quad_local_max_coeff hlo hhi hle_lo hle_hi).1
    have hρ_pos : 0 < (ℓb.k * (ℓa.h + ℓa.k)) / (ℓa.k * (ℓa.h + ℓb.k)) :=
      div_pos (mul_pos ℓb.hk (add_pos ℓa.hh ℓa.hk)) (mul_pos ℓa.hk (add_pos ℓa.hh ℓb.hk))
    nlinarith
  have hopp_B : ∀ (ℓa ℓb : LockedCurve), 2 ≤ (paramA D ℓb).card → ℓa.side ≠ ℓb.side →
      Disjoint (Bint D ℓa) (Bset D ℓb) := by
    intro ℓa ℓb hAb hne
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rcases Finset.mem_image.mp hb1 with ⟨y0, hy0_int, rfl⟩
    rcases Finset.mem_image.mp hb2 with ⟨y0', hy0', hshare⟩
    rcases Finset.mem_filter.mp hy0_int with ⟨_, ⟨ylo, hylo, hlo⟩, ⟨yhi, hyhi, hhi⟩⟩
    obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by omega : 0 < (paramA D ℓb).card)
    obtain ⟨A1, hquad⟩ := lensPhi_crossMid_lockedB_opp_quad ℓa ℓb hne y0 y0' x2 hshare.symm
    have hle_lo : ((ℓb.h * (ℓa.h + ℓa.k)) / (ℓa.h * (ℓb.h + ℓa.k)) *
        ((ℓb.h * (ℓa.h + ℓa.k)) / (ℓa.h * (ℓb.h + ℓa.k)) + 1) / 40) * (ylo - y0) ^ 2 +
        A1 * (ylo - y0) ≤ 0 := by
      rw [← hquad ylo]; linarith [hcross_phi ℓb.side ℓb ℓa x2 ylo hx2 hylo]
    have hle_hi : ((ℓb.h * (ℓa.h + ℓa.k)) / (ℓa.h * (ℓb.h + ℓa.k)) *
        ((ℓb.h * (ℓa.h + ℓa.k)) / (ℓa.h * (ℓb.h + ℓa.k)) + 1) / 40) * (yhi - y0) ^ 2 +
        A1 * (yhi - y0) ≤ 0 := by
      rw [← hquad yhi]; linarith [hcross_phi ℓb.side ℓb ℓa x2 yhi hx2 hyhi]
    have hA2_le := (quad_local_max_coeff hlo hhi hle_lo hle_hi).1
    have hρ_pos : 0 < (ℓb.h * (ℓa.h + ℓa.k)) / (ℓa.h * (ℓb.h + ℓa.k)) :=
      div_pos (mul_pos ℓb.hh (add_pos ℓa.hh ℓa.hk)) (mul_pos ℓa.hh (add_pos ℓb.hh ℓa.hk))
    nlinarith
  refine ⟨fun hne => ⟨hopp_A ℓ1 ℓ2 hB2 hne, hopp_B ℓ1 ℓ2 hA2 hne⟩, fun hne => ?_⟩
  by_cases hside : ℓ1.side = ℓ2.side
  · constructor
    · rw [Finset.disjoint_left]; intro a ha1 ha2
      apply hne
      rcases Finset.mem_image.mp ha1 with ⟨x1, hx1_int, rfl⟩
      rcases Finset.mem_image.mp ha2 with ⟨x2, hx2_int, hshare⟩
      rcases Finset.mem_filter.mp hx1_int with ⟨_, ⟨x1lo, hx1lo, hlo1⟩, ⟨x1hi, hx1hi, hhi1⟩⟩
      rcases Finset.mem_filter.mp hx2_int with ⟨_, ⟨x2lo, hx2lo, hlo2⟩, ⟨x2hi, hx2hi, hhi2⟩⟩
      have hh : ℓ1.h = ℓ2.h := by
        have := congr_fun hshare.symm 3; simpa [lockedA] using this
      obtain ⟨y2a, hy2a, y2b, hy2b, hy2_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (paramB D ℓ2).card)
      obtain ⟨y1a, hy1a⟩ := Finset.card_pos.mp (by omega : 0 < (paramB D ℓ1).card)
      have hρ12_le : (ℓ2.k * (ℓ1.h + ℓ1.k)) / (ℓ1.k * (ℓ1.h + ℓ2.k)) ≤ 1 := by
        have hq := fun x => lensPhi_crossMid_lockedA_quad ℓ1 ℓ2 x1 x2 y2a x hshare.symm hside
        have hlo_le := (hq x1lo) ▸ (show lensPhi ℓ2.side (crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2a)) - 41 / 20 ≤ 0 by
          linarith [hcross_phi ℓ2.side ℓ1 ℓ2 x1lo y2a hx1lo hy2a])
        have hhi_le := (hq x1hi) ▸ (show lensPhi ℓ2.side (crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2a)) - 41 / 20 ≤ 0 by
          linarith [hcross_phi ℓ2.side ℓ1 ℓ2 x1hi y2a hx1hi hy2a])
        have hA2 := (quad_local_max_coeff hlo1 hhi1 hlo_le hhi_le).1
        have hρ_pos : 0 < (ℓ2.k * (ℓ1.h + ℓ1.k)) / (ℓ1.k * (ℓ1.h + ℓ2.k)) :=
          div_pos (mul_pos ℓ2.hk (add_pos ℓ1.hh ℓ1.hk)) (mul_pos ℓ1.hk (add_pos ℓ1.hh ℓ2.hk))
        nlinarith
      have hρ21_le : (ℓ1.k * (ℓ2.h + ℓ2.k)) / (ℓ2.k * (ℓ2.h + ℓ1.k)) ≤ 1 := by
        have hq := fun x => lensPhi_crossMid_lockedA_quad ℓ2 ℓ1 x2 x1 y1a x hshare hside.symm
        have hlo_le := (hq x2lo) ▸ (show lensPhi ℓ1.side (crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1a)) - 41 / 20 ≤ 0 by
          linarith [hcross_phi ℓ1.side ℓ2 ℓ1 x2lo y1a hx2lo hy1a])
        have hhi_le := (hq x2hi) ▸ (show lensPhi ℓ1.side (crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1a)) - 41 / 20 ≤ 0 by
          linarith [hcross_phi ℓ1.side ℓ2 ℓ1 x2hi y1a hx2hi hy1a])
        have hA2 := (quad_local_max_coeff hlo2 hhi2 hlo_le hhi_le).1
        have hρ_pos : 0 < (ℓ1.k * (ℓ2.h + ℓ2.k)) / (ℓ2.k * (ℓ2.h + ℓ1.k)) :=
          div_pos (mul_pos ℓ1.hk (add_pos ℓ2.hh ℓ2.hk)) (mul_pos ℓ2.hk (add_pos ℓ2.hh ℓ1.hk))
        nlinarith
      have hk : ℓ1.k = ℓ2.k := by
        have h1 : ℓ2.k * (ℓ1.h + ℓ1.k) ≤ ℓ1.k * (ℓ1.h + ℓ2.k) :=
          (div_le_one (mul_pos ℓ1.hk (add_pos ℓ1.hh ℓ2.hk))).mp hρ12_le
        have h2 : ℓ1.k * (ℓ2.h + ℓ2.k) ≤ ℓ2.k * (ℓ2.h + ℓ1.k) :=
          (div_le_one (mul_pos ℓ2.hk (add_pos ℓ2.hh ℓ1.hk))).mp hρ21_le
        have h3 : (ℓ2.k - ℓ1.k) * ℓ1.h ≤ 0 := by nlinarith
        have h4 : (ℓ1.k - ℓ2.k) * ℓ1.h ≤ 0 := by rw [← hh] at h2; nlinarith
        nlinarith [ℓ1.hh]
      have hρ1 : (ℓ2.k * (ℓ1.h + ℓ1.k)) / (ℓ1.k * (ℓ1.h + ℓ2.k)) = 1 := by
        rw [hk]; exact div_self (ne_of_gt (mul_pos ℓ2.hk (add_pos ℓ1.hh ℓ2.hk)))
      have hA1_zero : ∀ y2 ∈ paramB D ℓ2,
          (if ℓ1.ori = ℓ2.ori then (x2 - x1) / 20 else (y2 - x1) / 20) = 0 := by
        intro y2 hy2
        have hq := fun x => lensPhi_crossMid_lockedA_quad ℓ1 ℓ2 x1 x2 y2 x hshare.symm hside
        have hlo_le := (hq x1lo) ▸ (show lensPhi ℓ2.side (crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2)) - 41 / 20 ≤ 0 by
          linarith [hcross_phi ℓ2.side ℓ1 ℓ2 x1lo y2 hx1lo hy2])
        have hhi_le := (hq x1hi) ▸ (show lensPhi ℓ2.side (crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2)) - 41 / 20 ≤ 0 by
          linarith [hcross_phi ℓ2.side ℓ1 ℓ2 x1hi y2 hx1hi hy2])
        have hA1 := (quad_local_max_coeff hlo1 hhi1 hlo_le hhi_le).2 (by simp [hρ1])
        simpa [hρ1] using hA1
      have hori : ℓ1.ori = ℓ2.ori := by
        by_contra hne_ori
        have ha := hA1_zero y2a hy2a; have hb := hA1_zero y2b hy2b
        simp only [hne_ori, ↓reduceIte] at ha hb
        exact hy2_ne (by linarith)
      have hx_eq : x1 = x2 := by
        have ha := hA1_zero y2a hy2a; simp only [hori, ↓reduceIte] at ha; linarith
      have hc0 : ℓ1.c0 = ℓ2.c0 := by
        ext j
        have hj := congr_fun hshare.symm j.castSucc
        rw [lockedA_castSucc, lockedA_castSucc, hh, hk, hside, hori, hx_eq] at hj
        linarith
      exact (LockedCurve.ext_iff ℓ1 ℓ2).mpr ⟨hc0, hh, hk, hside, hori⟩
    · rw [Finset.disjoint_left]; intro b hb1 hb2
      apply hne
      rcases Finset.mem_image.mp hb1 with ⟨y1, hy1_int, rfl⟩
      rcases Finset.mem_image.mp hb2 with ⟨y2, hy2_int, hshare⟩
      rcases Finset.mem_filter.mp hy1_int with ⟨_, ⟨y1lo, hy1lo, hlo1⟩, ⟨y1hi, hy1hi, hhi1⟩⟩
      rcases Finset.mem_filter.mp hy2_int with ⟨_, ⟨y2lo, hy2lo, hlo2⟩, ⟨y2hi, hy2hi, hhi2⟩⟩
      have hk : ℓ1.k = ℓ2.k := by
        have := congr_fun hshare.symm 3; simp [lockedB] at this; linarith
      obtain ⟨x2a, hx2a, x2b, hx2b, hx2_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (paramA D ℓ2).card)
      obtain ⟨x1a, hx1a⟩ := Finset.card_pos.mp (by omega : 0 < (paramA D ℓ1).card)
      have hρ12_le : (ℓ2.h * (ℓ1.h + ℓ1.k)) / (ℓ1.h * (ℓ2.h + ℓ1.k)) ≤ 1 := by
        have hq := fun y => lensPhi_crossMid_lockedB_quad ℓ1 ℓ2 y1 y2 x2a y hshare.symm hside
        have hlo_le := (hq y1lo) ▸ (show lensPhi ℓ2.side (crossMid4 (lockedA ℓ2 x2a) (lockedB ℓ1 y1lo)) - 41 / 20 ≤ 0 by
          linarith [hcross_phi ℓ2.side ℓ2 ℓ1 x2a y1lo hx2a hy1lo])
        have hhi_le := (hq y1hi) ▸ (show lensPhi ℓ2.side (crossMid4 (lockedA ℓ2 x2a) (lockedB ℓ1 y1hi)) - 41 / 20 ≤ 0 by
          linarith [hcross_phi ℓ2.side ℓ2 ℓ1 x2a y1hi hx2a hy1hi])
        have hA2 := (quad_local_max_coeff hlo1 hhi1 hlo_le hhi_le).1
        have hρ_pos : 0 < (ℓ2.h * (ℓ1.h + ℓ1.k)) / (ℓ1.h * (ℓ2.h + ℓ1.k)) :=
          div_pos (mul_pos ℓ2.hh (add_pos ℓ1.hh ℓ1.hk)) (mul_pos ℓ1.hh (add_pos ℓ2.hh ℓ1.hk))
        nlinarith
      have hρ21_le : (ℓ1.h * (ℓ2.h + ℓ2.k)) / (ℓ2.h * (ℓ1.h + ℓ2.k)) ≤ 1 := by
        have hq := fun y => lensPhi_crossMid_lockedB_quad ℓ2 ℓ1 y2 y1 x1a y hshare hside.symm
        have hlo_le := (hq y2lo) ▸ (show lensPhi ℓ1.side (crossMid4 (lockedA ℓ1 x1a) (lockedB ℓ2 y2lo)) - 41 / 20 ≤ 0 by
          linarith [hcross_phi ℓ1.side ℓ1 ℓ2 x1a y2lo hx1a hy2lo])
        have hhi_le := (hq y2hi) ▸ (show lensPhi ℓ1.side (crossMid4 (lockedA ℓ1 x1a) (lockedB ℓ2 y2hi)) - 41 / 20 ≤ 0 by
          linarith [hcross_phi ℓ1.side ℓ1 ℓ2 x1a y2hi hx1a hy2hi])
        have hA2 := (quad_local_max_coeff hlo2 hhi2 hlo_le hhi_le).1
        have hρ_pos : 0 < (ℓ1.h * (ℓ2.h + ℓ2.k)) / (ℓ2.h * (ℓ1.h + ℓ2.k)) :=
          div_pos (mul_pos ℓ1.hh (add_pos ℓ2.hh ℓ2.hk)) (mul_pos ℓ2.hh (add_pos ℓ1.hh ℓ2.hk))
        nlinarith
      have hh : ℓ1.h = ℓ2.h := by
        have h1 : ℓ2.h * (ℓ1.h + ℓ1.k) ≤ ℓ1.h * (ℓ2.h + ℓ1.k) :=
          (div_le_one (mul_pos ℓ1.hh (add_pos ℓ2.hh ℓ1.hk))).mp hρ12_le
        have h2 : ℓ1.h * (ℓ2.h + ℓ2.k) ≤ ℓ2.h * (ℓ1.h + ℓ2.k) :=
          (div_le_one (mul_pos ℓ2.hh (add_pos ℓ1.hh ℓ2.hk))).mp hρ21_le
        have h3 : (ℓ2.h - ℓ1.h) * ℓ1.k ≤ 0 := by nlinarith
        have h4 : (ℓ1.h - ℓ2.h) * ℓ1.k ≤ 0 := by rw [← hk] at h2; nlinarith
        nlinarith [ℓ1.hk]
      have hρ1 : (ℓ2.h * (ℓ1.h + ℓ1.k)) / (ℓ1.h * (ℓ2.h + ℓ1.k)) = 1 := by
        rw [hh]; exact div_self (ne_of_gt (mul_pos ℓ2.hh (add_pos ℓ2.hh ℓ1.hk)))
      have hA1_zero : ∀ x2 ∈ paramA D ℓ2,
          (if ℓ1.ori = ℓ2.ori then (y2 - y1) / 20 else (x2 - y1) / 20) = 0 := by
        intro x2 hx2
        have hq := fun y => lensPhi_crossMid_lockedB_quad ℓ1 ℓ2 y1 y2 x2 y hshare.symm hside
        have hlo_le := (hq y1lo) ▸ (show lensPhi ℓ2.side (crossMid4 (lockedA ℓ2 x2) (lockedB ℓ1 y1lo)) - 41 / 20 ≤ 0 by
          linarith [hcross_phi ℓ2.side ℓ2 ℓ1 x2 y1lo hx2 hy1lo])
        have hhi_le := (hq y1hi) ▸ (show lensPhi ℓ2.side (crossMid4 (lockedA ℓ2 x2) (lockedB ℓ1 y1hi)) - 41 / 20 ≤ 0 by
          linarith [hcross_phi ℓ2.side ℓ2 ℓ1 x2 y1hi hx2 hy1hi])
        have hA1 := (quad_local_max_coeff hlo1 hhi1 hlo_le hhi_le).2 (by simp [hρ1])
        simpa [hρ1] using hA1
      have hori : ℓ1.ori = ℓ2.ori := by
        by_contra hne_ori
        have ha := hA1_zero x2a hx2a; have hb := hA1_zero x2b hx2b
        simp only [hne_ori, ↓reduceIte] at ha hb
        exact hx2_ne (by linarith)
      have hy_eq : y1 = y2 := by
        have ha := hA1_zero x2a hx2a; simp only [hori, ↓reduceIte] at ha; linarith
      have hc0 : ℓ1.c0 = ℓ2.c0 := by
        ext j
        have hj := congr_fun hshare.symm j.castSucc
        rw [lockedB_castSucc, lockedB_castSucc, hh, hk, hside, hori, hy_eq] at hj
        have hkh : -(ℓ2.k / ℓ2.h) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (ne_of_gt ℓ2.hk) (ne_of_gt ℓ2.hh))
        have hdiff : -(ℓ2.k / ℓ2.h) * (ℓ1.c0 j - ℓ2.c0 j) = 0 := by linarith
        linarith [(mul_eq_zero.mp hdiff).resolve_left hkh]
      exact (LockedCurve.ext_iff ℓ1 ℓ2).mpr ⟨hc0, hh, hk, hside, hori⟩
  · exact ⟨(hopp_A ℓ1 ℓ2 hB2 hside).mono_right (Aint_subset_Aset D ℓ2),
           (hopp_B ℓ1 ℓ2 hA2 hside).mono_right (Bint_subset_Bset D ℓ2)⟩

/-- Exact tangent-line convexity inequality for `x (x - 1) (x - 2)` on `ℕ` (zero `Real.rpow`!). -/
lemma cubic_falling_tangent (x : ℕ) (d : ℝ) (hd : 2 ≤ d) :
    (d - 2) ^ 3 + 3 * (d - 2) ^ 2 * ((x : ℝ) - d) ≤ (x : ℝ) * ((x : ℝ) - 1) * ((x : ℝ) - 2) := by
  by_cases hx2 : x ≤ 2
  · have hRHS : (x : ℝ) * ((x : ℝ) - 1) * ((x : ℝ) - 2) = 0 := by
      interval_cases x <;> norm_num
    rw [hRHS]
    have h1 : (d - 2) ^ 2 * (3 * (x : ℝ) - 2 * d - 2) ≤ 0 := by
      have : (x : ℝ) ≤ 2 := by exact_mod_cast hx2
      have hsq : 0 ≤ (d - 2) ^ 2 := sq_nonneg _
      nlinarith
    linarith [show (d - 2) ^ 3 + 3 * (d - 2) ^ 2 * ((x : ℝ) - d) =
      (d - 2) ^ 2 * (3 * (x : ℝ) - 2 * d - 2) by ring]
  · have hx3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 3 ≤ x by omega)
    have hdiff : (x : ℝ) * ((x : ℝ) - 1) * ((x : ℝ) - 2) -
        ((d - 2) ^ 3 + 3 * (d - 2) ^ 2 * ((x : ℝ) - d)) =
        ((x : ℝ) - d) ^ 2 * ((x : ℝ) + 2 * d - 6) + 3 * ((x : ℝ) - 2) ^ 2 + 2 * ((x : ℝ) - 2) := by
      ring
    nlinarith [sq_nonneg ((x : ℝ) - d), sq_nonneg ((x : ℝ) - 2)]

lemma two_mul_choose_two_real (n : ℕ) : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

lemma six_mul_choose_three_real (n : ℕ) :
    (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    have h2 := two_mul_choose_two_real k
    push_cast
    linarith

/-- **Zero-`rpow` Kővári–Sós–Turán `K_{3,3}`-free bound:**
    If `G ⊆ A ×ˢ B` has no `K_{3,3}`, then `((G.card : ℝ) - 2 * B.card) ^ 3 ≤ 2 * A.card ^ 3 * B.card ^ 2`. -/
lemma kst_k33_free_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (G : Finset (α × β)) (hG : G ⊆ A ×ˢ B)
    (hfree : ∀ (SA : Finset α) (SB : Finset β), SA.card = 3 → SB.card = 3 → ¬(SA ×ˢ SB ⊆ G)) :
    ((G.card : ℝ) - 2 * (B.card : ℝ)) ^ 3 ≤ 2 * (A.card : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by
  by_cases hB0 : B.card = 0
  · have hBe : B = ∅ := Finset.card_eq_zero.mp hB0
    have hGe : G = ∅ := Finset.subset_empty.mp (by simpa [hBe] using hG)
    simp [hBe, hGe]
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
  by_cases he_le : (G.card : ℝ) ≤ 2 * (B.card : ℝ)
  · have hneg : ((G.card : ℝ) - 2 * (B.card : ℝ)) ^ 3 ≤ 0 := by
      nlinarith [sq_nonneg ((G.card : ℝ) - 2 * (B.card : ℝ))]
    have hpos : (0 : ℝ) ≤ 2 * (A.card : ℝ) ^ 3 * (B.card : ℝ) ^ 2 := by positivity
    linarith
  push Not at he_le
  let nbr : β → Finset α := fun b => A.filter fun a => (a, b) ∈ G
  have hsum_deg : ∑ b ∈ B, (nbr b).card = G.card := by
    have hbij : G = B.biUnion fun b => (nbr b).image fun a => (a, b) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, nbr, Finset.mem_filter]
      constructor
      · intro h
        have hab := Finset.mem_product.mp (hG h)
        exact ⟨b, hab.2, a, ⟨hab.1, h⟩, rfl⟩
      · rintro ⟨b', _, a', ⟨_, h⟩, heq⟩
        cases heq; exact h
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun b _ => ?_
      exact (Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1).symm
    · intro b1 _ b2 _ hne
      exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
        rcases Finset.mem_image.mp hx1 with ⟨a1, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨a2, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
  have hdouble : ∑ b ∈ B, ((nbr b).card.choose 3) ≤ 2 * (A.card.choose 3) := by
    have h1 : ∀ b ∈ B, ((nbr b).card.choose 3) = ((nbr b).powersetCard 3).card :=
      fun b _ => (Finset.card_powersetCard 3 (nbr b)).symm
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ b ∈ B, ((nbr b).powersetCard 3).card =
        ∑ SA ∈ A.powersetCard 3, (B.filter fun b => SA ⊆ nbr b).card := by
      simp_rw [Finset.card_eq_sum_ones]
      have hswap : ∑ b ∈ B, ∑ _SA ∈ (nbr b).powersetCard 3, (1 : ℕ) =
          ∑ b ∈ B, ∑ SA ∈ A.powersetCard 3, if SA ⊆ nbr b then 1 else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext SA
        simp only [Finset.mem_powersetCard, Finset.mem_filter]
        exact ⟨fun ⟨hsub, hc⟩ => ⟨⟨hsub.trans (Finset.filter_subset _ _), hc⟩, hsub⟩,
               fun ⟨⟨_, hc⟩, hsub⟩ => ⟨hsub, hc⟩⟩
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun SA _ => by rw [Finset.sum_filter]
    rw [h2]
    calc ∑ SA ∈ A.powersetCard 3, (B.filter fun b => SA ⊆ nbr b).card
        ≤ ∑ _SA ∈ A.powersetCard 3, 2 := by
          refine Finset.sum_le_sum fun SA hSA => ?_
          by_contra hgt; push Not at hgt
          obtain ⟨SB, hSB_sub, hSB_card⟩ :=
            Finset.exists_subset_card_eq (show 3 ≤ (B.filter fun b => SA ⊆ nbr b).card by omega)
          apply hfree SA SB (Finset.mem_powersetCard.mp hSA).2 hSB_card
          intro ⟨a, b⟩ hab
          rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
          have hb_flt := Finset.mem_filter.mp (hSB_sub hb)
          exact (Finset.mem_filter.mp (hb_flt.2 ha)).2
      _ = 2 * (A.card.choose 3) := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_comm]
  have hreal_ub : ∑ b ∈ B, ((nbr b).card : ℝ) * (((nbr b).card : ℝ) - 1) * (((nbr b).card : ℝ) - 2) ≤
      2 * (A.card : ℝ) ^ 3 := by
    have h6 : ∑ b ∈ B, (6 : ℝ) * ((nbr b).card.choose 3 : ℝ) ≤
        2 * ((6 : ℝ) * (A.card.choose 3 : ℝ)) := by
      have hdbl_r : (∑ b ∈ B, ((nbr b).card.choose 3 : ℝ)) ≤ 2 * (A.card.choose 3 : ℝ) := by
        exact_mod_cast hdouble
      rw [← Finset.mul_sum]; linarith
    simp_rw [six_mul_choose_three_real] at h6
    have hA3 : (A.card : ℝ) * ((A.card : ℝ) - 1) * ((A.card : ℝ) - 2) ≤ (A.card : ℝ) ^ 3 := by
      rcases lt_or_ge A.card 3 with hlt | hge
      · interval_cases A.card <;> norm_num
      · have hA : (3 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hge
        nlinarith
    nlinarith
  let d : ℝ := (G.card : ℝ) / (B.card : ℝ)
  have hd2 : 2 ≤ d := by dsimp [d]; rw [le_div_iff₀ hBpos]; linarith
  have hsum_tang : (B.card : ℝ) * (d - 2) ^ 3 ≤
      ∑ b ∈ B, ((nbr b).card : ℝ) * (((nbr b).card : ℝ) - 1) * (((nbr b).card : ℝ) - 2) := by
    have hle := Finset.sum_le_sum (s := B) fun b _ => cubic_falling_tangent (nbr b).card d hd2
    have hlin : ∑ b ∈ B, ((d - 2) ^ 3 + 3 * (d - 2) ^ 2 * (((nbr b).card : ℝ) - d)) =
        (B.card : ℝ) * (d - 2) ^ 3 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcast_sum : (∑ b ∈ B, ((nbr b).card : ℝ)) = (G.card : ℝ) := by exact_mod_cast hsum_deg
      rw [hcast_sum]
      have hdB : (B.card : ℝ) * d = (G.card : ℝ) := by dsimp [d]; field_simp [ne_of_gt hBpos]
      rw [hdB]; ring
    linarith
  have hfinal : (B.card : ℝ) * (d - 2) ^ 3 ≤ 2 * (A.card : ℝ) ^ 3 := le_trans hsum_tang hreal_ub
  have hmul : (B.card : ℝ) ^ 2 * ((B.card : ℝ) * (d - 2) ^ 3) ≤ (B.card : ℝ) ^ 2 * (2 * (A.card : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left hfinal (sq_nonneg _)
  have hlhs : (B.card : ℝ) ^ 2 * ((B.card : ℝ) * (d - 2) ^ 3) = ((G.card : ℝ) - 2 * (B.card : ℝ)) ^ 3 := by
    dsimp [d]; field_simp [ne_of_gt hBpos]
  linarith

/-- Exact polynomial AM-GM identity (zero `Real.rpow`!):
    `108 * (a + b)^5 - 3125 * a^3 * b^2 = (2a - 3b)^2 * (27a^3 + 216a^2 b + 76a b^2 + 12b^3) ≥ 0`. -/
lemma amgm_a3_b2_poly {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    3125 * a ^ 3 * b ^ 2 ≤ 108 * (a + b) ^ 5 := by
  have hid : 108 * (a + b) ^ 5 - 3125 * a ^ 3 * b ^ 2 =
      (2 * a - 3 * b) ^ 2 * (27 * a ^ 3 + 216 * a ^ 2 * b + 76 * a * b ^ 2 + 12 * b ^ 3) := by
    ring
  have hpos : 0 ≤ (2 * a - 3 * b) ^ 2 * (27 * a ^ 3 + 216 * a ^ 2 * b + 76 * a * b ^ 2 + 12 * b ^ 3) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Exact numeric KST ceiling at `r_max = 4_000_508`:
    any `K_{3,3}`-free graph on `a + b ≤ 4_000_508` vertices has `≤ 41_500_000_000` edges. -/
lemma kst_numeric_cap {a b e : ℕ} (hab : a + b ≤ 4_000_508)
    (hkst : ((e : ℝ) - 2 * (b : ℝ)) ^ 3 ≤ 2 * (a : ℝ) ^ 3 * (b : ℝ) ^ 2) :
    e ≤ 41_500_000_000 := by
  by_contra hgt
  push Not at hgt
  have h1 : (41_500_000_001 : ℝ) ≤ (e : ℝ) := by exact_mod_cast hgt
  have hb_le : (b : ℝ) ≤ 4_000_508 := by exact_mod_cast (show b ≤ 4_000_508 by omega)
  have hab_r : (a : ℝ) + (b : ℝ) ≤ 4_000_508 := by exact_mod_cast hab
  have hdiff : (41_491_998_985 : ℝ) ≤ (e : ℝ) - 2 * (b : ℝ) := by linarith
  have hcube : (41_491_998_985 : ℝ) ^ 3 ≤ ((e : ℝ) - 2 * (b : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hdiff 3
  have hamgm : 3125 * (a : ℝ) ^ 3 * (b : ℝ) ^ 2 ≤ 108 * ((a : ℝ) + (b : ℝ)) ^ 5 :=
    amgm_a3_b2_poly (Nat.cast_nonneg a) (Nat.cast_nonneg b)
  have hpow5 : ((a : ℝ) + (b : ℝ)) ^ 5 ≤ (4_000_508 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hab_r 5
  have hcomb : 3125 * (41_491_998_985 : ℝ) ^ 3 ≤ 2 * 108 * (4_000_508 : ℝ) ^ 5 := by linarith
  norm_num at hcomb

lemma four_mul_le_sq_add (a b : ℕ) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  zify; nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]

/-- **Step 3.4 Main Theorem (`step34_maximal_curves` — interior curve counts `S_c° / M_c°`):**
    At `N = 1_000_000` and `r' ≤ 4 * N + 8 + 500 = 4_000_508`, there exist two maximal locked
    curves `ℓ₁*, ℓ₂*` (with `ℓ₁*.side = true`, `ℓ₂*.side = false`) whose interior counts
    `m_c° := (Aint D ℓ_c*).card`, `n_c° := (Bint D ℓ_c*).card` satisfy
    `1_838_324 ≤ m_c° + n_c°`, hence `(paramA D ℓ_c*).card ≥ 838_328` and
    `(paramB D ℓ_c*).card ≥ 838_328` (missing count `≤ 161_672 < 250_000 = N / 4`). -/
theorem step34_maximal_curves {N : ℕ} {hN : 2 ≤ N} {r' : ℕ}
    (D : NormalizedLiftData N hN r')
    (hN_eq : N = 1_000_000) (hr' : r' ≤ 4_000_508) :
    ∃ ℓ1 ℓ2 : LockedCurve,
      ℓ1.side = true ∧ ℓ2.side = false ∧
      1_838_324 ≤ (Aint D ℓ1).card + (Bint D ℓ1).card ∧
      1_838_324 ≤ (Aint D ℓ2).card + (Bint D ℓ2).card ∧
      838_328 ≤ (paramA D ℓ1).card ∧ 838_328 ≤ (paramB D ℓ1).card ∧
      838_328 ≤ (paramA D ℓ2).card ∧ 838_328 ≤ (paramB D ℓ2).card := by
  classical
  have hABV_sum : D.A.card + D.B'.card + D.V0.card = D.E.card := by
    have hdisjAB : Disjoint D.A D.B' := by
      rw [D.hA_def, D.hB'_def]; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hdisjABV : Disjoint (D.A ∪ D.B') D.V0 := by
      rw [D.hA_def, D.hB'_def, D.hV0_def]
      exact Finset.disjoint_left.mpr fun u hu hv => by
        simp only [Finset.mem_union, Finset.mem_filter] at hu hv
        rcases hu with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [hv.2]
    have hun : D.A ∪ D.B' ∪ D.V0 = D.E := by
      ext u; rw [D.hA_def, D.hB'_def, D.hV0_def]
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h; rcases lt_trichotomy (u 3) 0 with h1 | h2 | h3
        · exact Or.inl (Or.inr ⟨h, h1⟩)
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl (Or.inl ⟨h, h3⟩)
    rw [← hun, Finset.card_union_of_disjoint hdisjABV, Finset.card_union_of_disjoint hdisjAB]
  have hAB_le : D.A.card + D.B'.card ≤ 4_000_508 := by
    have := D.hE_card; have := D.hr₁_le; omega
  have hV0_le : D.V0.card ≤ 4_000_508 := by
    have := D.hE_card; have := D.hr₁_le; omega
  let Gside : Bool → Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := fun c => if c then D.G1 else D.G2
  let K33s : Bool → Finset (Finset (Fin 4 → ℝ) × Finset (Fin 4 → ℝ)) := fun c =>
    (D.A.powersetCard 3 ×ˢ D.B'.powersetCard 3).filter fun p => p.1 ×ˢ p.2 ⊆ Gside c
  have hK33_curve : ∀ (c : Bool) (p : Finset (Fin 4 → ℝ) × Finset (Fin 4 → ℝ)), p ∈ K33s c →
      ∃ ℓ : LockedCurve, ℓ.side = c ∧
        3 ≤ (paramA D ℓ).card ∧ 3 ≤ (paramB D ℓ).card ∧
        p.1 ⊆ Aset D ℓ ∧ p.2 ⊆ Bset D ℓ := by
    intro c p hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hsub⟩
    rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
    have hc1 : p.1.card = 3 := (Finset.mem_powersetCard.mp hp1).2
    have hc2 : p.2.card = 3 := (Finset.mem_powersetCard.mp hp2).2
    let e1 : Fin 3 ≃ p.1 := (finCongr hc1.symm).trans p.1.equivFin.symm
    let e2 : Fin 3 ≃ p.2 := (finCongr hc2.symm).trans p.2.equivFin.symm
    let fa : Fin 3 → Fin 4 → ℝ := fun i => (e1 i).1
    let fb : Fin 3 → Fin 4 → ℝ := fun j => (e2 j).1
    have hfa_inj : Function.Injective fa := fun i1 i2 h => e1.injective (Subtype.ext h)
    have hfb_inj : Function.Injective fb := fun j1 j2 h => e2.injective (Subtype.ext h)
    obtain ⟨ℓ, hside, hla, hlb⟩ := k33_locks_to_curve D c fa fb hfa_inj hfb_inj
      (fun i j => hsub (Finset.mem_product.mpr ⟨(e1 i).2, (e2 j).2⟩))
    have h1sub : p.1 ⊆ Aset D ℓ := by
      intro a ha
      let i := e1.symm ⟨a, ha⟩
      have hfa : fa i = a := by simp [fa, i]
      obtain ⟨idx, hidx⟩ := hla i
      rw [← hfa, hidx]
      refine Finset.mem_image.mpr ⟨if ℓ.ori then aprileT N hN idx else aprileS N hN idx, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · cases hori : ℓ.ori <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          exact Finset.mem_image_of_mem _ (Finset.mem_univ idx)
      · rw [← hidx, hfa]; exact (Finset.mem_powersetCard.mp hp1).1 ha
    have h2sub : p.2 ⊆ Bset D ℓ := by
      intro b hb
      let j := e2.symm ⟨b, hb⟩
      have hfb : fb j = b := by simp [fb, j]
      obtain ⟨idx, hidx⟩ := hlb j
      rw [← hfb, hidx]
      refine Finset.mem_image.mpr ⟨if ℓ.ori then aprileS N hN idx else aprileT N hN idx, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · cases hori : ℓ.ori <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          exact Finset.mem_image_of_mem _ (Finset.mem_univ idx)
      · rw [← hidx, hfb]; exact (Finset.mem_powersetCard.mp hp2).1 hb
    have hA3 : 3 ≤ (paramA D ℓ).card := by
      rw [← card_Aset_eq D ℓ, ← hc1]; exact Finset.card_le_card h1sub
    have hB3 : 3 ≤ (paramB D ℓ).card := by
      rw [← card_Bset_eq D ℓ, ← hc2]; exact Finset.card_le_card h2sub
    exact ⟨ℓ, hside, hA3, hB3, h1sub, h2sub⟩
  choose curveOf hcurve_side hcurve_A3 hcurve_B3 hcurve_sub1 hcurve_sub2 using hK33_curve
  let Curves : Bool → Finset LockedCurve := fun c =>
    (K33s c).attach.image fun x => curveOf c x.1 x.2
  have hC_spec : ∀ c (ℓ : LockedCurve), ℓ ∈ Curves c →
      ℓ.side = c ∧ 3 ≤ (paramA D ℓ).card ∧ 3 ≤ (paramB D ℓ).card := by
    intro c ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨⟨p, hp⟩, _, rfl⟩
    exact ⟨hcurve_side c p hp, hcurve_A3 c p hp, hcurve_B3 c p hp⟩
  have hC_int_pos : ∀ c ℓ, ℓ ∈ Curves c → 1 ≤ (Aint D ℓ).card ∧ 1 ≤ (Bint D ℓ).card := by
    intro c ℓ hℓ
    obtain ⟨_, hA3, hB3⟩ := hC_spec c ℓ hℓ
    have h1 := card_interiorFinset_add_two_ge (paramA D ℓ)
    have h2 := card_interiorFinset_add_two_ge (paramB D ℓ)
    rw [card_Aint_eq, card_Bint_eq]; omega
  have hC_param_le : ∀ ℓ : LockedCurve, (paramA D ℓ).card ≤ 1_000_000 ∧ (paramB D ℓ).card ≤ 1_000_000 := by
    intro ℓ
    have h1 : (paramA D ℓ).card ≤ N :=
      (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans (by simp))
    have h2 : (paramB D ℓ).card ≤ N :=
      (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans (by simp))
    omega
  have hC_disj_side : Disjoint (Curves true) (Curves false) :=
    Finset.disjoint_left.mpr fun ℓ h1 h2 => by
      have s1 := (hC_spec true ℓ h1).1; have s2 := (hC_spec false ℓ h2).1
      rw [s1] at s2; cases s2
  have hAint_pw : ∀ (S : Finset LockedCurve), S ⊆ Curves true ∪ Curves false →
      (S : Set LockedCurve).PairwiseDisjoint (Aint D) := by
    intro S hS ℓ1 h1 ℓ2 h2 hne
    have h1' : ℓ1 ∈ Curves true ∨ ℓ1 ∈ Curves false := Finset.mem_union.mp (hS h1)
    have h2' : ℓ2 ∈ Curves true ∨ ℓ2 ∈ Curves false := Finset.mem_union.mp (hS h2)
    have hA1 : 2 ≤ (paramA D ℓ1).card := by rcases h1' with h | h <;> have := (hC_spec _ ℓ1 h).2.1 <;> omega
    have hB1 : 2 ≤ (paramB D ℓ1).card := by rcases h1' with h | h <;> have := (hC_spec _ ℓ1 h).2.2 <;> omega
    have hA2 : 2 ≤ (paramA D ℓ2).card := by rcases h2' with h | h <;> have := (hC_spec _ ℓ2 h).2.1 <;> omega
    have hB2 : 2 ≤ (paramB D ℓ2).card := by rcases h2' with h | h <;> have := (hC_spec _ ℓ2 h).2.2 <;> omega
    exact ((two_sided_lens_disjoint D hA1 hB1 hA2 hB2).2 hne).1
  have hBint_pw : ∀ (S : Finset LockedCurve), S ⊆ Curves true ∪ Curves false →
      (S : Set LockedCurve).PairwiseDisjoint (Bint D) := by
    intro S hS ℓ1 h1 ℓ2 h2 hne
    have h1' : ℓ1 ∈ Curves true ∨ ℓ1 ∈ Curves false := Finset.mem_union.mp (hS h1)
    have h2' : ℓ2 ∈ Curves true ∨ ℓ2 ∈ Curves false := Finset.mem_union.mp (hS h2)
    have hA1 : 2 ≤ (paramA D ℓ1).card := by rcases h1' with h | h <;> have := (hC_spec _ ℓ1 h).2.1 <;> omega
    have hB1 : 2 ≤ (paramB D ℓ1).card := by rcases h1' with h | h <;> have := (hC_spec _ ℓ1 h).2.2 <;> omega
    have hA2 : 2 ≤ (paramA D ℓ2).card := by rcases h2' with h | h <;> have := (hC_spec _ ℓ2 h).2.1 <;> omega
    have hB2 : 2 ≤ (paramB D ℓ2).card := by rcases h2' with h | h <;> have := (hC_spec _ ℓ2 h).2.2 <;> omega
    exact ((two_sided_lens_disjoint D hA1 hB1 hA2 hB2).2 hne).2
  -- Interior counts: `S_c° := ∑_{ℓ ∈ Curves c} (m_ℓ° + n_ℓ°)` satisfies `S_true° + S_false° ≤ |A| + |B'| ≤ 4_000_508`
  let Scirc : Bool → ℕ := fun c => ∑ ℓ ∈ Curves c, ((Aint D ℓ).card + (Bint D ℓ).card)
  have hScirc_sum_le : Scirc true + Scirc false ≤ D.A.card + D.B'.card := by
    have hsumA : ∑ ℓ ∈ Curves true ∪ Curves false, (Aint D ℓ).card ≤ D.A.card := by
      rw [← Finset.card_biUnion (hAint_pw _ (Finset.Subset.refl _))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun ℓ _ => (Aint_subset_Aset D ℓ).trans (Aset_subset_A D ℓ))
    have hsumB : ∑ ℓ ∈ Curves true ∪ Curves false, (Bint D ℓ).card ≤ D.B'.card := by
      rw [← Finset.card_biUnion (hBint_pw _ (Finset.Subset.refl _))]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun ℓ _ => (Bint_subset_Bset D ℓ).trans (Bset_subset_B' D ℓ))
    have hu : Scirc true + Scirc false =
        (∑ ℓ ∈ Curves true ∪ Curves false, (Aint D ℓ).card) +
        (∑ ℓ ∈ Curves true ∪ Curves false, (Bint D ℓ).card) := by
      dsimp [Scirc]
      rw [← Finset.sum_union hC_disj_side, Finset.sum_add_distrib]
    omega
  have hside_int_bound : ∀ c : Bool,
      958_000_000_000 ≤ ∑ ℓ ∈ Curves c, (Aint D ℓ).card * (Bint D ℓ).card := by
    intro c
    let Gint : Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
      (Curves c).biUnion fun ℓ => Aint D ℓ ×ˢ Bint D ℓ
    let Gbdry : Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
      (Curves c).biUnion fun ℓ => (Aset D ℓ ×ˢ Bset D ℓ) \ (Aint D ℓ ×ˢ Bint D ℓ)
    let Gfree : Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ)) :=
      (Gside c).filter fun ab => ∀ ℓ ∈ Curves c, ab ∉ Aset D ℓ ×ˢ Bset D ℓ
    have hcov : Gside c ⊆ Gint ∪ Gbdry ∪ Gfree := by
      intro ab hab
      by_cases hex : ∃ ℓ ∈ Curves c, ab ∈ Aset D ℓ ×ˢ Bset D ℓ
      · obtain ⟨ℓ, hℓ, habℓ⟩ := hex
        by_cases hint : ab ∈ Aint D ℓ ×ˢ Bint D ℓ
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨ℓ, hℓ, hint⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_sdiff.mpr ⟨habℓ, hint⟩⟩))
      · push Not at hex
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hab, hex⟩)
    have hGint_le : Gint.card ≤ ∑ ℓ ∈ Curves c, (Aint D ℓ).card * (Bint D ℓ).card :=
      (Finset.card_biUnion_le).trans (by simp [Finset.card_product])
    have hGbdry_le : Gbdry.card ≤ 6 * (D.A.card + D.B'.card) := by
      have h1 : Gbdry.card ≤ ∑ ℓ ∈ Curves c, ((Aset D ℓ ×ˢ Bset D ℓ) \ (Aint D ℓ ×ˢ Bint D ℓ)).card :=
        Finset.card_biUnion_le
      have h2 : ∀ ℓ ∈ Curves c, ((Aset D ℓ ×ˢ Bset D ℓ) \ (Aint D ℓ ×ˢ Bint D ℓ)).card ≤
          2 * ((Aint D ℓ).card + (Bint D ℓ).card) + 8 := by
        intro ℓ _
        have hsub : Aint D ℓ ×ˢ Bint D ℓ ⊆ Aset D ℓ ×ˢ Bset D ℓ :=
          Finset.product_subset_product (Aint_subset_Aset D ℓ) (Bint_subset_Bset D ℓ)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_product, Finset.card_product]
        have ha : (Aset D ℓ).card ≤ (Aint D ℓ).card + 2 := by
          rw [card_Aset_eq, card_Aint_eq]; exact card_interiorFinset_add_two_ge _
        have hb : (Bset D ℓ).card ≤ (Bint D ℓ).card + 2 := by
          rw [card_Bset_eq, card_Bint_eq]; exact card_interiorFinset_add_two_ge _
        have hmul : (Aset D ℓ).card * (Bset D ℓ).card ≤ ((Aint D ℓ).card + 2) * ((Bint D ℓ).card + 2) :=
          Nat.mul_le_mul ha hb
        have hexp : ((Aint D ℓ).card + 2) * ((Bint D ℓ).card + 2) =
            (Aint D ℓ).card * (Bint D ℓ).card + 2 * ((Aint D ℓ).card + (Bint D ℓ).card) + 4 := by ring
        omega
      have hC_card_leA : (Curves c).card ≤ D.A.card := by
        calc (Curves c).card = ∑ _ℓ ∈ Curves c, 1 := by simp
          _ ≤ ∑ ℓ ∈ Curves c, (Aint D ℓ).card := Finset.sum_le_sum fun ℓ hℓ => (hC_int_pos c ℓ hℓ).1
          _ ≤ D.A.card := by
            rw [← Finset.card_biUnion (hAint_pw _ (by cases c <;> simp))]
            exact Finset.card_le_card (Finset.biUnion_subset.mpr fun ℓ _ => (Aint_subset_Aset D ℓ).trans (Aset_subset_A D ℓ))
      have hC_card_leB : (Curves c).card ≤ D.B'.card := by
        calc (Curves c).card = ∑ _ℓ ∈ Curves c, 1 := by simp
          _ ≤ ∑ ℓ ∈ Curves c, (Bint D ℓ).card := Finset.sum_le_sum fun ℓ hℓ => (hC_int_pos c ℓ hℓ).2
          _ ≤ D.B'.card := by
            rw [← Finset.card_biUnion (hBint_pw _ (by cases c <;> simp))]
            exact Finset.card_le_card (Finset.biUnion_subset.mpr fun ℓ _ => (Bint_subset_Bset D ℓ).trans (Bset_subset_B' D ℓ))
      have hSc_le : Scirc c ≤ D.A.card + D.B'.card := by cases c <;> omega
      calc Gbdry.card
          ≤ ∑ ℓ ∈ Curves c, (2 * ((Aint D ℓ).card + (Bint D ℓ).card) + 8) :=
            h1.trans (Finset.sum_le_sum h2)
        _ = 2 * Scirc c + 8 * (Curves c).card := by
            dsimp [Scirc]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]; ring
        _ ≤ 6 * (D.A.card + D.B'.card) := by omega
    have hGfree_le : Gfree.card ≤ 41_500_000_000 := by
      have hsub : Gfree ⊆ D.A ×ˢ D.B' := (Finset.filter_subset _ _).trans (by
        cases c; exact D.hG2_sub; exact D.hG1_sub)
      have hfree : ∀ (SA SB : Finset (Fin 4 → ℝ)), SA.card = 3 → SB.card = 3 → ¬(SA ×ˢ SB ⊆ Gfree) := by
        intro SA SB hSA hSB hprod
        have hSA_sub : SA ⊆ D.A := fun a ha => by
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < SB.card)
          have hmem : (a, b) ∈ SA ×ˢ SB := Finset.mem_product.mpr ⟨ha, hb⟩
          exact (Finset.mem_product.mp (hsub (hprod hmem))).1
        have hSB_sub : SB ⊆ D.B' := fun b hb => by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < SA.card)
          have hmem : (a, b) ∈ SA ×ˢ SB := Finset.mem_product.mpr ⟨ha, hb⟩
          exact (Finset.mem_product.mp (hsub (hprod hmem))).2
        have hK : (SA, SB) ∈ K33s c := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSA_sub, hSA⟩,
                                   Finset.mem_powersetCard.mpr ⟨hSB_sub, hSB⟩⟩,
           hprod.trans (Finset.filter_subset _ _)⟩
        let ℓ := curveOf c (SA, SB) hK
        have hℓ_mem : ℓ ∈ Curves c := Finset.mem_image.mpr ⟨⟨(SA, SB), hK⟩, Finset.mem_attach _ _, rfl⟩
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < SA.card)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < SB.card)
        have hmem_ab : (a, b) ∈ SA ×ˢ SB := Finset.mem_product.mpr ⟨ha, hb⟩
        have hmem_free := hprod hmem_ab
        exact (Finset.mem_filter.mp hmem_free).2 ℓ hℓ_mem
          (Finset.mem_product.mpr ⟨hcurve_sub1 c (SA, SB) hK ha, hcurve_sub2 c (SA, SB) hK hb⟩)
      exact kst_numeric_cap hAB_le (kst_k33_free_bound D.A D.B' Gfree hsub hfree)
    have hGc_ge : 1_000_000 ^ 2 ≤ (Gside c).card + D.V0.card := by
      have hN2 : N ^ 2 = 1_000_000 ^ 2 := by rw [hN_eq]
      rw [← hN2]; cases c; exact D.hG2_card; exact D.hG1_card
    have hcov_card : (Gside c).card ≤ Gint.card + Gbdry.card + Gfree.card :=
      (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  have hM_exists : ∀ c : Bool, ∃ ℓ ∈ Curves c,
      4 * 958_000_000_000 ≤ ((Aint D ℓ).card + (Bint D ℓ).card) * Scirc c ∧
      (Aint D ℓ).card + (Bint D ℓ).card ≤ 2_000_000 := by
    intro c
    have hpos_sum : 0 < ∑ ℓ ∈ Curves c, (Aint D ℓ).card * (Bint D ℓ).card :=
      lt_of_lt_of_le (by norm_num) (hside_int_bound c)
    have hne : (Curves c).Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; rw [he] at hpos_sum; simp at hpos_sum
    obtain ⟨ℓstar, hℓstar, hmax⟩ := Finset.exists_max_image (Curves c)
      (fun ℓ => (Aint D ℓ).card + (Bint D ℓ).card) hne
    let Mcirc := (Aint D ℓstar).card + (Bint D ℓstar).card
    have h4prod : 4 * (∑ ℓ ∈ Curves c, (Aint D ℓ).card * (Bint D ℓ).card) ≤ Mcirc * Scirc c := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      have hle : (Aint D ℓ).card + (Bint D ℓ).card ≤ Mcirc := hmax ℓ hℓ
      have hsq := four_mul_le_sq_add (Aint D ℓ).card (Bint D ℓ).card
      exact hsq.trans (Nat.mul_le_mul_right _ hle)
    have hMle : Mcirc ≤ 2_000_000 := by
      have ha := (hC_param_le ℓstar).1; have hb := (hC_param_le ℓstar).2
      have h1 : (Aint D ℓstar).card ≤ (paramA D ℓstar).card := by
        rw [card_Aint_eq]; exact Finset.card_le_card (interiorFinset_subset _)
      have h2 : (Bint D ℓstar).card ≤ (paramB D ℓstar).card := by
        rw [card_Bint_eq]; exact Finset.card_le_card (interiorFinset_subset _)
      omega
    exact ⟨ℓstar, hℓstar, (Nat.mul_le_mul_left 4 (hside_int_bound c)).trans h4prod, hMle⟩
  obtain ⟨ℓ1, hℓ1_mem, h1_prod, h1_Mle⟩ := hM_exists true
  obtain ⟨ℓ2, hℓ2_mem, h2_prod, h2_Mle⟩ := hM_exists false
  have hS1_ge : 1_916_000 ≤ Scirc true := by nlinarith
  have hS2_ge : 1_916_000 ≤ Scirc false := by nlinarith
  have hS1_le : Scirc true ≤ 2_084_508 := by omega
  have hS2_le : Scirc false ≤ 2_084_508 := by omega
  have hM1_ge : 1_838_324 ≤ (Aint D ℓ1).card + (Bint D ℓ1).card := by nlinarith
  have hM2_ge : 1_838_324 ≤ (Aint D ℓ2).card + (Bint D ℓ2).card := by nlinarith
  have hparam_from_int : ∀ ℓ : LockedCurve, 1_838_324 ≤ (Aint D ℓ).card + (Bint D ℓ).card →
      838_328 ≤ (paramA D ℓ).card ∧ 838_328 ≤ (paramB D ℓ).card := by
    intro ℓ hM
    have hA_le := (hC_param_le ℓ).1; have hB_le := (hC_param_le ℓ).2
    have hAi_sub : (Aint D ℓ).card ≤ (paramA D ℓ).card := by
      rw [card_Aint_eq]; exact Finset.card_le_card (interiorFinset_subset _)
    have hBi_sub : (Bint D ℓ).card ≤ (paramB D ℓ).card := by
      rw [card_Bint_eq]; exact Finset.card_le_card (interiorFinset_subset _)
    have hA_ge2 : 2 ≤ (paramA D ℓ).card := by omega
    have hB_ge2 : 2 ≤ (paramB D ℓ).card := by omega
    have hAi2 : (Aint D ℓ).card + 2 ≤ (paramA D ℓ).card := by
      rw [card_Aint_eq]; exact card_interiorFinset_add_two_le _ hA_ge2
    have hBi2 : (Bint D ℓ).card + 2 ≤ (paramB D ℓ).card := by
      rw [card_Bint_eq]; exact card_interiorFinset_add_two_le _ hB_ge2
    omega
  obtain ⟨hA1_ge, hB1_ge⟩ := hparam_from_int ℓ1 hM1_ge
  obtain ⟨hA2_ge, hB2_ge⟩ := hparam_from_int ℓ2 hM2_ge
  exact ⟨ℓ1, ℓ2, (hC_spec true ℓ1 hℓ1_mem).1, (hC_spec false ℓ2 hℓ2_mem).1,
    hM1_ge, hM2_ge, hA1_ge, hB1_ge, hA2_ge, hB2_ge⟩

end Step34LensKST

/-! ## Section 2: Step 3.5 — Sign Selection, Zero Cross-Edges, `R`-Degree `≤ 2`, & Bootstrap `m = 0` -/

section Step35Bootstrap

/-- A quadratic vanishing at three pairwise distinct real numbers is identically zero. -/
lemma quad_three_roots_zero {A2 A1 A0 y0 y1 y2 : ℝ}
    (h01 : y0 ≠ y1) (h02 : y0 ≠ y2) (h12 : y1 ≠ y2)
    (hr0 : A2 * y0 ^ 2 + A1 * y0 + A0 = 0)
    (hr1 : A2 * y1 ^ 2 + A1 * y1 + A0 = 0)
    (hr2 : A2 * y2 ^ 2 + A1 * y2 + A0 = 0) :
    A2 = 0 ∧ A1 = 0 ∧ A0 = 0 := by
  have hd01 : y1 - y0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
  have hd02 : y2 - y0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h02)
  have hd12 : y2 - y1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have h1 : (y1 - y0) * (A2 * (y1 + y0) + A1) = 0 := by linarith
  have h2 : (y2 - y0) * (A2 * (y2 + y0) + A1) = 0 := by linarith
  have h1' := (mul_eq_zero.mp h1).resolve_left hd01
  have h2' := (mul_eq_zero.mp h2).resolve_left hd02
  have h3 : (y2 - y1) * A2 = 0 := by linarith
  have hA2 : A2 = 0 := (mul_eq_zero.mp h3).resolve_left hd12
  have hA1 : A1 = 0 := by rw [hA2] at h1'; linarith
  have hA0 : A0 = 0 := by rw [hA2, hA1] at hr0; linarith
  exact ⟨hA2, hA1, hA0⟩

/-- Exact coordinate formula for `crossMid4 (lockedA ℓa x) (lockedB ℓb y)` for any two locked curves. -/
lemma crossMid4_locked_pair (ℓa ℓb : LockedCurve) (x y : ℝ) (j : Fin 3) :
    let W := (ℓb.k * (ℓa.h + ℓa.k)) / (ℓa.k * (ℓa.h + ℓb.k))
    let U := (ℓa.h * (ℓb.h + ℓb.k)) / (ℓb.h * (ℓa.h + ℓb.k))
    crossMid4 (lockedA ℓa x) (lockedB ℓb y) j =
      (ℓb.k / (ℓa.h + ℓb.k)) * (ℓa.c0 j - (ℓa.h / ℓb.h) * ℓb.c0 j) +
        (W / 2) * curveA ℓa.side ℓa.ori x j +
        (U / 2) * curveB ℓb.side ℓb.ori y j := by
  have hka : ℓa.k ≠ 0 := ne_of_gt ℓa.hk
  have hhb : ℓb.h ≠ 0 := ne_of_gt ℓb.hh
  have hd : ℓa.h + ℓb.k ≠ 0 := ne_of_gt (add_pos ℓa.hh ℓb.hk)
  have hden : ℓa.h - -ℓb.k = ℓa.h + ℓb.k := by ring
  simp only [crossMid4, lockedA_castSucc, lockedB_castSucc, lockedA_three, lockedB_three, neg_neg, hden]
  field_simp [hka, hhb, hd]; ring

/-- Exact AM-GM identity for the average cross-midpoint weights:
    `W_avg_12 * W_avg_21 - 1 = (h₂ k₁ (h₁ + k₂) - h₁ k₂ (h₂ + k₁))² / (4 h₁ k₁ h₂ k₂ (h₁ + k₂) (h₂ + k₁)) ≥ 0`. -/
lemma cross_weight_amgm {h1 k1 h2 k2 : ℝ} (hh1 : 0 < h1) (hk1 : 0 < k1) (hh2 : 0 < h2) (hk2 : 0 < k2) :
    let W0 := (k2 * (h1 + k1)) / (k1 * (h1 + k2))
    let U0 := (h1 * (h2 + k2)) / (h2 * (h1 + k2))
    let W1 := (k1 * (h2 + k2)) / (k2 * (h2 + k1))
    let U1 := (h2 * (h1 + k1)) / (h1 * (h2 + k1))
    ((W0 + U0) / 2) * ((W1 + U1) / 2) - 1 =
      (h2 * k1 * (h1 + k2) - h1 * k2 * (h2 + k1)) ^ 2 /
        (4 * h1 * k1 * h2 * k2 * (h1 + k2) * (h2 + k1)) ∧
    1 ≤ ((W0 + U0) / 2) * ((W1 + U1) / 2) := by
  intro W0 U0 W1 U1
  have h12 : h1 + k2 ≠ 0 := ne_of_gt (add_pos hh1 hk2)
  have h21 : h2 + k1 ≠ 0 := ne_of_gt (add_pos hh2 hk1)
  have hid : ((W0 + U0) / 2) * ((W1 + U1) / 2) - 1 =
      (h2 * k1 * (h1 + k2) - h1 * k2 * (h2 + k1)) ^ 2 /
        (4 * h1 * k1 * h2 * k2 * (h1 + k2) * (h2 + k1)) := by
    dsimp only [W0, U0, W1, U1]
    field_simp [ne_of_gt hh1, ne_of_gt hk1, ne_of_gt hh2, ne_of_gt hk2, h12, h21]
    ring
  have hnn : 0 ≤ (h2 * k1 * (h1 + k2) - h1 * k2 * (h2 + k1)) ^ 2 /
      (4 * h1 * k1 * h2 * k2 * (h1 + k2) * (h2 + k1)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  exact ⟨hid, by linarith⟩

/-- Any subset of size `≥ 838_328` inside `T_N` or `S_N` (at `N = 1_000_000`) hits both the
    left `10⁻³`-cluster `[-1, -1 + 10⁻³]` and the right `10⁻³`-cluster `[1 - 10⁻³, 1]`. -/
lemma cluster_witnesses {N : ℕ} {hN : 2 ≤ N} (hN_eq : N = 1_000_000)
    (useT : Bool) {S : Finset ℝ}
    (hsub : S ⊆ Finset.univ.image (if useT then aprileT N hN else aprileS N hN))
    (hcard : 838_328 ≤ S.card) :
    (∃ xlo ∈ S, -1 ≤ xlo ∧ xlo ≤ -1 + 1 / 1000) ∧
    (∃ xhi ∈ S, 1 - 1 / 1000 ≤ xhi ∧ xhi ≤ 1) := by
  classical
  have hspec := aprileTS_spec N hN
  let f : Fin N → ℝ := if useT then aprileT N hN else aprileS N hN
  have hf_inj : Function.Injective f := by cases useT <;> simp [f, hspec.1, hspec.2.1]
  have hf_bd : ∀ i : Fin N, -1 ≤ f i ∧ f i ≤ 1 := fun i => by
    cases useT <;> simp [f, hspec.2.2.2.2.2.2.1 i, hspec.2.2.2.2.2.2.2.1 i]
  have hlo_cnt : N / 4 ≤ (Finset.univ.filter fun i : Fin N => f i ≤ -1 + 1 / 1000).card := by
    cases useT
    · exact hspec.2.2.2.2.2.2.2.2.2.2.1
    · exact hspec.2.2.2.2.2.2.2.2.1
  have hhi_cnt : N / 4 ≤ (Finset.univ.filter fun i : Fin N => 1 - 1 / 1000 ≤ f i).card := by
    cases useT
    · exact hspec.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hspec.2.2.2.2.2.2.2.2.2.1
  have himg_card : (Finset.univ.image f).card = N := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hhit : ∀ (P : ℝ → Prop) [DecidablePred P],
      N / 4 ≤ (Finset.univ.filter fun i : Fin N => P (f i)).card →
      ∃ x ∈ S, -1 ≤ x ∧ x ≤ 1 ∧ P x := by
    intro P _ hP
    let C := (Finset.univ.filter fun i : Fin N => P (f i)).image f
    have hC_card : N / 4 ≤ C.card := by
      rwa [Finset.card_image_of_injective _ hf_inj]
    have hC_sub : C ⊆ Finset.univ.image f := Finset.image_subset_image (Finset.filter_subset _ _)
    by_contra hnone; push Not at hnone
    have hdisj : Disjoint S C := Finset.disjoint_left.mpr fun x hxS hxC => by
      rcases Finset.mem_image.mp hxC with ⟨i, hi, rfl⟩
      exact hnone (f i) hxS (hf_bd i).1 (hf_bd i).2 (Finset.mem_filter.mp hi).2
    have hle := Finset.card_le_card (Finset.union_subset hsub hC_sub)
    rw [Finset.card_union_of_disjoint hdisj, himg_card] at hle
    omega
  obtain ⟨xlo, hloS, hlo1, _, hloP⟩ := hhit (fun x => x ≤ -1 + 1 / 1000) hlo_cnt
  obtain ⟨xhi, hhiS, _, hhi2, hhiP⟩ := hhit (fun x => 1 - 1 / 1000 ≤ x) hhi_cnt
  exact ⟨⟨xlo, hloS, hlo1, hloP⟩, ⟨xhi, hhiS, hhiP, hhi2⟩⟩

/-- Pure-scalar opposite-orientation contradiction from `(12/5)(999/1000) W_avg ≤ 11/5` and `W_avg_12 * W_avg_21 ≥ 1`. -/
private lemma opp_ori_scalar_kill {W0 U0 W1 U1 : ℝ} (hW0 : 0 < W0) (hU0 : 0 < U0)
    (hW1 : 0 < W1) (hU1 : 0 < U1) (hamgm : 1 ≤ ((W0 + U0) / 2) * ((W1 + U1) / 2))
    (h12 : (12 / 5 : ℝ) * (999 / 1000) * ((W0 + U0) / 2) ≤ 11 / 5)
    (h21 : (12 / 5 : ℝ) * (999 / 1000) * ((W1 + U1) / 2) ≤ 11 / 5) : False := by
  have hpos1 : 0 < (12 / 5 : ℝ) * (999 / 1000) * ((W0 + U0) / 2) := by positivity
  have hpos2 : 0 < (12 / 5 : ℝ) * (999 / 1000) * ((W1 + U1) / 2) := by positivity
  have hmul : ((12 / 5 : ℝ) * (999 / 1000)) ^ 2 * (((W0 + U0) / 2) * ((W1 + U1) / 2)) ≤ (11 / 5 : ℝ) ^ 2 := by
    nlinarith only [h12, h21, hpos1, hpos2]
  nlinarith only [hmul, hamgm]

/-- Pure-scalar same-orientation `|x₂| < 2` bound from endpoint width and `|x_c| + |x₂|/5 ≤ 1`. -/
private lemma same_ori_x2_lt_two {W U dx dy p0hi p0lo p2hi p2lo p2 : ℝ}
    (hW : 0 < W) (hU : 0 < U)
    (hdx : 2 * (999 / 1000 : ℝ) ≤ dx) (hdy : 2 * (999 / 1000 : ℝ) ≤ dy)
    (havg_ge : (999 / 1000 : ℝ) ≤ (W + U) / 2) (havg_le : (999 / 1000 : ℝ) * ((W + U) / 2) ≤ 1)
    (hdiff0 : p0hi - p0lo = (W / 2) * dx + (U / 2) * dy)
    (hbd_hi : |p0hi| + (1 / 5 : ℝ) * |p2hi| ≤ 1) (hbd_lo : |p0lo| + (1 / 5 : ℝ) * |p2lo| ≤ 1)
    (hstep2 : |p2 - p2hi| ≤ ((W + U) / 2) * (1 / 20)) : |p2| < 2 := by
  have h1 := le_abs_self p0hi; have h2 := neg_le_abs p0lo; have h3 := abs_nonneg p2lo
  have hdx_ge : 2 * (999 / 1000 : ℝ) * ((W + U) / 2) ≤ p0hi - p0lo := by nlinarith only [hdiff0, hdx, hdy, hW, hU]
  have hp2hi_le : |p2hi| ≤ 1 / 10 := by nlinarith only [hbd_hi, hbd_lo, h1, h2, h3, hdx_ge, havg_ge]
  have htri := abs_sub_abs_le_abs_sub p2 p2hi
  linarith only [htri, hp2hi_le, hstep2, havg_le]

/-- Step 3.5A (part 1): Opposite orientations `ℓ1.ori ≠ ℓ2.ori` are ruled out by `(12/5)(999/1000) > 11/5`. -/
private lemma step35_same_ori {N : ℕ} {hN : 2 ≤ N} {r' : ℕ}
    (D : NormalizedLiftData N hN r') (hN_eq : N = 1_000_000)
    {ℓ1 ℓ2 : LockedCurve} (hs1 : ℓ1.side = true) (hs2 : ℓ2.side = false)
    (hA1 : 838_328 ≤ (paramA D ℓ1).card) (hB1 : 838_328 ≤ (paramB D ℓ1).card)
    (hA2 : 838_328 ≤ (paramA D ℓ2).card) (hB2 : 838_328 ≤ (paramB D ℓ2).card) :
    ℓ1.ori = ℓ2.ori := by
  obtain ⟨⟨x1lo, hx1lo, _, hx1lo2⟩, ⟨x1hi, hx1hi, hx1hi1, _⟩⟩ :=
    cluster_witnesses (hN := hN) hN_eq ℓ1.ori (Finset.filter_subset _ _) hA1
  obtain ⟨⟨y1lo, hy1lo, _, hy1lo2⟩, ⟨y1hi, hy1hi, hy1hi1, _⟩⟩ :=
    cluster_witnesses (hN := hN) hN_eq (!ℓ1.ori) (by cases ho : ℓ1.ori <;> simpa [paramB, ho] using Finset.filter_subset _ _) hB1
  obtain ⟨⟨x2lo, hx2lo, _, hx2lo2⟩, ⟨x2hi, hx2hi, hx2hi1, _⟩⟩ :=
    cluster_witnesses (hN := hN) hN_eq ℓ2.ori (Finset.filter_subset _ _) hA2
  obtain ⟨⟨y2lo, hy2lo, _, hy2lo2⟩, ⟨y2hi, hy2hi, hy2hi1, _⟩⟩ :=
    cluster_witnesses (hN := hN) hN_eq (!ℓ2.ori) (by cases ho : ℓ2.ori <;> simpa [paramB, ho] using Finset.filter_subset _ _) hB2
  have hdx1 : 2 * (999 / 1000 : ℝ) ≤ x1hi - x1lo := by linarith only [hx1lo2, hx1hi1]
  have hdy1 : 2 * (999 / 1000 : ℝ) ≤ y1hi - y1lo := by linarith only [hy1lo2, hy1hi1]
  have hdx2 : 2 * (999 / 1000 : ℝ) ≤ x2hi - x2lo := by linarith only [hx2lo2, hx2hi1]
  have hdy2 : 2 * (999 / 1000 : ℝ) ≤ y2hi - y2lo := by linarith only [hy2lo2, hy2hi1]
  have hbd_sum : ∀ (ℓa ℓb : LockedCurve) (x y : ℝ), x ∈ paramA D ℓa → y ∈ paramB D ℓb →
      |crossMid4 (lockedA ℓa x) (lockedB ℓb y) 0| + |crossMid4 (lockedA ℓa x) (lockedB ℓb y) 1| ≤ 11 / 10 := by
    intro ℓa ℓb x y hx hy
    have ha := (Finset.mem_filter.mp (D.hA_def ▸ (Finset.mem_filter.mp hx).2))
    have hb := (Finset.mem_filter.mp (D.hB'_def ▸ (Finset.mem_filter.mp hy).2))
    have h := (mem_convexHull_polar_bounds N hN (D.hcross_mem _ ha.1 _ hb.1 ha.2 hb.2)).2.2.2.2
    have h2nn := abs_nonneg (crossMid4 (lockedA ℓa x) (lockedB ℓb y) 2)
    linarith only [h, h2nn]
  set W0 : ℝ := (ℓ2.k * (ℓ1.h + ℓ1.k)) / (ℓ1.k * (ℓ1.h + ℓ2.k))
  set U0 : ℝ := (ℓ1.h * (ℓ2.h + ℓ2.k)) / (ℓ2.h * (ℓ1.h + ℓ2.k))
  set W1 : ℝ := (ℓ1.k * (ℓ2.h + ℓ2.k)) / (ℓ2.k * (ℓ2.h + ℓ1.k))
  set U1 : ℝ := (ℓ2.h * (ℓ1.h + ℓ1.k)) / (ℓ1.h * (ℓ2.h + ℓ1.k))
  have hW0_pos : 0 < W0 := div_pos (mul_pos ℓ2.hk (add_pos ℓ1.hh ℓ1.hk)) (mul_pos ℓ1.hk (add_pos ℓ1.hh ℓ2.hk))
  have hU0_pos : 0 < U0 := div_pos (mul_pos ℓ1.hh (add_pos ℓ2.hh ℓ2.hk)) (mul_pos ℓ2.hh (add_pos ℓ1.hh ℓ2.hk))
  have hW1_pos : 0 < W1 := div_pos (mul_pos ℓ1.hk (add_pos ℓ2.hh ℓ2.hk)) (mul_pos ℓ2.hk (add_pos ℓ2.hh ℓ1.hk))
  have hU1_pos : 0 < U1 := div_pos (mul_pos ℓ2.hh (add_pos ℓ1.hh ℓ1.hk)) (mul_pos ℓ1.hh (add_pos ℓ2.hh ℓ1.hk))
  have hamgm : 1 ≤ ((W0 + U0) / 2) * ((W1 + U1) / 2) := (cross_weight_amgm ℓ1.hh ℓ1.hk ℓ2.hh ℓ2.hk).2
  by_contra hne_ori
  have h12_le : (12 / 5 : ℝ) * (999 / 1000) * ((W0 + U0) / 2) ≤ 11 / 5 := by
    cases ho1 : ℓ1.ori <;> cases ho2 : ℓ2.ori
    · rw [ho1, ho2] at hne_ori; exact absurd rfl hne_ori
    · have hp := hbd_sum ℓ1 ℓ2 x1hi y2lo hx1hi hy2lo; have hm := hbd_sum ℓ1 ℓ2 x1lo y2hi hx1lo hy2hi
      have hdiff : (crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2lo) 1 - crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2lo) 0) -
          (crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2hi) 1 - crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2hi) 0) =
          (3 / 5 : ℝ) * W0 * (x1hi - x1lo) + (3 / 5 : ℝ) * U0 * (y2hi - y2lo) := by
        rw [crossMid4_locked_pair ℓ1 ℓ2 x1hi y2lo 1, crossMid4_locked_pair ℓ1 ℓ2 x1hi y2lo 0,
            crossMid4_locked_pair ℓ1 ℓ2 x1lo y2hi 1, crossMid4_locked_pair ℓ1 ℓ2 x1lo y2hi 0]
        simp only [hs1, hs2, ho1, ho2, curveA, curveB, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring
      have hbd : (3 / 5 : ℝ) * W0 * (x1hi - x1lo) + (3 / 5 : ℝ) * U0 * (y2hi - y2lo) ≤ 11 / 5 := by
        linarith only [hdiff, hp, hm, le_abs_self (crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2lo) 1),
          neg_le_abs (crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2lo) 0),
          neg_le_abs (crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2hi) 1),
          le_abs_self (crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2hi) 0)]
      nlinarith only [hbd, hdx1, hdy2, hW0_pos, hU0_pos]
    · have hp := hbd_sum ℓ1 ℓ2 x1hi y2hi hx1hi hy2hi; have hm := hbd_sum ℓ1 ℓ2 x1lo y2lo hx1lo hy2lo
      have hdiff : (crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2hi) 0 + crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2hi) 1) -
          (crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2lo) 0 + crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2lo) 1) =
          (3 / 5 : ℝ) * W0 * (x1hi - x1lo) + (3 / 5 : ℝ) * U0 * (y2hi - y2lo) := by
        rw [crossMid4_locked_pair ℓ1 ℓ2 x1hi y2hi 0, crossMid4_locked_pair ℓ1 ℓ2 x1hi y2hi 1,
            crossMid4_locked_pair ℓ1 ℓ2 x1lo y2lo 0, crossMid4_locked_pair ℓ1 ℓ2 x1lo y2lo 1]
        simp only [hs1, hs2, ho1, ho2, curveA, curveB, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring
      have hbd : (3 / 5 : ℝ) * W0 * (x1hi - x1lo) + (3 / 5 : ℝ) * U0 * (y2hi - y2lo) ≤ 11 / 5 := by
        linarith only [hdiff, hp, hm, le_abs_self (crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2hi) 0),
          le_abs_self (crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2hi) 1),
          neg_le_abs (crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2lo) 0),
          neg_le_abs (crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2lo) 1)]
      nlinarith only [hbd, hdx1, hdy2, hW0_pos, hU0_pos]
    · rw [ho1, ho2] at hne_ori; exact absurd rfl hne_ori
  have h21_le : (12 / 5 : ℝ) * (999 / 1000) * ((W1 + U1) / 2) ≤ 11 / 5 := by
    cases ho1 : ℓ1.ori <;> cases ho2 : ℓ2.ori
    · rw [ho1, ho2] at hne_ori; exact absurd rfl hne_ori
    · have hp := hbd_sum ℓ2 ℓ1 x2hi y1hi hx2hi hy1hi; have hm := hbd_sum ℓ2 ℓ1 x2lo y1lo hx2lo hy1lo
      have hdiff : (crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1hi) 0 + crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1hi) 1) -
          (crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1lo) 0 + crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1lo) 1) =
          (3 / 5 : ℝ) * W1 * (x2hi - x2lo) + (3 / 5 : ℝ) * U1 * (y1hi - y1lo) := by
        rw [crossMid4_locked_pair ℓ2 ℓ1 x2hi y1hi 0, crossMid4_locked_pair ℓ2 ℓ1 x2hi y1hi 1,
            crossMid4_locked_pair ℓ2 ℓ1 x2lo y1lo 0, crossMid4_locked_pair ℓ2 ℓ1 x2lo y1lo 1]
        simp only [hs1, hs2, ho1, ho2, curveA, curveB, s1pPt, s2pPt, u1Vec, u2Vec, e2Vec, parabF,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring
      have hbd : (3 / 5 : ℝ) * W1 * (x2hi - x2lo) + (3 / 5 : ℝ) * U1 * (y1hi - y1lo) ≤ 11 / 5 := by
        linarith only [hdiff, hp, hm, le_abs_self (crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1hi) 0),
          le_abs_self (crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1hi) 1),
          neg_le_abs (crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1lo) 0),
          neg_le_abs (crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1lo) 1)]
      nlinarith only [hbd, hdx2, hdy1, hW1_pos, hU1_pos]
    · have hp := hbd_sum ℓ2 ℓ1 x2hi y1lo hx2hi hy1lo; have hm := hbd_sum ℓ2 ℓ1 x2lo y1hi hx2lo hy1hi
      have hdiff : (crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1lo) 0 - crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1lo) 1) -
          (crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1hi) 0 - crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1hi) 1) =
          (3 / 5 : ℝ) * W1 * (x2hi - x2lo) + (3 / 5 : ℝ) * U1 * (y1hi - y1lo) := by
        rw [crossMid4_locked_pair ℓ2 ℓ1 x2hi y1lo 0, crossMid4_locked_pair ℓ2 ℓ1 x2hi y1lo 1,
            crossMid4_locked_pair ℓ2 ℓ1 x2lo y1hi 0, crossMid4_locked_pair ℓ2 ℓ1 x2lo y1hi 1]
        simp only [hs1, hs2, ho1, ho2, curveA, curveB, s1mPt, s2mPt, v1Vec, v2Vec, e2Vec, parabF,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring
      have hbd : (3 / 5 : ℝ) * W1 * (x2hi - x2lo) + (3 / 5 : ℝ) * U1 * (y1hi - y1lo) ≤ 11 / 5 := by
        linarith only [hdiff, hp, hm, le_abs_self (crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1lo) 0),
          neg_le_abs (crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1lo) 1),
          neg_le_abs (crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1hi) 0),
          le_abs_self (crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1hi) 1)]
      nlinarith only [hbd, hdx2, hdy1, hW1_pos, hU1_pos]
    · rw [ho1, ho2] at hne_ori; exact absurd rfl hne_ori
  exact opp_ori_scalar_kill hW0_pos hU0_pos hW1_pos hU1_pos hamgm h12_le h21_le

/-- Step 3.5A (part 2): Cross-midpoints between `ℓ1` and `ℓ2` satisfy `|x₂| < 2`. -/
private lemma step35_cross_x2 {N : ℕ} {hN : 2 ≤ N} {r' : ℕ}
    (D : NormalizedLiftData N hN r') (hN_eq : N = 1_000_000)
    {ℓ1 ℓ2 : LockedCurve} (hs1 : ℓ1.side = true) (hs2 : ℓ2.side = false)
    (hA1 : 838_328 ≤ (paramA D ℓ1).card) (hB1 : 838_328 ≤ (paramB D ℓ1).card)
    (hA2 : 838_328 ≤ (paramA D ℓ2).card) (hB2 : 838_328 ≤ (paramB D ℓ2).card) :
    ℓ1.ori = ℓ2.ori ∧
    (∀ x ∈ paramA D ℓ1, ∀ y ∈ paramB D ℓ2, |crossMid4 (lockedA ℓ1 x) (lockedB ℓ2 y) 2| < 2) ∧
    (∀ x ∈ paramA D ℓ2, ∀ y ∈ paramB D ℓ1, |crossMid4 (lockedA ℓ2 x) (lockedB ℓ1 y) 2| < 2) := by
  have hori_eq : ℓ1.ori = ℓ2.ori := step35_same_ori D hN_eq hs1 hs2 hA1 hB1 hA2 hB2
  have hspec := aprileTS_spec N hN
  have hparamA_bd : ∀ ℓ x, x ∈ paramA D ℓ → -1 ≤ x ∧ x ≤ 1 := fun ℓ x hx => by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨i, _, rfl⟩
    cases ℓ.ori <;> simp [hspec.2.2.2.2.2.2.1 i, hspec.2.2.2.2.2.2.2.1 i]
  have hparamB_bd : ∀ ℓ y, y ∈ paramB D ℓ → -1 ≤ y ∧ y ≤ 1 := fun ℓ y hy => by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨j, _, rfl⟩
    cases ℓ.ori <;> simp [hspec.2.2.2.2.2.2.1 j, hspec.2.2.2.2.2.2.2.1 j]
  obtain ⟨⟨x1lo, hx1lo, _, hx1lo2⟩, ⟨x1hi, hx1hi, hx1hi1, _⟩⟩ :=
    cluster_witnesses (hN := hN) hN_eq ℓ1.ori (Finset.filter_subset _ _) hA1
  obtain ⟨⟨y1lo, hy1lo, _, hy1lo2⟩, ⟨y1hi, hy1hi, hy1hi1, _⟩⟩ :=
    cluster_witnesses (hN := hN) hN_eq (!ℓ1.ori) (by cases ho : ℓ1.ori <;> simpa [paramB, ho] using Finset.filter_subset _ _) hB1
  obtain ⟨⟨x2lo, hx2lo, _, hx2lo2⟩, ⟨x2hi, hx2hi, hx2hi1, _⟩⟩ :=
    cluster_witnesses (hN := hN) hN_eq ℓ2.ori (Finset.filter_subset _ _) hA2
  obtain ⟨⟨y2lo, hy2lo, _, hy2lo2⟩, ⟨y2hi, hy2hi, hy2hi1, _⟩⟩ :=
    cluster_witnesses (hN := hN) hN_eq (!ℓ2.ori) (by cases ho : ℓ2.ori <;> simpa [paramB, ho] using Finset.filter_subset _ _) hB2
  have hdx1 : 2 * (999 / 1000 : ℝ) ≤ x1hi - x1lo := by linarith only [hx1lo2, hx1hi1]
  have hdy1 : 2 * (999 / 1000 : ℝ) ≤ y1hi - y1lo := by linarith only [hy1lo2, hy1hi1]
  have hdx2 : 2 * (999 / 1000 : ℝ) ≤ x2hi - x2lo := by linarith only [hx2lo2, hx2hi1]
  have hdy2 : 2 * (999 / 1000 : ℝ) ≤ y2hi - y2lo := by linarith only [hy2lo2, hy2hi1]
  have hbd_cross : ∀ (ℓa ℓb : LockedCurve) (x y : ℝ), x ∈ paramA D ℓa → y ∈ paramB D ℓb →
      |crossMid4 (lockedA ℓa x) (lockedB ℓb y) 0| + (1 / 5 : ℝ) * |crossMid4 (lockedA ℓa x) (lockedB ℓb y) 2| ≤ 1 ∧
      |crossMid4 (lockedA ℓa x) (lockedB ℓb y) 1| + (1 / 5 : ℝ) * |crossMid4 (lockedA ℓa x) (lockedB ℓb y) 2| ≤ 1 := by
    intro ℓa ℓb x y hx hy
    have ha := (Finset.mem_filter.mp (D.hA_def ▸ (Finset.mem_filter.mp hx).2))
    have hb := (Finset.mem_filter.mp (D.hB'_def ▸ (Finset.mem_filter.mp hy).2))
    have h := mem_convexHull_polar_bounds N hN (D.hcross_mem _ ha.1 _ hb.1 ha.2 hb.2)
    exact ⟨h.2.2.1, h.2.2.2.1⟩
  set W0 : ℝ := (ℓ2.k * (ℓ1.h + ℓ1.k)) / (ℓ1.k * (ℓ1.h + ℓ2.k))
  set U0 : ℝ := (ℓ1.h * (ℓ2.h + ℓ2.k)) / (ℓ2.h * (ℓ1.h + ℓ2.k))
  set W1 : ℝ := (ℓ1.k * (ℓ2.h + ℓ2.k)) / (ℓ2.k * (ℓ2.h + ℓ1.k))
  set U1 : ℝ := (ℓ2.h * (ℓ1.h + ℓ1.k)) / (ℓ1.h * (ℓ2.h + ℓ1.k))
  have hW0_pos : 0 < W0 := div_pos (mul_pos ℓ2.hk (add_pos ℓ1.hh ℓ1.hk)) (mul_pos ℓ1.hk (add_pos ℓ1.hh ℓ2.hk))
  have hU0_pos : 0 < U0 := div_pos (mul_pos ℓ1.hh (add_pos ℓ2.hh ℓ2.hk)) (mul_pos ℓ2.hh (add_pos ℓ1.hh ℓ2.hk))
  have hW1_pos : 0 < W1 := div_pos (mul_pos ℓ1.hk (add_pos ℓ2.hh ℓ2.hk)) (mul_pos ℓ2.hk (add_pos ℓ2.hh ℓ1.hk))
  have hU1_pos : 0 < U1 := div_pos (mul_pos ℓ2.hh (add_pos ℓ1.hh ℓ1.hk)) (mul_pos ℓ1.hh (add_pos ℓ2.hh ℓ1.hk))
  have hamgm : 1 ≤ ((W0 + U0) / 2) * ((W1 + U1) / 2) := (cross_weight_amgm ℓ1.hh ℓ1.hk ℓ2.hh ℓ2.hk).2
  let c12 : Fin 3 := if ℓ1.ori then 0 else 1
  let c21 : Fin 3 := if ℓ1.ori then 1 else 0
  have hd12 : crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2hi) c12 -
      crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2lo) c12 =
      (W0 / 2) * (x1hi - x1lo) + (U0 / 2) * (y2hi - y2lo) := by
    rw [crossMid4_locked_pair ℓ1 ℓ2 x1hi y2hi c12, crossMid4_locked_pair ℓ1 ℓ2 x1lo y2lo c12]
    cases ho : ℓ1.ori <;>
      (have ho2 : ℓ2.ori = _ := hori_eq.symm.trans ho
       simp only [c12, hs1, hs2, ho, ho2, curveA, curveB, s1pPt, s1mPt, s2pPt, s2mPt, u1Vec, v1Vec, u2Vec, v2Vec,
         e2Vec, parabF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
  have hd21 : crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1hi) c21 -
      crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1lo) c21 =
      (W1 / 2) * (x2hi - x2lo) + (U1 / 2) * (y1hi - y1lo) := by
    rw [crossMid4_locked_pair ℓ2 ℓ1 x2hi y1hi c21, crossMid4_locked_pair ℓ2 ℓ1 x2lo y1lo c21]
    cases ho : ℓ1.ori <;>
      (have ho2 : ℓ2.ori = _ := hori_eq.symm.trans ho
       simp only [c21, hs1, hs2, ho, ho2, curveA, curveB, s1pPt, s1mPt, s2pPt, s2mPt, u1Vec, v1Vec, u2Vec, v2Vec,
         e2Vec, parabF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
  have h12_hi := hbd_cross ℓ1 ℓ2 x1hi y2hi hx1hi hy2hi
  have h12_lo := hbd_cross ℓ1 ℓ2 x1lo y2lo hx1lo hy2lo
  have h21_hi := hbd_cross ℓ2 ℓ1 x2hi y1hi hx2hi hy1hi
  have h21_lo := hbd_cross ℓ2 ℓ1 x2lo y1lo hx2lo hy1lo
  have hc12_hi : |crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2hi) c12| +
      (1 / 5 : ℝ) * |crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2hi) 2| ≤ 1 := by
    dsimp [c12]; cases ℓ1.ori; exact h12_hi.2; exact h12_hi.1
  have hc12_lo : |crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2lo) c12| +
      (1 / 5 : ℝ) * |crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2lo) 2| ≤ 1 := by
    dsimp [c12]; cases ℓ1.ori; exact h12_lo.2; exact h12_lo.1
  have hc21_hi : |crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1hi) c21| +
      (1 / 5 : ℝ) * |crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1hi) 2| ≤ 1 := by
    dsimp [c21]; cases ℓ1.ori; exact h21_hi.1; exact h21_hi.2
  have hc21_lo : |crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1lo) c21| +
      (1 / 5 : ℝ) * |crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1lo) 2| ≤ 1 := by
    dsimp [c21]; cases ℓ1.ori; exact h21_lo.1; exact h21_lo.2
  have h12_avg_le : (999 / 1000 : ℝ) * ((W0 + U0) / 2) ≤ 1 := by
    have h1 := le_abs_self (crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2hi) c12)
    have h2 := neg_le_abs (crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2lo) c12)
    have h3 := abs_nonneg (crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2hi) 2)
    have h4 := abs_nonneg (crossMid4 (lockedA ℓ1 x1lo) (lockedB ℓ2 y2lo) 2)
    nlinarith only [hd12, hc12_hi, hc12_lo, h1, h2, h3, h4, hdx1, hdy2, hW0_pos, hU0_pos]
  have h21_avg_le : (999 / 1000 : ℝ) * ((W1 + U1) / 2) ≤ 1 := by
    have h1 := le_abs_self (crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1hi) c21)
    have h2 := neg_le_abs (crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1lo) c21)
    have h3 := abs_nonneg (crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1hi) 2)
    have h4 := abs_nonneg (crossMid4 (lockedA ℓ2 x2lo) (lockedB ℓ1 y1lo) 2)
    nlinarith only [hd21, hc21_hi, hc21_lo, h1, h2, h3, h4, hdx2, hdy1, hW1_pos, hU1_pos]
  have h12_avg_ge : (999 / 1000 : ℝ) ≤ (W0 + U0) / 2 := by nlinarith only [hamgm, h21_avg_le, hW0_pos, hU0_pos]
  have h21_avg_ge : (999 / 1000 : ℝ) ≤ (W1 + U1) / 2 := by nlinarith only [hamgm, h12_avg_le, hW1_pos, hU1_pos]
  have hparab_diff : ∀ a b : ℝ, -1 ≤ a ∧ a ≤ 1 → -1 ≤ b ∧ b ≤ 1 → |parabF a - parabF b| ≤ 1 / 20 := fun a b ha hb => by
    rw [abs_le]; unfold parabF; constructor <;> nlinarith only [ha.1, ha.2, hb.1, hb.2]
  refine ⟨hori_eq, ?_, ?_⟩
  · intro x hx y hy
    have hdiff2 : crossMid4 (lockedA ℓ1 x) (lockedB ℓ2 y) 2 -
        crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2hi) 2 =
        (W0 / 2) * (parabF x - parabF x1hi) - (U0 / 2) * (parabF y - parabF y2hi) := by
      rw [crossMid4_locked_pair ℓ1 ℓ2 x y 2, crossMid4_locked_pair ℓ1 ℓ2 x1hi y2hi 2]
      cases ho : ℓ1.ori <;>
        (have ho2 : ℓ2.ori = _ := hori_eq.symm.trans ho
         simp only [hs1, hs2, ho, ho2, curveA, curveB, s1pPt, s1mPt, s2pPt, s2mPt, u1Vec, v1Vec, u2Vec, v2Vec,
           e2Vec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
    have hpf1 := hparab_diff x x1hi (hparamA_bd ℓ1 x hx) (hparamA_bd ℓ1 x1hi hx1hi)
    have hpf2 := hparab_diff y y2hi (hparamB_bd ℓ2 y hy) (hparamB_bd ℓ2 y2hi hy2hi)
    have hstep : |crossMid4 (lockedA ℓ1 x) (lockedB ℓ2 y) 2 -
        crossMid4 (lockedA ℓ1 x1hi) (lockedB ℓ2 y2hi) 2| ≤ ((W0 + U0) / 2) * (1 / 20) := by
      rw [hdiff2]
      calc |(W0 / 2) * (parabF x - parabF x1hi) - (U0 / 2) * (parabF y - parabF y2hi)|
          ≤ |(W0 / 2) * (parabF x - parabF x1hi)| + |(U0 / 2) * (parabF y - parabF y2hi)| := abs_sub _ _
        _ = (W0 / 2) * |parabF x - parabF x1hi| + (U0 / 2) * |parabF y - parabF y2hi| := by
            rw [abs_mul, abs_mul, abs_of_pos (div_pos hW0_pos two_pos), abs_of_pos (div_pos hU0_pos two_pos)]
        _ ≤ (W0 / 2) * (1 / 20) + (U0 / 2) * (1 / 20) := by nlinarith only [hW0_pos, hU0_pos, hpf1, hpf2]
        _ = ((W0 + U0) / 2) * (1 / 20) := by ring
    exact same_ori_x2_lt_two hW0_pos hU0_pos hdx1 hdy2 h12_avg_ge h12_avg_le hd12 hc12_hi hc12_lo hstep
  · intro x hx y hy
    have hdiff2 : crossMid4 (lockedA ℓ2 x) (lockedB ℓ1 y) 2 -
        crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1hi) 2 =
        -(W1 / 2) * (parabF x - parabF x2hi) + (U1 / 2) * (parabF y - parabF y1hi) := by
      rw [crossMid4_locked_pair ℓ2 ℓ1 x y 2, crossMid4_locked_pair ℓ2 ℓ1 x2hi y1hi 2]
      cases ho : ℓ1.ori <;>
        (have ho2 : ℓ2.ori = _ := hori_eq.symm.trans ho
         simp only [hs1, hs2, ho, ho2, curveA, curveB, s1pPt, s1mPt, s2pPt, s2mPt, u1Vec, v1Vec, u2Vec, v2Vec,
           e2Vec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; ring)
    have hpf1 := hparab_diff x x2hi (hparamA_bd ℓ2 x hx) (hparamA_bd ℓ2 x2hi hx2hi)
    have hpf2 := hparab_diff y y1hi (hparamB_bd ℓ1 y hy) (hparamB_bd ℓ1 y1hi hy1hi)
    have hstep : |crossMid4 (lockedA ℓ2 x) (lockedB ℓ1 y) 2 -
        crossMid4 (lockedA ℓ2 x2hi) (lockedB ℓ1 y1hi) 2| ≤ ((W1 + U1) / 2) * (1 / 20) := by
      rw [hdiff2]
      calc |-(W1 / 2) * (parabF x - parabF x2hi) + (U1 / 2) * (parabF y - parabF y1hi)|
          ≤ |-(W1 / 2) * (parabF x - parabF x2hi)| + |(U1 / 2) * (parabF y - parabF y1hi)| := abs_add_le _ _
        _ = (W1 / 2) * |parabF x - parabF x2hi| + (U1 / 2) * |parabF y - parabF y1hi| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hW1_pos two_pos), abs_of_pos (div_pos hU1_pos two_pos)]
        _ ≤ (W1 / 2) * (1 / 20) + (U1 / 2) * (1 / 20) := by nlinarith only [hW1_pos, hU1_pos, hpf1, hpf2]
        _ = ((W1 + U1) / 2) * (1 / 20) := by ring
    exact same_ori_x2_lt_two hW1_pos hU1_pos hdx2 hdy1 h21_avg_ge h21_avg_le hd21 hc21_hi hc21_lo hstep

/-- **Step 3.5A (`step35_sign_and_cross_x2`):**
    For the two maximal curves `ℓ1, ℓ2` from Step 3.4: `ℓ1.ori = ℓ2.ori`, every cross-midpoint
    has `|x₂| < 2`, `Aset`/`Bset` are disjoint, and there are ZERO cross-edges in `D.G1 ∪ D.G2`. -/
lemma step35_sign_and_cross_x2 {N : ℕ} {hN : 2 ≤ N} {r' : ℕ}
    (D : NormalizedLiftData N hN r') (hN_eq : N = 1_000_000)
    {ℓ1 ℓ2 : LockedCurve} (hs1 : ℓ1.side = true) (hs2 : ℓ2.side = false)
    (hA1 : 838_328 ≤ (paramA D ℓ1).card) (hB1 : 838_328 ≤ (paramB D ℓ1).card)
    (hA2 : 838_328 ≤ (paramA D ℓ2).card) (hB2 : 838_328 ≤ (paramB D ℓ2).card) :
    ℓ1.ori = ℓ2.ori ∧
    (∀ x ∈ paramA D ℓ1, ∀ y ∈ paramB D ℓ2, |crossMid4 (lockedA ℓ1 x) (lockedB ℓ2 y) 2| < 2) ∧
    (∀ x ∈ paramA D ℓ2, ∀ y ∈ paramB D ℓ1, |crossMid4 (lockedA ℓ2 x) (lockedB ℓ1 y) 2| < 2) ∧
    Disjoint (Aset D ℓ1) (Aset D ℓ2) ∧ Disjoint (Bset D ℓ1) (Bset D ℓ2) ∧
    (∀ a ∈ Aset D ℓ1, ∀ b ∈ Bset D ℓ2, (a, b) ∉ D.G1 ∧ (a, b) ∉ D.G2) ∧
    (∀ a ∈ Aset D ℓ2, ∀ b ∈ Bset D ℓ1, (a, b) ∉ D.G1 ∧ (a, b) ∉ D.G2) ∧
    (∀ a ∈ Aset D ℓ2, ∀ b ∈ Bset D ℓ2, (a, b) ∉ D.G1) ∧
    (∀ a ∈ Aset D ℓ1, ∀ b ∈ Bset D ℓ1, (a, b) ∉ D.G2) := by
  obtain ⟨hori_eq, hx2_12, hx2_21⟩ := step35_cross_x2 D hN_eq hs1 hs2 hA1 hB1 hA2 hB2
  have hspec := aprileTS_spec N hN
  have hparamA_bd : ∀ ℓ x, x ∈ paramA D ℓ → -1 ≤ x ∧ x ≤ 1 := fun ℓ x hx => by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨i, _, rfl⟩
    cases ℓ.ori <;> simp [hspec.2.2.2.2.2.2.1 i, hspec.2.2.2.2.2.2.2.1 i]
  have hparamB_bd : ∀ ℓ y, y ∈ paramB D ℓ → -1 ≤ y ∧ y ≤ 1 := fun ℓ y hy => by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨j, _, rfl⟩
    cases ℓ.ori <;> simp [hspec.2.2.2.2.2.2.1 j, hspec.2.2.2.2.2.2.2.1 j]
  obtain ⟨x1hi, hx1hi⟩ := Finset.card_pos.mp (show 0 < (paramA D ℓ1).card by omega)
  obtain ⟨y2hi, hy2hi⟩ := Finset.card_pos.mp (show 0 < (paramB D ℓ2).card by omega)
  have hcap1_z : ∀ t s : ℝ, -1 ≤ t ∧ t ≤ 1 → -1 ≤ s ∧ s ≤ 1 → 2 ≤ capPt1 t s 2 := fun t s ht hs => by
    rw [(capPt1_coords t s).2.2]; nlinarith
  have hcap2_z : ∀ t s : ℝ, -1 ≤ t ∧ t ≤ 1 → -1 ≤ s ∧ s ≤ 1 → capPt2 t s 2 ≤ -2 := fun t s ht hs => by
    rw [(capPt2_coords t s).2.2]; nlinarith
  have hdisjA : Disjoint (Aset D ℓ1) (Aset D ℓ2) := Finset.disjoint_left.mpr fun a ha1 ha2 => by
    rcases Finset.mem_image.mp ha1 with ⟨x1, hx1, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨x2, hx2, heq⟩
    have hlt := hx2_12 x1 hx1 y2hi hy2hi
    rw [← heq, crossMid4_locked, hs2] at hlt
    have hx2b := hparamA_bd ℓ2 x2 hx2; have hy2b := hparamB_bd ℓ2 y2hi hy2hi
    cases ho : ℓ2.ori <;> simp only [ho, capPt, Bool.false_eq_true, ↓reduceIte] at hlt
    · have hz := hcap2_z y2hi x2 hy2b hx2b; linarith [neg_le_abs (capPt2 y2hi x2 2)]
    · have hz := hcap2_z x2 y2hi hx2b hy2b; linarith [neg_le_abs (capPt2 x2 y2hi 2)]
  have hdisjB : Disjoint (Bset D ℓ1) (Bset D ℓ2) := Finset.disjoint_left.mpr fun b hb1 hb2 => by
    rcases Finset.mem_image.mp hb1 with ⟨y1, hy1, rfl⟩
    rcases Finset.mem_image.mp hb2 with ⟨y2, hy2, heq⟩
    have hlt := hx2_12 x1hi hx1hi y2 hy2
    rw [heq, crossMid4_locked, hs1] at hlt
    have hx1b := hparamA_bd ℓ1 x1hi hx1hi; have hy1b := hparamB_bd ℓ1 y1 hy1
    cases ho : ℓ1.ori <;> simp only [ho, capPt, Bool.false_eq_true, ↓reduceIte] at hlt
    · have hz := hcap1_z y1 x1hi hy1b hx1b; linarith [le_abs_self (capPt1 y1 x1hi 2)]
    · have hz := hcap1_z x1hi y1 hx1b hy1b; linarith [le_abs_self (capPt1 x1hi y1 2)]
  have hzero12 : ∀ a ∈ Aset D ℓ1, ∀ b ∈ Bset D ℓ2, (a, b) ∉ D.G1 ∧ (a, b) ∉ D.G2 := by
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    have hlt := hx2_12 x hx y hy
    constructor
    · intro hG
      rcases (D.hG1_mem _).mp hG with ⟨_, _, i, j, hm, _⟩
      rw [hm] at hlt
      have hz := hcap1_z _ _ (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j)
      linarith [le_abs_self (capPt1 (aprileT N hN i) (aprileS N hN j) 2)]
    · intro hG
      rcases (D.hG2_mem _).mp hG with ⟨_, _, i, j, hm, _⟩
      rw [hm] at hlt
      have hz := hcap2_z _ _ (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j)
      linarith [neg_le_abs (capPt2 (aprileT N hN i) (aprileS N hN j) 2)]
  have hzero21 : ∀ a ∈ Aset D ℓ2, ∀ b ∈ Bset D ℓ1, (a, b) ∉ D.G1 ∧ (a, b) ∉ D.G2 := by
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    have hlt := hx2_21 x hx y hy
    constructor
    · intro hG
      rcases (D.hG1_mem _).mp hG with ⟨_, _, i, j, hm, _⟩
      rw [hm] at hlt
      have hz := hcap1_z _ _ (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j)
      linarith [le_abs_self (capPt1 (aprileT N hN i) (aprileS N hN j) 2)]
    · intro hG
      rcases (D.hG2_mem _).mp hG with ⟨_, _, i, j, hm, _⟩
      rw [hm] at hlt
      have hz := hcap2_z _ _ (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j)
      linarith [neg_le_abs (capPt2 (aprileT N hN i) (aprileS N hN j) 2)]
  have hwrong2 : ∀ a ∈ Aset D ℓ2, ∀ b ∈ Bset D ℓ2, (a, b) ∉ D.G1 := by
    intro a ha b hb hG
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rcases (D.hG1_mem _).mp hG with ⟨_, _, i, j, hm, _⟩
    rw [crossMid4_locked, hs2] at hm
    have hz1 := hcap1_z _ _ (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j)
    have hxb := hparamA_bd ℓ2 x hx; have hyb := hparamB_bd ℓ2 y hy
    have hz2 := congr_fun hm 2
    cases ho : ℓ2.ori <;> simp only [ho, capPt, Bool.false_eq_true, ↓reduceIte] at hz2
    · linarith [hcap2_z y x hyb hxb]
    · linarith [hcap2_z x y hxb hyb]
  have hwrong1 : ∀ a ∈ Aset D ℓ1, ∀ b ∈ Bset D ℓ1, (a, b) ∉ D.G2 := by
    intro a ha b hb hG
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rcases (D.hG2_mem _).mp hG with ⟨_, _, i, j, hm, _⟩
    rw [crossMid4_locked, hs1] at hm
    have hz2 := hcap2_z _ _ (hspec.2.2.2.2.2.2.1 i) (hspec.2.2.2.2.2.2.2.1 j)
    have hxb := hparamA_bd ℓ1 x hx; have hyb := hparamB_bd ℓ1 y hy
    have hz1 := congr_fun hm 2
    cases ho : ℓ1.ori <;> simp only [ho, capPt, Bool.false_eq_true, ↓reduceIte] at hz1
    · linarith [hcap1_z y x hyb hxb]
    · linarith [hcap1_z x y hxb hyb]
  exact ⟨hori_eq, hx2_12, hx2_21, hdisjA, hdisjB, hzero12, hzero21, hwrong2, hwrong1⟩

/-- Orthogonal basis coordinates `(a0, a1)` for `curveA` and `(b0, b1)` for `curveB`. -/
private lemma curveAB_coords (s o : Bool) :
    ∃ a0 a1 b0 b1 : ℝ,
      (∀ t, curveA s o t 0 = a0 * t ∧ curveA s o t 1 = a1 * t ∧
            curveA s o t 2 = (if s then 1 else -1) * (41 / 20 - t ^ 2 / 20)) ∧
      (∀ y, curveB s o y 0 = b0 * y ∧ curveB s o y 1 = b1 * y ∧
            curveB s o y 2 = (if s then 1 else -1) * (41 / 20 - y ^ 2 / 20)) ∧
      a0 ^ 2 + a1 ^ 2 = 26 / 25 ∧ b0 ^ 2 + b1 ^ 2 = 26 / 25 ∧
      a0 ^ 2 + b0 ^ 2 = 26 / 25 ∧ a1 ^ 2 + b1 ^ 2 = 26 / 25 ∧ a0 * a1 + b0 * b1 = 0 := by
  cases s <;> cases o
  · refine ⟨1, -1 / 5, 1 / 5, 1, fun t => ?_, fun y => ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ <;>
      (simp only [curveA, curveB, s2pPt, s2mPt, u2Vec, v2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; exact ⟨by ring, by ring, by ring⟩)
  · refine ⟨1 / 5, 1, 1, -1 / 5, fun t => ?_, fun y => ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ <;>
      (simp only [curveA, curveB, s2pPt, s2mPt, u2Vec, v2Vec, e2Vec, parabF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; exact ⟨by ring, by ring, by ring⟩)
  · refine ⟨-1 / 5, 1, 1, 1 / 5, fun t => ?_, fun y => ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ <;>
      (simp only [curveA, curveB, s1pPt, s1mPt, u1Vec, v1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; exact ⟨by ring, by ring, by ring⟩)
  · refine ⟨1, 1 / 5, -1 / 5, 1, fun t => ?_, fun y => ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ <;>
      (simp only [curveA, curveB, s1pPt, s1mPt, u1Vec, v1Vec, e2Vec, parabF, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]; exact ⟨by ring, by ring, by ring⟩)

/-- **Step 3.5B (`R`-Degree `≤ 2` on `A`-side):**
    Any off-curve vertex `r ∈ D.A \ Aset D ℓ` has at most 2 neighbors in `Bset D ℓ` inside `G_d`. -/
lemma R_deg_le_two_A {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r')
    (ℓ : LockedCurve) (d : Bool) {r : Fin 4 → ℝ} (hrA : r ∈ D.A) (hr_not : r ∉ Aset D ℓ) :
    ((Bset D ℓ).filter fun b => (r, b) ∈ if d then D.G1 else D.G2).card ≤ 2 := by
  classical
  let nbr := (Bset D ℓ).filter fun b => (r, b) ∈ if d then D.G1 else D.G2
  change nbr.card ≤ 2
  by_contra hgt; push Not at hgt
  obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq (show 3 ≤ nbr.card by omega)
  obtain ⟨b0, b1, b2, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp hS3_card
  have hm0 := Finset.mem_filter.mp (hS3_sub (show b0 ∈ ({b0, b1, b2} : Finset _) by simp))
  have hm1 := Finset.mem_filter.mp (hS3_sub (show b1 ∈ ({b0, b1, b2} : Finset _) by simp))
  have hm2 := Finset.mem_filter.mp (hS3_sub (show b2 ∈ ({b0, b1, b2} : Finset _) by simp))
  rcases Finset.mem_image.mp hm0.1 with ⟨y0, hy0, rfl⟩
  rcases Finset.mem_image.mp hm1.1 with ⟨y1, hy1, rfl⟩
  rcases Finset.mem_image.mp hm2.1 with ⟨y2, hy2, rfl⟩
  have hy01 : y0 ≠ y1 := fun h => h01 (by rw [h])
  have hy02 : y0 ≠ y2 := fun h => h02 (by rw [h])
  have hy12 : y1 ≠ y2 := fun h => h12 (by rw [h])
  have hr3 : 0 < r 3 := by
    have hrA' := hrA; rw [D.hA_def] at hrA'; exact (Finset.mem_filter.mp hrA').2
  let ρ : ℝ := (r 3 * (ℓ.h + ℓ.k)) / (ℓ.h * (r 3 + ℓ.k))
  have hρ_pos : 0 < ρ := div_pos (mul_pos hr3 (add_pos ℓ.hh ℓ.hk)) (mul_pos ℓ.hh (add_pos hr3 ℓ.hk))
  let pB : Fin 3 → ℝ := fun j => (ℓ.k * r j.castSucc - r 3 * (ℓ.k / ℓ.h) * ℓ.c0 j) / (r 3 + ℓ.k)
  have hmid : ∀ y j, crossMid4 r (lockedB ℓ y) j = pB j + (ρ / 2) * curveB ℓ.side ℓ.ori y j := by
    intro y j
    have hh : ℓ.h ≠ 0 := ne_of_gt ℓ.hh
    have hd : r 3 + ℓ.k ≠ 0 := ne_of_gt (add_pos hr3 ℓ.hk)
    have hden : r 3 - -ℓ.k = r 3 + ℓ.k := by ring
    simp only [crossMid4, lockedB_castSucc, lockedB_three, pB, ρ, neg_neg, hden]
    field_simp [hh, hd]; ring
  have hphi0 : ∀ y, (r, lockedB ℓ y) ∈ (if d then D.G1 else D.G2) →
      lensPhi d (crossMid4 r (lockedB ℓ y)) - 41 / 20 = 0 := by
    intro y hG
    cases d
    · rcases (D.hG2_mem _).mp (by simpa using hG) with ⟨_, _, i, j, hm, _⟩
      rw [hm]; simp [lensPhi, lensPhi2_capPt2]
    · rcases (D.hG1_mem _).mp (by simpa using hG) with ⟨_, _, i, j, hm, _⟩
      rw [hm]; simp [lensPhi, lensPhi1_capPt1]
  have hz0 := hphi0 y0 hm0.2; have hz1 := hphi0 y1 hm1.2; have hz2 := hphi0 y2 hm2.2
  have hcore : ∀ (a0 a1 d0 d1 : ℝ),
      (∀ y, curveB ℓ.side ℓ.ori y 0 = d0 * y ∧ curveB ℓ.side ℓ.ori y 1 = d1 * y ∧
            curveB ℓ.side ℓ.ori y 2 = (if ℓ.side then 1 else -1) * (41 / 20 - y ^ 2 / 20)) →
      (∀ t, curveA ℓ.side ℓ.ori t 0 = a0 * t ∧ curveA ℓ.side ℓ.ori t 1 = a1 * t ∧
            curveA ℓ.side ℓ.ori t 2 = (if ℓ.side then 1 else -1) * (41 / 20 - t ^ 2 / 20)) →
      d0 ^ 2 + d1 ^ 2 = 26 / 25 → a0 ^ 2 + d0 ^ 2 = 26 / 25 →
      a1 ^ 2 + d1 ^ 2 = 26 / 25 → a0 * a1 + d0 * d1 = 0 → a0 ^ 2 + a1 ^ 2 = 26 / 25 → False := by
    intro a0 a1 d0 d1 hB hA hd2 ha0d0 ha1d1 horth ha2
    let sgn : ℝ := if ℓ.side then 1 else -1
    let sd : ℝ := if d then 1 else -1
    let A2 : ℝ := if d = ℓ.side then ρ * (ρ - 1) / 40 else ρ * (ρ + 1) / 40
    let A1 : ℝ := (5 / 52 : ℝ) * ρ * (pB 0 * d0 + pB 1 * d1)
    let A0 : ℝ := sd * (pB 2 + (ρ / 2) * sgn * (41 / 20)) + (5 / 52 : ℝ) * (pB 0 ^ 2 + pB 1 ^ 2) - 41 / 20
    have hq : ∀ y, lensPhi d (crossMid4 r (lockedB ℓ y)) - 41 / 20 = A2 * y ^ 2 + A1 * y + A0 := by
      intro y
      have hBy := hB y
      cases hd' : d <;> cases hs' : ℓ.side <;> (
        simp only [A2, A1, A0, sd, sgn, hd', hs', lensPhi, lensPhi1, lensPhi2,
          Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hBy ⊢
        rw [hmid y 0, hmid y 1, hmid y 2, hs', hBy.1, hBy.2.1, hBy.2.2]
        linear_combination ((5 / 52 : ℝ) * (ρ / 2) ^ 2 * y ^ 2) * hd2)
    have hvan := quad_three_roots_zero hy01 hy02 hy12
      ((hq y0).symm.trans hz0) ((hq y1).symm.trans hz1) ((hq y2).symm.trans hz2)
    by_cases hds : d = ℓ.side
    · simp only [A2, hds, ↓reduceIte] at hvan
      have hρ1 : ρ = 1 := by nlinarith
      have hr3_eq : r 3 = ℓ.h := by
        dsimp [ρ] at hρ1
        have hden : ℓ.h * (r 3 + ℓ.k) ≠ 0 := ne_of_gt (mul_pos ℓ.hh (add_pos hr3 ℓ.hk))
        have hmul := (div_eq_one_iff_eq hden).mp hρ1
        nlinarith [ℓ.hk]
      have hdp : pB 0 * d0 + pB 1 * d1 = 0 := by dsimp [A1] at hvan; nlinarith
      let t0 : ℝ := (25 / 13 : ℝ) * (pB 0 * a0 + pB 1 * a1)
      have hp0 : 2 * pB 0 = a0 * t0 := by
        dsimp [t0]
        linear_combination -(25 / 13 : ℝ) * pB 0 * ha0d0 - (25 / 13 : ℝ) * pB 1 * horth +
          (25 / 13 : ℝ) * d0 * hdp
      have hp1 : 2 * pB 1 = a1 * t0 := by
        dsimp [t0]
        linear_combination -(25 / 13 : ℝ) * pB 1 * ha1d1 - (25 / 13 : ℝ) * pB 0 * horth +
          (25 / 13 : ℝ) * d1 * hdp
      have hp2 : 2 * pB 2 = sgn * (41 / 20 - t0 ^ 2 / 20) := by
        have hA0 := hvan.2.2
        dsimp [A0] at hA0
        rw [hρ1] at hA0
        have hsq : pB 0 ^ 2 + pB 1 ^ 2 = (t0 ^ 2 / 4) * (a0 ^ 2 + a1 ^ 2) := by
          linear_combination (1 / 4 : ℝ) * (2 * pB 0 + a0 * t0) * hp0 +
            (1 / 4 : ℝ) * (2 * pB 1 + a1 * t0) * hp1
        rw [hsq, ha2] at hA0
        have hsd_eq : sd = sgn := by dsimp [sd, sgn]; rw [hds]
        rw [hsd_eq] at hA0
        cases hs'' : ℓ.side <;> simp [sgn, hs''] at hA0 ⊢ <;> linarith
      have hr_eq : r = lockedA ℓ t0 := by
        have hh : ℓ.h ≠ 0 := ne_of_gt ℓ.hh
        have hk : ℓ.k ≠ 0 := ne_of_gt ℓ.hk
        have hsum : ℓ.h + ℓ.k ≠ 0 := ne_of_gt (add_pos ℓ.hh ℓ.hk)
        ext j; fin_cases j
        · change r (0 : Fin 3).castSucc = lockedA ℓ t0 (0 : Fin 3).castSucc
          rw [lockedA_castSucc, (hA t0).1, ← hp0]; dsimp only [pB]; rw [hr3_eq]; field_simp [hh, hk, hsum]; ring
        · change r (1 : Fin 3).castSucc = lockedA ℓ t0 (1 : Fin 3).castSucc
          rw [lockedA_castSucc, (hA t0).2.1, ← hp1]; dsimp only [pB]; rw [hr3_eq]; field_simp [hh, hk, hsum]; ring
        · change r (2 : Fin 3).castSucc = lockedA ℓ t0 (2 : Fin 3).castSucc
          dsimp only [sgn] at hp2
          rw [lockedA_castSucc, (hA t0).2.2, ← hp2]; dsimp only [pB]; rw [hr3_eq]; field_simp [hh, hk, hsum]; ring
        · exact hr3_eq
      -- Show `t0 ∈ paramA D ℓ` via `(r, lockedB ℓ y0) ∈ G_d` (`d = ℓ.side`) and `capPt_injective`!
      have ht0_mem : t0 ∈ paramA D ℓ := by
        refine Finset.mem_filter.mpr ⟨?_, hr_eq ▸ hrA⟩
        have hG0 := hm0.2
        rw [hds, hr_eq] at hG0
        cases hs' : ℓ.side
        · rcases (D.hG2_mem _).mp (by simpa [hs'] using hG0) with ⟨_, _, i, j, hm, _⟩
          rw [crossMid4_locked, hs'] at hm
          cases ho' : ℓ.ori <;> simp only [ho', capPt, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (capPt2_injective_coords hm).2.symm⟩
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (capPt2_injective_coords hm).1.symm⟩
        · rcases (D.hG1_mem _).mp (by simpa [hs'] using hG0) with ⟨_, _, i, j, hm, _⟩
          rw [crossMid4_locked, hs'] at hm
          cases ho' : ℓ.ori <;> simp only [ho', capPt, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (capPt1_injective_coords hm).2.symm⟩
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (capPt1_injective_coords hm).1.symm⟩
      exact hr_not (Finset.mem_image.mpr ⟨t0, ht0_mem, hr_eq.symm⟩)
    · simp only [A2, hds, ↓reduceIte] at hvan
      nlinarith
  obtain ⟨a0, a1, d0, d1, hA, hB, ha2, hd2, ha0d0, ha1d1, horth⟩ := curveAB_coords ℓ.side ℓ.ori
  exact hcore a0 a1 d0 d1 hB hA hd2 ha0d0 ha1d1 horth ha2

/-- **Step 3.5B (`R`-Degree `≤ 2` on `B`-side):**
    Any off-curve vertex `r ∈ D.B' \ Bset D ℓ` has at most 2 neighbors in `Aset D ℓ` inside `G_d`. -/
lemma R_deg_le_two_B {N : ℕ} {hN : 2 ≤ N} {r' : ℕ} (D : NormalizedLiftData N hN r')
    (ℓ : LockedCurve) (d : Bool) {r : Fin 4 → ℝ} (hrB : r ∈ D.B') (hr_not : r ∉ Bset D ℓ) :
    ((Aset D ℓ).filter fun a => (a, r) ∈ if d then D.G1 else D.G2).card ≤ 2 := by
  classical
  let nbr := (Aset D ℓ).filter fun a => (a, r) ∈ if d then D.G1 else D.G2
  change nbr.card ≤ 2
  by_contra hgt; push Not at hgt
  obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq (show 3 ≤ nbr.card by omega)
  obtain ⟨a0, a1, a2, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp hS3_card
  have hm0 := Finset.mem_filter.mp (hS3_sub (show a0 ∈ ({a0, a1, a2} : Finset _) by simp))
  have hm1 := Finset.mem_filter.mp (hS3_sub (show a1 ∈ ({a0, a1, a2} : Finset _) by simp))
  have hm2 := Finset.mem_filter.mp (hS3_sub (show a2 ∈ ({a0, a1, a2} : Finset _) by simp))
  rcases Finset.mem_image.mp hm0.1 with ⟨x0, hx0, rfl⟩
  rcases Finset.mem_image.mp hm1.1 with ⟨x1, hx1, rfl⟩
  rcases Finset.mem_image.mp hm2.1 with ⟨x2, hx2, rfl⟩
  have hx01 : x0 ≠ x1 := fun h => h01 (by rw [h])
  have hx02 : x0 ≠ x2 := fun h => h02 (by rw [h])
  have hx12 : x1 ≠ x2 := fun h => h12 (by rw [h])
  have hr3 : r 3 < 0 := by
    have hrB' := hrB; rw [D.hB'_def] at hrB'; exact (Finset.mem_filter.mp hrB').2
  let kr : ℝ := -r 3
  have hkr_pos : 0 < kr := by dsimp [kr]; linarith
  let ρ : ℝ := (kr * (ℓ.h + ℓ.k)) / (ℓ.k * (ℓ.h + kr))
  have hρ_pos : 0 < ρ := div_pos (mul_pos hkr_pos (add_pos ℓ.hh ℓ.hk)) (mul_pos ℓ.hk (add_pos ℓ.hh hkr_pos))
  let pA : Fin 3 → ℝ := fun j => (kr * ℓ.c0 j + ℓ.h * r j.castSucc) / (ℓ.h + kr)
  have hmid : ∀ x j, crossMid4 (lockedA ℓ x) r j = pA j + (ρ / 2) * curveA ℓ.side ℓ.ori x j := by
    intro x j
    have hk : ℓ.k ≠ 0 := ne_of_gt ℓ.hk
    have hd : ℓ.h + kr ≠ 0 := ne_of_gt (add_pos ℓ.hh hkr_pos)
    have hden : ℓ.h - r 3 = ℓ.h + kr := by dsimp [kr]; ring
    simp only [crossMid4, lockedA_castSucc, lockedA_three, pA, ρ, hden]
    have hrk : -r 3 = kr := rfl
    rw [hrk]; field_simp [hk, hd]; ring
  have hphi0 : ∀ x, (lockedA ℓ x, r) ∈ (if d then D.G1 else D.G2) →
      lensPhi d (crossMid4 (lockedA ℓ x) r) - 41 / 20 = 0 := by
    intro x hG
    cases d
    · rcases (D.hG2_mem _).mp (by simpa using hG) with ⟨_, _, i, j, hm, _⟩
      rw [hm]; simp [lensPhi, lensPhi2_capPt2]
    · rcases (D.hG1_mem _).mp (by simpa using hG) with ⟨_, _, i, j, hm, _⟩
      rw [hm]; simp [lensPhi, lensPhi1_capPt1]
  have hz0 := hphi0 x0 hm0.2; have hz1 := hphi0 x1 hm1.2; have hz2 := hphi0 x2 hm2.2
  have hcore : ∀ (b0 b1 d0 d1 : ℝ),
      (∀ x, curveA ℓ.side ℓ.ori x 0 = d0 * x ∧ curveA ℓ.side ℓ.ori x 1 = d1 * x ∧
            curveA ℓ.side ℓ.ori x 2 = (if ℓ.side then 1 else -1) * (41 / 20 - x ^ 2 / 20)) →
      (∀ s, curveB ℓ.side ℓ.ori s 0 = b0 * s ∧ curveB ℓ.side ℓ.ori s 1 = b1 * s ∧
            curveB ℓ.side ℓ.ori s 2 = (if ℓ.side then 1 else -1) * (41 / 20 - s ^ 2 / 20)) →
      d0 ^ 2 + d1 ^ 2 = 26 / 25 → b0 ^ 2 + d0 ^ 2 = 26 / 25 →
      b1 ^ 2 + d1 ^ 2 = 26 / 25 → b0 * b1 + d0 * d1 = 0 → b0 ^ 2 + b1 ^ 2 = 26 / 25 → False := by
    intro b0 b1 d0 d1 hA hB hd2 hb0d0 hb1d1 horth hb2
    let sgn : ℝ := if ℓ.side then 1 else -1
    let sd : ℝ := if d then 1 else -1
    let A2 : ℝ := if d = ℓ.side then ρ * (ρ - 1) / 40 else ρ * (ρ + 1) / 40
    let A1 : ℝ := (5 / 52 : ℝ) * ρ * (pA 0 * d0 + pA 1 * d1)
    let A0 : ℝ := sd * (pA 2 + (ρ / 2) * sgn * (41 / 20)) + (5 / 52 : ℝ) * (pA 0 ^ 2 + pA 1 ^ 2) - 41 / 20
    have hq : ∀ x, lensPhi d (crossMid4 (lockedA ℓ x) r) - 41 / 20 = A2 * x ^ 2 + A1 * x + A0 := by
      intro x
      have hAx := hA x
      cases hd' : d <;> cases hs' : ℓ.side <;> (
        simp only [A2, A1, A0, sd, sgn, hd', hs', lensPhi, lensPhi1, lensPhi2,
          Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hAx ⊢
        rw [hmid x 0, hmid x 1, hmid x 2, hs', hAx.1, hAx.2.1, hAx.2.2]
        linear_combination ((5 / 52 : ℝ) * (ρ / 2) ^ 2 * x ^ 2) * hd2)
    have hvan := quad_three_roots_zero hx01 hx02 hx12
      ((hq x0).symm.trans hz0) ((hq x1).symm.trans hz1) ((hq x2).symm.trans hz2)
    by_cases hds : d = ℓ.side
    · simp only [A2, hds, ↓reduceIte] at hvan
      have hρ1 : ρ = 1 := by nlinarith
      have hkr_eq : kr = ℓ.k := by
        dsimp [ρ] at hρ1
        have hden : ℓ.k * (ℓ.h + kr) ≠ 0 := ne_of_gt (mul_pos ℓ.hk (add_pos ℓ.hh hkr_pos))
        have hmul := (div_eq_one_iff_eq hden).mp hρ1
        nlinarith [ℓ.hh]
      have hdp : pA 0 * d0 + pA 1 * d1 = 0 := by dsimp [A1] at hvan; nlinarith
      let s0 : ℝ := (25 / 13 : ℝ) * (pA 0 * b0 + pA 1 * b1)
      have hp0 : 2 * pA 0 = b0 * s0 := by
        dsimp [s0]
        linear_combination -(25 / 13 : ℝ) * pA 0 * hb0d0 - (25 / 13 : ℝ) * pA 1 * horth +
          (25 / 13 : ℝ) * d0 * hdp
      have hp1 : 2 * pA 1 = b1 * s0 := by
        dsimp [s0]
        linear_combination -(25 / 13 : ℝ) * pA 1 * hb1d1 - (25 / 13 : ℝ) * pA 0 * horth +
          (25 / 13 : ℝ) * d1 * hdp
      have hp2 : 2 * pA 2 = sgn * (41 / 20 - s0 ^ 2 / 20) := by
        have hA0 := hvan.2.2
        dsimp [A0] at hA0
        rw [hρ1] at hA0
        have hsq : pA 0 ^ 2 + pA 1 ^ 2 = (s0 ^ 2 / 4) * (b0 ^ 2 + b1 ^ 2) := by
          linear_combination (1 / 4 : ℝ) * (2 * pA 0 + b0 * s0) * hp0 +
            (1 / 4 : ℝ) * (2 * pA 1 + b1 * s0) * hp1
        rw [hsq, hb2] at hA0
        have hsd_eq : sd = sgn := by dsimp [sd, sgn]; rw [hds]
        rw [hsd_eq] at hA0
        cases hs'' : ℓ.side <;> simp [sgn, hs''] at hA0 ⊢ <;> linarith
      have hr_eq : r = lockedB ℓ s0 := by
        have hh : ℓ.h ≠ 0 := ne_of_gt ℓ.hh
        have hsum : ℓ.h + ℓ.k ≠ 0 := ne_of_gt (add_pos ℓ.hh ℓ.hk)
        ext j; fin_cases j
        · change r (0 : Fin 3).castSucc = lockedB ℓ s0 (0 : Fin 3).castSucc
          rw [lockedB_castSucc, (hB s0).1, ← hp0]; dsimp only [pA]; rw [hkr_eq]; field_simp [hh, hsum]; ring
        · change r (1 : Fin 3).castSucc = lockedB ℓ s0 (1 : Fin 3).castSucc
          rw [lockedB_castSucc, (hB s0).2.1, ← hp1]; dsimp only [pA]; rw [hkr_eq]; field_simp [hh, hsum]; ring
        · change r (2 : Fin 3).castSucc = lockedB ℓ s0 (2 : Fin 3).castSucc
          dsimp only [sgn] at hp2
          rw [lockedB_castSucc, (hB s0).2.2, ← hp2]; dsimp only [pA]; rw [hkr_eq]; field_simp [hh, hsum]; ring
        · dsimp [kr] at hkr_eq; simp [lockedB]; linarith
      have hs0_mem : s0 ∈ paramB D ℓ := by
        refine Finset.mem_filter.mpr ⟨?_, hr_eq ▸ hrB⟩
        have hG0 := hm0.2
        rw [hds, hr_eq] at hG0
        cases hs' : ℓ.side
        · rcases (D.hG2_mem _).mp (by simpa [hs'] using hG0) with ⟨_, _, i, j, hm, _⟩
          rw [crossMid4_locked, hs'] at hm
          cases ho' : ℓ.ori <;> simp only [ho', capPt, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (capPt2_injective_coords hm).1.symm⟩
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (capPt2_injective_coords hm).2.symm⟩
        · rcases (D.hG1_mem _).mp (by simpa [hs'] using hG0) with ⟨_, _, i, j, hm, _⟩
          rw [crossMid4_locked, hs'] at hm
          cases ho' : ℓ.ori <;> simp only [ho', capPt, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (capPt1_injective_coords hm).1.symm⟩
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (capPt1_injective_coords hm).2.symm⟩
      exact hr_not (Finset.mem_image.mpr ⟨s0, hs0_mem, hr_eq.symm⟩)
    · simp only [A2, hds, ↓reduceIte] at hvan
      nlinarith
  obtain ⟨d0, d1, b0, b1, hA, hB, hd2, hb2, hb0d0, hb1d1, horth⟩ := curveAB_coords ℓ.side ℓ.ori
  exact hcore b0 b1 d0 d1 hA hB hd2 (by linarith) (by linarith) (by linarith) hb2

/-- **Step 3.5 Main Theorem (`step35_bootstrap_m_zero`):**
    At `N = 1_000_000` and `r' ≤ 4_000_508`, the bootstrap forces `m = 0`:
    all `N` parameter points on BOTH curves `ℓ1` (side `true`) and `ℓ2` (side `false`) are realized
    with matching orientations `ℓ1.ori = ℓ2.ori`, disjoint vertex sets `Aset`/`Bset`, and zero
    cap points in `D.V0`. -/
theorem step35_bootstrap_m_zero {N : ℕ} {hN : 2 ≤ N} {r' : ℕ}
    (D : NormalizedLiftData N hN r')
    (hN_eq : N = 1_000_000) (hr' : r' ≤ 4_000_508) :
    ∃ ℓ1 ℓ2 : LockedCurve,
      ℓ1.side = true ∧ ℓ2.side = false ∧ ℓ1.ori = ℓ2.ori ∧
      Disjoint (Aset D ℓ1) (Aset D ℓ2) ∧ Disjoint (Bset D ℓ1) (Bset D ℓ2) ∧
      (∀ i : Fin N, (if ℓ1.ori then aprileT N hN i else aprileS N hN i) ∈ paramA D ℓ1) ∧
      (∀ j : Fin N, (if ℓ1.ori then aprileS N hN j else aprileT N hN j) ∈ paramB D ℓ1) ∧
      (∀ i : Fin N, (if ℓ2.ori then aprileT N hN i else aprileS N hN i) ∈ paramA D ℓ2) ∧
      (∀ j : Fin N, (if ℓ2.ori then aprileS N hN j else aprileT N hN j) ∈ paramB D ℓ2) := by
  classical
  obtain ⟨ℓ1, ℓ2, hs1, hs2, _, _, hA1, hB1, hA2, hB2⟩ := step34_maximal_curves D hN_eq hr'
  obtain ⟨hori, _, _, hdisjA, hdisjB, hzero12, hzero21, hwrong2, hwrong1⟩ :=
    step35_sign_and_cross_x2 D hN_eq hs1 hs2 hA1 hB1 hA2 hB2
  have hspec := aprileTS_spec N hN
  have hparam_le : ∀ ℓ : LockedCurve, (paramA D ℓ).card ≤ N ∧ (paramB D ℓ).card ≤ N := fun ℓ =>
    ⟨(Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans (by simp)),
     (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans (by simp))⟩
  let a1 := (Aset D ℓ1).card; let b1 := (Bset D ℓ1).card
  let a2 := (Aset D ℓ2).card; let b2 := (Bset D ℓ2).card
  have ha1_eq : a1 = (paramA D ℓ1).card := card_Aset_eq D ℓ1
  have hb1_eq : b1 = (paramB D ℓ1).card := card_Bset_eq D ℓ1
  have ha2_eq : a2 = (paramA D ℓ2).card := card_Aset_eq D ℓ2
  have hb2_eq : b2 = (paramB D ℓ2).card := card_Bset_eq D ℓ2
  have ha1_le : a1 ≤ N := ha1_eq ▸ (hparam_le ℓ1).1
  have hb1_le : b1 ≤ N := hb1_eq ▸ (hparam_le ℓ1).2
  have ha2_le : a2 ≤ N := ha2_eq ▸ (hparam_le ℓ2).1
  have hb2_le : b2 ≤ N := hb2_eq ▸ (hparam_le ℓ2).2
  let m : ℕ := (N - a1) + (N - b1) + (N - a2) + (N - b2)
  have hm_ub : m ≤ 646_688 := by omega
  let RA := D.A \ (Aset D ℓ1 ∪ Aset D ℓ2)
  let RB := D.B' \ (Bset D ℓ1 ∪ Bset D ℓ2)
  have hA_split : RA.card + a1 + a2 = D.A.card := by
    have hsub : Aset D ℓ1 ∪ Aset D ℓ2 ⊆ D.A := Finset.union_subset (Aset_subset_A D ℓ1) (Aset_subset_A D ℓ2)
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hdisjA] at h1
    dsimp only [RA, a1, a2]; omega
  have hB_split : RB.card + b1 + b2 = D.B'.card := by
    have hsub : Bset D ℓ1 ∪ Bset D ℓ2 ⊆ D.B' := Finset.union_subset (Bset_subset_B' D ℓ1) (Bset_subset_B' D ℓ2)
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hdisjB] at h1
    dsimp only [RB, b1, b2]; omega
  have hABV : D.A.card + D.B'.card + D.V0.card = D.E.card := by
    have hdisjAB : Disjoint D.A D.B' := by
      rw [D.hA_def, D.hB'_def]; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hdisjABV : Disjoint (D.A ∪ D.B') D.V0 := by
      rw [D.hA_def, D.hB'_def, D.hV0_def]
      exact Finset.disjoint_left.mpr fun u hu hv => by
        simp only [Finset.mem_union, Finset.mem_filter] at hu hv
        rcases hu with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [hv.2]
    have hun : D.A ∪ D.B' ∪ D.V0 = D.E := by
      ext u; rw [D.hA_def, D.hB'_def, D.hV0_def]
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h; rcases lt_trichotomy (u 3) 0 with h1 | h2 | h3
        · exact Or.inl (Or.inr ⟨h, h1⟩)
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl (Or.inl ⟨h, h3⟩)
    rw [← hun, Finset.card_union_of_disjoint hdisjABV, Finset.card_union_of_disjoint hdisjAB]
  have hrR_le : RA.card + RB.card + D.V0.card ≤ m + 508 := by
    have := D.hE_card; have := D.hr₁_le; omega
  have hRA_bd' : ∀ (d : Bool) (ℓ : LockedCurve), Aset D ℓ ⊆ Aset D ℓ1 ∪ Aset D ℓ2 →
      ((if d then D.G1 else D.G2).filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ Bset D ℓ).card ≤ 2 * RA.card := by
    intro d ℓ hsubℓ
    have hsub : ((if d then D.G1 else D.G2).filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ Bset D ℓ) ⊆
        RA.biUnion fun r => ((Bset D ℓ).filter fun b => (r, b) ∈ if d then D.G1 else D.G2).image (fun b => (r, b)) := by
      intro ⟨a, b⟩ hab
      rcases Finset.mem_filter.mp hab with ⟨hG, haR, hbB⟩
      exact Finset.mem_biUnion.mpr ⟨a, haR, Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, hG⟩, rfl⟩⟩
    calc _ ≤ ∑ r ∈ RA, (((Bset D ℓ).filter fun b => (r, b) ∈ if d then D.G1 else D.G2).image (fun b => (r, b))).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ r ∈ RA, ((Bset D ℓ).filter fun b => (r, b) ∈ if d then D.G1 else D.G2).card :=
            Finset.sum_le_sum fun r _ => Finset.card_image_le
      _ ≤ ∑ _r ∈ RA, 2 := Finset.sum_le_sum fun r hr =>
            R_deg_le_two_A D ℓ d (Finset.mem_sdiff.mp hr).1 (fun h => (Finset.mem_sdiff.mp hr).2 (hsubℓ h))
      _ = 2 * RA.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hRB_bd' : ∀ (d : Bool) (ℓ : LockedCurve), Bset D ℓ ⊆ Bset D ℓ1 ∪ Bset D ℓ2 →
      ((if d then D.G1 else D.G2).filter fun ab => ab.1 ∈ Aset D ℓ ∧ ab.2 ∈ RB).card ≤ 2 * RB.card := by
    intro d ℓ hsubℓ
    have hsub : ((if d then D.G1 else D.G2).filter fun ab => ab.1 ∈ Aset D ℓ ∧ ab.2 ∈ RB) ⊆
        RB.biUnion fun r => ((Aset D ℓ).filter fun a => (a, r) ∈ if d then D.G1 else D.G2).image (fun a => (a, r)) := by
      intro ⟨a, b⟩ hab
      rcases Finset.mem_filter.mp hab with ⟨hG, haA, hbR⟩
      exact Finset.mem_biUnion.mpr ⟨b, hbR, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, hG⟩, rfl⟩⟩
    calc _ ≤ ∑ r ∈ RB, (((Aset D ℓ).filter fun a => (a, r) ∈ if d then D.G1 else D.G2).image (fun a => (a, r))).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ r ∈ RB, ((Aset D ℓ).filter fun a => (a, r) ∈ if d then D.G1 else D.G2).card :=
            Finset.sum_le_sum fun r _ => Finset.card_image_le
      _ ≤ ∑ _r ∈ RB, 2 := Finset.sum_le_sum fun r hr =>
            R_deg_le_two_B D ℓ d (Finset.mem_sdiff.mp hr).1 (fun h => (Finset.mem_sdiff.mp hr).2 (hsubℓ h))
      _ = 2 * RB.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Decompose `D.G1` and `D.G2`
  have hG1_ub : D.G1.card ≤ a1 * b1 + 4 * RA.card + 4 * RB.card + (D.G1.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ RB).card := by
    let S0 := Aset D ℓ1 ×ˢ Bset D ℓ1
    let S1 := D.G1.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ Bset D ℓ1
    let S2 := D.G1.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ Bset D ℓ2
    let S3 := D.G1.filter fun ab => ab.1 ∈ Aset D ℓ1 ∧ ab.2 ∈ RB
    let S4 := D.G1.filter fun ab => ab.1 ∈ Aset D ℓ2 ∧ ab.2 ∈ RB
    let S5 := D.G1.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ RB
    have hcov : D.G1 ⊆ S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
      intro ⟨a, b⟩ hG
      have hab := Finset.mem_product.mp (D.hG1_sub hG)
      by_cases ha1 : a ∈ Aset D ℓ1
      · by_cases hb1 : b ∈ Bset D ℓ1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨ha1, hb1⟩)))))
        · by_cases hb2 : b ∈ Bset D ℓ2
          · exact absurd hG (hzero12 a ha1 b hb2).1
          · have hbR : b ∈ RB := Finset.mem_sdiff.mpr ⟨hab.2, by simp [hb1, hb2]⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hG, ha1, hbR⟩)))
      · by_cases ha2 : a ∈ Aset D ℓ2
        · by_cases hb1 : b ∈ Bset D ℓ1
          · exact absurd hG (hzero21 a ha2 b hb1).1
          · by_cases hb2 : b ∈ Bset D ℓ2
            · exact absurd hG (hwrong2 a ha2 b hb2)
            · have hbR : b ∈ RB := Finset.mem_sdiff.mpr ⟨hab.2, by simp [hb1, hb2]⟩
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, ha2, hbR⟩))
        · have haR : a ∈ RA := Finset.mem_sdiff.mpr ⟨hab.1, by simp [ha1, ha2]⟩
          by_cases hb1 : b ∈ Bset D ℓ1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, haR, hb1⟩)))))
          · by_cases hb2 : b ∈ Bset D ℓ2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, haR, hb2⟩))))
            · have hbR : b ∈ RB := Finset.mem_sdiff.mpr ⟨hab.2, by simp [hb1, hb2]⟩
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, haR, hbR⟩)
    have hc := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
              (Finset.card_union_le _ _) _)) _)) _)) _))
    have hc0 : S0.card = a1 * b1 := Finset.card_product _ _
    have hc1 := hRA_bd' true ℓ1 Finset.subset_union_left
    have hc2 := hRA_bd' true ℓ2 Finset.subset_union_right
    have hc3 := hRB_bd' true ℓ1 Finset.subset_union_left
    have hc4 := hRB_bd' true ℓ2 Finset.subset_union_right
    simp only [↓reduceIte] at hc1 hc2 hc3 hc4
    dsimp only [S0, S1, S2, S3, S4, S5] at hc hc0
    omega
  have hG2_ub : D.G2.card ≤ a2 * b2 + 4 * RA.card + 4 * RB.card + (D.G2.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ RB).card := by
    let S0 := Aset D ℓ2 ×ˢ Bset D ℓ2
    let S1 := D.G2.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ Bset D ℓ1
    let S2 := D.G2.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ Bset D ℓ2
    let S3 := D.G2.filter fun ab => ab.1 ∈ Aset D ℓ1 ∧ ab.2 ∈ RB
    let S4 := D.G2.filter fun ab => ab.1 ∈ Aset D ℓ2 ∧ ab.2 ∈ RB
    let S5 := D.G2.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ RB
    have hcov : D.G2 ⊆ S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
      intro ⟨a, b⟩ hG
      have hab := Finset.mem_product.mp (D.hG2_sub hG)
      by_cases ha2 : a ∈ Aset D ℓ2
      · by_cases hb2 : b ∈ Bset D ℓ2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨ha2, hb2⟩)))))
        · by_cases hb1 : b ∈ Bset D ℓ1
          · exact absurd hG (hzero21 a ha2 b hb1).2
          · have hbR : b ∈ RB := Finset.mem_sdiff.mpr ⟨hab.2, by simp [hb1, hb2]⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, ha2, hbR⟩))
      · by_cases ha1 : a ∈ Aset D ℓ1
        · by_cases hb2 : b ∈ Bset D ℓ2
          · exact absurd hG (hzero12 a ha1 b hb2).2
          · by_cases hb1 : b ∈ Bset D ℓ1
            · exact absurd hG (hwrong1 a ha1 b hb1)
            · have hbR : b ∈ RB := Finset.mem_sdiff.mpr ⟨hab.2, by simp [hb1, hb2]⟩
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hG, ha1, hbR⟩)))
        · have haR : a ∈ RA := Finset.mem_sdiff.mpr ⟨hab.1, by simp [ha1, ha2]⟩
          by_cases hb1 : b ∈ Bset D ℓ1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, haR, hb1⟩)))))
          · by_cases hb2 : b ∈ Bset D ℓ2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, haR, hb2⟩))))
            · have hbR : b ∈ RB := Finset.mem_sdiff.mpr ⟨hab.2, by simp [hb1, hb2]⟩
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, haR, hbR⟩)
    have hc := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
              (Finset.card_union_le _ _) _)) _)) _)) _))
    have hc0 : S0.card = a2 * b2 := Finset.card_product _ _
    have hc1 := hRA_bd' false ℓ1 Finset.subset_union_left
    have hc2 := hRA_bd' false ℓ2 Finset.subset_union_right
    have hc3 := hRB_bd' false ℓ1 Finset.subset_union_left
    have hc4 := hRB_bd' false ℓ2 Finset.subset_union_right
    simp only [Bool.false_eq_true, ↓reduceIte] at hc1 hc2 hc3 hc4
    dsimp only [S0, S1, S2, S3, S4, S5] at hc hc0
    omega
  -- Disjointness of `G1` and `G2` bounds total `RA × RB` edges by `RA.card * RB.card`!
  have hRARB_ub : (D.G1.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ RB).card +
      (D.G2.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ RB).card ≤ RA.card * RB.card := by
    have hdisj : Disjoint (D.G1.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ RB)
        (D.G2.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ RB) :=
      D.hG_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsub : (D.G1.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ RB) ∪
        (D.G2.filter fun ab => ab.1 ∈ RA ∧ ab.2 ∈ RB) ⊆ RA ×ˢ RB := by
      refine Finset.union_subset ?_ ?_ <;> (
        intro ab hab; exact Finset.mem_product.mpr (Finset.mem_filter.mp hab).2)
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product])
  have h4RARB : 4 * (RA.card * RB.card) ≤ (m + 508) * (m + 508) := by
    have h1 := four_mul_le_sq_add RA.card RB.card
    have h2 : RA.card + RB.card ≤ m + 508 := by omega
    exact h1.trans (Nat.mul_le_mul h2 h2)
  -- Lower bound on uncovered cap points: `2 N² - a1 b1 - a2 b2 ≥ 838_328 * m`
  have hprod_lb : ∀ (a b : ℕ), 838_328 ≤ a → a ≤ N → 838_328 ≤ b → b ≤ N →
      a * b + 838_328 * ((N - a) + (N - b)) ≤ N ^ 2 ∧ a * b ≤ N ^ 2 := fun a b ha1 ha2 hb1 hb2 => by
    constructor
    · zify [ha2, hb2]; nlinarith only [ha1, ha2, hb1, hb2]
    · have : a * b ≤ N * N := Nat.mul_le_mul ha2 hb2
      simpa [sq] using this
  have h1p := hprod_lb a1 b1 (by omega) ha1_le (by omega) hb1_le
  have h2p := hprod_lb a2 b2 (by omega) ha2_le (by omega) hb2_le
  have huncov_lb : 838_328 * m ≤ (N ^ 2 - a1 * b1) + (N ^ 2 - a2 * b2) := by
    dsimp only [m]; omega
  -- Combine with `2 N² ≤ |G1| + |G2| + |V0|` to force `m = 0`!
  have hm0 : m = 0 := by
    have hG12 := D.hG12_card
    have hlin : 838_328 * m ≤ 8 * (RA.card + RB.card) + D.V0.card + RA.card * RB.card := by
      have := h1p.2; have := h2p.2; omega
    have hquad : 4 * 838_328 * m ≤ 32 * (m + 508) + (m + 508) * (m + 508) := by omega
    nlinarith only [hm_ub, hquad]
  have hall_param : ∀ ℓ : LockedCurve, (paramA D ℓ).card = N →
      ∀ i : Fin N, (if ℓ.ori then aprileT N hN i else aprileS N hN i) ∈ paramA D ℓ := by
    intro ℓ hcard i
    have hf_inj : Function.Injective (if ℓ.ori then aprileT N hN else aprileS N hN) := by
      cases ℓ.ori; exact hspec.2.1; exact hspec.1
    have himg : (Finset.univ.image (if ℓ.ori then aprileT N hN else aprileS N hN)).card = N := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have heq : paramA D ℓ = Finset.univ.image (if ℓ.ori then aprileT N hN else aprileS N hN) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    rw [heq]; cases ℓ.ori <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hall_paramB : ∀ ℓ : LockedCurve, (paramB D ℓ).card = N →
      ∀ j : Fin N, (if ℓ.ori then aprileS N hN j else aprileT N hN j) ∈ paramB D ℓ := by
    intro ℓ hcard j
    have hf_inj : Function.Injective (if ℓ.ori then aprileS N hN else aprileT N hN) := by
      cases ℓ.ori; exact hspec.1; exact hspec.2.1
    have himg : (Finset.univ.image (if ℓ.ori then aprileS N hN else aprileT N hN)).card = N := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have heq : paramB D ℓ = Finset.univ.image (if ℓ.ori then aprileS N hN else aprileT N hN) :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    rw [heq]; cases ℓ.ori <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  exact ⟨ℓ1, ℓ2, hs1, hs2, hori, hdisjA, hdisjB,
    hall_param ℓ1 (by omega), hall_paramB ℓ1 (by omega),
    hall_param ℓ2 (by omega), hall_paramB ℓ2 (by omega)⟩

end Step35Bootstrap

end

end AprileXd
