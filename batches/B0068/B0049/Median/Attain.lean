module

public import B0049.Median.Upper

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem smul_div_self_eq {s : ℝ} (hs : 0 ≤ s) {v : E} (hv : ‖v‖ ≤ s) : (s / s) • v = v := by
  rcases hs.eq_or_lt with rfl | hs
  · have : v = 0 := norm_le_zero_iff.1 hv
    simp [this]
  · rw [div_self hs.ne', one_smul]

theorem medianValue_ge_of_block_dual {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (β : Fin k → Fin 3) (y F : Fin 3 → E) (hF0 : ∑ j, F j = 0)
    (hFs : ∀ j, ‖F j‖ ≤ blockSum w β j) :
    ∑ j, ⟪F j, y j⟫ ≤ medianValue w (fun i ↦ y (β i)) := by
  have hs0 : ∀ j, 0 ≤ blockSum w β j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hw i
  set f : Fin k → E := fun i ↦ (w i / blockSum w β (β i)) • F (β i) with hfdef
  have hsumf : ∑ i, f i = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ β f]
    have h : ∀ j, ∑ i with β i = j, f i = F j := by
      intro j
      calc ∑ i with β i = j, f i = ∑ i with β i = j, (w i / blockSum w β j) • F j :=
            Finset.sum_congr rfl fun i hi ↦ by simp only [hfdef, (Finset.mem_filter.1 hi).2]
        _ = (blockSum w β j / blockSum w β j) • F j := by
            rw [← Finset.sum_smul, ← Finset.sum_div]
            rfl
        _ = F j := smul_div_self_eq (hs0 j) (hFs j)
    simp only [h, hF0]
  have hfw : ∀ i, ‖f i‖ ≤ w i := by
    intro i
    simp only [hfdef]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hw i) (hs0 _))]
    rcases (hs0 (β i)).eq_or_lt with h | h
    · rw [← h, div_zero, zero_mul]
      exact hw i
    · calc w i / blockSum w β (β i) * ‖F (β i)‖ ≤ w i / blockSum w β (β i) * blockSum w β (β i) :=
            mul_le_mul_of_nonneg_left (hFs _) (div_nonneg (hw i) h.le)
        _ = w i := div_mul_cancel₀ _ h.ne'
  have hval : ∑ i, ⟪f i, y (β i)⟫ = ∑ j, ⟪F j, y j⟫ := by
    rw [← Finset.sum_fiberwise Finset.univ β (fun i ↦ ⟪f i, y (β i)⟫)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∑ i with β i = j, ⟪f i, y (β i)⟫ =
          ∑ i with β i = j, w i / blockSum w β j * ⟪F j, y j⟫ :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp only [hfdef, (Finset.mem_filter.1 hi).2, real_inner_smul_left]
      _ = blockSum w β j / blockSum w β j * ⟪F j, y j⟫ := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
          rfl
      _ = ⟪F j, y j⟫ := by rw [← real_inner_smul_left, smul_div_self_eq (hs0 j) (hFs j)]
  rw [← hval]
  exact inner_sum_le_medianValue _ hsumf hfw

noncomputable def unitVec (φ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[cos φ, sin φ]

theorem inner_unitVec (α β : ℝ) : ⟪unitVec α, unitVec β⟫ = cos (α - β) := by
  simp [unitVec, PiLp.inner_apply, Fin.sum_univ_two, cos_sub]
  ring

theorem norm_unitVec (φ : ℝ) : ‖unitVec φ‖ = 1 := by
  have h := inner_unitVec φ φ
  rw [sub_self, cos_zero, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])

theorem unitVec_ne_zero (φ : ℝ) : unitVec φ ≠ 0 := fun h ↦ by
  simpa [h] using norm_unitVec φ

theorem norm_unitVec_sub {α β A : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ π)
    (h : cos (α - β) = cos (2 * A)) : ‖unitVec α - unitVec β‖ = 2 * sin A := by
  have hs : 0 ≤ sin A := sin_nonneg_of_nonneg_of_le_pi hA0 hA1
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two hs)).1 ?_
  rw [@norm_sub_sq_real, norm_unitVec, norm_unitVec, inner_unitVec, h, cos_two_mul]
  linear_combination (-4 : ℝ) * sin_sq_add_cos_sq A

theorem bary_unitVec (φ0 φ1 φ2 : ℝ) :
    sin (φ2 - φ1) • unitVec φ0 + sin (φ0 - φ2) • unitVec φ1 + sin (φ1 - φ0) • unitVec φ2 = 0 := by
  ext i
  fin_cases i <;> simp [unitVec, sin_sub] <;> ring

theorem fin_three_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> simp

theorem exists_acute_config {s : Fin 3 → ℝ} (hs : ∀ j, 0 < s j)
    (hac : ∀ j, 2 * s j ^ 2 < s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) :
    ∃ y F : Fin 3 → EuclideanSpace ℝ (Fin 2), ∑ j, F j = 0 ∧ (∀ j, ‖F j‖ ≤ s j) ∧
      2 * s 0 * s 1 * s 2 / √((s 0 + s 1 + s 2) * (-s 0 + s 1 + s 2) * (s 0 - s 1 + s 2) *
        (s 0 + s 1 - s 2)) * ((‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖) / 2) ≤
        ∑ j, ⟪F j, y j⟫ ∧ y 0 ≠ y 1 := by
  obtain ⟨hD0, hD1, hD2, hsum⟩ := acute_arcsin (hs 0) (hs 1) (hs 2) (by linarith [hac 0])
    (by linarith [hac 1]) (by linarith [hac 2])
  obtain ⟨D, hDdef⟩ : ∃ D, D = 2 * s 0 * s 1 * s 2 / √((s 0 + s 1 + s 2) *
      (-s 0 + s 1 + s 2) * (s 0 - s 1 + s 2) * (s 0 + s 1 - s 2)) := ⟨_, rfl⟩
  rw [← hDdef] at hD0 hD1 hD2 hsum ⊢
  have hDpos : 0 < D := lt_trans (hs 0) hD0
  have hlt : ∀ j, s j < D := fun j ↦ by
    rcases fin_three_cases j with rfl | rfl | rfl <;> assumption
  set A : Fin 3 → ℝ := fun j ↦ arcsin (s j / D) with hAdef
  have hA0 : ∀ j, 0 < A j := fun j ↦ arcsin_pos.2 (div_pos (hs j) hDpos)
  have hA1 : ∀ j, A j < π / 2 := fun j ↦ arcsin_lt_pi_div_two.2 ((div_lt_one hDpos).2 (hlt j))
  have hsinA : ∀ j, sin (A j) = s j / D := fun j ↦
    sin_arcsin (by linarith [div_pos (hs j) hDpos]) ((div_lt_one hDpos).2 (hlt j)).le
  have hsumA : A 0 + A 1 + A 2 = π := hsum
  have hρ : 0 < D / 2 := by positivity
  set u0 := unitVec 0
  set u1 := unitVec (2 * A 1)
  set u2 := unitVec (2 * A 1 + 2 * A 2)
  have hn01 : ‖u0 - u1‖ = 2 * sin (A 1) :=
    norm_unitVec_sub (hA0 1).le (by linarith [hA1 1, pi_pos]) (by rw [zero_sub, cos_neg])
  have hn12 : ‖u1 - u2‖ = 2 * sin (A 2) :=
    norm_unitVec_sub (hA0 2).le (by linarith [hA1 2, pi_pos])
      (by rw [show 2 * A 1 - (2 * A 1 + 2 * A 2) = -(2 * A 2) by ring, cos_neg])
  have hn20 : ‖u2 - u0‖ = 2 * sin (A 0) :=
    norm_unitVec_sub (hA0 0).le (by linarith [hA1 0, pi_pos])
      (by rw [sub_zero, show 2 * A 1 + 2 * A 2 = 2 * π - 2 * A 0 by linarith, cos_two_pi_sub])
  have hnq : ∀ a b : EuclideanSpace ℝ (Fin 2), ‖(D / 2) • a - (D / 2) • b‖ = D / 2 * ‖a - b‖ :=
    fun a b ↦ by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le]
  have hσ0 : 0 < sin (2 * A 1 + 2 * A 2 - 2 * A 1) := by
    rw [show 2 * A 1 + 2 * A 2 - 2 * A 1 = 2 * A 2 by ring]
    exact sin_pos_of_pos_of_lt_pi (by linarith [hA0 2]) (by linarith [hA1 2])
  have hσ1 : 0 < sin (0 - (2 * A 1 + 2 * A 2)) := by
    rw [show 0 - (2 * A 1 + 2 * A 2) = 2 * A 0 - 2 * π by linarith, sin_sub_two_pi]
    exact sin_pos_of_pos_of_lt_pi (by linarith [hA0 0]) (by linarith [hA1 0])
  have hσ2 : 0 < sin (2 * A 1 - 0) := by
    rw [sub_zero]
    exact sin_pos_of_pos_of_lt_pi (by linarith [hA0 1]) (by linarith [hA1 1])
  set σ0 := sin (2 * A 1 + 2 * A 2 - 2 * A 1)
  set σ1 := sin (0 - (2 * A 1 + 2 * A 2))
  set σ2 := sin (2 * A 1 - 0)
  have hbary : σ0 • u0 + σ1 • u1 + σ2 • u2 = 0 := bary_unitVec 0 (2 * A 1) (2 * A 1 + 2 * A 2)
  set S := σ0 + σ1 + σ2 with hSdef
  have hS : 0 < S := by linarith
  set e0 := (2 * (σ0 / S)) • u0
  set e1 := (2 * (σ1 / S)) • u1
  set e2 := (2 * (σ2 / S)) • u2
  have he : e0 + e1 = -e2 := by
    have h : e0 + e1 + e2 = (2 / S) • (σ0 • u0 + σ1 • u1 + σ2 • u2) := by
      simp only [e0, e1, e2]
      module
    rw [hbary, smul_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hne : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)), 0 ≤ t → ‖v‖ = 1 → ‖t • v‖ = t :=
    fun t v ht hv ↦ by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht]
  have hl0 : 0 ≤ 2 * (σ0 / S) := mul_nonneg zero_le_two (div_nonneg hσ0.le hS.le)
  have hl1 : 0 ≤ 2 * (σ1 / S) := mul_nonneg zero_le_two (div_nonneg hσ1.le hS.le)
  have hl2 : 0 ≤ 2 * (σ2 / S) := mul_nonneg zero_le_two (div_nonneg hσ2.le hS.le)
  refine ⟨![0, e0, e0 + e1], ![(D / 2) • u2 - (D / 2) • u0, (D / 2) • u0 - (D / 2) • u1,
    (D / 2) • u1 - (D / 2) • u2], ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    abel
  · intro j
    rcases fin_three_cases j with rfl | rfl | rfl
    · show ‖(D / 2) • u2 - (D / 2) • u0‖ ≤ s 0
      apply le_of_eq
      rw [hnq, hn20, hsinA]
      field_simp
    · show ‖(D / 2) • u0 - (D / 2) • u1‖ ≤ s 1
      apply le_of_eq
      rw [hnq, hn01, hsinA]
      field_simp
    · show ‖(D / 2) • u1 - (D / 2) • u2‖ ≤ s 2
      apply le_of_eq
      rw [hnq, hn12, hsinA]
      field_simp
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hper : ‖(0 : EuclideanSpace ℝ (Fin 2)) - e0‖ + ‖e0 - (e0 + e1)‖ + ‖e0 + e1 - 0‖ =
        2 * (σ0 / S) + 2 * (σ1 / S) + 2 * (σ2 / S) := by
      rw [zero_sub, norm_neg, sub_add_cancel_left, norm_neg, sub_zero, he, norm_neg,
        hne _ _ hl0 (norm_unitVec _), hne _ _ hl1 (norm_unitVec _), hne _ _ hl2 (norm_unitVec _)]
    rw [hper]
    have hq : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)), ‖v‖ = 1 →
        ⟪(D / 2) • v, t • v⟫ = D / 2 * t := fun t v hv ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
      ring
    have hval : ⟪(D / 2) • u2 - (D / 2) • u0, (0 : EuclideanSpace ℝ (Fin 2))⟫ +
        ⟪(D / 2) • u0 - (D / 2) • u1, e0⟫ + ⟪(D / 2) • u1 - (D / 2) • u2, e0 + e1⟫ =
        ⟪(D / 2) • u0, e0⟫ + ⟪(D / 2) • u1, e1⟫ + ⟪(D / 2) • u2, e2⟫ := by
      have h2 : ⟪(D / 2) • u2, e0 + e1⟫ = -⟪(D / 2) • u2, e2⟫ := by rw [he, inner_neg_right]
      simp only [inner_zero_right, inner_sub_left, inner_add_right] at h2 ⊢
      linarith
    rw [hval, hq _ _ (norm_unitVec _), hq _ _ (norm_unitVec _), hq _ _ (norm_unitVec _)]
    have : σ0 / S + σ1 / S + σ2 / S = 1 := by
      rw [← add_div, ← add_div, div_self hS.ne']
    nlinarith [this]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    intro h
    have h' := congrArg norm h
    rw [norm_zero, hne _ _ hl0 (norm_unitVec _)] at h'
    have : 0 < 2 * (σ0 / S) := mul_pos two_pos (div_pos hσ0 hS)
    linarith

theorem perm_values (s : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (j : Fin 3) :
    s j = s (σ 0) ∨ s j = s (σ 1) ∨ s j = s (σ 2) := by
  obtain ⟨t, rfl⟩ := σ.surjective j
  rcases fin_three_cases t with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem exists_config (s : Fin 3 → ℝ) (hs : ∀ j, 0 ≤ s j) (σ : Equiv.Perm (Fin 3))
    (h01 : s (σ 0) ≤ s (σ 1)) (h12 : s (σ 1) ≤ s (σ 2)) :
    ∃ y F : Fin 3 → EuclideanSpace ℝ (Fin 2), ∑ j, F j = 0 ∧ (∀ j, ‖F j‖ ≤ s j) ∧
      orderedBlockValue (s (σ 2)) (s (σ 1)) (s (σ 0)) *
        ((‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖) / 2) ≤ ∑ j, ⟪F j, y j⟫ ∧
      (0 < orderedBlockValue (s (σ 2)) (s (σ 1)) (s (σ 0)) →
        ∃ j j', 0 < s j ∧ 0 < s j' ∧ y j ≠ y j') := by
  have h20 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h21 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hc0 : 0 ≤ s (σ 0) := hs _
  unfold orderedBlockValue
  split_ifs with hcase
  · rcases (add_nonneg (hs (σ 1)) hc0).eq_or_lt with hbc | hbc
    · refine ⟨0, 0, by simp, fun j ↦ by simpa using hs j, ?_, fun hV ↦ ?_⟩
      · rw [← hbc, min_eq_right (hs _)]
        simp
      · have := hV.trans_le (min_le_right _ _)
        rw [← hbc] at this
        exact absurd this (lt_irrefl 0)
    have hV0 : 0 ≤ min (s (σ 2)) (s (σ 1) + s (σ 0)) :=
      le_min (hs _) (add_nonneg (hs _) hc0)
    have hVa : min (s (σ 2)) (s (σ 1) + s (σ 0)) ≤ s (σ 2) := min_le_left _ _
    have hVbc : min (s (σ 2)) (s (σ 1) + s (σ 0)) ≤ s (σ 1) + s (σ 0) := min_le_right _ _
    set V := min (s (σ 2)) (s (σ 1) + s (σ 0)) with hVdef
    have he : ‖unitVec 0‖ = 1 := norm_unitVec 0
    refine ⟨fun j ↦ if j = σ 2 then 0 else unitVec 0, fun j ↦ if j = σ 2 then (-V) • unitVec 0
      else (V * s j / (s (σ 1) + s (σ 0))) • unitVec 0, ?_, ?_, ?_, fun _ ↦ ?_⟩
    · rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
      simp only [h20, h21, ↓reduceIte]
      rw [← add_smul, ← add_smul]
      have e : V * s (σ 0) / (s (σ 1) + s (σ 0)) + V * s (σ 1) / (s (σ 1) + s (σ 0)) + -V = 0 := by
        field_simp
        ring
      rw [e, zero_smul]
    · intro j
      by_cases hj : j = σ 2
      · simp only [hj, ↓reduceIte]
        rw [norm_smul, he, mul_one, norm_neg, Real.norm_of_nonneg hV0]
        exact hVa
      · simp only [hj, ↓reduceIte]
        rw [norm_smul, he, mul_one, Real.norm_of_nonneg (div_nonneg (mul_nonneg hV0 (hs j))
          hbc.le), div_le_iff₀ hbc]
        nlinarith [hs j]
    · have hper : ‖(fun j ↦ if j = σ 2 then (0 : EuclideanSpace ℝ (Fin 2)) else unitVec 0) 0 -
          (fun j ↦ if j = σ 2 then (0 : EuclideanSpace ℝ (Fin 2)) else unitVec 0) 1‖ +
          ‖(fun j ↦ if j = σ 2 then (0 : EuclideanSpace ℝ (Fin 2)) else unitVec 0) 1 -
          (fun j ↦ if j = σ 2 then (0 : EuclideanSpace ℝ (Fin 2)) else unitVec 0) 2‖ +
          ‖(fun j ↦ if j = σ 2 then (0 : EuclideanSpace ℝ (Fin 2)) else unitVec 0) 2 -
          (fun j ↦ if j = σ 2 then (0 : EuclideanSpace ℝ (Fin 2)) else unitVec 0) 0‖ = 2 := by
        rcases fin_three_cases (σ 2) with h | h | h <;> simp [h, he] <;> norm_num
      rw [hper, ← Equiv.sum_comp σ, Fin.sum_univ_three]
      simp only [h20, h21, ↓reduceIte, inner_zero_right, add_zero, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he]
      have e : V * s (σ 0) / (s (σ 1) + s (σ 0)) * 1 ^ 2 +
          V * s (σ 1) / (s (σ 1) + s (σ 0)) * 1 ^ 2 = V := by
        field_simp
        ring
      rw [e]
      linarith
    · refine ⟨σ 2, σ 1, by linarith, by linarith, ?_⟩
      simpa [h21] using (unitVec_ne_zero 0).symm
  · push Not at hcase
    have hc : 0 < s (σ 0) := by
      rcases hc0.eq_or_lt with h | h
      · rw [← h] at hcase
        nlinarith
      · exact h
    have hrange : ∀ j, s (σ 0) ≤ s j ∧ s j ≤ s (σ 2) := fun j ↦ by
      rcases perm_values s σ j with h | h | h <;> rw [h] <;> constructor <;> linarith
    have hpos : ∀ j, 0 < s j := fun j ↦ lt_of_lt_of_le hc (hrange j).1
    have hsq : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = s (σ 2) ^ 2 + s (σ 1) ^ 2 + s (σ 0) ^ 2 := by
      have := sum_perm_three σ (fun j ↦ s j ^ 2)
      linarith
    have h4 : s 0 ^ 4 + s 1 ^ 4 + s 2 ^ 4 = s (σ 2) ^ 4 + s (σ 1) ^ 4 + s (σ 0) ^ 4 := by
      have := sum_perm_three σ (fun j ↦ s j ^ 4)
      linarith
    have hac : ∀ j, 2 * s j ^ 2 < s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 := fun j ↦ by
      rw [hsq]
      have := (hrange j).2
      have := hpos j
      nlinarith
    obtain ⟨y, F, h1, h2, h3, hy01⟩ := exists_acute_config hpos hac
    refine ⟨y, F, h1, h2, ?_, fun _ ↦ ⟨0, 1, hpos 0, hpos 1, hy01⟩⟩
    have hprod : s (σ 2) * s (σ 1) * s (σ 0) = s 0 * s 1 * s 2 := by
      have h := Equiv.prod_comp σ s
      rw [Fin.prod_univ_three, Fin.prod_univ_three] at h
      linear_combination h
    have hP : (s (σ 2) + s (σ 1) + s (σ 0)) * (-s (σ 2) + s (σ 1) + s (σ 0)) *
        (s (σ 2) - s (σ 1) + s (σ 0)) * (s (σ 2) + s (σ 1) - s (σ 0)) =
        (s 0 + s 1 + s 2) * (-s 0 + s 1 + s 2) * (s 0 - s 1 + s 2) * (s 0 + s 1 - s 2) := by
      have e1 : ∀ x y z : ℝ, (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) =
          (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 2 * (x ^ 4 + y ^ 4 + z ^ 4) := fun x y z ↦ by ring
      rw [e1, e1, hsq, h4]
    rw [hP, show 2 * s (σ 2) * s (σ 1) * s (σ 0) = 2 * s 0 * s 1 * s 2 by
      linear_combination 2 * hprod]
    exact h3

theorem medianValue_attained_of_eq {k : ℕ} [NeZero k] (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (β : Fin k → Fin 3) (hβ : blockValue w β = bestBlockValue w) (hpos : 0 < bestBlockValue w) :
    ∃ y : Fin 3 → EuclideanSpace ℝ (Fin 2), 0 < firstIntrinsicVolume (fun i ↦ y (β i)) ∧
      medianValue w (fun i ↦ y (β i)) =
        bestBlockValue w * firstIntrinsicVolume (fun i ↦ y (β i)) := by
  classical
  have hs0 : ∀ j, 0 ≤ blockSum w β j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hw i
  obtain ⟨σ, hv, h01, h12⟩ := blockValue_eq w β
  obtain ⟨y, F, hF0, hFs, hle, hne⟩ := exists_config (blockSum w β) hs0 σ h01 h12
  obtain ⟨j, j', hj, hj', hyj⟩ := hne (by rw [← hv, hβ]; exact hpos)
  have hmem : ∀ l, 0 < blockSum w β l → ∃ i, β i = l := fun l hl ↦ by
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ.filter fun i ↦ β i = l) (f := w) hl.ne'
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  obtain ⟨i, hi⟩ := hmem j hj
  obtain ⟨i', hi'⟩ := hmem j' hj'
  refine ⟨y, ?_, le_antisymm (medianValue_le_firstIntrinsicVolume w hw _) ?_⟩
  · have h := dist_le_firstIntrinsicVolume (fun i ↦ y (β i)) i i'
    simp only [hi, hi'] at h
    exact lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 hyj)) h
  rw [← hβ, hv]
  have hV0 := orderedBlockValue_nonneg (hs0 (σ 2)) (hs0 (σ 1)) (hs0 (σ 0))
  calc orderedBlockValue (blockSum w β (σ 2)) (blockSum w β (σ 1)) (blockSum w β (σ 0)) *
        firstIntrinsicVolume (fun i ↦ y (β i)) ≤
        orderedBlockValue (blockSum w β (σ 2)) (blockSum w β (σ 1)) (blockSum w β (σ 0)) *
          ((‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖) / 2) :=
        mul_le_mul_of_nonneg_left (firstIntrinsicVolume_le_three y β) hV0
    _ ≤ ∑ j, ⟪F j, y j⟫ := hle
    _ ≤ medianValue w (fun i ↦ y (β i)) := medianValue_ge_of_block_dual w hw β y F hF0 hFs

end B0049
