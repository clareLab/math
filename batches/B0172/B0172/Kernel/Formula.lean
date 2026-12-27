module

public import B0172.Kernel.ThreeLabels

@[expose] public section

namespace B0172

open scoped RealInnerProductSpace

theorem one_div_le_add_one_div {c₁ c₂ c₃ s : ℝ} (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃)
    (hs : c₂ + c₃ = 2 * s) (hc : s ≤ 2 * c₁) : 1 / c₁ ≤ 1 / c₂ + 1 / c₃ := by
  rw [div_add_div _ _ h2.ne' h3.ne', div_le_div_iff₀ h1 (mul_pos h2 h3),
    show c₃ = 2 * s - c₂ by linarith]
  nlinarith [sq_nonneg (c₂ - s), mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ s)]

theorem sqDist_bounds (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hε : ∀ i j, |B i j - if i = j then 1 else 0| ≤ 1 / 14) :
    12 / 7 ≤ sqDist B 0 1 ∧ sqDist B 0 1 ≤ 16 / 7 ∧ 12 / 7 ≤ sqDist B 1 2 ∧
      sqDist B 1 2 ≤ 16 / 7 ∧ 12 / 7 ≤ sqDist B 2 0 ∧ sqDist B 2 0 ≤ 16 / 7 := by
  have e00 := abs_le.1 (by simpa using hε 0 0)
  have e11 := abs_le.1 (by simpa using hε 1 1)
  have e22 := abs_le.1 (by simpa using hε 2 2)
  have e01 := abs_le.1 (by simpa using hε 0 1)
  have e12 := abs_le.1 (by simpa using hε 1 2)
  have e20 := abs_le.1 (by simpa using hε 2 0)
  simp only [sqDist]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [e00.1, e00.2, e11.1, e11.2, e22.1, e22.2,
    e01.1, e01.2, e12.1, e12.2, e20.1, e20.2]

theorem edgeWeight_inv_le {B : Matrix (Fin 3) (Fin 3) ℝ} {a b c : Fin 3} (hD : 0 < sixteenAreaSq B)
    (h1 : 0 < sqDist B b c + sqDist B c a - sqDist B a b)
    (h2 : 0 < sqDist B c a + sqDist B a b - sqDist B b c)
    (h3 : 0 < sqDist B a b + sqDist B b c - sqDist B c a)
    (hc : sqDist B a b ≤ 2 * (sqDist B b c + sqDist B c a - sqDist B a b)) :
    1 / edgeWeight B a b c ≤ 1 / edgeWeight B b c a + 1 / edgeWeight B c a b := by
  have key := one_div_le_add_one_div h1 h2 h3 (by ring) hc
  simp only [edgeWeight, one_div_div]
  have e : ∀ x : ℝ, sixteenAreaSq B / (2 * x) = sixteenAreaSq B / 2 * (1 / x) := fun x ↦ by ring
  rw [e, e, e, ← mul_add]
  exact mul_le_mul_of_nonneg_left key (by positivity)

theorem one_div_edgeWeight (B : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3) :
    1 / edgeWeight B a b c =
      sixteenAreaSq B / 2 * (1 / (sqDist B b c + sqDist B c a - sqDist B a b)) := by
  rw [edgeWeight, one_div_div]
  exact (fun x : ℝ ↦ show sixteenAreaSq B / (2 * x) = sixteenAreaSq B / 2 * (1 / x) by ring) _

theorem formula_conditions_of_bounds (B : Matrix (Fin 3) (Fin 3) ℝ)
    (h : 12 / 7 ≤ sqDist B 0 1 ∧ sqDist B 0 1 ≤ 16 / 7 ∧ 12 / 7 ≤ sqDist B 1 2 ∧
      sqDist B 1 2 ≤ 16 / 7 ∧ 12 / 7 ≤ sqDist B 2 0 ∧ sqDist B 2 0 ≤ 16 / 7) :
    0 < sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1 ∧
      0 < sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2 ∧
      0 < sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0 ∧
      1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) ≤
        1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0) ∧
      1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) ≤
        1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) ∧
      1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0) ≤
        1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) := by
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := h
  have e₁ : sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1 =
      sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1 := by ring
  have e₂ : sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2 =
      sqDist B 2 0 + sqDist B 0 1 - sqDist B 1 2 := by ring
  have e₃ : sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0 =
      sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0 := by ring
  rw [e₁, e₂, e₃]
  have hc₁ : 0 < sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1 := by linarith
  have hc₂ : 0 < sqDist B 2 0 + sqDist B 0 1 - sqDist B 1 2 := by linarith
  have hc₃ : 0 < sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0 := by linarith
  exact ⟨hc₁, hc₂, hc₃,
    one_div_le_add_one_div (s := sqDist B 0 1) hc₁ hc₂ hc₃ (by ring) (by linarith),
    one_div_le_add_one_div (s := sqDist B 1 2) hc₂ hc₃ hc₁ (by ring) (by linarith),
    one_div_le_add_one_div (s := sqDist B 2 0) hc₃ hc₁ hc₂ (by ring) (by linarith)⟩

theorem three_label_formula_of_bounds {n : ℕ} (hn : 2 ≤ n) {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B.PosSemidef) (h₁ : 0 < sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1)
    (h₂ : 0 < sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2)
    (h₃ : 0 < sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0)
    (r₁ : 1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) ≤
      1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) +
        1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0))
    (r₂ : 1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) ≤
      1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0) +
        1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1))
    (r₃ : 1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0) ≤
      1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) +
        1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2)) :
    (∀ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A → kernelValue B A ≤
      sixteenAreaSq B / (16 * Real.pi) *
        (1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0))) ∧
    ∃ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧ kernelValue B A =
      sixteenAreaSq B / (16 * Real.pi) *
        (1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0)) := by
  have hsymm : ∀ i j, B i j = B j i := fun i j ↦ by simpa using hB.1.apply j i
  have hc₁ : 0 < sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1 := by linarith
  have hc₂ : 0 < sqDist B 2 0 + sqDist B 0 1 - sqDist B 1 2 := by linarith
  have hc₃ : 0 < sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0 := by linarith
  have hDpos : 0 < sixteenAreaSq B := by
    have e : sixteenAreaSq B = sqDist B 0 1 * (sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1) +
        sqDist B 1 2 * (sqDist B 2 0 + sqDist B 0 1 - sqDist B 1 2) +
        sqDist B 2 0 * (sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0) := by
      unfold sixteenAreaSq
      ring
    rw [e]
    have := mul_pos (by linarith : 0 < sqDist B 0 1) hc₁
    have := mul_pos (by linarith : 0 < sqDist B 1 2) hc₂
    have := mul_pos (by linarith : 0 < sqDist B 2 0) hc₃
    linarith
  have hl₁ : 0 < edgeWeight B 0 1 2 := div_pos (by linarith) hDpos
  have hl₂ : 0 < edgeWeight B 1 2 0 := div_pos (by linarith) hDpos
  have hl₃ : 0 < edgeWeight B 2 0 1 := div_pos (by linarith) hDpos
  have e₁ : sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1 =
      sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1 := by ring
  have e₂ : sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2 =
      sqDist B 2 0 + sqDist B 0 1 - sqDist B 1 2 := by ring
  have e₃ : sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0 =
      sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0 := by ring
  rw [e₁, e₂, e₃] at r₁ r₂ r₃
  have t1 : 1 / edgeWeight B 0 1 2 ≤ 1 / edgeWeight B 1 2 0 + 1 / edgeWeight B 2 0 1 := by
    rw [one_div_edgeWeight, one_div_edgeWeight, one_div_edgeWeight, ← mul_add]
    exact mul_le_mul_of_nonneg_left r₁ (half_pos hDpos).le
  have t2 : 1 / edgeWeight B 1 2 0 ≤ 1 / edgeWeight B 2 0 1 + 1 / edgeWeight B 0 1 2 := by
    rw [one_div_edgeWeight, one_div_edgeWeight, one_div_edgeWeight, ← mul_add]
    exact mul_le_mul_of_nonneg_left r₂ (half_pos hDpos).le
  have t3 : 1 / edgeWeight B 2 0 1 ≤ 1 / edgeWeight B 0 1 2 + 1 / edgeWeight B 1 2 0 := by
    rw [one_div_edgeWeight, one_div_edgeWeight, one_div_edgeWeight, ← mul_add]
    exact mul_le_mul_of_nonneg_left r₃ (half_pos hDpos).le
  have hC : phi 0 ^ 2 / 4 *
      (1 / edgeWeight B 0 1 2 + 1 / edgeWeight B 1 2 0 + 1 / edgeWeight B 2 0 1) =
      sixteenAreaSq B / (16 * Real.pi) *
        (1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2) +
          1 / (sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0)) := by
    rw [show sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 0 1 =
        sqDist B 1 2 + sqDist B 2 0 - sqDist B 0 1 by ring,
      show sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 1 2 =
        sqDist B 2 0 + sqDist B 0 1 - sqDist B 1 2 by ring,
      show sqDist B 0 1 + sqDist B 1 2 + sqDist B 2 0 - 2 * sqDist B 2 0 =
        sqDist B 0 1 + sqDist B 1 2 - sqDist B 2 0 by ring]
    have e : ∀ x : ℝ, 1 / (2 * x / sixteenAreaSq B) = sixteenAreaSq B / 2 * x⁻¹ :=
      fun x ↦ by rw [one_div_div]; ring
    simp only [edgeWeight, e]
    rw [phi_zero_sq]
    ring
  have hup := fun (A : Fin 3 → Set (EuclideanSpace ℝ (Fin n))) (hA : IsPartition A) ↦
    three_label_upper B (hsymm 1 0) (hsymm 2 1) (hsymm 0 2) hDpos.ne' hl₁ hl₂ hl₃ hA
  refine ⟨fun A hA ↦ (hup A hA).trans_eq hC, ?_⟩
  obtain ⟨A, hA, hge⟩ := three_label_attained B hn hB (hsymm 1 0) (hsymm 2 1) (hsymm 0 2)
    hDpos.ne' hl₁ hl₂ hl₃ t1 t2 t3
  exact ⟨A, hA, le_antisymm ((hup A hA).trans_eq hC) (hC ▸ hge)⟩

end B0172
