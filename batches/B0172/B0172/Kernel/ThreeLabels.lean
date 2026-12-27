module

public import B0172.Gaussian.ThreePoints
public import B0172.Kernel.WeightedLaplacian

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem le_half_mul_add (a : ℝ) {l t : ℝ} (hl : 0 < l) (ht : 0 < t) :
    a ≤ (t * l * a ^ 2 + 1 / (t * l)) / 2 := by
  have h := mul_pos ht hl
  have h1 : (t * l * a ^ 2 + 1 / (t * l)) / 2 - a = (t * l * a - 1) ^ 2 / (2 * (t * l)) := by
    field_simp
    ring
  have h2 : 0 ≤ (t * l * a - 1) ^ 2 / (2 * (t * l)) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

theorem phi_zero_sq : phi 0 ^ 2 = 1 / (2 * Real.pi) := by
  rw [phi, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  simp

theorem norm_sq_smul_add_smul {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (α β : ℝ) : ‖α • u + β • v‖ ^ 2 = α ^ 2 + β ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, huv,
    hu, hv, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

theorem exists_triangle (hn : 2 ≤ n) {a₁ a₂ a₃ : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) (h3 : 0 < a₃)
    (t1 : a₁ ≤ a₂ + a₃) (t2 : a₂ ≤ a₃ + a₁) (t3 : a₃ ≤ a₁ + a₂) :
    ∃ w : Fin 3 → EuclideanSpace ℝ (Fin n),
      ‖w 0 - w 1‖ = a₁ ∧ ‖w 1 - w 2‖ = a₂ ∧ ‖w 2 - w 0‖ = a₃ := by
  have hon := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
  set u := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩
  set v := EuclideanSpace.basisFun (Fin n) ℝ ⟨1, by omega⟩
  have hu : ‖u‖ = 1 := hon.1 _
  have hv : ‖v‖ = 1 := hon.1 _
  have huv : ⟪u, v⟫ = 0 := hon.2 (by simp [Fin.ext_iff])
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (a₁ ^ 2 + a₃ ^ 2 - a₂ ^ 2) / (2 * a₁) := ⟨_, rfl⟩
  have f1 : 0 ≤ a₂ ^ 2 - (a₁ - a₃) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ a₂ - a₁ + a₃) (by linarith : 0 ≤ a₂ + a₁ - a₃)]
  have f2 : 0 ≤ (a₁ + a₃) ^ 2 - a₂ ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ a₁ + a₃ - a₂) (by linarith : 0 ≤ a₁ + a₃ + a₂)]
  have hq : 0 ≤ a₃ ^ 2 - p ^ 2 := by
    have e : a₃ ^ 2 - p ^ 2 =
        (a₂ ^ 2 - (a₁ - a₃) ^ 2) * ((a₁ + a₃) ^ 2 - a₂ ^ 2) / (4 * a₁ ^ 2) := by
      rw [hp]
      field_simp
      ring
    rw [e]
    exact div_nonneg (mul_nonneg f1 f2) (by positivity)
  refine ⟨![0, a₁ • u, p • u + √(a₃ ^ 2 - p ^ 2) • v], ?_, ?_, ?_⟩
  · simp [norm_smul, hu, abs_of_pos h1]
  · have e : a₁ • u - (p • u + √(a₃ ^ 2 - p ^ 2) • v) =
        (a₁ - p) • u + (-√(a₃ ^ 2 - p ^ 2)) • v := by
      rw [sub_smul, neg_smul]
      abel
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [e]
    refine (sq_eq_sq₀ (norm_nonneg _) h2.le).1 ?_
    rw [norm_sq_smul_add_smul hu hv huv, neg_sq, Real.sq_sqrt hq, hp]
    field_simp
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      sub_zero]
    refine (sq_eq_sq₀ (norm_nonneg _) h3.le).1 ?_
    rw [norm_sq_smul_add_smul hu hv huv, Real.sq_sqrt hq]
    ring

section ThreeLabels

variable (B : Matrix (Fin 3) (Fin 3) ℝ)

theorem three_label_upper (h10 : B 1 0 = B 0 1) (h21 : B 2 1 = B 1 2)
    (h02 : B 0 2 = B 2 0) (hD : sixteenAreaSq B ≠ 0) (hl₁ : 0 < edgeWeight B 0 1 2)
    (hl₂ : 0 < edgeWeight B 1 2 0) (hl₃ : 0 < edgeWeight B 2 0 1)
    {A : Fin 3 → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    kernelValue B A ≤ phi 0 ^ 2 / 4 *
      (1 / edgeWeight B 0 1 2 + 1 / edgeWeight B 1 2 0 + 1 / edgeWeight B 2 0 1) := by
  set z : Fin 3 → EuclideanSpace ℝ (Fin n) := fun i ↦ moment (A i)
  have hz : z 0 + z 1 + z 2 = 0 := by
    have := sum_moment hA
    simpa [Fin.sum_univ_three] using this
  obtain ⟨y, hy⟩ : ∃ y : Fin 3 → EuclideanSpace ℝ (Fin n),
      ∀ i, y i = B i 0 • z 0 + B i 1 • z 1 + B i 2 • z 2 := ⟨_, fun _ ↦ rfl⟩
  have hF : kernelValue B A = weightedInner B z z := rfl
  have h1 : ⟪y 0, z 0⟫ + ⟪y 1, z 1⟫ + ⟪y 2, z 2⟫ = weightedInner B z z :=
    sum_inner_eq_weightedInner B h10 h21 h02 z y hy
  have h2 : ⟪y 0, z 0⟫ + ⟪y 1, z 1⟫ + ⟪y 2, z 2⟫ ≤
      phi 0 / 2 * (‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖) := by
    have := sum_inner_moment_le hA y
    rw [Fin.sum_univ_three, integral_maxInner_three] at this
    exact this
  have h3 := edge_sum_eq_weightedInner B h10 h21 h02 hD z hz y hy
  have hφ := phi_pos 0
  set t := 2 / phi 0 with ht_def
  have ht : 0 < t := by positivity
  have e1 := le_half_mul_add ‖y 0 - y 1‖ hl₁ ht
  have e2 := le_half_mul_add ‖y 1 - y 2‖ hl₂ ht
  have e3 := le_half_mul_add ‖y 2 - y 0‖ hl₃ ht
  have hsum' : ‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖ ≤
      (t * edgeWeight B 0 1 2 * ‖y 0 - y 1‖ ^ 2 + t * edgeWeight B 1 2 0 * ‖y 1 - y 2‖ ^ 2 +
        t * edgeWeight B 2 0 1 * ‖y 2 - y 0‖ ^ 2 + (1 / (t * edgeWeight B 0 1 2) +
          1 / (t * edgeWeight B 1 2 0) + 1 / (t * edgeWeight B 2 0 1))) / 2 := by
    linarith
  have hlin : t * edgeWeight B 0 1 2 * ‖y 0 - y 1‖ ^ 2 +
      t * edgeWeight B 1 2 0 * ‖y 1 - y 2‖ ^ 2 + t * edgeWeight B 2 0 1 * ‖y 2 - y 0‖ ^ 2 =
        t * weightedInner B z z := by
    rw [← h3]
    ring
  have hsum : ‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖ ≤
      (t * weightedInner B z z + (1 / (t * edgeWeight B 0 1 2) + 1 / (t * edgeWeight B 1 2 0) +
        1 / (t * edgeWeight B 2 0 1))) / 2 := by
    rw [← hlin]
    exact hsum'
  have hmain := h2.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [h1] at hmain
  have key : phi 0 / 2 * ((t * weightedInner B z z + (1 / (t * edgeWeight B 0 1 2) +
      1 / (t * edgeWeight B 1 2 0) + 1 / (t * edgeWeight B 2 0 1))) / 2) =
      weightedInner B z z / 2 + phi 0 ^ 2 / 4 *
        (1 / edgeWeight B 0 1 2 + 1 / edgeWeight B 1 2 0 + 1 / edgeWeight B 2 0 1) / 2 := by
    rw [ht_def]
    field_simp
    ring
  rw [hF]
  linarith

theorem three_label_attained (hn : 2 ≤ n) (hB : B.PosSemidef) (h10 : B 1 0 = B 0 1)
    (h21 : B 2 1 = B 1 2) (h02 : B 0 2 = B 2 0) (hD : sixteenAreaSq B ≠ 0)
    (hl₁ : 0 < edgeWeight B 0 1 2) (hl₂ : 0 < edgeWeight B 1 2 0) (hl₃ : 0 < edgeWeight B 2 0 1)
    (t1 : 1 / edgeWeight B 0 1 2 ≤ 1 / edgeWeight B 1 2 0 + 1 / edgeWeight B 2 0 1)
    (t2 : 1 / edgeWeight B 1 2 0 ≤ 1 / edgeWeight B 2 0 1 + 1 / edgeWeight B 0 1 2)
    (t3 : 1 / edgeWeight B 2 0 1 ≤ 1 / edgeWeight B 0 1 2 + 1 / edgeWeight B 1 2 0) :
    ∃ A : Fin 3 → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
      phi 0 ^ 2 / 4 * (1 / edgeWeight B 0 1 2 + 1 / edgeWeight B 1 2 0 + 1 / edgeWeight B 2 0 1)
        ≤ kernelValue B A := by
  set l₁ := edgeWeight B 0 1 2 with hl₁def
  set l₂ := edgeWeight B 1 2 0 with hl₂def
  set l₃ := edgeWeight B 2 0 1 with hl₃def
  obtain ⟨w, hw1, hw2, hw3⟩ := exists_triangle hn (one_div_pos.2 hl₁) (one_div_pos.2 hl₂)
    (one_div_pos.2 hl₃) t1 t2 t3
  have hd : ∀ i j : Fin 3, i ≠ j → 0 < ‖w i - w j‖ := by
    have hw1' : ‖w 1 - w 0‖ = 1 / l₁ := by rw [norm_sub_rev]; exact hw1
    have hw2' : ‖w 2 - w 1‖ = 1 / l₂ := by rw [norm_sub_rev]; exact hw2
    have hw3' : ‖w 0 - w 2‖ = 1 / l₃ := by rw [norm_sub_rev]; exact hw3
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hinj : Function.Injective w := by
    intro i j hij
    by_contra hne
    have := hd i j hne
    rw [hij, sub_self, norm_zero] at this
    exact lt_irrefl 0 this
  refine ⟨scoreCell w Finset.univ, isPartition_scoreCell hinj, ?_⟩
  set A := scoreCell w Finset.univ
  set z : Fin 3 → EuclideanSpace ℝ (Fin n) := fun i ↦ moment (A i)
  have hz : z 0 + z 1 + z 2 = 0 := by
    have := sum_moment (isPartition_scoreCell hinj)
    simpa [Fin.sum_univ_three] using this
  have hF : kernelValue B A = weightedInner B z z := rfl
  have h1 : ⟪w 0, z 0⟫ + ⟪w 1, z 1⟫ + ⟪w 2, z 2⟫ = phi 0 / 2 * (1 / l₁ + 1 / l₂ + 1 / l₃) := by
    have := sum_inner_moment_scoreCell hinj
    rw [Fin.sum_univ_three, integral_maxInner_three, hw1, hw2, hw3] at this
    exact this
  have h2 := sum_inner_eq_weightedInner_weightedLaplacian B h10 h21 h02 hD w z hz
  have hsymm : ∀ i j, B i j = B j i := fun i j ↦ by
    have := hB.1.apply j i
    simpa using this
  have hφ := phi_pos 0
  have h3 := weightedInner_le_of_nonneg B hsymm (weightedInner_self_nonneg hB)
    (weightedLaplacian B w) z (by positivity : 0 < phi 0 / 2)
  have h4 := weightedInner_weightedLaplacian B h10 h21 h02 hD w
  rw [hw1, hw2, hw3, ← hl₁def, ← hl₂def, ← hl₃def] at h4
  have h5 : l₁ * (1 / l₁) ^ 2 + l₂ * (1 / l₂) ^ 2 + l₃ * (1 / l₃) ^ 2 =
      1 / l₁ + 1 / l₂ + 1 / l₃ := by
    field_simp
  rw [h4, h5, ← h2, h1] at h3
  set Λ := 1 / l₁ + 1 / l₂ + 1 / l₃
  have key : (phi 0 / 2 * Λ + weightedInner B z z / (phi 0 / 2)) / 2 - phi 0 / 2 * Λ =
      (weightedInner B z z - phi 0 ^ 2 / 4 * Λ) / phi 0 := by
    field_simp
    ring
  have hq : 0 ≤ (weightedInner B z z - phi 0 ^ 2 / 4 * Λ) / phi 0 := by linarith
  rw [le_div_iff₀ hφ, zero_mul] at hq
  rw [hF]
  linarith

end ThreeLabels

end B0172
