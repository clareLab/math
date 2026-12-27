module

public import B0142.Sharp.Covariance

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace

def centredGram {n : ℕ} (p : Fin n → ℝ) (g : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  g i j - ∑ l, p l * g i l - ∑ l, p l * g l j + ∑ l, ∑ l', p l * (p l' * g l l')

theorem inner_sub_sum_smul_eq_centredGram {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (w : Fin n → H) (p : Fin n → ℝ) (i j : Fin n) :
    ⟪w i - ∑ l, p l • w l, w j - ∑ l, p l • w l⟫ = centredGram p (fun i j ↦ ⟪w i, w j⟫) i j := by
  have e0 : ⟪w i - ∑ l, p l • w l, w j - ∑ l, p l • w l⟫ = ⟪w i, w j⟫ - ⟪w i, ∑ l, p l • w l⟫ -
      ⟪∑ l, p l • w l, w j⟫ + ⟪∑ l, p l • w l, ∑ l, p l • w l⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have e1 : ⟪w i, ∑ l, p l • w l⟫ = ∑ l, p l * ⟪w i, w l⟫ := by
    rw [inner_sum]
    simp only [real_inner_smul_right]
  have e2 : ⟪∑ l, p l • w l, w j⟫ = ∑ l, p l * ⟪w l, w j⟫ := by
    rw [sum_inner]
    simp only [real_inner_smul_left]
  have e3 : ⟪∑ l, p l • w l, ∑ l, p l • w l⟫ = ∑ l, ∑ l', p l * (p l' * ⟪w l, w l'⟫) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
    simp only [real_inner_smul_right]
  rw [e0, e1, e2, e3]
  rfl

theorem sum_mul_le_two_mul_sqrt {n : ℕ} {m : Fin n → ℝ} (hm0 : ∀ i, 0 ≤ m i)
    {G C : Fin n → Fin n → ℝ} (hC : ∀ i j, C i j = C j i) (hCm : ∀ i, ∑ j, C i j * √(m j) = 0)
    (hC4 : ∑ i, ∑ j, C i j ^ 2 ≤ 4) :
    ∑ i, ∑ j, G i j * (C i j * √(m i * m j)) ≤
      2 * √(∑ i, ∑ j, m i * m j * centredGram m G i j ^ 2) := by
  have hs : ∀ i j, √(m i * m j) = √(m i) * √(m j) := fun i j ↦ Real.sqrt_mul (hm0 i) _
  simp_rw [hs]
  set a : Fin n → ℝ := fun i ↦ ∑ l, m l * G i l
  set b : Fin n → ℝ := fun j ↦ ∑ l, m l * G l j
  set c : ℝ := ∑ l, ∑ l', m l * (m l' * G l l')
  have hcg : ∀ i j, G i j = centredGram m G i j + a i + b j - c := fun i j ↦ by
    unfold centredGram
    ring
  have t1 : ∑ i, ∑ j, a i * (C i j * (√(m i) * √(m j))) = 0 := by
    have : ∀ i, ∑ j, a i * (C i j * (√(m i) * √(m j))) = a i * √(m i) * ∑ j, C i j * √(m j) :=
      fun i ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [this, hCm, mul_zero, Finset.sum_const_zero]
  have t2 : ∑ i, ∑ j, b j * (C i j * (√(m i) * √(m j))) = 0 := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, b j * (C i j * (√(m i) * √(m j))) = b j * √(m j) * ∑ i, C j i * √(m i) :=
      fun j ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hC i j]; ring
    simp_rw [this, hCm, mul_zero, Finset.sum_const_zero]
  have t3 : ∑ i, ∑ j, c * (C i j * (√(m i) * √(m j))) = 0 := by
    have : ∀ i, ∑ j, c * (C i j * (√(m i) * √(m j))) = c * √(m i) * ∑ j, C i j * √(m j) :=
      fun i ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [this, hCm, mul_zero, Finset.sum_const_zero]
  have hsplit : ∑ i, ∑ j, G i j * (C i j * (√(m i) * √(m j))) =
      ∑ i, ∑ j, centredGram m G i j * (C i j * (√(m i) * √(m j))) := by
    have e : ∀ i j, G i j * (C i j * (√(m i) * √(m j))) =
        centredGram m G i j * (C i j * (√(m i) * √(m j))) +
          a i * (C i j * (√(m i) * √(m j))) + b j * (C i j * (√(m i) * √(m j))) -
            c * (C i j * (√(m i) * √(m j))) := fun i j ↦ by rw [hcg i j]; ring
    simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, t1, t2, t3]
    ring
  rw [hsplit]
  set f : Fin n × Fin n → ℝ := fun q ↦ √(m q.1) * √(m q.2) * centredGram m G q.1 q.2
  set h : Fin n × Fin n → ℝ := fun q ↦ C q.1 q.2
  have e1 : ∑ i, ∑ j, centredGram m G i j * (C i j * (√(m i) * √(m j))) =
      ∑ q ∈ Finset.univ ×ˢ Finset.univ, f q * h q := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp only [f, h]; ring
  have e2 : ∑ i, ∑ j, m i * m j * centredGram m G i j ^ 2 =
      ∑ q ∈ Finset.univ ×ˢ Finset.univ, f q ^ 2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hm0 i), Real.sq_sqrt (hm0 j)]
  have e3 : ∑ i, ∑ j, C i j ^ 2 = ∑ q ∈ Finset.univ ×ˢ Finset.univ, h q ^ 2 := by
    rw [Finset.sum_product]
  rw [e1, e2]
  rw [e3] at hC4
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ) f h
  have hF0 : 0 ≤ ∑ q ∈ Finset.univ ×ˢ Finset.univ, f q ^ 2 :=
    Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  have h1 : ∑ q ∈ Finset.univ ×ˢ Finset.univ, f q * h q ≤
      √(∑ q ∈ Finset.univ ×ˢ Finset.univ, f q ^ 2) *
        √(∑ q ∈ Finset.univ ×ˢ Finset.univ, h q ^ 2) := by
    rw [← Real.sqrt_mul hF0]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)
  have h2 : √(∑ q ∈ Finset.univ ×ˢ Finset.univ, h q ^ 2) ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hC4
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg
    (∑ q ∈ Finset.univ ×ˢ Finset.univ, f q ^ 2))
  linarith

theorem sum_eq_sum_equiv {n n' : ℕ} {m : Fin n → ℝ} (e : {i // m i ≠ 0} ≃ Fin n')
    (h : Fin n → ℝ) (hh : ∀ i, m i = 0 → h i = 0) : ∑ i, h i = ∑ j, h (e.symm j).1 := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i ↦ m i ≠ 0) fun i _ hi hm ↦ hi (hh i hm),
    Finset.sum_subtype (p := fun i ↦ m i ≠ 0) _ (fun i ↦ by simp)]
  exact (Equiv.sum_comp e.symm (fun x ↦ h x.1)).symm

end B0142
