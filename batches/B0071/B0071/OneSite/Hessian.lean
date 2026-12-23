module

public import B0071.OneSite.Differentiation

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

theorem segmentRatio_zero {m : ℝ} (hm : m ≠ 0) (δ B R A : ℝ) : segmentRatio m δ B 0 R A = -R := by
  unfold segmentRatio
  have h : segmentNumerator m δ B 0 R A = -(m * R) := by unfold segmentNumerator; ring
  rw [h, zero_mul, add_zero, neg_div, mul_div_cancel_left₀ R hm]

theorem segmentTermDeriv_zero {m : ℝ} (hm : m ≠ 0) (δ B R A : ℝ) :
    segmentTermDeriv m δ B 0 R A = δ * (phi R - m * normalTail R) + normalTail R * A := by
  unfold segmentTermDeriv
  rw [segmentRatio_zero hm, phi_neg, normalCdf_neg]
  ring

theorem segmentTermDeriv2_zero {m : ℝ} (hm : m ≠ 0) (δ B R A : ℝ) :
    segmentTermDeriv2 m δ B 0 R A =
      -(normalTail R) * (δ ^ 2 + B) + phi R / m * ((m - R) * δ - A) ^ 2 := by
  unfold segmentTermDeriv2
  rw [segmentRatio_zero hm, phi_neg, normalCdf_neg]
  ring_nf

theorem abs_coord_le {N : ℕ} (U : Fin N → ℝ) (j : Fin N) : |U j| ≤ 1 * (1 + ∑ i, U i ^ 2) := by
  have h := Finset.single_le_sum (fun i _ ↦ sq_nonneg (U i)) (Finset.mem_univ j)
  have := abs_le_one_add_sq (U j)
  linarith

theorem abs_coord_mul_le {N : ℕ} (U : Fin N → ℝ) (i j : Fin N) :
    |U i * U j| ≤ 1 * (1 + ∑ l, U l ^ 2) := by
  rw [abs_mul]
  by_cases hij : i = j
  · subst hij
    have h := Finset.single_le_sum (fun l _ ↦ sq_nonneg (U l)) (Finset.mem_univ i)
    nlinarith [sq_abs (U i)]
  · have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
      (fun l _ _ ↦ sq_nonneg (U l))
    rw [Finset.sum_pair hij] at h
    nlinarith [sq_abs (U i), sq_abs (U j), sq_nonneg (|U i| - |U j|)]

theorem segmentValueDeriv_zero (k : ℕ) (δ : ℝ) (η : Fin (k + 1) → ℝ) :
    segmentValueDeriv (expectedMaxAbs (k + 2)) δ η 0 = 0 := by
  have hm := expectedMaxAbs_pos k
  set m := expectedMaxAbs (k + 2)
  unfold segmentValueDeriv
  simp_rw [segmentTermDeriv_zero hm.ne', Finset.mul_sum]
  have i1 := integrable_phi_maxAbs (k + 1)
  have i2 := integrable_normalTail_maxAbs (k + 1)
  have i3 : ∀ j : Fin (k + 1), Integrable (fun U : Fin (k + 1) → ℝ ↦
      normalTail (maxAbs U) * (η j * U j)) (gaussianPi (k + 1)) := fun j ↦
    integrable_of_abs_le (Measurable.aestronglyMeasurable (by fun_prop)) |η j| 1 fun U ↦ by
      rw [pow_one, abs_mul, abs_mul, abs_of_nonneg (normalTail_nonneg _)]
      have h1 := normalTail_le_one (maxAbs U)
      have h2 := abs_coord_le U j
      have h3 : 0 ≤ |η j| * |U j| := by positivity
      nlinarith [abs_nonneg (η j), abs_nonneg (U j)]
  have i4 : Integrable (fun U : Fin (k + 1) → ℝ ↦ δ * (phi (maxAbs U) - m * normalTail (maxAbs U)))
      (gaussianPi (k + 1)) := (i1.sub (i2.const_mul m)).const_mul δ
  rw [integral_add i4 (integrable_finsetSum _ fun j _ ↦ i3 j), integral_finsetSum _
    fun j _ ↦ i3 j, integral_const_mul, integral_sub i1 (i2.const_mul m), integral_const_mul,
    integral_phi_maxAbs, integral_normalTail_maxAbs]
  have h0 : ∀ j : Fin (k + 1),
      ∫ U, normalTail (maxAbs U) * (η j * U j) ∂gaussianPi (k + 1) = 0 := fun j ↦ by
    have e : ∀ U : Fin (k + 1) → ℝ, normalTail (maxAbs U) * (η j * U j) =
        η j * (normalTail (maxAbs U) * U j) := fun U ↦ by ring
    simp_rw [e]
    rw [integral_const_mul, integral_mul_coord_eq_zero j continuous_normalTail.measurable,
      mul_zero]
  simp only [h0, Finset.sum_const_zero, add_zero]
  field_simp
  ring

theorem integrable_phi_mul_coord_mul (k : ℕ) (i j : Fin (k + 1)) :
    Integrable (fun U : Fin (k + 1) → ℝ ↦ phi (maxAbs U) * (U i * U j)) (gaussianPi (k + 1)) :=
  integrable_of_abs_le (Measurable.aestronglyMeasurable (by fun_prop)) 1 1 fun U ↦ by
    rw [pow_one, abs_mul, abs_of_nonneg (phi_nonneg _)]
    have h1 := phi_le_one (maxAbs U)
    have h2 := abs_coord_mul_le U i j
    nlinarith [abs_nonneg (U i * U j), phi_nonneg (maxAbs U)]

theorem integral_phi_mul_sum_sq (k : ℕ) (η : Fin (k + 1) → ℝ) :
    ∫ U, phi (maxAbs U) * (∑ j, η j * U j) ^ 2 ∂gaussianPi (k + 1) =
      (∑ j, η j ^ 2) * ∫ U, phi (maxAbs U) * U 0 ^ 2 ∂gaussianPi (k + 1) := by
  have e : ∀ U : Fin (k + 1) → ℝ, phi (maxAbs U) * (∑ j, η j * U j) ^ 2 =
      ∑ i, ∑ j, η i * η j * (phi (maxAbs U) * (U i * U j)) := fun U ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [e]
  have hi : ∀ i j : Fin (k + 1), Integrable (fun U : Fin (k + 1) → ℝ ↦
      η i * η j * (phi (maxAbs U) * (U i * U j))) (gaussianPi (k + 1)) := fun i j ↦
    (integrable_phi_mul_coord_mul k i j).const_mul _
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hi _ j, integral_const_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have e2 : ∀ U : Fin (k + 1) → ℝ, phi (maxAbs U) * (U i * U i) = phi (maxAbs U) * U i ^ 2 :=
      fun U ↦ by ring
    simp_rw [e2]
    rw [integral_maxAbs_coord_eq i (F := fun r t ↦ phi r * t ^ 2) (by fun_prop)]
    ring
  · intro j _ hji
    rw [integral_mul_coord_mul_coord_eq_zero (Ne.symm hji) measurable_phi, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

noncomputable def hessianRadial (k : ℕ) : ℝ :=
  1 / (2 * (k + 2)) - (∫ x, maxAbs x * (maxAbs x - expectedMaxAbs (k + 2)) ^ 2
    ∂gaussianPi (k + 2)) / (2 * (k + 2)) / expectedMaxAbs (k + 2)

noncomputable def hessianTangent (k : ℕ) : ℝ :=
  -(∫ U, phi (maxAbs U) * (U 0 ^ 2 - 1) ∂gaussianPi (k + 1)) / expectedMaxAbs (k + 2)

theorem hessianRadial_pos (k : ℕ) : 0 < hessianRadial k := by
  have hm := expectedMaxAbs_pos k
  have h := integral_maxAbs_mul_sub_sq_lt k
  unfold hessianRadial
  rw [sub_pos, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem hessianTangent_pos (k : ℕ) : 0 < hessianTangent k := by
  have hm := expectedMaxAbs_pos k
  have h := integral_phi_maxAbs_mul_sq_sub_one_neg k 0
  unfold hessianTangent
  exact div_pos (by linarith) hm

theorem segmentValueDeriv2_zero (k : ℕ) (δ : ℝ) (η : Fin (k + 1) → ℝ) :
    segmentValueDeriv2 (expectedMaxAbs (k + 2)) δ η 0 =
      -(hessianRadial k * δ ^ 2) - hessianTangent k * ∑ j, η j ^ 2 := by
  have hm := expectedMaxAbs_pos k
  set m := expectedMaxAbs (k + 2)
  set B := ∑ j, η j ^ 2
  have hB : 0 ≤ B := sum_sq_nonneg _
  unfold segmentValueDeriv2
  simp_rw [segmentTermDeriv2_zero hm.ne']
  set A : (Fin (k + 1) → ℝ) → ℝ := fun U ↦ ∑ j, η j * U j
  have hAm : Measurable A := by fun_prop
  have hS : ∀ U : Fin (k + 1) → ℝ, 0 ≤ ∑ i, U i ^ 2 := fun U ↦
    sum_sq_nonneg _
  have hAb : ∀ U, |A U| ≤ (1 + B) * (1 + ∑ i, U i ^ 2) := fun U ↦ by
    have := abs_sum_mul_le η U
    nlinarith [hS U]
  have i1 := integrable_normalTail_maxAbs (k + 1)
  have i0 := integrable_phi_maxAbs (k + 1)
  have i2 : Integrable (fun U : Fin (k + 1) → ℝ ↦ phi (maxAbs U) * (maxAbs U - m) ^ 2)
      (gaussianPi (k + 1)) :=
    integrable_of_abs_le (Measurable.aestronglyMeasurable (by fun_prop)) (2 * (1 + m ^ 2)) 2
      fun U ↦ by
      rw [abs_mul, abs_of_nonneg (phi_nonneg _), abs_of_nonneg (sq_nonneg _)]
      have h1 := phi_le_one (maxAbs U)
      have h2 := sub_sq_le (maxAbs U) m
      have h3 := maxAbs_sq_le U
      have h4 : (1 + maxAbs U ^ 2) ≤ (1 + ∑ i, U i ^ 2) ^ 2 := by nlinarith [hS U]
      nlinarith [phi_nonneg (maxAbs U), sq_nonneg (maxAbs U - m), sq_nonneg m]
  have i3j : ∀ j : Fin (k + 1), Integrable (fun U : Fin (k + 1) → ℝ ↦
      phi (maxAbs U) * (m - maxAbs U) * U j) (gaussianPi (k + 1)) := fun j ↦
    integrable_of_abs_le (Measurable.aestronglyMeasurable (by fun_prop)) (1 + m) 2 fun U ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (phi_nonneg _)]
      have h1 := phi_le_one (maxAbs U)
      have h2 := abs_coord_le U j
      have h3 := maxAbs_le_one_add_sum U
      have h4 : |m - maxAbs U| ≤ (1 + m) * (1 + ∑ i, U i ^ 2) := by
        rw [abs_le]; constructor <;> nlinarith [maxAbs_nonneg U, hS U]
      have h5 : phi (maxAbs U) * |m - maxAbs U| ≤ |m - maxAbs U| :=
        mul_le_of_le_one_left (abs_nonneg _) h1
      calc phi (maxAbs U) * |m - maxAbs U| * |U j| ≤ |m - maxAbs U| * |U j| :=
            mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
        _ ≤ (1 + m) * (1 + ∑ i, U i ^ 2) * (1 * (1 + ∑ i, U i ^ 2)) :=
            mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
        _ = (1 + m) * (1 + ∑ i, U i ^ 2) ^ 2 := by ring
  have i3 : Integrable (fun U : Fin (k + 1) → ℝ ↦ phi (maxAbs U) * (m - maxAbs U) * A U)
      (gaussianPi (k + 1)) := by
    have e : (fun U : Fin (k + 1) → ℝ ↦ phi (maxAbs U) * (m - maxAbs U) * A U) =
        fun U ↦ ∑ j, η j * (phi (maxAbs U) * (m - maxAbs U) * U j) := by
      funext U
      simp only [A, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]
    exact integrable_finsetSum _ fun j _ ↦ (i3j j).const_mul _
  have i4 : Integrable (fun U : Fin (k + 1) → ℝ ↦ phi (maxAbs U) * A U ^ 2)
      (gaussianPi (k + 1)) :=
    integrable_of_abs_le (Measurable.aestronglyMeasurable (by fun_prop)) ((1 + B) ^ 2) 2
      fun U ↦ by
      rw [abs_mul, abs_of_nonneg (phi_nonneg _), abs_of_nonneg (sq_nonneg _), ← mul_pow]
      have h1 := phi_le_one (maxAbs U)
      have h2 : A U ^ 2 ≤ ((1 + B) * (1 + ∑ i, U i ^ 2)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hAb U) 2
      nlinarith [phi_nonneg (maxAbs U), sq_nonneg (A U)]
  have hT3 : ∫ U, phi (maxAbs U) * (m - maxAbs U) * A U ∂gaussianPi (k + 1) = 0 := by
    have e : ∀ U : Fin (k + 1) → ℝ, phi (maxAbs U) * (m - maxAbs U) * A U =
        ∑ j, η j * (phi (maxAbs U) * (m - maxAbs U) * U j) := fun U ↦ by
      simp only [A, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun j _ ↦ (i3j j).const_mul _]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul,
      integral_mul_coord_eq_zero j (F := fun r ↦ phi r * (m - r)) (by fun_prop), mul_zero]
  have hT4 : ∫ U, phi (maxAbs U) * A U ^ 2 ∂gaussianPi (k + 1) =
      B * ((∫ U, phi (maxAbs U) * (U 0 ^ 2 - 1) ∂gaussianPi (k + 1)) + m / (2 * (k + 2))) := by
    rw [integral_phi_mul_sum_sq]
    have i5 : Integrable (fun U : Fin (k + 1) → ℝ ↦ phi (maxAbs U) * (U 0 ^ 2 - 1))
        (gaussianPi (k + 1)) :=
      ((integrable_phi_mul_coord_mul k 0 0).sub i0).congr (ae_of_all _ fun U ↦ by
        simp only [Pi.sub_apply]; ring)
    have e : ∀ U : Fin (k + 1) → ℝ, phi (maxAbs U) * U 0 ^ 2 =
        phi (maxAbs U) * (U 0 ^ 2 - 1) + phi (maxAbs U) := fun U ↦ by ring
    simp_rw [e]
    rw [integral_add i5 i0, integral_phi_maxAbs]
  have hT2 : ∫ U, phi (maxAbs U) * (maxAbs U - m) ^ 2 ∂gaussianPi (k + 1) =
      (∫ x, maxAbs x * (maxAbs x - m) ^ 2 ∂gaussianPi (k + 2)) / (2 * (k + 2)) :=
    integral_phi_maxAbs_mul_sub_sq k
  have hT1 := integral_normalTail_maxAbs k
  have e : ∀ U : Fin (k + 1) → ℝ, -normalTail (maxAbs U) * (δ ^ 2 + B) +
      phi (maxAbs U) / m * ((m - maxAbs U) * δ - A U) ^ 2 =
      -(δ ^ 2 + B) * normalTail (maxAbs U) +
        δ ^ 2 / m * (phi (maxAbs U) * (maxAbs U - m) ^ 2) -
        2 * δ / m * (phi (maxAbs U) * (m - maxAbs U) * A U) +
        1 / m * (phi (maxAbs U) * A U ^ 2) := fun U ↦ by
    field_simp
    ring
  rw [integral_congr_ae (ae_of_all _ e)]
  have j1 : Integrable (fun U : Fin (k + 1) → ℝ ↦ -(δ ^ 2 + B) * normalTail (maxAbs U))
      (gaussianPi (k + 1)) := i1.const_mul _
  have j2 : Integrable (fun U : Fin (k + 1) → ℝ ↦
      δ ^ 2 / m * (phi (maxAbs U) * (maxAbs U - m) ^ 2)) (gaussianPi (k + 1)) := i2.const_mul _
  have j3 : Integrable (fun U : Fin (k + 1) → ℝ ↦
      2 * δ / m * (phi (maxAbs U) * (m - maxAbs U) * A U)) (gaussianPi (k + 1)) := i3.const_mul _
  have j4 : Integrable (fun U : Fin (k + 1) → ℝ ↦ 1 / m * (phi (maxAbs U) * A U ^ 2))
      (gaussianPi (k + 1)) := i4.const_mul _
  have j12 : Integrable (fun U : Fin (k + 1) → ℝ ↦ -(δ ^ 2 + B) * normalTail (maxAbs U) +
      δ ^ 2 / m * (phi (maxAbs U) * (maxAbs U - m) ^ 2)) (gaussianPi (k + 1)) := j1.add j2
  have j123 : Integrable (fun U : Fin (k + 1) → ℝ ↦ -(δ ^ 2 + B) * normalTail (maxAbs U) +
      δ ^ 2 / m * (phi (maxAbs U) * (maxAbs U - m) ^ 2) -
      2 * δ / m * (phi (maxAbs U) * (m - maxAbs U) * A U)) (gaussianPi (k + 1)) := j12.sub j3
  rw [integral_add j123 j4, integral_sub j12 j3, integral_add j1 j2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, hT1, hT2, hT3, hT4]
  have hmd : expectedMaxAbs (k + 2) = m := rfl
  unfold hessianRadial hessianTangent
  rw [hmd]
  field_simp
  ring

end B0071
