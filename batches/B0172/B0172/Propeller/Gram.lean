module

public import B0172.Propeller.Structure
public import B0172.Gaussian.Density

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n k : ℕ}

theorem exists_separating_point {z : Fin k → EuclideanSpace ℝ (Fin n)} (hsum : ∑ m, z m = 0)
    {i j : Fin k} (h0 : ⟪z i, z j⟫ = 0) (hneg : ∀ m, m ≠ i → ⟪z m, z i⟫ ≤ 0)
    (hi : z i ≠ 0) (hj : z j ≠ 0) :
    ∃ (y : EuclideanSpace ℝ (Fin n)) (l : Fin k), l ≠ i ∧ l ≠ j ∧
      (∀ m, m ≠ i → ⟪z m, y⟫ < ⟪z i, y⟫) ∧ ⟪z i + z j, y⟫ < ⟪z l, y⟫ := by
  have hc : 0 < ‖z i‖ ^ 2 := pow_pos (norm_pos_iff.2 hi) 2
  have hd : 0 < ‖z j‖ ^ 2 := pow_pos (norm_pos_iff.2 hj) 2
  have hLne : (Finset.univ.filter fun m ↦ ⟪z m, z j⟫ < 0).Nonempty := by
    by_contra hL
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hL
    have hsum' : ∑ m, ⟪z m, z j⟫ = 0 := by rw [← sum_inner, hsum, inner_zero_left]
    have hle : ⟪z j, z j⟫ ≤ ∑ m, ⟪z m, z j⟫ :=
      Finset.single_le_sum (f := fun m ↦ ⟪z m, z j⟫)
        (fun m _ ↦ not_lt.1 (hL (Finset.mem_univ m))) (Finset.mem_univ j)
    rw [real_inner_self_eq_norm_sq] at hle
    linarith
  obtain ⟨l, hlL, hmin⟩ := Finset.exists_min_image _
    (fun m ↦ (‖z i‖ ^ 2 - ⟪z m, z i⟫) / -⟪z m, z j⟫) hLne
  have hbl : ⟪z l, z j⟫ < 0 := (Finset.mem_filter.1 hlL).2
  have hli : l ≠ i := by
    rintro rfl
    rw [h0] at hbl
    exact lt_irrefl 0 hbl
  have hlj : l ≠ j := by
    rintro rfl
    rw [real_inner_self_eq_norm_sq] at hbl
    linarith
  have hal : ⟪z l, z i⟫ ≤ 0 := hneg l hli
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (‖z i‖ ^ 2 - ⟪z l, z i⟫) / -⟪z l, z j⟫ := ⟨_, rfl⟩
  beta_reduce at hmin
  rw [← hs] at hmin
  have hsmul : s * -⟪z l, z j⟫ = ‖z i‖ ^ 2 - ⟪z l, z i⟫ := by
    rw [hs]
    exact div_mul_cancel₀ _ (neg_pos.2 hbl).ne'
  have hspos : 0 < s := by
    rw [hs]
    exact div_pos (by linarith) (neg_pos.2 hbl)
  have hden : 0 < 2 * (‖z j‖ ^ 2 - ⟪z l, z j⟫) := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = s * ‖z j‖ ^ 2 / (2 * (‖z j‖ ^ 2 - ⟪z l, z j⟫)) := ⟨_, rfl⟩
  have htmul : t * (2 * (‖z j‖ ^ 2 - ⟪z l, z j⟫)) = s * ‖z j‖ ^ 2 := by
    rw [ht]
    exact div_mul_cancel₀ _ hden.ne'
  have htlt : t < s := by
    by_contra h
    push Not at h
    have h1 := mul_le_mul_of_nonneg_right h hden.le
    nlinarith [mul_pos hspos (show 0 < ‖z j‖ ^ 2 - 2 * ⟪z l, z j⟫ by linarith)]
  have htpos : 0 < t := by
    rw [ht]
    exact div_pos (mul_pos hspos hd) hden
  have hzi : ⟪z i, z i - (s - t) • z j⟫ = ‖z i‖ ^ 2 := by
    rw [inner_sub_right, real_inner_smul_right, h0, real_inner_self_eq_norm_sq]
    ring
  refine ⟨z i - (s - t) • z j, l, hli, hlj, fun m hm ↦ ?_, ?_⟩
  · rw [hzi, inner_sub_right, real_inner_smul_right]
    have ham : ⟪z m, z i⟫ ≤ 0 := hneg m hm
    by_cases hbm : ⟪z m, z j⟫ < 0
    · have h1 : s ≤ (‖z i‖ ^ 2 - ⟪z m, z i⟫) / -⟪z m, z j⟫ :=
        hmin m (Finset.mem_filter.2 ⟨Finset.mem_univ m, hbm⟩)
      rw [le_div_iff₀ (neg_pos.2 hbm)] at h1
      nlinarith [mul_pos htpos (neg_pos.2 hbm)]
    · push Not at hbm
      nlinarith [mul_nonneg (show 0 ≤ s - t by linarith) hbm]
  · have hji : ⟪z j, z i⟫ = 0 := by rw [real_inner_comm]; exact h0
    simp only [inner_add_left, inner_sub_right, real_inner_smul_right]
    rw [h0, hji, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith [mul_pos hspos hd]

theorem inner_moment_neg_of_maximal {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      ∑ m, ‖moment (A' m)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2)
    (hF : 0 < ∑ m, ‖moment (A m)‖ ^ 2) {i j : Fin k} (hij : i ≠ j)
    (hi : stdGaussian (EuclideanSpace ℝ (Fin n)) (A i) ≠ 0)
    (hj : stdGaussian (EuclideanSpace ℝ (Fin n)) (A j) ≠ 0) :
    ⟪moment (A i), moment (A j)⟫ < 0 := by
  refine lt_of_le_of_ne (inner_moment_nonpos_of_maximal hA hmax hij) fun h0 ↦ ?_
  obtain ⟨y, l, hli, hlj, hy1, hy2⟩ := exists_separating_point (sum_moment hA) h0
    (fun m hm ↦ inner_moment_nonpos_of_maximal hA hmax hm)
    (moment_ne_zero_of_maximal hA hmax hF hi) (moment_ne_zero_of_maximal hA hmax hF hj)
  obtain ⟨A', hA'_def⟩ : ∃ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)),
      A' = Function.update (Function.update A j (A j \ A j)) i (A i ∪ A j) := ⟨_, rfl⟩
  have hA' : IsPartition A' := by
    rw [hA'_def]
    exact isPartition_update hA (i := j) (j := i) (hA.1 j) subset_rfl
  have hF' : ∑ m, ‖moment (A' m)‖ ^ 2 = ∑ m, ‖moment (A m)‖ ^ 2 := by
    rw [hA'_def, sum_norm_sq_update hA (Ne.symm hij) (hA.1 j) subset_rfl, inner_sub_left,
      real_inner_self_eq_norm_sq, h0]
    ring
  have hmax' : ∀ A'' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A'' →
      ∑ m, ‖moment (A'' m)‖ ^ 2 ≤ ∑ m, ‖moment (A' m)‖ ^ 2 :=
    fun A'' h ↦ (hmax A'' h).trans_eq hF'.symm
  have hAi' : A' i = A i ∪ A j := by rw [hA'_def, Function.update_self]
  have hAl' : A' l = A l := by
    rw [hA'_def, Function.update_of_ne hli, Function.update_of_ne hlj]
  have hmi' : moment (A' i) = moment (A i) + moment (A j) := by
    rw [hAi']
    exact moment_union_eq_add hA (Ne.symm hij) (hA.1 j) subset_rfl
  have hUo : IsOpen ((⋂ m : {m : Fin k // m ≠ i}, {x : EuclideanSpace ℝ (Fin n) |
      ⟪moment (A m), x⟫ < ⟪moment (A i), x⟫}) ∩
      {x | ⟪moment (A i) + moment (A j), x⟫ < ⟪moment (A l), x⟫}) :=
    (isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (by fun_prop))
  refine stdGaussian_ne_zero_of_isOpen hUo ⟨y, mem_iInter.2 fun m ↦ hy1 m m.2, hy2⟩ ?_
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hA.2, ae_all_iff.2 fun m ↦ ae_inner_le_of_maximal hA hmax m i,
    ae_inner_le_of_maximal hA' hmax' i l] with x hx hle hle' hxU
  obtain ⟨m, hm, _⟩ := hx
  have hmi : m = i := by
    by_contra hmi
    exact absurd (hle m hm) (not_le.2 (mem_iInter.1 hxU.1 ⟨m, hmi⟩))
  rw [hmi] at hm
  have h1 := hle' (by rw [hAi']; exact Or.inl hm)
  rw [hmi', hAl'] at h1
  exact absurd h1 (not_le.2 hxU.2)

theorem eq_of_sum_smul_moment_eq_zero {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      ∑ m, ‖moment (A' m)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2)
    (hF : 0 < ∑ m, ‖moment (A m)‖ ^ 2) {a : Fin k → ℝ}
    (ha : ∑ m, a m • moment (A m) = 0) {i j : Fin k}
    (hi : stdGaussian (EuclideanSpace ℝ (Fin n)) (A i) ≠ 0)
    (hj : stdGaussian (EuclideanSpace ℝ (Fin n)) (A j) ≠ 0) : a i = a j := by
  by_cases hij : i = j
  · rw [hij]
  have hrow : ∀ p, ∑ q, ⟪moment (A p), moment (A q)⟫ = 0 := fun p ↦ by
    rw [← inner_sum, sum_moment hA, inner_zero_right]
  have hcol : ∀ q, ∑ p, ⟪moment (A p), moment (A q)⟫ = 0 := fun q ↦ by
    rw [← sum_inner, sum_moment hA, inner_zero_left]
  have s1 : ∑ p, ∑ q, a p ^ 2 * ⟪moment (A p), moment (A q)⟫ = 0 := by
    simp only [← Finset.mul_sum, hrow, mul_zero, Finset.sum_const_zero]
  have s2 : ∑ p, ∑ q, a q ^ 2 * ⟪moment (A p), moment (A q)⟫ = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hcol, mul_zero, Finset.sum_const_zero]
  have s3 : ∑ p, ∑ q, a p * (a q * ⟪moment (A p), moment (A q)⟫) = 0 := by
    have h : ⟪∑ p, a p • moment (A p), ∑ q, a q • moment (A q)⟫ = 0 := by
      rw [ha, inner_zero_left]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [real_inner_comm]
  have e : ∑ p, ∑ q, ⟪moment (A p), moment (A q)⟫ * (a p - a q) ^ 2 =
      ∑ p, ∑ q, a p ^ 2 * ⟪moment (A p), moment (A q)⟫ +
        ∑ p, ∑ q, a q ^ 2 * ⟪moment (A p), moment (A q)⟫ -
          2 * ∑ p, ∑ q, a p * (a q * ⟪moment (A p), moment (A q)⟫) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [s1, s2, s3, mul_zero, add_zero, sub_zero] at e
  have hterm : ∀ p q, ⟪moment (A p), moment (A q)⟫ * (a p - a q) ^ 2 ≤ 0 := fun p q ↦ by
    by_cases hpq : p = q
    · rw [hpq, sub_self]
      ring_nf
      exact le_rfl
    · nlinarith [inner_moment_nonpos_of_maximal hA hmax hpq, sq_nonneg (a p - a q)]
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos fun p _ ↦
    Finset.sum_nonpos fun q _ ↦ hterm p q).1 e i (Finset.mem_univ i)
  have hzero' := (Finset.sum_eq_zero_iff_of_nonpos fun q _ ↦ hterm i q).1 hzero j
    (Finset.mem_univ j)
  have hneg := inner_moment_neg_of_maximal hA hmax hF hij hi hj
  rcases mul_eq_zero.1 hzero' with h | h
  · exact absurd h hneg.ne
  · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)

end B0172
