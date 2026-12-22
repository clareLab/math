module

public import B0049.Median.IntrinsicVolume

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Median

variable {k : ℕ} {w : Fin k → ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem medianValue_le_sum (hw : ∀ i, 0 ≤ w i) (x : Fin k → E) (z : E) :
    medianValue w x ≤ ∑ i, w i * ‖x i - z‖ :=
  ciInf_le ⟨0, forall_mem_range.2 fun _ ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (norm_nonneg _)⟩ z

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem le_medianValue (x : Fin k → E) {c : ℝ} (h : ∀ z, c ≤ ∑ i, w i * ‖x i - z‖) :
    c ≤ medianValue w x :=
  le_ciInf h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem medianValue_nonneg (hw : ∀ i, 0 ≤ w i) (x : Fin k → E) : 0 ≤ medianValue w x :=
  le_medianValue x fun _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (norm_nonneg _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem medianValue_add_const (hw : ∀ i, 0 ≤ w i) (x : Fin k → E) (c : E) :
    medianValue w (fun i ↦ x i + c) = medianValue w x := by
  apply le_antisymm
  · refine le_medianValue x fun z ↦ ?_
    refine (medianValue_le_sum hw _ (z + c)).trans (le_of_eq ?_)
    congr 1
    ext i
    rw [add_sub_add_right_eq_sub]
  · refine le_medianValue _ fun z ↦ ?_
    refine (medianValue_le_sum hw x (z - c)).trans (le_of_eq ?_)
    congr 1
    ext i
    rw [sub_sub_eq_add_sub]

omit [FiniteDimensional ℝ E] in
theorem medianValue_smul (hw : ∀ i, 0 ≤ w i) (x : Fin k → E) {t : ℝ} (ht : 0 < t) :
    medianValue w (fun i ↦ t • x i) = t * medianValue w x := by
  have e : ∀ z : E, ∑ i, w i * ‖t • x i - t • z‖ = t * ∑ i, w i * ‖x i - z‖ := by
    intro z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
    ring
  apply le_antisymm
  · have h : medianValue w (fun i ↦ t • x i) / t ≤ medianValue w x := by
      refine le_medianValue x fun z ↦ ?_
      rw [div_le_iff₀ ht, mul_comm, ← e]
      exact medianValue_le_sum hw _ (t • z)
    rwa [div_le_iff₀ ht, mul_comm] at h
  · refine le_medianValue _ fun z ↦ ?_
    have h := medianValue_le_sum hw x (t⁻¹ • z)
    have h2 := e (t⁻¹ • z)
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at h2
    rw [h2]
    exact mul_le_mul_of_nonneg_left h ht.le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem medianValue_le_add (hw : ∀ i, 0 ≤ w i) (x y : Fin k → E) :
    medianValue w x ≤ medianValue w y + ∑ i, w i * ‖x i - y i‖ := by
  have h : medianValue w x - ∑ i, w i * ‖x i - y i‖ ≤ medianValue w y := by
    refine le_medianValue y fun z ↦ ?_
    have h1 := medianValue_le_sum hw x z
    have h2 : ∑ i, w i * ‖x i - z‖ ≤ ∑ i, w i * ‖y i - z‖ + ∑ i, w i * ‖x i - y i‖ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := norm_sub_le_norm_sub_add_norm_sub (x i) (y i) z
      nlinarith [hw i, norm_sub_rev (x i) (y i)]
    linarith
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem continuous_medianValue (hw : ∀ i, 0 ≤ w i) :
    Continuous (fun x : Fin k → E ↦ medianValue w x) := by
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ ↦ hw i
  refine (LipschitzWith.of_dist_le_mul (K := ⟨∑ i, w i, hW⟩) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, abs_sub_le_iff]
  show medianValue w x - medianValue w y ≤ (∑ i, w i) * dist x y ∧
    medianValue w y - medianValue w x ≤ (∑ i, w i) * dist x y
  have hs : ∀ x y : Fin k → E, ∑ i, w i * ‖x i - y i‖ ≤ (∑ i, w i) * dist x y := by
    intro x y
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
    rw [← dist_eq_norm]
    exact dist_le_pi_dist x y i
  constructor
  · linarith [medianValue_le_add hw x y, hs x y]
  · have h := hs y x
    rw [dist_comm] at h
    linarith [medianValue_le_add hw y x]

omit [FiniteDimensional ℝ E] in
theorem inner_sum_le_medianValue (x : Fin k → E) {f : Fin k → E}
    (hf : ∑ i, f i = 0) (hfw : ∀ i, ‖f i‖ ≤ w i) : ∑ i, ⟪f i, x i⟫ ≤ medianValue w x := by
  refine le_medianValue x fun z ↦ ?_
  have e : ∑ i, ⟪f i, x i⟫ = ∑ i, ⟪f i, x i - z⟫ := by
    simp only [inner_sub_right, Finset.sum_sub_distrib, ← sum_inner, hf, inner_zero_left,
      sub_zero]
  rw [e]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hfw i) (norm_nonneg _))

theorem exists_medianValue_eq (hw : ∀ i, 0 ≤ w i) (x : Fin k → E) :
    ∃ z, ∑ i, w i * ‖x i - z‖ = medianValue w x := by
  have hfc : Continuous fun z : E ↦ ∑ i, w i * ‖x i - z‖ := by fun_prop
  rcases (Finset.sum_nonneg (fun i _ ↦ hw i) : 0 ≤ ∑ i, w i).eq_or_lt with hW | hW
  · have hw0 : ∀ i, w i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hw i).1 hW.symm i (Finset.mem_univ i)
    refine ⟨0, le_antisymm ?_ (medianValue_le_sum hw x 0)⟩
    simp only [hw0, zero_mul, Finset.sum_const_zero]
    exact medianValue_nonneg hw x
  · have h1 : ∀ z : E, (∑ i, w i) * ‖z‖ + -∑ i, w i * ‖x i‖ ≤ ∑ i, w i * ‖x i - z‖ := by
      intro z
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := norm_sub_norm_le z (x i)
      rw [norm_sub_rev] at this
      nlinarith [hw i]
    have htend : Tendsto (fun z : E ↦ ∑ i, w i * ‖x i - z‖) (cocompact E) atTop :=
      tendsto_atTop_mono h1 (tendsto_atTop_add_const_right _ _
        (tendsto_norm_cocompact_atTop.const_mul_atTop hW))
    obtain ⟨z, hz⟩ := hfc.exists_forall_le htend
    exact ⟨z, le_antisymm (le_medianValue x fun z' ↦ hz z') (medianValue_le_sum hw x z)⟩

omit [FiniteDimensional ℝ E] in
theorem norm_sub_smul_le {v e : E} (hv : v ≠ 0) (he : ‖e‖ = 1) {t : ℝ} :
    ‖v - t • e‖ ≤ ‖v‖ - t * ⟪e, v⟫ / ‖v‖ + t ^ 2 / (2 * ‖v‖) := by
  have hN : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hR2 : ‖v - t • e‖ ^ 2 = ‖v‖ ^ 2 - 2 * t * ⟪e, v⟫ + t ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, real_inner_smul_right, he, Real.norm_eq_abs, mul_one,
      sq_abs, real_inner_comm]
    ring
  have hexpr : ‖v‖ - t * ⟪e, v⟫ / ‖v‖ + t ^ 2 / (2 * ‖v‖) =
      (‖v‖ ^ 2 + ‖v - t • e‖ ^ 2) / (2 * ‖v‖) := by
    rw [hR2]
    field_simp
    ring
  rw [hexpr, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖v - t • e‖ - ‖v‖)]

theorem exists_dual_vectors (hw : ∀ i, 0 ≤ w i) (x : Fin k → E) :
    ∃ f : Fin k → E, ∑ i, f i = 0 ∧ (∀ i, ‖f i‖ ≤ w i) ∧ ∑ i, ⟪f i, x i⟫ = medianValue w x := by
  classical
  obtain ⟨z, hz⟩ := exists_medianValue_eq hw x
  have hmin : ∀ z', ∑ i, w i * ‖x i - z‖ ≤ ∑ i, w i * ‖x i - z'‖ := fun z' ↦
    hz ▸ medianValue_le_sum hw x z'
  set W0 := ∑ i with x i - z = 0, w i with hW0
  set F := ∑ i with x i - z ≠ 0, (w i / ‖x i - z‖) • (x i - z) with hFdef
  have hW00 : 0 ≤ W0 := Finset.sum_nonneg fun i _ ↦ hw i
  have hF : ‖F‖ ≤ W0 := by
    rcases eq_or_ne F 0 with h0 | h0
    · rw [h0, norm_zero]
      exact hW00
    have hFn : 0 < ‖F‖ := norm_pos_iff.2 h0
    set e := ‖F‖⁻¹ • F with hedef
    have he : ‖e‖ = 1 := by
      rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hFn.ne']
    have heF : ⟪e, F⟫ = ‖F‖ := by
      rw [hedef, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
        inv_mul_cancel₀ hFn.ne', one_mul]
    set C := ∑ i with x i - z ≠ 0, w i / (2 * ‖x i - z‖)
    have hbound : ∀ t : ℝ, 0 < t → ⟪e, F⟫ ≤ W0 + t * C := by
      intro t ht
      have h1 := hmin (z + t • e)
      have e1 : ∀ i, x i - (z + t • e) = (x i - z) - t • e := fun i ↦ by abel
      simp only [e1] at h1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x i - z = 0),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x i - z = 0)
          (fun i ↦ w i * ‖x i - z - t • e‖)] at h1
      have hA : ∑ i with x i - z = 0, w i * ‖x i - z‖ = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2, norm_zero, mul_zero]
      have hB : ∑ i with x i - z = 0, w i * ‖x i - z - t • e‖ = t * W0 := by
        rw [hW0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.1 hi).2, zero_sub, norm_neg, norm_smul, he,
          Real.norm_of_nonneg ht.le]
        ring
      have hC : ∑ i with x i - z ≠ 0, w i * ‖x i - z - t • e‖ ≤
          ∑ i with x i - z ≠ 0, w i * ‖x i - z‖ - t * ⟪e, F⟫ + t ^ 2 * C := by
        have hinner : ⟪e, F⟫ = ∑ i with x i - z ≠ 0, w i / ‖x i - z‖ * ⟪e, x i - z⟫ := by
          rw [hFdef, inner_sum]
          exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_right _ _ _
        rw [hinner, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hv := (Finset.mem_filter.1 hi).2
        have hN : 0 < ‖x i - z‖ := norm_pos_iff.2 hv
        have h2 := norm_sub_smul_le hv he (t := t)
        have h3 := mul_le_mul_of_nonneg_left h2 (hw i)
        have e2 : w i * (‖x i - z‖ - t * ⟪e, x i - z⟫ / ‖x i - z‖ + t ^ 2 / (2 * ‖x i - z‖)) =
            w i * ‖x i - z‖ - t * (w i / ‖x i - z‖ * ⟪e, x i - z⟫) +
              t ^ 2 * (w i / (2 * ‖x i - z‖)) := by
          field_simp
        linarith
      rw [hA, hB] at h1
      have h4 : t * ⟪e, F⟫ ≤ t * W0 + t ^ 2 * C := by linarith
      have h5 : t * ⟪e, F⟫ ≤ t * (W0 + t * C) := by linarith
      exact le_of_mul_le_mul_left h5 ht
    rw [← heF]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun i hi ↦
      div_nonneg (hw i) (by positivity)
    rcases hC0.eq_or_lt with hC | hC
    · have := hbound 1 one_pos
      rw [← hC] at this
      linarith
    · have := hbound (ε / C) (div_pos hε hC)
      rw [div_mul_cancel₀ _ hC.ne'] at this
      exact this
  set f : Fin k → E := fun i ↦ if x i - z = 0 then
    (if W0 = 0 then 0 else -(w i / W0) • F) else (w i / ‖x i - z‖) • (x i - z) with hfdef
  have hsumf : ∑ i, f i = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x i - z = 0)]
    have h2 : ∑ i with x i - z ≠ 0, f i = F :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp only [hfdef, (Finset.mem_filter.1 hi).2, ↓reduceIte]
    rw [h2]
    by_cases hW : W0 = 0
    · have hF0 : F = 0 := norm_eq_zero.1 (le_antisymm (hW ▸ hF) (norm_nonneg _))
      rw [hF0, add_zero]
      exact Finset.sum_eq_zero fun i hi ↦ by
        simp only [hfdef, (Finset.mem_filter.1 hi).2, hW, ↓reduceIte]
    · have h1 : ∑ i with x i - z = 0, f i = -F := by
        calc ∑ i with x i - z = 0, f i = ∑ i with x i - z = 0, (-(w i / W0)) • F :=
              Finset.sum_congr rfl fun i hi ↦ by
                simp only [hfdef, (Finset.mem_filter.1 hi).2, hW, ↓reduceIte]
          _ = (∑ i with x i - z = 0, -(w i / W0)) • F := Finset.sum_smul.symm
          _ = -F := by
            rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← hW0, div_self hW, neg_smul,
              one_smul]
      rw [h1, neg_add_cancel]
  refine ⟨f, hsumf, fun i ↦ ?_, ?_⟩
  · by_cases hv : x i - z = 0
    · simp only [hfdef, hv, ↓reduceIte]
      split_ifs with hW
      · simp [hw i]
      · rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg (hw i) hW00)]
        calc w i / W0 * ‖F‖ ≤ w i / W0 * W0 :=
              mul_le_mul_of_nonneg_left hF (div_nonneg (hw i) hW00)
          _ = w i := div_mul_cancel₀ _ hW
    · simp only [hfdef, hv, ↓reduceIte]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hw i) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
  · have e1 : ∑ i, ⟪f i, x i⟫ = ∑ i, ⟪f i, x i - z⟫ := by
      simp only [inner_sub_right, Finset.sum_sub_distrib, ← sum_inner, hsumf, inner_zero_left,
        sub_zero]
    rw [e1, ← hz, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x i - z = 0),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x i - z = 0)
        (fun i ↦ w i * ‖x i - z‖)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.1 hi).2, inner_zero_right, norm_zero, mul_zero]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hv := (Finset.mem_filter.1 hi).2
      simp only [hfdef, hv, ↓reduceIte]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.2 hv]

end Median

end B0049
