module

public import B0172.Stability.Expansion

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace symmDiff

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

section Cells

variable {A P : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hP : MeasurableSet P)
include hA hP

theorem integral_chaosRemainder_eq_zero : ∫ x, chaosRemainder A P x ∂γ = 0 :=
  integral_sub_sub_inner_eq_zero (linearGrowth_indicator_sub hA hP)
    (integral_indicator_sub hA hP) _

theorem integral_inner_mul_chaosRemainder_eq_zero (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, ⟪v, x⟫ * chaosRemainder A P x ∂γ = 0 :=
  integral_inner_mul_sub_sub_inner_eq_zero (linearGrowth_indicator_sub hA hP)
    (integral_indicator_sub_smul hA hP) _ v

theorem abs_integral_chaosRemainder_mul_le {ρ σ : ℝ} (hρσ : |ρ| ≤ σ) (hσ : σ ≤ 1) :
    |∫ x, chaosRemainder A P x * ornsteinUhlenbeck ρ (chaosRemainder A P) x ∂γ| ≤
      (ρ / σ) ^ 2 * ∫ x, chaosRemainder A P x * ornsteinUhlenbeck σ (chaosRemainder A P) x ∂γ := by
  have hr := linearGrowth_chaosRemainder hA hP
  have h0 := integral_chaosRemainder_eq_zero hA hP
  have h1 := integral_inner_mul_chaosRemainder_eq_zero hA hP
  rcases le_or_gt 0 ρ with hρ | hρ
  · have hρσ' : ρ ≤ σ := (le_abs_self ρ).trans hρσ
    rw [abs_of_nonneg (integral_mul_ornsteinUhlenbeck_nonneg hr ⟨hρ, hρσ'.trans hσ⟩)]
    exact integral_mul_ornsteinUhlenbeck_le_of_le hr h0 h1 hρ hρσ' hσ
  · have hs : -ρ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by rw [← abs_of_neg hρ]; linarith⟩
    have h2 := abs_integral_mul_ornsteinUhlenbeck_neg_le hr hs
    rw [neg_neg] at h2
    have h3 := integral_mul_ornsteinUhlenbeck_le_of_le hr h0 h1 hs.1
      (show -ρ ≤ σ by rw [← abs_of_neg hρ]; exact hρσ) hσ
    rw [show (-ρ / σ) ^ 2 = (ρ / σ) ^ 2 by ring] at h3
    exact h2.trans h3

theorem integral_chaosRemainder_mul_le {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∫ x, chaosRemainder A P x * ornsteinUhlenbeck σ (chaosRemainder A P) x ∂γ ≤
      ∫ x, (A.indicator 1 x - P.indicator 1 x) *
        ornsteinUhlenbeck σ (fun y ↦ A.indicator 1 y - P.indicator 1 y) x ∂γ := by
  have he := linearGrowth_indicator_sub hA hP
  have heq : ∫ x, (A.indicator 1 x - P.indicator 1 x) *
      ornsteinUhlenbeck σ (fun y ↦ A.indicator 1 y - P.indicator 1 y) x ∂γ =
      ((γ).real A - (γ).real P) ^ 2 + σ * ‖moment A - moment P‖ ^ 2 +
        ∫ x, chaosRemainder A P x * ornsteinUhlenbeck σ (chaosRemainder A P) x ∂γ :=
    integral_mul_ornsteinUhlenbeck_eq_add he (integral_indicator_sub hA hP)
      (integral_indicator_sub_smul hA hP) ⟨by linarith [hσ.1], hσ.2⟩
  rw [heq]
  nlinarith [sq_nonneg ((γ).real A - (γ).real P), sq_nonneg ‖moment A - moment P‖, hσ.1]

omit hA hP in
theorem abs_indicator_sub_eq (x : EuclideanSpace ℝ (Fin n)) :
    |A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x - P.indicator 1 x| =
      (A ∆ P).indicator 1 x := by
  by_cases ha : x ∈ A <;> by_cases hp : x ∈ P <;>
    simp [ha, hp, Set.mem_symmDiff, indicator_of_mem, indicator_of_notMem]

theorem integral_indicator_sub_mul_le {M : Set (EuclideanSpace ℝ (Fin n))}
    (hM : MeasurableSet M) (hsub : A ∆ P ⊆ M) {σ : ℝ} (hσ : |σ| ≤ 1) :
    ∫ x, (A.indicator 1 x - P.indicator 1 x) *
        ornsteinUhlenbeck σ (fun y ↦ A.indicator 1 y - P.indicator 1 y) x ∂γ ≤
      ∫ x, (A ∆ P).indicator 1 x * ornsteinUhlenbeck σ (M.indicator 1) x ∂γ := by
  have he := linearGrowth_indicator_sub hA hP
  have hD : MeasurableSet (A ∆ P) := hA.symmDiff hP
  have hTe := linearGrowth_ornsteinUhlenbeck he hσ
  have hTM := linearGrowth_ornsteinUhlenbeck (linearGrowth_indicator hM) hσ
  refine integral_mono (he.integrable_mul hTe) ((linearGrowth_indicator hD).integrable_mul hTM)
    fun x ↦ ?_
  have h1 : |ornsteinUhlenbeck σ (fun y ↦ A.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) y -
      P.indicator 1 y) x| ≤ ornsteinUhlenbeck σ ((A ∆ P).indicator 1) x := by
    unfold ornsteinUhlenbeck
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact abs_indicator_sub_eq (A := A) (P := P) _
  have h2 : ornsteinUhlenbeck σ ((A ∆ P).indicator 1) x ≤
      ornsteinUhlenbeck σ (M.indicator 1) x :=
    ornsteinUhlenbeck_mono (linearGrowth_indicator hD) (linearGrowth_indicator hM)
      (fun y ↦ indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le_one) y) σ x
  have h3 : 0 ≤ (A ∆ P).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    by_cases hx : x ∈ A ∆ P <;> simp [hx]
  calc (A.indicator 1 x - P.indicator 1 x) *
        ornsteinUhlenbeck σ (fun y ↦ A.indicator 1 y - P.indicator 1 y) x ≤
      |(A.indicator 1 x - P.indicator 1 x) *
        ornsteinUhlenbeck σ (fun y ↦ A.indicator 1 y - P.indicator 1 y) x| := le_abs_self _
    _ = (A ∆ P).indicator 1 x *
        |ornsteinUhlenbeck σ (fun y ↦ A.indicator 1 y - P.indicator 1 y) x| := by
        rw [abs_mul, abs_indicator_sub_eq (A := A) (P := P)]
    _ ≤ (A ∆ P).indicator 1 x * ornsteinUhlenbeck σ (M.indicator 1) x :=
        mul_le_mul_of_nonneg_left (h1.trans h2) h3

end Cells

theorem ae_sum_indicator_symmDiff_le {A P : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (hP : IsPartition P) :
    ∀ᵐ x ∂γ, ∑ m, (A m ∆ P m).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ≤
      2 * (⋃ m, A m ∆ P m).indicator 1 x := by
  filter_upwards [hA.2, hP.2] with x ⟨a, ha, hau⟩ ⟨b, hb, hbu⟩
  by_cases hx : x ∈ ⋃ m, A m ∆ P m
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hle : ∀ m, (A m ∆ P m).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ≤
        (if m = a then 1 else 0) + (if m = b then 1 else 0) := by
      intro m
      by_cases hm : x ∈ A m ∆ P m
      · rw [indicator_of_mem hm, Pi.one_apply]
        rcases Set.mem_symmDiff.1 hm with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [ite_eq_left (hau m h1)]
          split_ifs <;> norm_num
        · rw [ite_eq_left (hbu m h1)]
          split_ifs <;> norm_num
      · rw [indicator_of_notMem hm]
        split_ifs <;> norm_num
    calc ∑ m, (A m ∆ P m).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x ≤
        ∑ m, ((if m = a then (1 : ℝ) else 0) + (if m = b then 1 else 0)) :=
          Finset.sum_le_sum fun m _ ↦ hle m
      _ = 2 * 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left
            (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
          norm_num
  · rw [indicator_of_notMem hx, mul_zero]
    refine Finset.sum_nonpos fun m _ ↦ ?_
    rw [indicator_of_notMem fun hm ↦ hx (mem_iUnion.2 ⟨m, hm⟩)]

theorem abs_noiseStabilityRemainder_le {A P : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (hP : IsPartition P) {ρ σ : ℝ} (hρσ : |ρ| ≤ σ) (hσ : σ ≤ 1)
    (hσ0 : 0 < σ) :
    |noiseStabilityRemainder ρ A P| ≤ 2 * |ρ| / σ ^ 2 *
      ∫ x, (⋃ m, A m ∆ P m).indicator 1 x *
        ornsteinUhlenbeck σ ((⋃ m, A m ∆ P m).indicator 1) x ∂γ := by
  set M := ⋃ m, A m ∆ P m with hM_def
  have hMm : MeasurableSet M := MeasurableSet.iUnion fun m ↦ (hA.1 m).symmDiff (hP.1 m)
  have hσ1 : |σ| ≤ 1 := by rw [abs_of_pos hσ0]; exact hσ
  have hTM := linearGrowth_ornsteinUhlenbeck (linearGrowth_indicator hMm) hσ1
  have hint0 : 0 ≤ ∫ x, M.indicator 1 x * ornsteinUhlenbeck σ (M.indicator 1) x ∂γ :=
    integral_mul_ornsteinUhlenbeck_nonneg (linearGrowth_indicator hMm) ⟨hσ0.le, hσ⟩
  by_cases hρ0 : ρ = 0
  · simp only [noiseStabilityRemainder, abs_zero, hρ0]
    simp
  have hρpos : 0 < |ρ| := abs_pos.2 hρ0
  simp only [noiseStabilityRemainder, ite_eq_right hρ0]
  have hcell : ∀ m, |∫ x, chaosRemainder (A m) (P m) x *
      ornsteinUhlenbeck ρ (chaosRemainder (A m) (P m)) x ∂γ| ≤
      (ρ / σ) ^ 2 * ∫ x, (A m ∆ P m).indicator 1 x * ornsteinUhlenbeck σ (M.indicator 1) x ∂γ :=
    fun m ↦ (abs_integral_chaosRemainder_mul_le (hA.1 m) (hP.1 m) hρσ hσ).trans
      (mul_le_mul_of_nonneg_left ((integral_chaosRemainder_mul_le (hA.1 m) (hP.1 m)
        ⟨hσ0.le, hσ⟩).trans (integral_indicator_sub_mul_le (hA.1 m) (hP.1 m) hMm
          (subset_iUnion (fun m ↦ A m ∆ P m) m) hσ1)) (sq_nonneg _))
  have hsum : ∑ m, ∫ x, (A m ∆ P m).indicator 1 x * ornsteinUhlenbeck σ (M.indicator 1) x ∂γ ≤
      ∫ x, 2 * M.indicator 1 x * ornsteinUhlenbeck σ (M.indicator 1) x ∂γ := by
    rw [← integral_finsetSum _ fun m _ ↦
      (linearGrowth_indicator ((hA.1 m).symmDiff (hP.1 m))).integrable_mul hTM]
    refine integral_mono_ae (integrable_finsetSum _ fun m _ ↦
      (linearGrowth_indicator ((hA.1 m).symmDiff (hP.1 m))).integrable_mul hTM)
      (((linearGrowth_indicator hMm).integrable_mul hTM).const_mul 2 |>.congr
        (ae_of_all _ fun x ↦ by simp only [mul_assoc])) ?_
    filter_upwards [ae_sum_indicator_symmDiff_le hA hP] with x hx
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hx (ornsteinUhlenbeck_nonneg (fun y ↦ by
      by_cases hy : y ∈ M <;> simp [hy]) σ x)
  rw [abs_mul, abs_inv]
  calc |ρ|⁻¹ * |∑ m, ∫ x, chaosRemainder (A m) (P m) x *
        ornsteinUhlenbeck ρ (chaosRemainder (A m) (P m)) x ∂γ| ≤
      |ρ|⁻¹ * ∑ m, (ρ / σ) ^ 2 * ∫ x, (A m ∆ P m).indicator 1 x *
        ornsteinUhlenbeck σ (M.indicator 1) x ∂γ :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun m _ ↦ hcell m)) (inv_nonneg.2 (abs_nonneg ρ))
    _ = |ρ| / σ ^ 2 * ∑ m, ∫ x, (A m ∆ P m).indicator 1 x *
        ornsteinUhlenbeck σ (M.indicator 1) x ∂γ := by
        rw [← Finset.mul_sum, ← mul_assoc]
        congr 1
        rw [div_pow, ← sq_abs ρ]
        field_simp
    _ ≤ |ρ| / σ ^ 2 * ∫ x, 2 * M.indicator 1 x * ornsteinUhlenbeck σ (M.indicator 1) x ∂γ :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * |ρ| / σ ^ 2 * ∫ x, M.indicator 1 x * ornsteinUhlenbeck σ (M.indicator 1) x ∂γ := by
        simp_rw [mul_assoc (2 : ℝ)]
        rw [integral_const_mul]
        ring

theorem abs_noiseStabilityRemainder_le_two {A P : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (hP : IsPartition P) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    |noiseStabilityRemainder ρ A P| ≤ 2 * |ρ| := by
  have h := abs_noiseStabilityRemainder_le hA hP hρ le_rfl one_pos
  have hMm : MeasurableSet (⋃ m, A m ∆ P m) :=
    MeasurableSet.iUnion fun m ↦ (hA.1 m).symmDiff (hP.1 m)
  simp only [ornsteinUhlenbeck_one, one_pow, div_one] at h
  have hle : ∫ x, (⋃ m, A m ∆ P m).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
      (⋃ m, A m ∆ P m).indicator 1 x ∂γ ≤ 1 := by
    have e : (fun x ↦ (⋃ m, A m ∆ P m).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (⋃ m, A m ∆ P m).indicator 1 x) = (⋃ m, A m ∆ P m).indicator 1 := by
      funext x
      by_cases hx : x ∈ ⋃ m, A m ∆ P m <;> simp [hx]
    rw [e, integral_indicator_one hMm]
    exact measureReal_le_one
  calc |noiseStabilityRemainder ρ A P| ≤ 2 * |ρ| * ∫ x, (⋃ m, A m ∆ P m).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ) x * (⋃ m, A m ∆ P m).indicator 1 x ∂γ := h
    _ ≤ 2 * |ρ| * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * |ρ| := mul_one _

end B0172
