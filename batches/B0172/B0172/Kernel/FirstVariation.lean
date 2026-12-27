module

public import B0172.Propeller.Perturbation
public import B0172.Kernel.Comparison

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n k : ℕ}

local notation "γ" => stdGaussian (EuclideanSpace ℝ (Fin n))

noncomputable def kernelMoment (B : Matrix (Fin k) (Fin k) ℝ)
    (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) (m : Fin k) : EuclideanSpace ℝ (Fin n) :=
  ∑ l, B m l • moment (A l)

theorem kernelValue_eq_sum_norm_sq {B X : Matrix (Fin k) (Fin k) ℝ}
    (hX : ∀ i j, B i j = ∑ c, X c i * X c j) (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) :
    kernelValue B A = ∑ c, ‖∑ l, X c l • moment (A l)‖ ^ 2 := by
  simp_rw [norm_sum_smul_sq]
  rw [sum_sum_mul_eq_of_eq_sum_mul hX (fun i j ↦ ⟪moment (A i), moment (A j)⟫)]
  rfl

theorem kernelMoment_eq {B X : Matrix (Fin k) (Fin k) ℝ}
    (hX : ∀ i j, B i j = ∑ c, X c i * X c j) (A : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (m : Fin k) : kernelMoment B A m = ∑ c, X c m • ∑ l, X c l • moment (A l) := by
  simp_rw [kernelMoment, hX, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem inner_kernelMoment_sub {B X : Matrix (Fin k) (Fin k) ℝ}
    (hX : ∀ i j, B i j = ∑ c, X c i * X c j) (A : Fin k → Set (EuclideanSpace ℝ (Fin n)))
    (i j : Fin k) (s : EuclideanSpace ℝ (Fin n)) :
    ⟪kernelMoment B A j - kernelMoment B A i, s⟫ =
      ∑ c, (X c j - X c i) * ⟪∑ l, X c l • moment (A l), s⟫ := by
  rw [kernelMoment_eq hX, kernelMoment_eq hX, ← Finset.sum_sub_distrib, sum_inner]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← sub_smul, real_inner_smul_left]

theorem kernelValue_update_ge {B X : Matrix (Fin k) (Fin k) ℝ}
    (hX : ∀ i j, B i j = ∑ c, X c i * X c j) {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) {i j : Fin k} (hij : i ≠ j) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : MeasurableSet S) (hSi : S ⊆ A i) :
    kernelValue B A + 2 * ⟪kernelMoment B A j - kernelMoment B A i, moment S⟫ ≤
      kernelValue B (Function.update (Function.update A i (A i \ S)) j (A j ∪ S)) := by
  set A' := Function.update (Function.update A i (A i \ S)) j (A j ∪ S)
  have hdiff : moment (A i \ S) = moment (A i) - moment S :=
    eq_sub_of_add_eq (moment_diff_add hS (hA.1 i) hSi)
  have hunion := moment_union_eq_add hA hij hS hSi
  have hm : ∀ l, moment (A' l) = moment (A l) +
      ((if l = j then moment S else 0) - (if l = i then moment S else 0)) := by
    intro l
    by_cases hlj : l = j
    · subst hlj
      simp only [A', Function.update_apply, ite_true, ite_eq_right (Ne.symm hij), hunion, sub_zero]
    · by_cases hli : l = i
      · subst hli
        simp only [A', Function.update_apply, ite_eq_right hlj, ite_true, hdiff, zero_sub]
        abel
      · simp only [A', Function.update_apply, ite_eq_right hlj, ite_eq_right hli, sub_self,
          add_zero]
  have hU : ∀ c, ∑ l, X c l • moment (A' l) =
      ∑ l, X c l • moment (A l) + (X c j - X c i) • moment S := by
    intro c
    simp_rw [hm, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_ite,
      smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_smul]
  rw [kernelValue_eq_sum_norm_sq hX, kernelValue_eq_sum_norm_sq hX, inner_kernelMoment_sub hX,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [hU, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg (sq_nonneg (X c j - X c i)) (sq_nonneg ‖moment S‖)]

theorem ae_inner_kernelMoment_le_of_maximal {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.PosSemidef)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      kernelValue B A' ≤ kernelValue B A) (i j : Fin k) :
    ∀ᵐ x ∂γ, x ∈ A i → ⟪kernelMoment B A j, x⟫ ≤ ⟪kernelMoment B A i, x⟫ := by
  obtain ⟨X, hX⟩ := exists_eq_sum_mul_of_posSemidef hB
  by_cases hij : i = j
  · subst hij
    exact ae_of_all _ fun x _ ↦ le_rfl
  have hS : MeasurableSet (A i ∩ {x | 0 < ⟪kernelMoment B A j - kernelMoment B A i, x⟫}) :=
    (hA.1 i).inter (measurableSet_lt measurable_const (by fun_prop))
  have h0 : γ (A i ∩ {x | 0 < ⟪kernelMoment B A j - kernelMoment B A i, x⟫}) = 0 := by
    by_contra hne
    have hpos := setIntegral_inner_pos hS (fun x hx ↦ hx.2) hne
    have h := (kernelValue_update_ge hX hA hij hS inter_subset_left).trans
      (hmax _ (isPartition_update hA (j := j) hS inter_subset_left))
    linarith
  rw [measure_eq_zero_iff_ae_notMem] at h0
  filter_upwards [h0] with x hx hxA
  have h1 : ¬0 < ⟪kernelMoment B A j - kernelMoment B A i, x⟫ := fun h ↦ hx ⟨hxA, h⟩
  rw [inner_sub_left] at h1
  linarith

end B0172
