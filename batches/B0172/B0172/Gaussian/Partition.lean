module

public import B0172.Gaussian.Projection
public import B0172.Statements.Main
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.Topology.Order.Lattice

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n k : ℕ}

theorem integrable_id_stdGaussian :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  IsGaussian.integrable_id

theorem inner_moment (w : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    ⟪w, moment A⟫ = ∫ x in A, ⟪w, x⟫ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [moment]
  exact (integral_inner integrable_id_stdGaussian.integrableOn w).symm

theorem sum_indicator_eq_one {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), ∑ i, (A i).indicator (fun _ ↦ (1 : ℝ)) x = 1 := by
  filter_upwards [hA.2] with x hx
  obtain ⟨i, hi, huniq⟩ := hx
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    have : x ∉ A j := fun h ↦ hj (huniq j h)
    simp [this]
  · simp

theorem sum_setIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : Integrable f (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    ∑ i, ∫ x in A i, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  simp_rw [← integral_indicator (hA.1 _)]
  rw [← integral_finsetSum _ fun i _ ↦ hf.indicator (hA.1 i)]
  refine integral_congr_ae ?_
  filter_upwards [sum_indicator_eq_one hA] with x hx
  have h : ∀ i, (A i).indicator f x = (A i).indicator (fun _ ↦ (1 : ℝ)) x • f x := by
    intro i
    by_cases hi : x ∈ A i <;> simp [hi]
  simp_rw [h, ← Finset.sum_smul, hx, one_smul]

theorem sum_moment {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A) :
    ∑ i, moment (A i) = 0 := by
  simp_rw [moment]
  rw [sum_setIntegral hA integrable_id_stdGaussian, integral_id_stdGaussian]

noncomputable def maxInner {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪w i, x⟫

section MaxInner

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem inner_le_maxInner (w : ι → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (i : ι) : ⟪w i, x⟫ ≤ maxInner w x :=
  Finset.le_sup' (fun i ↦ ⟪w i, x⟫) (Finset.mem_univ i)

theorem maxInner_le {w : ι → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (h : ∀ i, ⟪w i, x⟫ ≤ c) : maxInner w x ≤ c :=
  Finset.sup'_le _ _ fun i _ ↦ h i

theorem exists_maxInner_eq (w : ι → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ i, maxInner w x = ⟪w i, x⟫ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ⟪w i, x⟫
  exact ⟨i, hi⟩

theorem continuous_maxInner (w : ι → EuclideanSpace ℝ (Fin n)) : Continuous (maxInner w) := by
  have h := Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty
    (f := fun i (x : EuclideanSpace ℝ (Fin n)) ↦ ⟪w i, x⟫) fun i _ ↦ by fun_prop
  exact h

theorem integrable_maxInner (w : ι → EuclideanSpace ℝ (Fin n)) :
    Integrable (maxInner w) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_inner_stdGaussian (w i)).abs).mono'
    (continuous_maxInner w).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  obtain ⟨i, hi⟩ := exists_maxInner_eq w x
  rw [hi, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j ↦ |⟪w j, x⟫|) (fun j _ ↦ abs_nonneg _)
    (Finset.mem_univ i)

end MaxInner

theorem sum_inner_moment_le [NeZero k] {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (w : Fin k → EuclideanSpace ℝ (Fin n)) :
    ∑ i, ⟪w i, moment (A i)⟫ ≤
      ∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [← sum_setIntegral hA (integrable_maxInner w)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [inner_moment]
  exact setIntegral_mono (integrable_inner_stdGaussian (w i)).integrableOn
    (integrable_maxInner w).integrableOn fun x ↦ inner_le_maxInner w x i

theorem mem_scoreCell {w : Fin k → EuclideanSpace ℝ (Fin n)} {J : Finset (Fin k)} {m : Fin k}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ scoreCell w J m ↔ ∀ j ∈ J, ⟪w j, x⟫ ≤ ⟪w m, x⟫ :=
  Iff.rfl

theorem scoreCell_eq_iInter (w : Fin k → EuclideanSpace ℝ (Fin n)) (J : Finset (Fin k))
    (m : Fin k) : scoreCell w J m = ⋂ j ∈ J, {x | ⟪w j, x⟫ ≤ ⟪w m, x⟫} := by
  ext x
  simp [scoreCell]

theorem measurableSet_scoreCell (w : Fin k → EuclideanSpace ℝ (Fin n)) (J : Finset (Fin k))
    (m : Fin k) : MeasurableSet (scoreCell w J m) := by
  rw [scoreCell_eq_iInter]
  exact MeasurableSet.biInter J.countable_toSet fun j _ ↦
    measurableSet_le (by fun_prop) (by fun_prop)

theorem stdGaussian_inner_eq_zero {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) {x | ⟪v, x⟫ = 0} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h := stdGaussian_inner_preimage v (measurableSet_singleton (0 : ℝ))
  simp only [mem_singleton_iff, mul_eq_zero, norm_eq_zero, hv, false_or] at h
  rw [h, show {t : ℝ | t = 0} = {0} from rfl, measure_singleton]

theorem ae_inner_sub_ne_zero {w : Fin k → EuclideanSpace ℝ (Fin n)} (hw : Function.Injective w) :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), ∀ i j, i ≠ j → ⟪w i, x⟫ ≠ ⟪w j, x⟫ := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact ae_of_all _ fun x h ↦ absurd hij h
  · have h0 := stdGaussian_inner_eq_zero (sub_ne_zero.2 (hw.ne hij))
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with x hx _ heq
    apply hx
    simp [inner_sub_left, heq]

theorem isPartition_scoreCell [NeZero k] {w : Fin k → EuclideanSpace ℝ (Fin n)}
    (hw : Function.Injective w) : IsPartition (scoreCell w Finset.univ) := by
  refine ⟨measurableSet_scoreCell w _, ?_⟩
  filter_upwards [ae_inner_sub_ne_zero hw] with x hx
  obtain ⟨i, hi⟩ := exists_maxInner_eq w x
  refine ⟨i, mem_scoreCell.2 fun j _ ↦ (inner_le_maxInner w x j).trans hi.le, fun j hj ↦ ?_⟩
  by_contra hne
  apply hx j i hne
  exact le_antisymm ((inner_le_maxInner w x j).trans hi.le)
    (mem_scoreCell.1 hj i (Finset.mem_univ i))

theorem sum_inner_moment_scoreCell [NeZero k] {w : Fin k → EuclideanSpace ℝ (Fin n)}
    (hw : Function.Injective w) :
    ∑ i, ⟪w i, moment (scoreCell w Finset.univ i)⟫ =
      ∫ x, maxInner w x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  rw [← sum_setIntegral (isPartition_scoreCell hw) (integrable_maxInner w)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_moment]
  refine setIntegral_congr_fun (measurableSet_scoreCell w _ i) fun x hx ↦ ?_
  exact le_antisymm (inner_le_maxInner w x i)
    (maxInner_le fun j ↦ mem_scoreCell.1 hx j (Finset.mem_univ j))

end B0172
