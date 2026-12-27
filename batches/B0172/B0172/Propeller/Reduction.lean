module

public import B0172.Propeller.Gram
public import B0172.Gaussian.Subspace
public import B0172.Propeller.Restriction

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n k : ℕ}

theorem exists_partition_of_mem_subspace (hn : 0 < n)
    {A : Fin k → Set (EuclideanSpace ℝ (Fin n))} (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      ∑ m, ‖moment (A' m)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hW : ∀ i, moment (A i) ∈ W) :
    ∃ B : Fin k → Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ W))), IsPartition B ∧
      (∀ i, stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) (B i) =
        stdGaussian (EuclideanSpace ℝ (Fin n)) (A i)) ∧
      (∀ i j, ⟪moment (B i), moment (B j)⟫ = ⟪moment (A i), moment (A j)⟫) ∧
      ∀ B' : Fin k → Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ W))), IsPartition B' →
        ∑ m, ‖moment (B' m)‖ ^ 2 ≤ ∑ m, ‖moment (B m)‖ ^ 2 := by
  have hmap := map_stdGaussian_orthonormalCoordinates W
  have hinner : ∀ j x, ⟪orthonormalCoordinates W (moment (A j)), orthonormalCoordinates W x⟫ =
      ⟪moment (A j), x⟫ := fun j x ↦ inner_orthonormalCoordinates_of_mem W (hW j) x
  obtain ⟨B, hB⟩ : ∃ B : Fin k → Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ W))),
      B = fun i ↦ if stdGaussian (EuclideanSpace ℝ (Fin n)) (A i) = 0 then ∅ else
        scoreCell (fun j ↦ orthonormalCoordinates W (moment (A j)))
          (Finset.univ.filter fun j ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) (A j) ≠ 0) i :=
    ⟨_, rfl⟩
  have hBm : ∀ i, MeasurableSet (B i) := fun i ↦ by
    rw [hB]
    dsimp only
    split_ifs
    exacts [MeasurableSet.empty, measurableSet_scoreCell _ _ _]
  have hpre : ∀ i, orthonormalCoordinates W ⁻¹' B i =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin n))]
      A i := fun i ↦ by
    by_cases h : stdGaussian (EuclideanSpace ℝ (Fin n)) (A i) = 0
    · rw [hB]
      dsimp only
      rw [ite_eq_left h, preimage_empty]
      exact (ae_eq_empty.2 h).symm
    · have hs : orthonormalCoordinates W ⁻¹' B i = scoreCell (fun j ↦ moment (A j))
          (Finset.univ.filter fun j ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) (A j) ≠ 0) i := by
        rw [hB]
        dsimp only
        rw [ite_eq_right h]
        ext x
        simp only [mem_preimage, mem_scoreCell, hinner]
      rw [hs]
      exact (ae_eq_scoreCell_of_maximal hn hA hmax h).symm
  have hBpart : IsPartition B := isPartition_of_preimage _ hmap hBm
    (isPartition_congr hA (fun i ↦ (orthonormalCoordinates W).continuous.measurable (hBm i)) hpre)
  have hmom : ∀ i, moment (B i) = orthonormalCoordinates W (moment (A i)) := fun i ↦ by
    rw [moment_eq_map_moment _ hmap (hBm i)]
    congr 1
    exact setIntegral_congr_set (hpre i)
  refine ⟨B, hBpart, fun i ↦ ?_, fun i j ↦ ?_, fun B' hB' ↦ ?_⟩
  · rw [← measure_preimage_eq _ hmap (hBm i)]
    exact measure_congr (hpre i)
  · rw [hmom, hmom, hinner]
  · have h1 := hmax _ (isPartition_preimage _ hmap hB')
    calc ∑ m, ‖moment (B' m)‖ ^ 2
        = ∑ m, ‖orthonormalCoordinates W (moment (orthonormalCoordinates W ⁻¹' B' m))‖ ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ by rw [moment_eq_map_moment _ hmap (hB'.1 m)]
      _ ≤ ∑ m, ‖moment (orthonormalCoordinates W ⁻¹' B' m)‖ ^ 2 :=
          Finset.sum_le_sum fun m _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_orthonormalCoordinates_le W _) 2
      _ ≤ ∑ m, ‖moment (A m)‖ ^ 2 := h1
      _ = ∑ m, ‖moment (B m)‖ ^ 2 :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [hmom, norm_orthonormalCoordinates_of_mem W (hW m)]

theorem finrank_span_moment_add_one {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A)
    (hmax : ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
      ∑ m, ‖moment (A' m)‖ ^ 2 ≤ ∑ m, ‖moment (A m)‖ ^ 2)
    (hF : 0 < ∑ m, ‖moment (A m)‖ ^ 2) :
    Module.finrank ℝ (Submodule.span ℝ (range fun i ↦ moment (A i))) + 1 =
      (Finset.univ.filter fun j ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) (A j) ≠ 0).card := by
  set J := Finset.univ.filter fun j ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) (A j) ≠ 0 with hJ
  have hnull : ∀ m, m ∉ J → moment (A m) = 0 := fun m hm ↦ moment_eq_zero_of_null (by
    by_contra h
    exact hm (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  have hmemJ : ∀ m, m ∈ J → stdGaussian (EuclideanSpace ℝ (Fin n)) (A m) ≠ 0 :=
    fun m hm ↦ (Finset.mem_filter.1 hm).2
  obtain ⟨j₀, hj₀⟩ : J.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∀ m, moment (A m) = 0 := fun m ↦ hnull m (by rw [h]; exact Finset.notMem_empty m)
    simp [h0] at hF
  have hli : LinearIndependent ℝ fun j : J.erase j₀ ↦ moment (A j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨a, ha⟩ : ∃ a : Fin k → ℝ, a = fun m ↦ if h : m ∈ J.erase j₀ then g ⟨m, h⟩ else 0 :=
      ⟨_, rfl⟩
    have ha_in : ∀ m (h : m ∈ J.erase j₀), a m = g ⟨m, h⟩ := fun m h ↦ by
      rw [ha]
      exact dite_eq_left h
    have ha_out : ∀ m, m ∉ J.erase j₀ → a m = 0 := fun m h ↦ by
      rw [ha]
      exact dite_eq_right h
    have hsum : ∑ m, a m • moment (A m) = 0 := by
      calc ∑ m, a m • moment (A m) = ∑ m ∈ J.erase j₀, a m • moment (A m) :=
            (Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ by
              rw [ha_out m hm, zero_smul]).symm
        _ = ∑ m : J.erase j₀, a m • moment (A m) := (Finset.sum_coe_sort _ _).symm
        _ = ∑ m : J.erase j₀, g m • moment (A m) :=
            Finset.sum_congr rfl fun m _ ↦ by rw [ha_in m m.2]
        _ = 0 := hg
    have h1 := eq_of_sum_smul_moment_eq_zero hA hmax hF hsum
      (hmemJ i (Finset.mem_of_mem_erase i.2)) (hmemJ j₀ hj₀)
    have h2 : a i = g i := ha_in i i.2
    have h3 : a j₀ = 0 := ha_out j₀ (Finset.notMem_erase j₀ J)
    rw [← h2, h1, h3]
  have hspan : Submodule.span ℝ (range fun j : J.erase j₀ ↦ moment (A j)) =
      Submodule.span ℝ (range fun i ↦ moment (A i)) := by
    have hmem : ∀ m, m ≠ j₀ →
        moment (A m) ∈ Submodule.span ℝ (range fun j : J.erase j₀ ↦ moment (A j)) := by
      intro m hm
      by_cases hmJ : m ∈ J
      · exact Submodule.subset_span ⟨⟨m, Finset.mem_erase.2 ⟨hm, hmJ⟩⟩, rfl⟩
      · rw [hnull m hmJ]
        exact Submodule.zero_mem _
    refine le_antisymm (Submodule.span_mono ?_) ((Submodule.span_le).2 ?_)
    · rintro _ ⟨j, rfl⟩
      exact ⟨j, rfl⟩
    · rintro _ ⟨m, rfl⟩
      change moment (A m) ∈ _
      by_cases hm : m = j₀
      · rw [hm]
        have h : moment (A j₀) = -∑ m ∈ Finset.univ.erase j₀, moment (A m) := by
          rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase Finset.univ (fun m ↦ moment (A m))
            (Finset.mem_univ j₀), sum_moment hA]
        rw [h]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun m hm' ↦
          hmem m (Finset.ne_of_mem_erase hm'))
      · exact hmem m hm
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe, Finset.card_erase_of_mem hj₀]
  have := Finset.card_pos.2 ⟨j₀, hj₀⟩
  omega

end B0172
