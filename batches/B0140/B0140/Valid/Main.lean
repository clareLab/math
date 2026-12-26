module

public import B0140.Family.Tripartite
public import B0140.Valid.Contraction
public import B0140.Valid.Regions

@[expose] public section

namespace B0140

open B0047

variable {k : ℕ}

theorem familyZ_union_familyP_tailSteps :
    familyZ k (tailSteps k) ∪ familyP k (tailSteps k) = labelSet k {4, 5} ∪ familyB k := by
  ext x
  have hx := x.isLt
  simp only [Finset.mem_union, mem_familyZ_iff, mem_familyP_iff, mem_familyB_iff,
    mem_labelSet_iff, Finset.mem_insert, Finset.mem_singleton, tailSteps]
  omega

theorem familyZ_union_familyP_odd (hk : k % 2 = 1) :
    familyZ k (k / 2 + 1) ∪ familyP k (k / 2) = labelSet k {4, 5} ∪ familyB k := by
  ext x
  have hx := x.isLt
  simp only [Finset.mem_union, mem_familyZ_iff, mem_familyP_iff, mem_familyB_iff,
    mem_labelSet_iff, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem familyZ_union_familyP_union_odd (hk : k % 2 = 1) :
    familyZ k (k / 2 + 1) ∪ familyP k (k / 2) ∪ labelSet k {6} =
      labelSet k {4, 5, 6} ∪ familyB k := by
  ext x
  have hx := x.isLt
  simp only [Finset.mem_union, mem_familyZ_iff, mem_familyP_iff, mem_familyB_iff,
    mem_labelSet_iff, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem sum_inputRegion (t : Finset (Label k) → ℝ) :
    ∑ i, (transducerWeight finalWeight i : ℝ) * t (inputRegion k i) =
      t (labelSet k {4, 5} ∪ familyA k) + t (familyZ k 0 ∪ familyP k 0) +
        t (familyZ k 0 ∪ labelSet k {6}) +
        ∑ s ∈ Finset.range (tailSteps k),
          (t (familyZ k (s + 1) ∪ familyP k s ∪ labelSet k {6}) +
            t (familyZ k (s + 1) ∪ familyP k (s + 1))) +
        (2 * t (labelSet k {1, 5, 6} ∪ familyA k) + t (labelSet k {5, 6} ∪ familyB k) +
          t (labelSet k {4, 6} ∪ familyB k) + 2 * t (labelSet k {4, 5} ∪ familyB k) +
          t (labelSet k {4, 6} ∪ familyA k) + 2 * t (labelSet k {1, 4, 6}) +
          3 * t (labelSet k {1, 4, 5}) + t (labelSet k {1, 6} ∪ familyB k) +
          2 * t (labelSet k {1, 4} ∪ familyB k)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun s => t (familyZ k (s + 1) ∪ familyP k s ∪ labelSet k {6}) +
      t (familyZ k (s + 1) ∪ familyP k (s + 1)))]
  simp [transducerWeight, inputRegion, finalInputRegion, finalWeight, finalWeightNat,
    Fin.sum_univ_succ]
  ring

theorem sum_outputRegion (t : Finset (Label k) → ℝ) :
    ∑ j, t (outputRegion k j) =
      t (familyZ k 0) +
        ∑ s ∈ Finset.range (tailSteps k),
          (t (familyZ k s ∪ familyP k s ∪ labelSet k {6}) +
            t (familyZ k (s + 1) ∪ familyP k s)) +
        (2 * t (labelSet k {1, 4, 5, 6} ∪ familyA k) + t (labelSet k {4, 5, 6} ∪ familyB k) +
          t (labelSet k {1, 4, 6} ∪ familyB k) + 2 * t (labelSet k {1, 4, 5} ∪ familyB k) +
          t (labelSet k {5, 6} ∪ familyA k) + t (labelSet k {4, 6}) +
          2 * t (labelSet k {4, 5}) + t (labelSet k {6} ∪ familyB k) +
          t (labelSet k {5} ∪ familyB k) + 2 * t (labelSet k {4} ∪ familyB k) +
          2 * t (labelSet k {1, 6}) + t (labelSet k {1, 5}) + 2 * t (labelSet k {1, 4}) +
          t (familyA k)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun s => t (familyZ k s ∪ familyP k s ∪ labelSet k {6}) +
      t (familyZ k (s + 1) ∪ familyP k s))]
  simp [outputRegion, finalOutputRegion, Fin.sum_univ_succ]
  ring

theorem evalTerms_familyLeft (t : Finset (Label k) → ℝ) : evalTerms t (familyLeft k) =
    2 * t (labelSet k {1, 4} ∪ familyB k) + t (labelSet k {1, 6} ∪ familyB k) +
      3 * t (labelSet k {1, 4, 5}) + 2 * t (labelSet k {1, 4, 6}) +
      t (labelSet k {4, 6} ∪ familyA k) + t (labelSet k {4, 6} ∪ familyB k) +
      t (labelSet k {5, 6} ∪ familyB k) + 2 * t (labelSet k {1, 5, 6} ∪ familyA k) +
      t (labelSet k {4, 5} ∪ familyA k) + t (familyZ k 0 ∪ labelSet k {6}) +
      ((if k % 2 = 1 then 2 else 3 : ℕ) : ℝ) * t (labelSet k {4, 5} ∪ familyB k) +
      ∑ s ∈ Finset.range ((k + 1) / 2), t (familyZ k s ∪ familyP k s) +
      ∑ s ∈ Finset.range (k / 2), t (familyZ k (s + 1) ∪ familyP k s ∪ labelSet k {6}) := by
  rw [familyLeft, evalTerms_append, evalTerms_append, evalTerms_map_range,
    evalTerms_map_range]
  simp only [evalTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem evalTerms_familyRight (t : Finset (Label k) → ℝ) : evalTerms t (familyRight k) =
    t (familyA k) + 2 * t (labelSet k {1, 4}) + t (labelSet k {1, 5}) +
      2 * t (labelSet k {1, 6}) + 2 * t (labelSet k {4} ∪ familyB k) +
      t (labelSet k {5} ∪ familyB k) + t (labelSet k {6} ∪ familyB k) +
      t (labelSet k {4, 6}) + t (labelSet k {5, 6} ∪ familyA k) +
      2 * t (labelSet k {1, 4, 5} ∪ familyB k) + t (labelSet k {1, 4, 6} ∪ familyB k) +
      2 * t (labelSet k {1, 4, 5, 6} ∪ familyA k) + 2 * t (labelSet k {4, 5}) +
      t (familyZ k 0) +
      ∑ s ∈ Finset.range (k / 2), t (familyZ k (s + 1) ∪ familyP k s) +
      ∑ s ∈ Finset.range ((k + 1) / 2), t (familyZ k s ∪ familyP k s ∪ labelSet k {6}) +
      ((if k % 2 = 0 then 1 else 0 : ℕ) : ℝ) * t (labelSet k {4, 5, 6} ∪ familyB k) := by
  rw [familyRight, evalTerms_append, evalTerms_append, evalTerms_append, evalTerms_map_range,
    evalTerms_map_range]
  simp only [evalTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem familyF_eq_transducer (t : Finset (Label k) → ℝ) :
    familyF k t = ∑ i, (transducerWeight finalWeight i : ℝ) * t (inputRegion k i) -
      ∑ j, t (outputRegion k j) := by
  rw [familyF, evalTerms_familyLeft, evalTerms_familyRight, sum_inputRegion, sum_outputRegion]
  have hZP := familyZ_union_familyP_tailSteps (k := k)
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ s ∈ Finset.range (tailSteps k), t (familyZ k (s + 1) ∪ familyP k (s + 1)) +
      t (familyZ k 0 ∪ familyP k 0) =
      ∑ s ∈ Finset.range (tailSteps k), t (familyZ k s ∪ familyP k s) +
        t (labelSet k {4, 5} ∪ familyB k) := by
    rw [← hZP, ← Finset.sum_range_succ, Finset.sum_range_succ' (fun s => t (familyZ k s ∪
      familyP k s))]
  unfold tailSteps at h1 ⊢
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have ha : (k + 1) / 2 = k / 2 := by omega
    rw [ha] at h1 ⊢
    rw [ite_eq_right (show ¬ k % 2 = 1 by omega), ite_eq_left hk]
    push_cast
    linarith
  · have ha : (k + 1) / 2 = k / 2 + 1 := by omega
    rw [ha] at h1 ⊢
    rw [ite_eq_left hk, ite_eq_right (show ¬ k % 2 = 0 by omega)]
    simp only [Finset.sum_range_succ] at h1 ⊢
    rw [familyZ_union_familyP_union_odd hk, familyZ_union_familyP_odd hk]
    push_cast
    linarith

theorem isHolographicEntropyInequality_familyF (k : ℕ) :
    IsHolographicEntropyInequality (familyF k) := by
  refine ⟨isLinearMap_familyF k, fun t ht => ?_⟩
  have h := le_of_contraction_index (inputRegion k) (outputRegion k) (transducerWeight finalWeight)
    (fun _ => 1) (transducerMap finalOutput) (fun p => transducerMap_word p)
    (transducerMap_contraction finalOutput_contraction) ht
  simp only [Nat.cast_one, one_mul] at h
  rw [familyF_eq_transducer]
  linarith

end B0140
