module

public import B0086.OneBit

@[expose] public section

namespace B0086

universe v

theorem sum_eq_sum_card_lt {α : Type*} [Fintype α] (h : α → ℕ) (B : ℕ) (hB : ∀ x, h x ≤ B) :
    ∑ x, h x = ∑ j ∈ Finset.range B, (Finset.univ.filter fun x => j < h x).card := by
  calc ∑ x, h x = ∑ x, ((Finset.range B).filter fun j => j < h x).card := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have : (Finset.range B).filter (fun j => j < h x) = Finset.range (h x) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          have := hB x
          exact ⟨fun h' => h'.2, fun h' => ⟨by omega, h'⟩⟩
        rw [this, Finset.card_range]
    _ = ∑ x, ∑ j ∈ Finset.range B, if j < h x then 1 else 0 := by
        simp only [Finset.card_filter]
    _ = ∑ j ∈ Finset.range B, ∑ x, if j < h x then 1 else 0 := Finset.sum_comm
    _ = _ := by simp only [Finset.card_filter]

namespace DecisionTree

variable {K : Type v} [Field K] [Fintype K] {d : ℕ}

theorem card_filter_lt (T : DecisionTree (Fin d) K (Fin d → K)) (j : ℕ) :
    (Finset.univ.filter fun x => j < T.cost x).card =
      Fintype.card K ^ d - (Finset.univ.filter fun x => T.cost x ≤ j).card := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d → K)))
    (fun x => T.cost x ≤ j)
  rw [card_univ_fun] at this
  simp only [not_le] at this
  omega

theorem sum_cost_linearSearchTree (ι : K ≃ Fin (Fintype.card K)) :
    2 * ∑ x : Fin d → K, (linearSearchTree ι).cost x =
      d * (Fintype.card K - 1) * Fintype.card K ^ d := by
  set D := d * (Fintype.card K - 1) with hDdef
  have hle : ∀ (κ : K ≃ Fin (Fintype.card K)) (x : Fin d → K), (linearSearchTree κ).cost x ≤ D := by
    intro κ x
    have := linearSearchTree_cost_add κ x
    omega
  have hsum : ∀ κ : K ≃ Fin (Fintype.card K), ∑ x : Fin d → K, (linearSearchTree κ).cost x =
      ∑ j ∈ Finset.range D, (Fintype.card K ^ d - boundedSumCount (Fintype.card K) d j) := by
    intro κ
    rw [sum_eq_sum_card_lt _ D (hle κ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [card_filter_lt, card_filter_linearSearchTree]
  have hadd : ∑ x : Fin d → K, ((linearSearchTree ι).cost x +
      (linearSearchTree (ι.trans Fin.revPerm)).cost x) = D * Fintype.card K ^ d := by
    rw [Finset.sum_congr rfl fun x _ => linearSearchTree_cost_add ι x, Finset.sum_const,
      card_univ_fun, smul_eq_mul, mul_comm]
  rw [Finset.sum_add_distrib, hsum ι, hsum (ι.trans Fin.revPerm)] at hadd
  rw [hsum ι]
  omega

theorem totalCost (T : DecisionTree (Fin d) K (Fin d → K)) (hT : ∀ x, T.output x = x) :
    d * (Fintype.card K - 1) * Fintype.card K ^ d ≤ 2 * ∑ x, T.cost x ∧
      ∃ x, d * (Fintype.card K - 1) ≤ T.cost x := by
  classical
  set D := d * (Fintype.card K - 1) with hDdef
  set ι := Fintype.equivFin K
  have hcount : ∀ j, (Finset.univ.filter fun x => T.cost x ≤ j).card ≤
      boundedSumCount (Fintype.card K) d j := fun j =>
    card_le_boundedSumCount T j _ (fun x _ y _ h => by rwa [hT, hT] at h)
      fun x hx => (Finset.mem_filter.1 hx).2
  have hV : ∀ j, boundedSumCount (Fintype.card K) d j ≤ Fintype.card K ^ d := by
    intro j
    rw [← card_filter_linearSearchTree (d := d) ι j, ← card_univ_fun]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  refine ⟨?_, ?_⟩
  · set B := D + ∑ x, T.cost x
    have hB : ∀ x, T.cost x ≤ B := fun x =>
      (Finset.single_le_sum (fun y _ => Nat.zero_le (T.cost y)) (Finset.mem_univ x)).trans
        (Nat.le_add_left _ _)
    have hG : ∀ x : Fin d → K, (linearSearchTree ι).cost x ≤ B := by
      intro x
      have := linearSearchTree_cost_add ι x
      omega
    have h1 := sum_eq_sum_card_lt _ B hB
    have h2 := sum_eq_sum_card_lt _ B hG
    have h3 : ∑ j ∈ Finset.range B,
        (Finset.univ.filter fun x : Fin d → K => j < (linearSearchTree (d := d) ι).cost x).card ≤
        ∑ j ∈ Finset.range B, (Finset.univ.filter fun x : Fin d → K => j < T.cost x).card := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [card_filter_lt, card_filter_lt, card_filter_linearSearchTree]
      have := hcount j
      have := hV j
      omega
    have h4 := sum_cost_linearSearchTree (d := d) ι
    rw [← hDdef] at h4
    omega
  · by_contra hne
    push Not at hne
    have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hne fun _ => 0)
    have hall : (Finset.univ.filter fun x => T.cost x ≤ D - 1) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hne x
      omega
    have h1 := hcount (D - 1)
    rw [hall, card_univ_fun] at h1
    have hq : 1 ≤ Fintype.card K := Fintype.card_pos
    let top : Fin (Fintype.card K) := ⟨Fintype.card K - 1, by omega⟩
    have hlt : boundedSumCount (Fintype.card K) d (D - 1) < Fintype.card K ^ d := by
      rw [← card_filter_linearSearchTree (d := d) ι (D - 1), ← card_univ_fun]
      refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨fun _ => ι.symm top,
        Finset.mem_univ _, ?_⟩)
      rw [(linearSearchTree_spec ι _).2]
      simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, not_le, top]
      omega
    omega

end DecisionTree

end B0086
