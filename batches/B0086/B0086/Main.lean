module

public import B0086.TotalCost

@[expose] public section

namespace B0086

universe u

theorem interpolationOnSeparatedSets : Statements.InterpolationOnSeparatedSets.{u} :=
  fun _ _ _ _ T m S hinj hcost f => T.interpolation m S hinj hcost f

theorem outputCountBound : Statements.OutputCountBound.{u} :=
  fun _ _ _ _ _ T m => card_image_output_le T m _ fun _ hx => (Finset.mem_filter.1 hx).2

theorem affineTestTreeOptimal : Statements.AffineTestTreeOptimal.{u} := fun _ _ _ _ ι =>
  ⟨DecisionTree.linearSearchTree ι, DecisionTree.linearSearchTree_affineTests ι,
    fun x => (DecisionTree.linearSearchTree_spec ι x).1,
    fun x => (DecisionTree.linearSearchTree_spec ι x).2,
    fun m => DecisionTree.card_filter_linearSearchTree ι m⟩

theorem oneBitAdvice : Statements.OneBitAdvice.{u} := by
  intro K _ _ d
  classical
  refine ⟨fun T β m => le_min ?_ ?_, ?_⟩
  · rw [← card_univ_fun]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  · rw [Finset.card_eq_sum_card_fiberwise (f := β) (t := Finset.univ)
      fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)]
    refine (Finset.sum_le_sum fun b _ => card_le_boundedSumCount (T b) m _ ?_ ?_).trans
      (le_of_eq ?_)
    · intro x hx y hy h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      obtain ⟨⟨hxo, -⟩, rfl⟩ := hx
      obtain ⟨⟨hyo, -⟩, hyb⟩ := hy
      rw [hyb] at hyo
      exact hxo.symm.trans (h.trans hyo)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨⟨-, hxc⟩, rfl⟩ := hx
      exact hxc
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul]
  · let ι := Fintype.equivFin K
    exact ⟨DecisionTree.linearSearchTree ι, DecisionTree.linearSearchTree (ι.trans Fin.revPerm),
      DecisionTree.linearSearchTree_affineTests ι, DecisionTree.linearSearchTree_affineTests _,
      fun x => (DecisionTree.linearSearchTree_spec ι x).1,
      fun x => (DecisionTree.linearSearchTree_spec _ x).1,
      fun x => DecisionTree.linearSearchTree_cost_add ι x,
      fun m => DecisionTree.card_filter_min_linearSearchTree ι m⟩

theorem totalCostBound : Statements.TotalCostBound.{u} := by
  intro K _ _ d
  let ι := Fintype.equivFin K
  exact ⟨fun T hT => DecisionTree.totalCost T hT, DecisionTree.linearSearchTree ι,
    DecisionTree.linearSearchTree_affineTests ι,
    fun x => (DecisionTree.linearSearchTree_spec ι x).1,
    DecisionTree.sum_cost_linearSearchTree ι⟩

end B0086
