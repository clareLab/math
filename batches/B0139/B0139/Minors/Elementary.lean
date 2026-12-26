module

public import B0139.Minors.RankModel
public import B0062.Main
public import B0062.Group.FG
public import B0062.Elementary.FG

@[expose] public section

namespace B0139

open Finset

theorem generatorsV_finite : Statements.generatorsV.Finite :=
  ((Set.finite_range _).union (Set.toFinite _)).union (Set.finite_range _)

theorem closure_generatorsV : Subgroup.closure Statements.generatorsV = ⊤ := by
  rw [eq_top_iff, ← B0062.closure_genV, Subgroup.closure_le]
  intro x hx
  have hx' : x ∈ B0062.genV := hx
  simp only [B0062.genV, B0062.genU, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_univ, true_and] at hx'
  apply Subgroup.subset_closure
  rcases hx' with ⟨u, hu, rfl⟩ | ⟨i, rfl⟩
  · rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl))
    · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨0, rfl⟩)
    · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨1, rfl⟩)
    · exact Set.mem_union_left _ (Set.mem_union_left _ ⟨2, rfl⟩)
    · exact Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_insert _ _))
  · exact Set.mem_union_right _ ⟨i, rfl⟩

theorem elementaryGenerators_finite (R : Type*) [Ring R] :
    (Statements.elementaryGenerators R).Finite := by
  classical
  set gV := Statements.generatorsV
  set Rs : Set (MonoidAlgebra R B0062.Statements.V) :=
    {1, -1} ∪ (MonoidAlgebra.of R _ '' gV ∪ (fun w => -MonoidAlgebra.of R _ w) '' gV ∪
      (fun w => MonoidAlgebra.of R _ w⁻¹) '' gV ∪ (fun w => -MonoidAlgebra.of R _ w⁻¹) '' gV)
  have hRs : Rs.Finite :=
    (Set.toFinite _).union ((((generatorsV_finite.image _).union (generatorsV_finite.image _)).union
      (generatorsV_finite.image _)).union (generatorsV_finite.image _))
  set Ms : Set (Matrix (Fin 4) (Fin 4) (MonoidAlgebra R B0062.Statements.V)) :=
    (fun p : Fin 4 × Fin 4 × MonoidAlgebra R B0062.Statements.V =>
      1 + Matrix.single p.1 p.2.1 p.2.2) '' (Set.univ ×ˢ Set.univ ×ˢ Rs)
  have hMs : Ms.Finite :=
    (((Set.finite_univ).prod ((Set.finite_univ).prod hRs))).image _
  set f : B0062.Statements.EL 4 (MonoidAlgebra R B0062.Statements.V) →
      Matrix (Fin 4) (Fin 4) (MonoidAlgebra R B0062.Statements.V) :=
    fun g => ((g : GL (Fin 4) (MonoidAlgebra R B0062.Statements.V)) :
      Matrix (Fin 4) (Fin 4) (MonoidAlgebra R B0062.Statements.V))
  have hf : Function.Injective f := fun a b h => Subtype.ext (Units.ext h)
  refine (hMs.preimage hf.injOn).subset fun g hg => ?_
  obtain ⟨i, j, r, -, hr, hg⟩ := hg
  refine ⟨(i, j, r), ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩, hg.symm⟩
  rcases hr with rfl | rfl | ⟨w, hw, rfl | rfl | rfl | rfl⟩
  · exact Or.inl (Set.mem_insert _ _)
  · exact Or.inl (Set.mem_insert_of_mem _ rfl)
  · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨w, hw, rfl⟩)))
  · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨w, hw, rfl⟩)))
  · exact Or.inr (Or.inl (Or.inr ⟨w, hw, rfl⟩))
  · exact Or.inr (Or.inr ⟨w, hw, rfl⟩)

theorem closure_elementaryGenerators (R : Type*) [Ring R] (hR : ∀ c : R, ∃ z : ℤ, (z : R) = c) :
    Subgroup.closure (Statements.elementaryGenerators R) = ⊤ := by
  classical
  set H := Subgroup.closure (Statements.elementaryGenerators R)
  set H' := H.map (B0062.Statements.EL 4 (MonoidAlgebra R B0062.Statements.V)).subtype
  have hmem : ∀ (i j : Fin 4) (h : i ≠ j) (r : MonoidAlgebra R B0062.Statements.V),
      (r = 1 ∨ r = -1 ∨ ∃ w ∈ Statements.generatorsV, r = MonoidAlgebra.of R _ w ∨
        r = -MonoidAlgebra.of R _ w ∨ r = MonoidAlgebra.of R _ w⁻¹ ∨
        r = -MonoidAlgebra.of R _ w⁻¹) → GroupApproximation.elementaryUnit i j h r ∈ H' := by
    intro i j h r hr
    have hEL : GroupApproximation.elementaryUnit i j h r ∈
        B0062.Statements.EL 4 (MonoidAlgebra R B0062.Statements.V) := by
      rw [B0062.EL_eq_elementaryGroup]
      exact GroupApproximation.elementaryUnit_mem i j h r
    exact ⟨⟨_, hEL⟩, Subgroup.subset_closure ⟨i, j, r, h, hr, rfl⟩, rfl⟩
  set A := B0062.elementaryCoefficients 4 (by norm_num) H'
    (fun i j h => hmem i j h 1 (Or.inl rfl))
  have hmemA : ∀ a, a ∈ A ↔ ∀ (i j : Fin 4) (h : i ≠ j),
      GroupApproximation.elementaryUnit i j h a ∈ H' := fun a => Iff.rfl
  set K : Subgroup B0062.Statements.V :=
    { carrier := {g | MonoidAlgebra.of R _ g ∈ A ∧ MonoidAlgebra.of R _ g⁻¹ ∈ A}
      mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul]; exact A.mul_mem ha.1 hb.1,
        by rw [mul_inv_rev, map_mul]; exact A.mul_mem hb.2 ha.2⟩
      one_mem' := ⟨by rw [map_one]; exact A.one_mem, by rw [inv_one, map_one]; exact A.one_mem⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩ }
  have hK : K = ⊤ := by
    rw [eq_top_iff, ← closure_generatorsV, Subgroup.closure_le]
    intro w hw
    exact ⟨(hmemA _).mpr fun i j h => hmem i j h _ (Or.inr (Or.inr ⟨w, hw, Or.inl rfl⟩)),
      (hmemA _).mpr fun i j h => hmem i j h _ (Or.inr (Or.inr ⟨w, hw, Or.inr (Or.inr
        (Or.inl rfl))⟩))⟩
  have hA : ∀ x, x ∈ A := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of m =>
      have : m ∈ K := by rw [hK]; exact Subgroup.mem_top m
      exact this.1
    | add x y hx hy => exact A.add_mem hx hy
    | smul c x hx =>
      obtain ⟨z, rfl⟩ := hR c
      rw [Int.cast_smul_eq_zsmul]
      exact zsmul_mem hx z
  rw [eq_top_iff]
  intro g _
  have hg : (g : GL (Fin 4) (MonoidAlgebra R B0062.Statements.V)) ∈ H' := by
    have hle : B0062.Statements.EL 4 (MonoidAlgebra R B0062.Statements.V) ≤ H' := by
      rw [B0062.EL_eq_elementaryGroup, GroupApproximation.elementaryGroup, Subgroup.closure_le]
      rintro _ ⟨i, j, h, a, rfl⟩
      exact (hmemA a).mp (hA a) i j h
    exact hle g.2
  obtain ⟨g', hg', hgg⟩ := hg
  rw [show g = g' from Subtype.ext hgg.symm]
  exact hg'

end B0139
