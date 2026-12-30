module

public import B0192.Descent.Section
public import B0192.GraphRing.FiniteGeneration
public import B0192.GraphRing.Injectivity
public import B0192.CrossedProduct.LinnellHughesFree

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {L M : Subgroup G} {D : DivRep (X.sub L)}

theorem isLinnell_of_fg_coefficientRep (he : D.IsEpic)
    (h : ∀ (N : Subgroup G) (hn : N ≤ L), N.FG → X.IsLinnell N (X.coefficientRep D hn)) :
    X.IsLinnell L D := by
  have hh (P : Subgroup G) (hp : P ≤ L) : X.IndependentCosets D P := by
    refine X.independentCosets_of_fg D hp ?_
    intro M hm hfg n g hg
    let s : Set G := Set.range fun j => (g j : G)
    let N := M ⊔ Subgroup.closure s
    have hn : N ≤ L :=
      sup_le (hm.trans hp) ((Subgroup.closure_le _).mpr (by rintro _ ⟨j, rfl⟩; exact (g j).2))
    have hN : N.FG := hfg.sup ((Subgroup.fg_iff _).mpr ⟨s, rfl, Set.finite_range _⟩)
    let r : Fin n → N := fun j => ⟨g j, (show Subgroup.closure s ≤ N from le_sup_right)
      (Subgroup.subset_closure (show (g j : G) ∈ s from ⟨j, rfl⟩))⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have heq : ∀ x : X.sub N, ∀ y : X.sub L, (x : X.R) = y →
        (X.coefficientField D N).subtype ((X.coefficientRep D hn).map x) = D.map y :=
      fun x y hxy => congrArg D.map (Subtype.ext hxy)
    have hz := X.sum_eq_zero_of_isLinnell (show M ≤ N from le_sup_left) hn (h N hn hN)
      (X.coefficientField D N).subtype heq Finset.univ r (fun j _ k _ => hg j k)
      (fun j => (c j).val) (fun j => (c j).2) hc a (Finset.mem_univ _)
    exact Subtype.ext hz
  exact ⟨X.injective_of_independentCosets_bot (hh ⊥ bot_le), he, hh⟩

theorem columnRank_coefficientRep (D : DivRep (X.sub L)) (h : M ≤ L)
    {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β (X.sub M)) :
    columnRank (A.map (X.coefficientRep D h).map) =
      columnRank (A.map (D.map.comp (Subring.inclusion (X.sub_mono h)))) := by
  exact (columnRank_map (X.coefficientField D M).subtype
    (A.map (X.coefficientRep D h).map)).symm

theorem isLinnell_coefficientRep_of_rank {B : DivRep (X.sub M)} (hB : X.IsLinnell M B)
    (h : M ≤ L) (hr : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (X.sub M)),
      columnRank (A.map B.map) =
        columnRank (A.map (D.map.comp (Subring.inclusion (X.sub_mono h))))) :
    X.IsLinnell M (X.coefficientRep D h) := by
  have he := DivRep.existsUnique_ringEquiv_of_rightRank_eq hB.2.1 (X.isEpic_coefficientRep D h)
    (fun n A => by
      rw [rightRank_eq_columnRank, rightRank_eq_columnRank, X.columnRank_coefficientRep, hr])
  obtain ⟨e, he, -⟩ := he
  exact X.isLinnell_of_ringEquiv hB e he

end B0192.CrossedProduct
