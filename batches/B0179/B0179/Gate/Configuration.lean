module

public import B0179.Gate.Algebra
public import B0179.Gate.Defect

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix PPFormula RankProfile

universe u

namespace PPFormula

open B0177.PPFormula

variable {U : Type u} [Ring U] {ν : Type} [Fintype ν] [DecidableEq ν]

def SolEq (φ ψ : PPFormula U ν) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module U M], φ.sol M = ψ.sol M

namespace SolEq

variable {φ φ' ψ ψ' χ : PPFormula U ν}

omit [DecidableEq ν] in
theorem refl (φ : PPFormula U ν) : SolEq φ φ := fun _ _ _ => rfl

omit [DecidableEq ν] in
theorem symm (h : SolEq φ ψ) : SolEq ψ φ := fun M _ _ => (h M).symm

omit [DecidableEq ν] in
theorem trans (h : SolEq φ ψ) (h' : SolEq ψ χ) : SolEq φ χ := fun M _ _ => (h M).trans (h' M)

omit [DecidableEq ν] in
theorem dim_eq (r : SylvesterRank U) (h : SolEq φ ψ) : φ.dim r = ψ.dim r :=
  dim_eq_of_sol_eq r h

theorem sup (h : SolEq φ φ') (h' : SolEq ψ ψ') : SolEq (φ.sup ψ) (φ'.sup ψ') := fun M _ _ => by
  ext x
  rw [mem_sup_sol, mem_sup_sol, h M, h' M]

omit [DecidableEq ν] in
theorem implies (h : SolEq φ ψ) : φ.Implies ψ := fun M _ _ => (h M).le

omit [DecidableEq ν] in
theorem of_implies (h : φ.Implies ψ) (h' : ψ.Implies φ) : SolEq φ ψ := fun M _ _ =>
  Set.Subset.antisymm (h M) (h' M)

theorem sup_assoc (φ ψ χ : PPFormula U ν) : SolEq ((φ.sup ψ).sup χ) (φ.sup (ψ.sup χ)) :=
  of_implies (sup_implies (sup_implies (implies_sup_left _ _)
      (implies_trans (implies_sup_left ψ χ) (implies_sup_right φ _)))
      (implies_trans (implies_sup_right ψ χ) (implies_sup_right φ _)))
    (sup_implies (implies_trans (implies_sup_left φ ψ) (implies_sup_left _ χ))
      (sup_implies (implies_trans (implies_sup_right φ ψ) (implies_sup_left _ χ))
        (implies_sup_right _ χ)))

end SolEq

end PPFormula

namespace Circuit

variable (C : Circuit) {U : Type u} [Ring U] (r : SylvesterRank U) {m : ℕ}
  (e : Fin C.size → RM U m m)

def labelSpan (T : Finset C.Label) : PPFormula U (Fin m) := sumImage e (C.labels T)

def lab (l : C.Label) : PPFormula U (Fin m) := range (e (C.index l))

theorem labelSpan_union (S T : Finset C.Label) :
    SolEq (C.labelSpan e (S ∪ T)) ((C.labelSpan e S).sup (C.labelSpan e T)) := by
  refine SolEq.of_implies ?_ (sup_implies (sumImage_mono e _ ?_) (sumImage_mono e _ ?_))
  · unfold labelSpan
    rw [C.labels_union]
    exact sumImage_union e _ _
  · exact Finset.map_subset_map.2 Finset.subset_union_left
  · exact Finset.map_subset_map.2 Finset.subset_union_right

theorem labelSpan_singleton (l : C.Label) : SolEq (C.labelSpan e {l}) (C.lab e l) := by
  have hl : C.labels {l} = {C.index l} := Finset.map_singleton _ _
  refine SolEq.of_implies ?_ ?_
  · unfold labelSpan
    rw [hl]
    refine sumImage_implies e _ _ fun T _ _ j hj x => ?_
    rw [Finset.mem_singleton] at hj
    subst hj
    exact (mem_range_sol _ _).2 ⟨x, rfl⟩
  · intro M _ _ x hx
    obtain ⟨z, rfl⟩ := (mem_range_sol _ _).1 hx
    unfold labelSpan
    rw [hl]
    exact mem_sumImage e _ _ (Finset.mem_singleton_self _) z

theorem labelSpan_pair (l₁ l₂ : C.Label) :
    SolEq (C.labelSpan e {l₁, l₂}) ((C.lab e l₁).sup (C.lab e l₂)) := by
  rw [Finset.insert_eq]
  exact (C.labelSpan_union e _ _).trans
    ((C.labelSpan_singleton e l₁).sup (C.labelSpan_singleton e l₂))

theorem labelSpan_triple (l₁ l₂ l₃ : C.Label) :
    SolEq (C.labelSpan e {l₁, l₂, l₃}) ((C.lab e l₁).sup ((C.lab e l₂).sup (C.lab e l₃))) := by
  rw [Finset.insert_eq]
  exact (C.labelSpan_union e _ _).trans
    ((C.labelSpan_singleton e l₁).sup (C.labelSpan_pair e l₂ l₃))

theorem lab_implies_univ (l : C.Label) : (C.lab e l).Implies (C.labelSpan e Finset.univ) :=
  implies_trans (C.labelSpan_singleton e l).symm.implies
    (sumImage_mono e _ (Finset.map_subset_map.2 (Finset.subset_univ _)))

theorem labelSpan_implies_univ (T : Finset C.Label) :
    (C.labelSpan e T).Implies (C.labelSpan e Finset.univ) :=
  sumImage_mono e _ (Finset.map_subset_map.2 (Finset.subset_univ _))

theorem profile_labels (T : Finset C.Label) :
    profile r (n := fun _ => m) e (C.labels T) = (C.labelSpan e T).dim r :=
  (dim_sumImage e _ r).symm

theorem evaluate_condForm' (S T : Finset C.Label) :
    evaluate (C.condForm S T) (profile r (n := fun _ => m) e) =
      (C.labelSpan e (S ∪ T)).dim r - (C.labelSpan e T).dim r := by
  rw [condForm, evaluate_conditional]
  simp only [← C.labels_union, C.profile_labels]

theorem evaluate_mutualForm' (S T : Finset C.Label) :
    evaluate (C.mutualForm S T) (profile r (n := fun _ => m) e) =
      (C.labelSpan e S).dim r + (C.labelSpan e T).dim r - (C.labelSpan e (S ∪ T)).dim r := by
  rw [mutualForm, evaluate_mutualInfo]
  simp only [← C.labels_union, C.profile_labels]

theorem evaluate_complementForm' (X Z E : Finset C.Label) :
    evaluate (C.complementForm X Z E) (profile r (n := fun _ => m) e) =
      ((C.labelSpan e (X ∪ Z)).dim r - (C.labelSpan e Z).dim r) +
        ((C.labelSpan e X).dim r + (C.labelSpan e E).dim r - (C.labelSpan e (X ∪ E)).dim r) +
        ((C.labelSpan e (Z ∪ (X ∪ E))).dim r - (C.labelSpan e (X ∪ E)).dim r) := by
  rw [complementForm, evaluate_complement]
  simp only [← C.labels_union, C.profile_labels]

end Circuit

end B0179
