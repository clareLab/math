module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.Group.Basic

@[expose] public section

namespace B0192

open SimpleGraph

variable {V D : Type*} [Group D] {Γ : SimpleGraph V}

def walkProduct (E : V → V → D) {a b : V} (q : Γ.Walk a b) : D :=
  (q.darts.map fun d => E d.fst d.snd).prod

theorem walkProduct_append (E : V → V → D) {a b c : V} (p : Γ.Walk a b) (q : Γ.Walk b c) :
    walkProduct E (p.append q) = walkProduct E p * walkProduct E q := by
  simp only [walkProduct, Walk.darts_append, List.map_append, List.prod_append]

theorem exists_group_potential (ht : Γ.IsTree) (E : V → V → D)
    (hi : ∀ x y, Γ.Adj x y → E y x = (E x y)⁻¹) (o : V) :
    ∃ p : V → D, p o = 1 ∧ ∀ x y, Γ.Adj x y → p y = p x * E x y := by
  classical
  choose q hq hu using ht.existsUnique_path o
  refine ⟨fun x => walkProduct E (q x), ?_, fun x y h => ?_⟩
  all_goals dsimp only
  · rw [← hu o _ Walk.IsPath.nil]
    rfl
  by_cases hy : y ∈ (q x).support
  · have h₁ : (q x).takeUntil y hy = q y := hu y _ ((hq x).takeUntil hy)
    have hpath : (Walk.cons h.symm Walk.nil : Γ.Walk y x).IsPath :=
      (Walk.cons_isPath_iff _ _).mpr ⟨Walk.IsPath.nil, by simpa using h.symm.ne⟩
    have h₂ : (q x).dropUntil y hy = Walk.cons h.symm Walk.nil :=
      (ht.existsUnique_path y x).unique ((hq x).dropUntil hy) hpath
    have he := congrArg (walkProduct E) ((q x).take_spec hy)
    rw [walkProduct_append, h₁, h₂] at he
    rw [← he]
    simp [walkProduct, hi x y h]
  rw [← hu y _ ((hq x).concat hy h)]
  simp [walkProduct, Walk.darts_concat, List.concat_eq_append]

end B0192
