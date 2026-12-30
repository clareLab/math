module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.Group.Equiv.Defs

@[expose] public section

namespace B0192

open SimpleGraph

variable {V : Type*} {Γ : SimpleGraph V} {W : V → Type*} [∀ x, AddCommGroup (W x)]
  (R : ∀ {x y}, Γ.Adj x y → W x ≃+ W y)

def walkTransport {x y : V} : Γ.Walk x y → W x ≃+ W y
  | .nil => AddEquiv.refl _
  | .cons h p => (R h).trans (walkTransport p)

theorem walkTransport_append {x y z : V} (p : Γ.Walk x y) (q : Γ.Walk y z) :
    walkTransport R (p.append q) = (walkTransport R p).trans (walkTransport R q) := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [Walk.cons_append, walkTransport, ih, walkTransport]
    rfl

theorem walkTransport_concat {x y z : V} (p : Γ.Walk x y) (h : Γ.Adj y z) :
    walkTransport R (p.concat h) = (walkTransport R p).trans (R h) := by
  exact walkTransport_append R p (Walk.cons h .nil)

theorem exists_treeTransport (ht : Γ.IsTree) (o : V)
    (hr : ∀ {x y} (h : Γ.Adj x y), R h.symm = (R h).symm) :
    ∃ k : ∀ x, W o ≃+ W x, k o = AddEquiv.refl (W o) ∧
      ∀ x y (h : Γ.Adj x y), (k x).trans (R h) = k y := by
  classical
  choose p hp hu using ht.existsUnique_path o
  refine ⟨fun x => walkTransport R (p x), ?_, fun x y h => ?_⟩
  all_goals dsimp only
  · have he : Walk.nil = p o := hu o _ Walk.IsPath.nil
    rw [← he]
    rfl
  by_cases hy : y ∈ (p x).support
  · have h₁ : (p x).takeUntil y hy = p y := hu y _ ((hp x).takeUntil hy)
    have hpath : (Walk.cons h.symm Walk.nil : Γ.Walk y x).IsPath :=
      (Walk.cons_isPath_iff _ _).mpr ⟨Walk.IsPath.nil, by simpa using h.symm.ne⟩
    have h₂ : (p x).dropUntil y hy = Walk.cons h.symm Walk.nil :=
      (ht.existsUnique_path y x).unique ((hp x).dropUntil hy) hpath
    have he := congrArg (walkTransport R) ((p x).take_spec hy)
    rw [walkTransport_append, h₁, h₂] at he
    rw [← he, walkTransport, walkTransport, hr h]
    exact AddEquiv.ext fun a => (R h).apply_symm_apply _
  · have he := hu y _ ((hp x).concat hy h)
    rw [← he, walkTransport_concat]

end B0192
