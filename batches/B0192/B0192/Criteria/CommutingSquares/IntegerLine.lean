module

public import B0192.Propositions
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0192.IntegerLine

open SimpleGraph

universe u

def graph : SimpleGraph (ULift.{u} ℤ) where
  Adj x y := x.down + 1 = y.down ∨ y.down + 1 = x.down
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by omega⟩

theorem reachable (x : ULift.{u} ℤ) : graph.Reachable (.up 0) x := by
  obtain ⟨z⟩ := x
  induction z using Int.induction_on with
  | zero => exact .refl _
  | succ n ih =>
    exact ih.trans (show graph.{u}.Adj (.up (n : ℤ)) (.up ((n : ℤ) + 1)) from
      Or.inl rfl).reachable
  | pred n ih =>
    exact ih.trans (show graph.{u}.Adj (.up (-(n : ℤ))) (.up (-(n : ℤ) - 1)) from
      Or.inr (sub_add_cancel _ _)).reachable

theorem bridge (x y : ULift.{u} ℤ) (h : x.down + 1 = y.down) :
    graph.IsBridge s(x, y) := by
  let Γ := graph.deleteEdges {s(x, y)}
  have step (a b : ULift.{u} ℤ) (hab : Γ.Adj a b) (ha : a.down ≤ x.down) :
      b.down ≤ x.down := by
    obtain ⟨he, hn⟩ := deleteEdges_adj.mp hab
    change a.down + 1 = b.down ∨ b.down + 1 = a.down at he
    by_contra! hb
    have ea : a = x := by apply ULift.ext; omega
    have eb : b = y := by apply ULift.ext; omega
    exact hn (by rw [ea, eb]; exact Set.mem_singleton _)
  have path (a b : ULift.{u} ℤ) (p : Γ.Walk a b) (ha : a.down ≤ x.down) :
      b.down ≤ x.down := by
    induction p with
    | nil => exact ha
    | cons h _ ih => exact ih (step _ _ h ha)
  rw [isBridge_iff]
  rintro ⟨p⟩
  have := path _ _ p le_rfl
  omega

theorem isTree : graph.{u}.IsTree := by
  refine { preconnected := fun x y => (reachable x).symm.trans (reachable y)
           nonempty := inferInstance
           isAcyclic := isAcyclic_iff_forall_adj_isBridge.mpr ?_ }
  intro x y h
  rcases h with h | h
  · exact bridge x y h
  rw [Sym2.eq_swap]
  exact bridge y x h

variable {G : Type u} [Group G]

def action (ε c : G → ℤ) (he : ∀ g, ε g = 1 ∨ ε g = -1)
    (h₁ : ε 1 = 1) (hm : ∀ g h, ε (g * h) = ε g * ε h)
    (hc : ∀ g h, c (g * h) = c g + ε g * c h) : TreeAction G where
  V := ULift.{u} ℤ
  graph := graph
  isTree := isTree
  action :=
    { smul := fun g x => ULift.up (2 * c g + ε g * x.down)
      one_smul := by
        intro x
        have h := hc 1 1
        rw [one_mul, h₁, one_mul] at h
        apply ULift.ext
        change 2 * c 1 + ε 1 * x.down = x.down
        rw [h₁, one_mul]
        omega
      mul_smul := by
        intro g h x
        apply ULift.ext
        change 2 * c (g * h) + ε (g * h) * x.down =
          2 * c g + ε g * (2 * c h + ε h * x.down)
        rw [hm, hc]
        ring }
  map_adj := by
    intro g x y h
    change x.down + 1 = y.down ∨ y.down + 1 = x.down at h
    change 2 * c g + ε g * x.down + 1 = 2 * c g + ε g * y.down ∨
      2 * c g + ε g * y.down + 1 = 2 * c g + ε g * x.down
    rcases he g with hg | hg <;> rw [hg] <;> omega
  no_inversion := by
    intro g x y h hx _
    have ha := congrArg ULift.down hx
    change 2 * c g + ε g * x.down = y.down at ha
    change x.down + 1 = y.down ∨ y.down + 1 = x.down at h
    rcases he g with hg | hg <;> rw [hg] at ha <;> omega

end B0192.IntegerLine
