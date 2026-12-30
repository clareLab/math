module

public import B0194.Groups.AmalgamatedProduct
public import Mathlib.Algebra.Group.Action.Sum

@[expose] public noncomputable section

namespace B0194.AmalgamatedProduct

open SimpleGraph Monoid
open scoped Classical

universe u

variable {G H : Type u} [Group G] [Group H] (φ : Bool → H →* G)

def graph : SimpleGraph (Vertex φ) where
  Adj v w := ∃ x, (v = left φ x ∧ w = right φ x) ∨ (v = right φ x ∧ w = left φ x)
  symm := ⟨by
    rintro v w ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨x, Or.inr ⟨rfl, rfl⟩⟩
    exact ⟨x, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨by
    rintro v ⟨x, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;> cases h⟩

theorem adj (x : GroupProduct φ) : (graph φ).Adj (left φ x) (right φ x) :=
  ⟨x, Or.inl ⟨rfl, rfl⟩⟩

theorem coset_mul (b : Bool) (x : GroupProduct φ) (g : G) :
    (↑(x * factor φ b g) : Side φ b) = ↑x := by
  symm
  apply QuotientGroup.eq.mpr
  rw [inv_mul_cancel_left]
  exact ⟨g, rfl⟩

theorem reachable_left (x : GroupProduct φ) :
    ∀ y, (graph φ).Reachable (left φ y) (left φ (y * x)) := by
  induction x using PushoutI.induction_on with
  | of b g =>
    intro y
    cases b
    · exact (show left φ y = left φ (y * factor φ false g) from
        congrArg Sum.inl (coset_mul φ false y g).symm) ▸ Reachable.rfl
    have he : right φ (y * factor φ true g) = right φ y :=
      congrArg Sum.inr (coset_mul φ true y g)
    have ht := (adj φ (y * factor φ true g)).symm.reachable
    rw [he] at ht
    exact (adj φ y).reachable.trans ht
  | base h =>
    intro y
    rw [← PushoutI.of_apply_eq_base φ false]
    have he : left φ (y * factor φ false (φ false h)) = left φ y :=
      congrArg Sum.inl (coset_mul φ false y _)
    rw [show left φ (y * PushoutI.of (φ := φ) false (φ false h)) = _ from he]
  | mul x z hx hz =>
    intro y
    rw [← mul_assoc]
    exact (hx y).trans (hz _)

theorem connected : (graph φ).Connected := by
  have h (x : GroupProduct φ) : (graph φ).Reachable (left φ 1) (left φ x) := by
    simpa only [one_mul] using reachable_left φ x 1
  have he (v : Vertex φ) : (graph φ).Reachable (left φ 1) v := by
    rcases v with v | v
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective v
      exact h x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective v
    exact (h x).trans (adj φ x).reachable
  exact ⟨fun v w => (he v).symm.trans (he w)⟩

theorem bridge (x : GroupProduct φ) : (graph φ).IsBridge s(left φ x, right φ x) := by
  have he (g : GroupProduct φ) (hn : s(left φ g, right φ g) ≠ s(left φ x, right φ x)) :
      count φ x (right φ g) = count φ x (left φ g) := by
    have hne : (↑g : GroupProduct φ ⧸ (edge φ).range) ≠ ↑x := by
      intro h
      obtain ⟨hl, hr⟩ := endpoints_eq φ h
      exact hn (by rw [hl, hr])
    rw [count_right, ite_eq_right hne, mul_one]
  let D := (graph φ).deleteEdges {s(left φ x, right φ x)}
  have hc (v w : Vertex φ) (h : D.Adj v w) : count φ x v = count φ x w := by
    have hn : s(v, w) ≠ s(left φ x, right φ x) := fun e => h.2 ⟨e, h.1.ne⟩
    obtain ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h.1
    · exact (he g hn).symm
    exact he g (by rwa [Sym2.eq_swap])
  have ht (w) (h : D.Reachable (left φ x) w) : count φ x (left φ x) = count φ x w := by
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (hc _ _ h)
  rw [isBridge_iff]
  intro h
  have hh := ht _ h
  rw [count_right, ite_eq_left rfl] at hh
  exact one_ne_zero (show (1 : ℤ) = 0 from
    congrArg Multiplicative.toAdd (mul_eq_left.mp hh.symm))

def tree : TreeAction (GroupProduct φ) where
  V := Vertex φ
  graph := graph φ
  isTree := by
    refine ⟨connected φ, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
    rintro v w ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact bridge φ x
    rw [Sym2.eq_swap]
    exact bridge φ x
  act := inferInstance
  adj_smul := by
    rintro g v w ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact adj φ (g * x)
    exact (adj φ (g * x)).symm
  not_inversion := by
    rintro g v w ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ h <;> cases h

end B0194.AmalgamatedProduct
