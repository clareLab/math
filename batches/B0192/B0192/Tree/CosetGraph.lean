module

public import B0192.Propositions
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace B0192

open SimpleGraph

universe u

variable {G : Type u} [Group G] (L R : Subgroup G)

abbrev CosetVertex := (G ⧸ L) ⊕ (G ⧸ R)

def leftVertex (g : G) : CosetVertex L R := .inl ↑g

def rightVertex (g : G) : CosetVertex L R := .inr ↑g

def cosetGraph : SimpleGraph (CosetVertex L R) where
  Adj x y := ∃ g, (x = leftVertex L R g ∧ y = rightVertex L R g) ∨
    (x = rightVertex L R g ∧ y = leftVertex L R g)
  symm := by
    constructor
    rintro x y ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨g, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨g, Or.inl ⟨rfl, rfl⟩⟩
  loopless := by
    constructor
    rintro x ⟨g, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;> cases h

theorem cosetGraph_adj (x : G) : (cosetGraph L R).Adj (leftVertex L R x) (rightVertex L R x) :=
  ⟨x, Or.inl ⟨rfl, rfl⟩⟩

theorem cosetGraph_connected
    (h : ∀ P : G → Prop, (∀ g ∈ L, P g) → (∀ g ∈ R, P g) →
      (∀ a b, P a → P b → P (a * b)) → ∀ g, P g) :
    (cosetGraph L R).Connected := by
  let Γ := cosetGraph L R
  let P (g : G) := ∀ a : G, Γ.Reachable (leftVertex L R a) (leftVertex L R (a * g))
  have hp : ∀ g, P g := by
    apply h P
    · intro g hg a
      unfold leftVertex
      rw [QuotientGroup.mk_mul_of_mem a hg]
    · intro g hg a
      have he : rightVertex L R (a * g) = rightVertex L R a :=
        congrArg Sum.inr (QuotientGroup.mk_mul_of_mem a hg)
      exact (cosetGraph_adj L R a).reachable.trans
        (he ▸ (cosetGraph_adj L R (a * g)).symm.reachable)
    · intro a b ha hb c
      rw [← mul_assoc]
      exact (ha c).trans (hb _)
  have hc : ∀ v, Γ.Reachable (leftVertex L R 1) v := by
    rintro (v | v)
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
      change Γ.Reachable (leftVertex L R 1) (leftVertex L R g)
      simpa only [one_mul] using hp g 1
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
      exact (show Γ.Reachable (leftVertex L R 1) (leftVertex L R g) by
        simpa only [one_mul] using hp g 1).trans
        (cosetGraph_adj L R g).reachable
  exact { preconnected := fun x y => (hc x).symm.trans (hc y)
          nonempty := ⟨leftVertex L R 1⟩ }

def HasCosetPotential : Prop :=
  ∀ c : G → ℤ, (∀ g, ∀ h ∈ L ⊓ R, c (g * h) = c g) →
    ∃ p : G → ℤ, (∀ g, ∀ h ∈ L, p (g * h) = p g) ∧
      ∀ g, ∀ h ∈ R, p (g * h) + c (g * h) = p g + c g

theorem cosetGraph_acyclic (hp : HasCosetPotential L R) : (cosetGraph L R).IsAcyclic := by
  classical
  have hb (g : G) : (cosetGraph L R).IsBridge s(leftVertex L R g, rightVertex L R g) := by
    let e (x) := s(leftVertex L R x, rightVertex L R x)
    let c (x) : ℤ := if e x = e g then 1 else 0
    obtain ⟨p, hl, hr⟩ := hp c (by
      intro x h hh
      unfold c e leftVertex rightVertex
      rw [QuotientGroup.mk_mul_of_mem x hh.1, QuotientGroup.mk_mul_of_mem x hh.2])
    let f : CosetVertex L R → ℤ := Sum.elim (fun x => p x.out) (fun x => p x.out + c x.out)
    have h₁ (x) : f (leftVertex L R x) = p x := by
      obtain ⟨h, he⟩ := QuotientGroup.mk_out_eq_mul (s := L) x
      exact (congrArg p he).trans (hl x h h.2)
    have h₂ (x) : f (rightVertex L R x) = p x + c x := by
      obtain ⟨h, he⟩ := QuotientGroup.mk_out_eq_mul (s := R) x
      exact (congrArg (fun y => p y + c y) he).trans (hr x h h.2)
    let Δ := (cosetGraph L R).deleteEdges {e g}
    have hf {x y} (h : Δ.Adj x y) : f x = f y := by
      obtain ⟨⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hn⟩ := deleteEdges_adj.mp h
      · rw [h₁, h₂, show c a = 0 from ite_eq_right hn, add_zero]
      rw [Sym2.eq_swap] at hn
      rw [h₂, h₁, show c a = 0 from ite_eq_right hn, add_zero]
    have he (x y) (q : Δ.Walk x y) : f x = f y := by
      induction q with
      | nil => rfl
      | cons h q ih => exact (hf h).trans ih
    rw [isBridge_iff]
    rintro ⟨q⟩
    have hh := he _ _ q
    rw [h₁, h₂, show c g = 1 from ite_eq_left rfl] at hh
    omega
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  rintro x y ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hb g
  · rw [Sym2.eq_swap]; exact hb g

def cosetTreeAction (ht : (cosetGraph L R).IsTree) : TreeAction G where
  V := CosetVertex L R
  graph := cosetGraph L R
  isTree := ht
  action := inferInstance
  map_adj := by
    rintro g x y ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨g * a, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨g * a, Or.inr ⟨rfl, rfl⟩⟩
  no_inversion := by
    rintro g x y ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ h <;> cases h

end B0192
