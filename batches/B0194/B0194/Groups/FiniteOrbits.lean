module

public import B0194.Rank.StabilizerMinimum

@[expose] public noncomputable section

namespace B0194.TreeAction

open scoped Classical

universe u

variable {G : Type u} [Group G] (T : TreeAction G)

def HasFiniteSuborbits : Prop :=
  ∀ x y : T.V, T.graph.Adj x y → (Set.range fun g : T.stab x => (g : G) • y).Finite

theorem hasFiniteSuborbits_of_locallyFinite (h : ∀ x, (T.graph.neighborSet x).Finite) :
    T.HasFiniteSuborbits := by
  intro x y he
  refine (h x).subset ?_
  rintro _ ⟨g, rfl⟩
  have ha := T.adj_smul (g : G) he
  rw [show (g : G) • x = x from g.2] at ha
  exact ha

variable {T}

theorem finiteIndex_of_orbit (x : T.V) (p : T.Position) (K : Subgroup (T.stab x))
    (hf : (Set.range fun g : T.stab x => (g : G) • p).Finite)
    (hk : ∀ g : T.stab x, (g : G) • p = p → g ∈ K) : K.FiniteIndex := by
  let S := Set.range fun g : T.stab x => (g : G) • p
  let F : (T.stab x ⧸ K) → S := fun q => ⟨(q.out : G) • p, q.out, rfl⟩
  have hi : Function.Injective F := by
    intro a b hab
    have he : (a.out : G) • p = (b.out : G) • p := congrArg Subtype.val hab
    have he' : ((a.out : T.stab x) : T.stab x ⧸ K) = (b.out : T.stab x) := by
      apply QuotientGroup.eq.mpr
      apply hk
      change ((a.out : G)⁻¹ * (b.out : G)) • p = p
      rw [mul_smul, ← he, inv_smul_smul]
    exact a.out_eq.symm.trans (he'.trans b.out_eq)
  have : Finite S := hf.to_subtype
  have : Finite (T.stab x ⧸ K) := Finite.of_injective F hi
  exact ⟨Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩⟩

end B0194.TreeAction
