module

public import B0192.Descent.FreeEdges
public import B0192.Descent.Relabel
public import B0192.GraphRing.FreeProductRelator
public import B0192.GraphRing.FiniteAlphabet
public import B0192.CrossedProduct.GroupAlgebra

public section

namespace B0192

open Monoid.Coprod MulAction

universe u

variable {G H A B K : Type u} [Group G] [Group H] [Group A] [Group B] [DivisionRing K]

theorem HasLinnellDivisionRings.of_equiv (e : G ≃* H) (h : HasLinnellDivisionRings K G) :
    HasLinnellDivisionRings K H := fun X => X.hasUniqueLinnell_of_relabel e (h _)

theorem HasLinnellDivisionRings.representation (h : HasLinnellDivisionRings K G) :
    ∃ (D : Type u) (_ : DivisionRing D) (ρ : G →* D), Function.Injective ρ := by
  let X := groupAlgebra K G
  obtain ⟨i, hi, -⟩ := h X
  let f : MonoidAlgebra K G →+* i.D := X.totalMap i
  have hf : Function.Injective f := fun _ _ he => congrArg Subtype.val (hi.1 he)
  exact ⟨i.D, inferInstance, f.toMonoidHom.comp (MonoidAlgebra.of K G),
    hf.comp MonoidAlgebra.of_injective⟩

theorem virtualIndicability_and_linnell_of_hughesFree (K : Type u) [DivisionRing K]
    (hg : IsHughesFreeEmbeddable G) :
    IsVirtuallyLocallyIndicable G ∧ HasLinnellDivisionRings K G := by
  have ht := isLocallyIndicable_of_injective _ (⊤ : Subgroup G).subtype_injective hg.1
  refine ⟨⟨⊤, inferInstance, inferInstance, ht⟩, fun X => ?_⟩
  obtain ⟨i, hi⟩ := hg.2 K X
  exact X.hasUniqueLinnell_of_finiteIndex ht (X.isLinnell_of_isHughesFree hi)

theorem virtualIndicability_and_linnell_of_equiv (e : G ≃* H)
    (h : IsVirtuallyLocallyIndicable G ∧ HasLinnellDivisionRings K G) :
    IsVirtuallyLocallyIndicable H ∧ HasLinnellDivisionRings K H :=
  ⟨h.1.of_injective e.symm.toMonoidHom e.symm.injective, h.2.of_equiv e⟩

theorem virtualIndicability_and_linnell_coprod [IsMulFG (Monoid.Coprod A B)]
    (ht : IsTorsionFreeGroup (Monoid.Coprod A B))
    (ha : IsVirtuallyLocallyIndicable A ∧ HasLinnellDivisionRings K A)
    (hb : IsVirtuallyLocallyIndicable B ∧ HasLinnellDivisionRings K B) :
    IsVirtuallyLocallyIndicable (Monoid.Coprod A B) ∧
      HasLinnellDivisionRings K (Monoid.Coprod A B) := by
  let h := isAmalgam_coprod (A := A) (B := B)
  let P (D : Type u) [Group D] := IsVirtuallyLocallyIndicable D ∧ HasLinnellDivisionRings K D
  have hv : ∀ v : h.tree.V, P (stabilizer (Monoid.Coprod A B) v) :=
    cosetTree_stabilizer h.isTree (P := @P)
      (fun e => virtualIndicability_and_linnell_of_equiv e)
      (virtualIndicability_and_linnell_of_equiv (MonoidHom.ofInjective inl_injective) ha)
      (virtualIndicability_and_linnell_of_equiv (MonoidHom.ofInjective inr_injective) hb)
  refine ⟨h.freeOnEdges.virtuallyLocallyIndicable_of_fg (fun v => (hv v).1), fun X => ?_⟩
  have hi (v : h.tree.V) : ∃ i : DivRep (X.sub (stabilizer (Monoid.Coprod A B) v)),
      X.IsLinnell _ i := by
    obtain ⟨i, hi, -⟩ := (hv v).2 (X.restrict _)
    exact ⟨_, X.isLinnell_of_restrict _ hi⟩
  choose i he using hi
  exact h.freeOnEdges.hasUniqueLinnell ht (fun v => (hv v).1) X i he

theorem freeProduct_retraction (e : Monoid.Coprod A B ≃* G)
    (q : B →* H) (s : H →* B) (hs : ∀ y, q (s y) = y) :
    ∃ (f : G →* Monoid.Coprod A H) (t : Monoid.Coprod A H →* G), ∀ x, f (t x) = x := by
  let f := (lift inl ((inr : H →* Monoid.Coprod A H).comp q)).comp e.symm.toMonoidHom
  let t := e.toMonoidHom.comp (lift inl ((inr : B →* Monoid.Coprod A B).comp s))
  refine ⟨f, t, fun x => ?_⟩
  refine Monoid.Coprod.induction_on x ?_ ?_ ?_
  · intro a
    simp [f, t]
  · intro b
    simp [f, t, hs]
  intro a b ha hb
  rw [map_mul, map_mul, ha, hb]

end B0192
