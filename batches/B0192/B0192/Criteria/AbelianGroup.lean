module

public import B0192.Criteria.CommutingSquares.TreeActions
public import B0192.GraphRing.FiniteAlphabet
public import B0192.CrossedProduct.ExtensionClosure

public section

namespace B0192

open CommutingSquares

universe u

variable {G : Type u} [Group G]

theorem isHughesFreeEmbeddable_of_characters (F : Finset (Character G))
    (H : Type u) [Group H] (i : H →* G)
    (h : ∀ x : H, (∀ χ ∈ F, χ (i x) = 1) → x = 1) : IsHughesFreeEmbeddable H := by
  classical
  revert H
  induction F using Finset.induction_on with
  | empty =>
    intro H _ i h
    have he (x : H) := h x (by simp)
    have : Subsingleton H := ⟨fun x y => (he x).trans (he y).symm⟩
    exact (isLewin_of_subsingleton H).isHughesFreeEmbeddable
  | @insert χ F _ ih =>
    intro H _ i h
    let ψ := χ.comp i
    apply isHughesFreeEmbeddable_of_character ψ
    refine ih ψ.ker (i.comp ψ.ker.subtype) ?_
    intro x hx
    apply Subtype.ext
    apply h x.val
    intro φ hφ
    rcases Finset.mem_insert.mp hφ with rfl | hm
    · exact x.2
    exact hx φ hm

theorem isHereditarilyHughesFreeEmbeddable_of_commutative
    (ht : IsTorsionFreeGroup G) (hc : ∀ x y : G, x * y = y * x) :
    IsHereditarilyHughesFreeEmbeddable G := by
  apply isHereditarilyHughesFreeEmbeddable_iff_fg.mpr
  intro L hl
  let _ : IsMulFG L := hl
  have ha (a b : L) : a * b = b * a := Subtype.ext (hc a.val b.val)
  obtain ⟨F, _, hf⟩ := CommutingSquares.finite_separation (Set.univ : Set (Character L))
    (fun x hx => by
      obtain ⟨χ, hχ⟩ := CommutingSquares.exists_character (isTorsionFreeGroup_subgroup ht L)
        ha x hx
      exact ⟨χ, Set.mem_univ _, hχ⟩)
  exact isHughesFreeEmbeddable_of_characters F L (MonoidHom.id L) hf


end B0192
