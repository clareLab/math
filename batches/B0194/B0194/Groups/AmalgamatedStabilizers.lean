module

public import B0194.Groups.AmalgamatedTree

@[expose] public noncomputable section

namespace B0194.AmalgamatedProduct

open Monoid MulAction

universe u

variable {G H : Type u} [Group G] [Group H] {φ : Bool → H →* G}
  (hi : ∀ b, Function.Injective (φ b))

include hi

theorem stabilizer_equiv (b : Bool) (x : Side φ b) :
    Nonempty (G ≃* stabilizer (GroupProduct φ) x) := by
  let i := factor φ b
  have hf : Function.Injective i := PushoutI.of_injective (φ := φ) hi b
  let e := MulEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have he : (↑g : Side φ b) = g • (↑(1 : GroupProduct φ) : Side φ b) :=
    congrArg (fun z : GroupProduct φ => (↑z : Side φ b)) (mul_one g).symm
  exact ⟨(e.trans (MulEquiv.subgroupCongr (stabilizer_quotient i.range).symm)).trans
    (stabilizerEquivStabilizer he)⟩

theorem vertex_equiv (x : (tree φ).V) : Nonempty (G ≃* (tree φ).stab x) := by
  rcases x with v | v
  · have he : (tree φ).stab (Sum.inl v) = stabilizer (GroupProduct φ) v := by
      ext g
      change Sum.inl (β := Side φ true) (g • v) = Sum.inl v ↔ g • v = v
      exact ⟨Sum.inl.inj, congrArg _⟩
    rw [he]
    exact stabilizer_equiv hi false v
  have he : (tree φ).stab (Sum.inr v) = stabilizer (GroupProduct φ) v := by
    ext g
    change Sum.inr (α := Side φ false) (g • v) = Sum.inr v ↔ g • v = v
    exact ⟨Sum.inr.inj, congrArg _⟩
  rw [he]
  exact stabilizer_equiv hi true v

theorem of_treeClosed {P : GroupClass.{u}} (he : IsoClosed P) (ht : TreeClosed P)
    (hg : P G) : P (GroupProduct φ) := by
  apply ht _ (tree φ)
  intro x
  obtain ⟨e⟩ := vertex_equiv hi x
  exact he _ _ e hg

theorem classT_isTorsionFree (hg : ClassT G ∧ IsTorsionFree G) :
    ClassT (GroupProduct φ) ∧ IsTorsionFree (GroupProduct φ) :=
  ⟨of_treeClosed hi classT_isoClosed classT_treeClosed hg.1,
    of_treeClosed hi isTorsionFree_isoClosed isTorsionFree_treeClosed hg.2⟩

end B0194.AmalgamatedProduct
