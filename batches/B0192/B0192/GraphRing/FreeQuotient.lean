module

public import B0192.GraphRing.Lewin
public import B0192.CrossedProduct.Trivial
public import B0192.Tree.FreeGroup

@[expose] public section

namespace B0192

open MulAction

universe u

variable {ι G K : Type u} [Group G] [DivisionRing K]

def freeGroupAction (f : G →* FreeGroup ι) : TreeAction G where
  V := FreeGroup ι
  graph := freeGroupGraph ι
  isTree := freeGroupGraph_isTree ι
  action := MulAction.compHom (FreeGroup ι) f
  map_adj := by
    rintro g x y ⟨a, h | h⟩
    · exact ⟨a, .inl (show f g * x * FreeGroup.of a = f g * y by rw [mul_assoc, h])⟩
    · exact ⟨a, .inr (show f g * y * FreeGroup.of a = f g * x by rw [mul_assoc, h])⟩
  no_inversion := fun g _ _ => freeGroupGraph_no_inversion (f g)

theorem stabilizer_freeGroupAction (f : G →* FreeGroup ι) (x : (freeGroupAction f).V) :
    stabilizer G x = f.ker := by
  ext g
  let y : FreeGroup ι := x
  change f g * y = y ↔ f g = 1
  exact mul_eq_right

theorem subsingleton_freeGroup_stabilizer (x : (freeGroupAction (MonoidHom.id (FreeGroup ι))).V) :
    Subsingleton (stabilizer (FreeGroup ι) x) := by
  rw [stabilizer_freeGroupAction]
  exact ⟨fun a b => Subtype.ext ((show a.val = 1 from a.2).trans
    (show b.val = 1 from b.2).symm)⟩

theorem isLewin_freeGroup (ι : Type u) : IsLewin (FreeGroup ι) := by
  let T := freeGroupAction (MonoidHom.id (FreeGroup ι))
  apply lewinCombination _ T
  · intro x
    have := subsingleton_freeGroup_stabilizer x
    exact isLewin_of_subsingleton _
  intro x y _
  let M := stabilizer (FreeGroup ι) x ⊓ stabilizer (FreeGroup ι) y
  have := subsingleton_freeGroup_stabilizer x
  have : Subsingleton M := (Subgroup.inclusion_injective
    (show M ≤ stabilizer (FreeGroup ι) x from inf_le_left)).subsingleton
  exact isLocallyCyclic_of_subsingleton _

theorem isHereditarilyHughesFreeEmbeddable_freeGroup (ι : Type u) :
    IsHereditarilyHughesFreeEmbeddable (FreeGroup ι) := by
  apply hereditaryGroupCombination _ (freeGroupAction (MonoidHom.id (FreeGroup ι)))
    (isLewin_freeGroup ι).1
  intro x L
  have := subsingleton_freeGroup_stabilizer x
  exact (isLewin_of_subsingleton L).isHughesFreeEmbeddable

theorem hasHughesFree_of_free_quotient (f : G →* FreeGroup ι) (X : CrossedProduct K G)
    (hk : X.HasHughesFree f.ker) : X.HasHughesFree ⊤ := by
  obtain ⟨D, hd⟩ := hk
  have hg := isLocallyIndicable_of_ker f hd.1 (isLewin_freeGroup ι).1
  let T := freeGroupAction f
  have hv (x : T.V) : X.HasHughesFree (stabilizer G x) := by
    rw [stabilizer_freeGroupAction f x]
    exact ⟨D, hd⟩
  choose i hi using hv
  obtain ⟨⟨U, hu⟩, hf⟩ := graphCombination _ _ T X i hg hi
  exact ⟨_, hf _ hu⟩

theorem isHughesFreeEmbeddable_of_free_quotient (f : G →* FreeGroup ι)
    (hk : IsHughesFreeEmbeddable f.ker) : IsHughesFreeEmbeddable G := by
  refine ⟨isLocallyIndicable_of_ker f hk.1 (isLewin_freeGroup ι).1, fun _ _ X => ?_⟩
  exact hasHughesFree_of_free_quotient f X (X.hasHughesFree_of_restrict _ (hk.2 _ _))

theorem isHereditarilyHughesFreeEmbeddable_of_free_quotient (f : G →* FreeGroup ι)
    (hk : IsHereditarilyHughesFreeEmbeddable f.ker) :
    IsHereditarilyHughesFreeEmbeddable G := by
  let e : f.ker ≃* (⊤ : Subgroup f.ker) := Subgroup.topEquiv.symm
  have hl := isLocallyIndicable_of_injective e.toMonoidHom e.injective (hk ⊤).1
  apply hereditaryGroupCombination _ (freeGroupAction f)
    (isLocallyIndicable_of_ker f hl (isLewin_freeGroup ι).1)
  intro x
  rw [stabilizer_freeGroupAction]
  exact hk

end B0192
