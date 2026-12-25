module

public import B0127.Groups.Folner
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.ZMod.Defs

@[expose] public section

namespace B0127.Groups

open scoped Classical

namespace FolnerCondition

theorem of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (hG : FolnerCondition G) :
    FolnerCondition H := by
  intro F ε hε
  obtain ⟨A, hA0, hA⟩ := hG (F.map e.symm.toEquiv.toEmbedding) ε hε
  refine ⟨A.map e.toEquiv.toEmbedding, hA0.map, fun h hh => ?_⟩
  have hmem : ∀ x : G, e x ∈ A.map e.toEquiv.toEmbedding ↔ x ∈ A := fun x => by
    rw [Finset.mem_map]
    exact ⟨fun ⟨y, hy, he⟩ => e.injective he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hf : (A.map e.toEquiv.toEmbedding).filter (fun a => h * a ∉ A.map e.toEquiv.toEmbedding) =
      (A.filter fun a => e.symm h * a ∉ A).map e.toEquiv.toEmbedding := by
    rw [Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun x _ => ?_
    show ¬ h * e x ∈ A.map e.toEquiv.toEmbedding ↔ ¬ e.symm h * x ∈ A
    rw [show h * e x = e (e.symm h * x) by rw [map_mul, MulEquiv.apply_symm_apply], hmem]
  rw [hf, Finset.card_map, Finset.card_map]
  exact hA _ (Finset.mem_map_of_mem _ hh)

theorem of_finite {G : Type*} [Group G] [Finite G] : FolnerCondition G := by
  have := Fintype.ofFinite G
  intro F ε hε
  refine ⟨Finset.univ, Finset.univ_nonempty, fun g _ => ?_⟩
  rw [Finset.filter_false_of_mem fun a _ => not_not.mpr (Finset.mem_univ (g * a)),
    Finset.card_empty, Nat.cast_zero]
  positivity

theorem prod {G : Type*} [Group G] (hG : FolnerCondition G) : FolnerCondition (G × G) := by
  let e : (MonoidHom.snd G G).ker ≃* G :=
    { toFun := fun n => n.1.1
      invFun := fun g => ⟨(g, 1), MonoidHom.mem_ker.mpr rfl⟩
      left_inv := fun n => by
        have h2 : n.1.2 = 1 := n.2
        exact Subtype.ext (Prod.ext rfl h2.symm)
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact of_normal _ (of_mulEquiv e.symm hG) (of_mulEquiv
    (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd G G) Prod.snd_surjective).symm hG)

end FolnerCondition

section Wreath

variable (G : Type*) [Group G]

theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

def swapHom : Multiplicative (ZMod 2) →* MulAut (G × G) where
  toFun s := if Multiplicative.toAdd s = 0 then 1 else MulEquiv.prodComm
  map_one' := by simp
  map_mul' s t := by
    have hpc : (MulEquiv.prodComm : MulAut (G × G)) * MulEquiv.prodComm = 1 :=
      MulEquiv.ext fun _ => rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : ¬ (1 : ZMod 2) = 0 := by decide
    rcases zmod_two_cases (Multiplicative.toAdd s) with hs | hs <;>
      rcases zmod_two_cases (Multiplicative.toAdd t) with ht | ht <;>
      simp [toAdd_mul, hs, ht, hpc, h11, h10]

abbrev Wreath : Type _ := SemidirectProduct (G × G) (Multiplicative (ZMod 2)) (swapHom G)

theorem FolnerCondition.wreath (hG : FolnerCondition G) : FolnerCondition (Wreath G) := by
  have e : G × G ≃* (SemidirectProduct.rightHom (φ := swapHom G)).ker :=
    (MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
      (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)
  exact FolnerCondition.of_normal _ (FolnerCondition.of_mulEquiv e hG.prod)
    (FolnerCondition.of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective _
      SemidirectProduct.rightHom_surjective).symm
      (@FolnerCondition.of_finite _ _ (Finite.of_equiv (ZMod 2) Multiplicative.ofAdd)))

end Wreath

end B0127.Groups
