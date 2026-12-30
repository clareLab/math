module

public import B0192.GraphRing.HNN
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

public section

namespace B0192

universe u

open MulAction

variable {G D : Type u} [Group G] [Group D]

theorem isLocallyCyclic_of_injective (f : D →* G) (hf : Function.Injective f)
    (hg : IsLocallyCyclic G) : IsLocallyCyclic D := by
  intro L hl
  let e := L.equivMapOfInjective f hf
  let _ : IsMulFG L := hl
  have hm : (L.map f).FG := IsMulFG.of_surjective _ (f.subgroupMap_surjective L)
  have := hg _ hm
  exact isCyclic_of_surjective e.symm e.symm.surjective

theorem lewin_subgroups_of_free_stabilizers (T : TreeAction G)
    (hv : ∀ x : T.V, IsFreeGroup (stabilizer G x))
    (he : ∀ x y : T.V, T.graph.Adj x y →
      IsLocallyCyclic ↥(stabilizer G x ⊓ stabilizer G y)) (H : Subgroup G) : IsLewin H := by
  apply lewinCombination H (T.restrict H)
  · intro x
    change T.V at x
    have := hv x
    let e := (IsFreeGroup.mulEquiv (stabilizer G x)).symm
    exact isLewin_of_injective_freeGroup (e.toMonoidHom.comp (stabilizerInclusion T H x))
      (e.injective.comp (stabilizerInclusion_injective T H x))
  intro x y h
  change T.V at x y
  let M := stabilizer H x ⊓ stabilizer H y
  let N := stabilizer G x ⊓ stabilizer G y
  let f := (H.subtype.comp M.subtype).codRestrict N (fun z => ⟨z.2.1, z.2.2⟩)
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : N => z.val) h))
  exact isLocallyCyclic_of_injective f hf (he x y h)

theorem IsHNN.lewin_subgroups {l : D →* G} {t : G} {R : D → D → Prop}
    (h : IsHNN l t R) (hl : Function.Injective l) [IsFreeGroup D]
    (L : Subgroup G) [IsCyclic L] (hL : ∀ a b, R a b → l a ∈ L) :
    ∀ H : Subgroup G, IsLewin H :=
  lewin_subgroups_of_free_stabilizers h.treeAction
    (fun x => IsFreeGroup.ofMulEquiv (h.stabilizer_equiv hl x).some) (h.locallyCyclic L hL)

theorem IsAmalgam.lewin_subgroups {A B : Type u} [Group A] [Group B]
    [IsFreeGroup A] [IsFreeGroup B] {l : A →* G} {r : B →* G} {a : A} {b : B}
    (h : IsAmalgam l r a b) (hl : Function.Injective l) (hr : Function.Injective r) :
    ∀ H : Subgroup G, IsLewin H := by
  let L := l.range
  let R := r.range
  have hv := cosetTree_stabilizer h.isTree (P := @IsFreeGroup)
    (fun e h => IsFreeGroup.ofMulEquiv e) (IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hl))
      (IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hr))
  apply lewin_subgroups_of_free_stabilizers (cosetTreeAction L R h.isTree) hv
  have hc : IsCyclic ↥(L ⊓ R) := by
    unfold L R
    rw [h.intersection]
    infer_instance
  have he (g : G) :
      IsLocallyCyclic ↥(stabilizer G (leftVertex L R g) ⊓ stabilizer G (rightVertex L R g)) := by
    rw [stabilizer_leftVertex, stabilizer_rightVertex,
      ← Subgroup.map_inf _ _ (MulAut.conj g).toMonoidHom (MulAut.conj g).injective]
    let e := (L ⊓ R).equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
    have := isCyclic_of_surjective e e.surjective
    exact fun _ _ => inferInstance
  change ∀ x y, (cosetGraph L R).Adj x y →
    IsLocallyCyclic ↥(stabilizer G x ⊓ stabilizer G y)
  rintro x y ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact he g
  · rw [inf_comm]; exact he g

end B0192
