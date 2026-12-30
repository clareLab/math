module

public import B0192.GraphRing.FreeQuotient
public import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace B0192

open MulAction

universe u

variable {ι G : Type u} [Group G]

theorem isLewin_of_injective_freeGroup (f : G →* FreeGroup ι) (hf : Function.Injective f) :
    IsLewin G := by
  let T := freeGroupAction f
  have hs (x : T.V) : Subsingleton (stabilizer G x) := by
    rw [stabilizer_freeGroupAction f x]
    exact ⟨fun a b => Subtype.ext (hf ((MonoidHom.mem_ker.mp a.2).trans
      (MonoidHom.mem_ker.mp b.2).symm))⟩
  refine lewinCombination _ T (fun x => @isLewin_of_subsingleton _ _ (hs x)) ?_
  intro x y _
  let M := stabilizer G x ⊓ stabilizer G y
  have := hs x
  have : Subsingleton M :=
    (Subgroup.inclusion_injective (show M ≤ stabilizer G x from inf_le_left)).subsingleton
  exact isLocallyCyclic_of_subsingleton _

theorem lewin_subgroups_of_retraction {r : FreeGroup ι} (φ : FreeGroup ι →* FreeGroup ι)
    (hr : φ r = 1)
    (h : ∀ a, let q := QuotientGroup.mk' (Subgroup.normalClosure {r})
      q (φ (FreeGroup.of a)) = q (FreeGroup.of a)) :
    ∀ H : Subgroup (FreeGroup ι ⧸ Subgroup.normalClosure {r}), IsLewin H := by
  let N := Subgroup.normalClosure {r}
  let q := QuotientGroup.mk' N
  have hn : N ≤ φ.ker := Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr hr))
  let s := QuotientGroup.lift N φ hn
  have he : q.comp φ = q := FreeGroup.ext_hom _ _ h
  have hl (x : FreeGroup ι ⧸ N) : q (s x) = x := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    exact DFunLike.congr_fun he y
  intro H
  exact isLewin_of_injective_freeGroup (s.comp H.subtype)
    ((Function.LeftInverse.injective hl).comp H.subtype_injective)

theorem lewin_subgroups_of_generator_elimination (a : ι) (w r : FreeGroup ι)
    (hw : w ∈ Subgroup.closure (FreeGroup.of '' {b : ι | b ≠ a}))
    (hr : Subgroup.normalClosure {r} =
      Subgroup.normalClosure {FreeGroup.of a * w⁻¹}) :
    ∀ H : Subgroup (FreeGroup ι ⧸ Subgroup.normalClosure {r}), IsLewin H := by
  classical
  let φ := FreeGroup.lift (fun b => if b = a then w else FreeGroup.of b)
  have he (b) : φ (FreeGroup.of b) = if b = a then w else FreeGroup.of b :=
    FreeGroup.lift_apply_of
  have hf : φ w = w := by
    suffices ∀ z ∈ Subgroup.closure (FreeGroup.of '' {b : ι | b ≠ a}), φ z = z from
      this w hw
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      exact (he b).trans (ite_eq_right hb)
    | one => exact map_one φ
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    | inv x _ hx => rw [map_inv, hx]
  have hn : Subgroup.normalClosure {r} ≤ φ.ker := by
    rw [hr]
    apply Subgroup.normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change φ (FreeGroup.of a * w⁻¹) = 1
    rw [map_mul, map_inv, hf, he, ite_eq_left rfl, mul_inv_cancel]
  apply lewin_subgroups_of_retraction φ
    (MonoidHom.mem_ker.mp (hn (Subgroup.subset_normalClosure (Set.mem_singleton r))))
  intro b q
  rw [he]
  split
  · next hb =>
    subst b
    have hq : q (FreeGroup.of a * w⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (by
      rw [hr]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _))
    rw [map_mul, map_inv, mul_inv_eq_one] at hq
    exact hq.symm
  · rfl

theorem hereditary_embedding_of_generator_elimination (a : ι) (w r : FreeGroup ι)
    (hw : w ∈ Subgroup.closure (FreeGroup.of '' {b : ι | b ≠ a}))
    (hr : Subgroup.normalClosure {r} =
      Subgroup.normalClosure {FreeGroup.of a * w⁻¹}) :
    IsHereditarilyHughesFreeEmbeddable (FreeGroup ι ⧸ Subgroup.normalClosure {r}) :=
  fun H => (lewin_subgroups_of_generator_elimination a w r hw hr H).isHughesFreeEmbeddable

end B0192
