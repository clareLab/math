module

public import B0190.Pictures.EdgeActions
public import B0190.Pictures.LabelGroups
public import B0190.Groups.PermutationRank

public section

namespace B0190

open Statements

theorem residuallyFinitePictureProducts : ResiduallyFinitePictureProducts := by
  intro α P G _ g a hn hl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h c x hc hx
    obtain ⟨f, hf⟩ := (pictureBaseChange.{_, _, 0} α P G g a c hn hc).2.1
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    exact residuallyFinite_of_injective (f.comp (labelAt G c i))
      (hf.comp (labelAt_injective G c i)) h
  · intro hr
    apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
    intro x hx
    obtain ⟨L, hs, he, hd⟩ := Diagram.exists_minimal hn x
    have h : IsReducedLoop g L :=
      ⟨hs, fun hh => hx (Subtype.ext (he.trans hh)), hd⟩
    obtain ⟨V, hV, hI, M, hM, _⟩ := Diagram.exists_finite_action hn h hl hr
    let f := (M.diagramAction a).comp (pictureProduct P G g a).subtype
    refine ⟨Equiv.Perm (Fin a.length → V), inferInstance, inferInstance, f, ?_⟩
    change M.diagramAction a x.val ≠ 1
    rwa [he]
  · intro h
    have hs := isSofic_of_residuallyFinite h
    exact ⟨hs, fun k _ => isLinearSofic_of_isSofic k hs⟩

end B0190
