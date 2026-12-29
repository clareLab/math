module

public import B0190.Pictures.RelationEstimates
public import B0190.Pictures.LabelGroups
public import B0190.Groups.PermutationRank

public section

namespace B0190

open Statements Diagram.FiniteReadings

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {g : Geometry} {a : List α}

theorem isSofic_of_reachable (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (hs : ∀ c x, ReachableWord P g a c → x ∈ c → B0062.Statements.IsSofic (G x)) :
    B0062.Statements.IsSofic (pictureProduct P G g a) := by
  apply Diagram.isSofic_of_readings hn hs
  intro L E _
  refine ⟨4 * bound E, mul_pos (by norm_num) (bound_pos E), ?_⟩
  intro z δ hδ N M D hN _ B A R hB
  let : NeZero N := ⟨hN.ne'⟩
  exact R.respectsRelations hδ

theorem soficityOfPictureProducts : SoficityOfPictureProducts := by
  intro α P G _ g a hn
  refine ⟨⟨?_, isSofic_of_reachable hn⟩,
    fun h k _ => isLinearSofic_of_isSofic k h, isSofic_of_reachable hn ?_⟩
  · intro h c x hc hx
    exact ((pictureBaseChange.{_, _, 0} α P G g a c hn hc).2.2 x hx).1 h
  · intro _ _ _ _
    apply sofic_of_locallyEmbeddable
    intro F
    exact ⟨Unit, inferInstance, inferInstance, id, rfl, fun _ _ _ _ => rfl,
      Function.injective_id.injOn⟩

end B0190
