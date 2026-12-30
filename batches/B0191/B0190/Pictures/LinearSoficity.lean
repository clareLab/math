module

public import B0190.Pictures.MatrixBounds
public import B0190.Pictures.Soficity

public section

namespace B0190

open Statements Diagram.FiniteReadings

variable {α k : Type*} [Field k] {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {g : Geometry} {a : List α}

theorem isLinearSofic_of_reachable (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ [])
    (hs : ∀ c x, ReachableWord P g a c → x ∈ c → B0062.Statements.IsLinearSofic k (G x)) :
    B0062.Statements.IsLinearSofic k (pictureProduct P G g a) := by
  apply Diagram.isLinearSofic_of_readings hn hs
  intro L E _
  refine ⟨matrixBound E, matrixBound_pos E, ?_⟩
  intro z δ hδ N M D hN _ B A p R hB _ _
  let : NeZero N := ⟨hN.ne'⟩
  exact R.respectsLinearRelations hδ

theorem pictureProducts : PictureProducts := by
  intro α P G _ g a hn
  have hs := soficityOfPictureProducts.{_, _, 0} α P G g a hn
  have hb := soficityOfPictureProducts.{_, _, 0} α P G .braided a hn
  refine ⟨hs.1, fun k _ => ⟨?_, isLinearSofic_of_reachable hn⟩, hb.2.2⟩
  intro h c x hc hx
  exact ((pictureBaseChange α P G g a c hn hc).2.2 x hx).2 k h

end B0190
