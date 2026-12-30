module

public import B0190.Statements.Pictures
public import B0190.Pictures.Straight
public import B0187.Statements.Ranks
public import B0187.Statements.Groups
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.ResiduallyFinite

@[expose] public section

namespace B0190.Statements

noncomputable section

open B0062.Statements (IsSofic IsLinearSofic HasPropertyT EL)

universe u v w

def PictureProducts : Prop :=
  ∀ (α : Type u) (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)] (b : Geometry)
    (w₀ : List α), (∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) →
    (IsSofic (pictureProduct P G b w₀) ↔
      ∀ c x, ReachableWord P b w₀ c → x ∈ c → IsSofic (G x)) ∧
    (∀ (k : Type w) [Field k], IsLinearSofic k (pictureProduct P G b w₀) ↔
      ∀ c x, ReachableWord P b w₀ c → x ∈ c → IsLinearSofic k (G x)) ∧
    IsSofic (pictureProduct P (fun _ => Unit) .braided w₀)

def PictureBaseChange : Prop :=
  ∀ (α : Type u) (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (g : Geometry) (a b : List α), (∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) →
    ReachableWord P g a b →
    (∃ (E : DiagramGroup P G b ≃* DiagramGroup P G a)
      (e : pictureProduct P G g b ≃* pictureProduct P G g a),
      (∀ x : pictureProduct P G g b, E x.val = (e x).val) ∧
      Function.Injective (e.toMonoidHom.comp (Diagram.straightHom P G b g))) ∧
    (∃ f : (∀ i, G (b.get i)) →* pictureProduct P G g a, Function.Injective f) ∧
    ∀ x ∈ b, (B0062.Statements.IsSofic (pictureProduct P G g a) → B0062.Statements.IsSofic (G x)) ∧
      ∀ (k : Type w) [Field k], B0062.Statements.IsLinearSofic k (pictureProduct P G g a) →
        B0062.Statements.IsLinearSofic k (G x)

def IsLocallyEmbeddableInFiniteGroups (H : Type u) [Group H] : Prop :=
  ∀ F : Finset H, ∃ (K : Type) (_ : Group K) (_ : Finite K) (f : H → K),
    f 1 = 1 ∧ (∀ x ∈ F, ∀ y ∈ F, f (x * y) = f x * f y) ∧ Set.InjOn f F

def ResiduallyFinitePictureProducts : Prop :=
  ∀ (α : Type u) (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (g : Geometry) (a : List α), (∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) →
    (∀ r, (P.lhs r).length = (P.rhs r).length) →
    (Group.ResiduallyFinite (pictureProduct P G g a) ↔
      ∀ c x, ReachableWord P g a c → x ∈ c → Group.ResiduallyFinite (G x)) ∧
    (Group.ResiduallyFinite (pictureProduct P G g a) →
      B0062.Statements.IsSofic (pictureProduct P G g a) ∧
      ∀ (k : Type w) [Field k], B0062.Statements.IsLinearSofic k (pictureProduct P G g a))

def LocalEmbeddingsOfPictureProducts : Prop :=
  ∀ (α : Type u) (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (g : Geometry) (a : List α), (∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) →
    (∀ r, (P.lhs r).length = (P.rhs r).length) →
    (IsLocallyEmbeddableInFiniteGroups (pictureProduct P G g a) ↔
      ∀ c x, ReachableWord P g a c → x ∈ c → IsLocallyEmbeddableInFiniteGroups (G x)) ∧
    (IsLocallyEmbeddableInFiniteGroups (pictureProduct P G g a) →
      B0062.Statements.IsSofic (pictureProduct P G g a) ∧
      ∀ (k : Type w) [Field k], B0062.Statements.IsLinearSofic k (pictureProduct P G g a))

def SoficityOfPictureProducts : Prop :=
  ∀ (α : Type u) (P : Presentation α) (G : α → Type v) [∀ x, Group (G x)]
    (b : Geometry) (a : List α), (∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) →
    (B0062.Statements.IsSofic (pictureProduct P G b a) ↔
      ∀ c x, ReachableWord P b a c → x ∈ c → B0062.Statements.IsSofic (G x)) ∧
    (B0062.Statements.IsSofic (pictureProduct P G b a) →
      ∀ (k : Type w) [Field k], B0062.Statements.IsLinearSofic k (pictureProduct P G b a)) ∧
    B0062.Statements.IsSofic (pictureProduct P (fun _ => Unit) b a)

end

end B0190.Statements
