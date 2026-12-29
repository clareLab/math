module

public import B0188.ProP.FoxTransition
public import B0188.LinearAlgebra.ChainHomotopy

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} {R : Type u} [Field R]
  {f : G →* Multiplicative ℤ_[p]} {t : Multiplicative ℤ_[p] →* G} [CompactSpace f.ker]
  {he : Function.RightInverse t f} {hp : (p : R) ∈ (⊥ : Ideal R)}
  {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

local notation "A" => completedGroupAlgebra G R
local notation "π" => quotientEvaluation R

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

namespace Presentation

variable {D} (P : Presentation D)

local notation "B" => MonoidAlgebra R (GroupQuotient P.U)

def augmentationProjection (Q : Presentation D) :
    MonoidAlgebra R (GroupQuotient Q.U) →ₗ[R] B :=
  (mapDomainAlgHom R R (1 : Unit →* GroupQuotient P.U)).toLinearMap ∘ₗ
    (augmentation R Q.U).toLinearMap

theorem augmentationProjection_apply (Q : Presentation D)
    (x : MonoidAlgebra R (GroupQuotient Q.U)) :
    P.augmentationProjection Q x =
      mapDomainAlgHom R R (1 : Unit →* GroupQuotient P.U) (augmentation R Q.U x) := rfl

theorem exists_homotopy [CharP R p] (hf : Continuous (t.comp f)) (ht : Continuous t)
    (S : Set (OpenNormalSubgroup G)) (hS : ∀ W, ∃ U ∈ S, U ≤ W) :
    ∃ (Q : Presentation D) (h : Refinement P Q), Q.U ∈ S ∧
      let C := MonoidAlgebra R (GroupQuotient Q.U)
      ∃ (s : C →ₗ[R] (Option P.I → B)) (l : (Option Q.I → C) →ₗ[R] (P.J → B)),
        (P.differentialOne.restrictScalars R) ∘ₗ s =
          (quotientAlgebraMap R h.le).toLinearMap - P.augmentationProjection Q ∧
        s ∘ₗ (Q.differentialOne.restrictScalars R) +
          (P.differentialTwo.restrictScalars R) ∘ₗ l = h.one ∧
        l ∘ₗ (Q.differentialTwo.restrictScalars R) = h.two := by
  obtain ⟨Q, h, hq, h₁, h₂⟩ := P.exists_homology_zero hf ht S hS
  refine ⟨Q, h, hq, ?_⟩
  let f₀ := (quotientAlgebraMap R h.le).toLinearMap - P.augmentationProjection Q
  refine exists_chain_homotopy (Q.differentialOne.restrictScalars R)
    (Q.differentialTwo.restrictScalars R) (P.differentialOne.restrictScalars R)
    (P.differentialTwo.restrictScalars R) f₀ h.one h.two Q.differentialOne_differentialTwo
    P.differentialOne_differentialTwo ?_ (fun x => (h.differentialTwo_comm x).symm)
    ?_ (fun x hx => h₁ x hx) (fun x hx => LinearMap.mem_ker.mpr (h₂ x hx))
  · intro y
    have hz := (Q.mem_range_differentialOne_iff ht _).mp
      (LinearMap.mem_range_self Q.differentialOne y)
    change P.differentialOne (h.one y) = quotientAlgebraMap R h.le (Q.differentialOne y) -
      P.augmentationProjection Q (Q.differentialOne y)
    rw [P.augmentationProjection_apply, hz, map_zero, sub_zero, h.differentialOne_comm]
  · rintro _ ⟨x, rfl⟩
    suffices augmentation R P.U (f₀ x) = 0 by
      obtain ⟨y, hy⟩ := (P.mem_range_differentialOne_iff ht (f₀ x)).mpr this
      exact ⟨y, hy⟩
    change augmentation R P.U (quotientAlgebraMap R h.le x - P.augmentationProjection Q x) = 0
    rw [map_sub, sub_eq_zero, P.augmentationProjection_apply]
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g a =>
      simp only [augmentation, quotientAlgebraMap, mapDomainAlgHom_apply, mapDomain_single]

end Presentation

end FoxDerivatives

end B0188
