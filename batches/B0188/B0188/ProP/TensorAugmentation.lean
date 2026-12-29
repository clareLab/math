module

public import B0188.ProP.ExpandedAugmentation
public import B0188.ProP.InducedComplex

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

open PiTensorProduct

variable (n : ℕ) (ι : Type*) [Fintype ι]

def tensorAugmentation :
    PiTensorProduct R (fun _ : ι => P.expandedSpace n) →ₗ[R] R :=
  (constantBaseRingEquiv ι R).toLinearMap ∘ₗ
    PiTensorProduct.map (fun _ : ι => P.expandedAugmentation n)

theorem tensorAugmentation_tprod (x : ι → P.expandedSpace n) :
    P.tensorAugmentation n ι (tprod R x) = ∏ i, P.expandedAugmentation n (x i) := by
  rw [tensorAugmentation, LinearMap.comp_apply, map_tprod]
  exact constantBaseRingEquiv_tprod _

theorem tensorAugmentation_one :
    P.tensorAugmentation n ι (tprod R (fun _ : ι =>
      ((1, 0, 0) : P.expandedSpace n))) = 1 := by
  rw [P.tensorAugmentation_tprod]
  simp [P.expandedAugmentation_one]

theorem tensorAugmentation_refinement {Q : Presentation D} (h : Refinement P Q)
    (x : PiTensorProduct R (fun _ : ι => Q.expandedSpace n)) :
    P.tensorAugmentation n ι (PiTensorProduct.map (fun _ : ι => h.expandedMap n) x) =
      Q.tensorAugmentation n ι x := by
  have he : P.tensorAugmentation n ι ∘ₗ PiTensorProduct.map (fun _ : ι => h.expandedMap n) =
      Q.tensorAugmentation n ι := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)
    change P.tensorAugmentation n ι (PiTensorProduct.map _ (tprod R y)) = _
    rw [map_tprod, P.tensorAugmentation_tprod]
    change _ = Q.tensorAugmentation n ι (tprod R y)
    rw [Q.tensorAugmentation_tprod]
    exact Finset.prod_congr rfl fun _ _ => P.expandedAugmentation_refinement n h _
  exact LinearMap.congr_fun he x

theorem tensorProjection_eq_zero (Q : Presentation D)
    (x : PiTensorProduct R (fun _ : ι => Q.expandedSpace n)) (hx : Q.tensorAugmentation n ι x = 0) :
    PiTensorProduct.map (fun _ : ι => P.expandedProjection Q n) x = 0 := by
  let L : R →ₗ[R] P.expandedSpace n := LinearMap.toSpanSingleton R (P.expandedSpace n) (1, 0, 0)
  have he : P.expandedProjection Q n = L ∘ₗ Q.expandedAugmentation n :=
    LinearMap.ext (P.expandedProjection_eq n Q)
  have hz : PiTensorProduct.map (fun _ : ι => Q.expandedAugmentation n) x = 0 :=
    (constantBaseRingEquiv ι R).injective (hx.trans (map_zero _).symm)
  simp only [he]
  rw [PiTensorProduct.map_comp (fun _ : ι => L) (fun _ => Q.expandedAugmentation n),
    LinearMap.comp_apply, hz, map_zero]

variable [DecidableEq ι]

theorem tensorAugmentation_differential [NeZero n] (ht : Continuous t)
    (x : PiTensorProduct R (fun _ : ι => P.expandedSpace n)) :
    P.tensorAugmentation n ι (tensorDifferential ι (P.expandedDifferential n) x) = 0 := by
  rw [tensorDifferential, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  let l := fun _ : ι => P.expandedAugmentation n
  have hz : l i ∘ₗ P.expandedDifferential n = 0 :=
    LinearMap.ext (P.expandedAugmentation_differential n ht)
  have h := comp_tensorComponent (P.expandedDifferential n) l i
  rw [hz] at h
  have he := (PiTensorProduct.mapMultilinear R (fun _ : ι => P.expandedSpace n)
    (fun _ : ι => R)).map_update_zero l i
  have hh := LinearMap.congr_fun (h.trans he) x
  exact (congrArg (constantBaseRingEquiv ι R) hh).trans (map_zero _)

end Presentation

end FoxDerivatives

end B0188
