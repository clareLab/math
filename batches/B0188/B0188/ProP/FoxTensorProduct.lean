module

public import B0188.ProP.FoxHomotopy
public import B0188.LinearAlgebra.ExpandedMap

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

abbrev expandedSpace (n : ℕ) := Expansion n B (Option P.I → B) (P.J → B)

def expandedDifferential (n : ℕ) [NeZero n] : Module.End R (P.expandedSpace n) :=
  Expansion.differential n (P.differentialOne.restrictScalars R)
    (P.differentialTwo.restrictScalars R)

variable {n : ℕ} [NeZero n] (ι : Type*) [Fintype ι] [DecidableEq ι]

theorem tensorDifferential_eq_zero [CharP R p] (hn : p = n + 1) :
    tensorDifferential ι (P.expandedDifferential n) ^ p = 0 := by
  apply tensorDifferential_pow
  refine (congrArg (fun m : ℕ => P.expandedDifferential n ^ m) hn).trans ?_
  exact Expansion.pow_eq_zero (P.differentialOne.restrictScalars R)
    (P.differentialTwo.restrictScalars R) P.differentialOne_differentialTwo

namespace Refinement

variable {P Q : Presentation D} (h : Refinement P Q)

def expandedMap (n : ℕ) : Q.expandedSpace n →ₗ[R] P.expandedSpace n :=
  Expansion.map n (quotientAlgebraMap R h.le).toLinearMap h.one h.two

theorem tensorDifferential_comm :
    tensorDifferential ι (P.expandedDifferential n) ∘ₗ
      PiTensorProduct.map (fun _ : ι => h.expandedMap n) =
    PiTensorProduct.map (fun _ : ι => h.expandedMap n) ∘ₗ
      tensorDifferential ι (Q.expandedDifferential n) := by
  refine tensorDifferential_comp _ _ _ (fun _ => ?_)
  exact Expansion.differential_map _ _ _ _ _ _ _
    (fun x => (h.differentialOne_comm x).symm) (fun x => (h.differentialTwo_comm x).symm)

end Refinement

def expandedProjection (Q : Presentation D) (n : ℕ) :
    Q.expandedSpace n →ₗ[R] P.expandedSpace n :=
  Expansion.map n (P.augmentationProjection Q) 0 0

theorem exists_tensor_refinement [CharP R p] (hn : p = n + 1)
    (hf : Continuous (t.comp f)) (ht : Continuous t)
    (S : Set (OpenNormalSubgroup G)) (hS : ∀ W, ∃ U ∈ S, U ≤ W) :
    ∃ (Q : Presentation D) (h : Refinement P Q), Q.U ∈ S ∧
      ∀ (r : ℕ) (x : PiTensorProduct R (fun _ : ι => Q.expandedSpace n)),
        (tensorDifferential ι (Q.expandedDifferential n) ^ (r + 1)) x = 0 →
        PiTensorProduct.map (fun _ : ι => P.expandedProjection Q n) x = 0 →
        PiTensorProduct.map (fun _ : ι => h.expandedMap n) x ∈
          LinearMap.range (tensorDifferential ι (P.expandedDifferential n) ^ (n - r)) := by
  obtain ⟨Q, h, hq, s, l, h₀, h₁, h₂⟩ := P.exists_homotopy hf ht S hS
  have : Fact (n + 1).Prime := ⟨hn ▸ (Fact.out : p.Prime)⟩
  have : CharP R (n + 1) := hn ▸ (inferInstance : CharP R p)
  refine ⟨Q, h, hq, ?_⟩
  refine Expansion.tensor_map_mem (Q.differentialOne.restrictScalars R)
    (Q.differentialTwo.restrictScalars R) (P.differentialOne.restrictScalars R)
    (P.differentialTwo.restrictScalars R) s l (quotientAlgebraMap R h.le).toLinearMap
    h.one h.two ι (P.augmentationProjection Q) (fun x => (h.differentialOne_comm x).symm)
    (fun x => (h.differentialTwo_comm x).symm) ?_ h₀ h₁ h₂
  intro y
  have hz := (Q.mem_range_differentialOne_iff ht _).mp
    (LinearMap.mem_range_self Q.differentialOne y)
  change P.augmentationProjection Q (Q.differentialOne y) = 0
  rw [P.augmentationProjection_apply, hz, map_zero]

end Presentation

end FoxDerivatives

end B0188
