module

public import B0188.ProP.ExpandedAction
public import B0188.LinearAlgebra.ExpandedGrading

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

variable (n : ℕ)

def expandedGrading : Grading R (P.expandedSpace n) (n + 2) :=
  Expansion.grading n R B (Option P.I → B) (P.J → B)

theorem expandedGrading_action (g : G) (i : Fin (n + 2)) (x : P.expandedSpace n) :
    (P.expandedGrading n).proj i (P.expandedAction n g x) =
      P.expandedAction n g ((P.expandedGrading n).proj i x) := by
  rw [P.expandedAction_apply, P.expandedAction_apply]
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_) <;>
    simp only [expandedGrading, Expansion.grading, Expansion.projection, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply] <;> split <;> simp

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

theorem tensorProjection_map {Q : Presentation D} (h : Refinement P Q) (m : ℕ)
    (x : PiTensorProduct R (fun _ : ι => Q.expandedSpace n)) :
    (P.expandedGrading n).projection ι m (PiTensorProduct.map (fun _ : ι => h.expandedMap n) x) =
    PiTensorProduct.map (fun _ : ι => h.expandedMap n) ((Q.expandedGrading n).projection ι m x) :=
  Grading.projection_map _ _ _ (fun _ => Expansion.grading_map _ _ _) _ _

theorem tensorProjection_pow [NeZero n] (a m : ℕ)
    (x : PiTensorProduct R (fun _ : ι => P.expandedSpace n)) :
    (P.expandedGrading n).projection ι m ((tensorDifferential ι (P.expandedDifferential n) ^ a) x) =
    (tensorDifferential ι (P.expandedDifferential n) ^ a)
      ((P.expandedGrading n).projection ι (m + a) x) :=
  Grading.projection_pow _ _ (Expansion.grading_differential _ _) _ _ _

theorem tensorProjection_zero (x : PiTensorProduct R (fun _ : ι => P.expandedSpace n)) :
    (P.expandedGrading n).projection ι 0 x =
      PiTensorProduct.map (fun _ : ι => (P.expandedGrading n).proj 0) x := by
  rw [Grading.projection, Finset.sum_eq_single (fun _ => 0)]
  · simp [Grading.component]
  · intro s _ hs
    refine ite_eq_right (fun h => hs ?_)
    funext j
    apply Fin.ext
    have hh := Finset.single_le_sum (f := fun i => (s i).val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    exact Nat.eq_zero_of_le_zero (hh.trans h.le)
  · simp

theorem differential_tensorProjection_zero [NeZero n]
    (x : PiTensorProduct R (fun _ : ι => P.expandedSpace n)) :
    tensorDifferential ι (P.expandedDifferential n)
      ((P.expandedGrading n).projection ι 0 x) = 0 := by
  rw [P.tensorProjection_zero, tensorDifferential, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  let f := fun _ : ι => (P.expandedGrading n).proj 0
  have hh : P.expandedDifferential n ∘ₗ f i = 0 := by
    refine LinearMap.ext fun y => Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_) <;>
      simp [expandedDifferential, Expansion.differential, f, expandedGrading, Expansion.grading,
        Expansion.projection]
  have hz := tensorComponent_comp (P.expandedDifferential n) f i
  rw [hh] at hz
  have he := (PiTensorProduct.mapMultilinear R (fun _ : ι => P.expandedSpace n)
    (fun _ : ι => P.expandedSpace n)).map_update_zero f i
  exact LinearMap.congr_fun (hz.trans he) x

theorem expandedProjection_tensorProjection (Q : Presentation D) {m : ℕ} (hm : 0 < m)
    (x : PiTensorProduct R (fun _ : ι => Q.expandedSpace n)) :
    PiTensorProduct.map (fun _ : ι => P.expandedProjection Q n)
      ((Q.expandedGrading n).projection ι m x) = 0 := by
  let f := fun _ : ι => P.expandedProjection Q n
  let F := PiTensorProduct.map f
  have he : F ∘ₗ PiTensorProduct.map (fun _ : ι => (Q.expandedGrading n).proj 0) = F := by
    unfold F
    rw [← PiTensorProduct.map_comp]
    congr 1
  have hz := (Q.expandedGrading n).component_projection m (fun _ : ι => 0) x
  simp only [Fin.val_zero, Finset.sum_const_zero, ite_eq_right (Ne.symm hm.ne')] at hz
  exact (LinearMap.congr_fun he _).symm.trans ((congrArg F hz).trans (map_zero F))

end Presentation

end FoxDerivatives

end B0188
