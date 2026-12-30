module

public import B0194.Analysis.OperatorDenominator
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.OreLocalization.OreSet

@[expose] public noncomputable section

namespace B0194

open ContinuousLinearMap OreLocalization
open scoped InnerProductSpace InnerProduct

def groupVonNeumannAlgebra (ι G : Type*) [Group G] :
    Subring (L2 (ι × G) →L[ℂ] L2 (ι × G)) where
  carrier := {A | CommutesWithRightTranslations A}
  zero_mem' := fun _ _ => (map_zero _).symm
  one_mem' := commutesWithRightTranslations_id
  add_mem' := fun ha hb => CommutesWithRightTranslations.add ha hb
  neg_mem' := by
    intro A ha g x
    change -(A (rightTranslate g x)) = rightTranslate g (-(A x))
    rw [map_neg, show A (rightTranslate g x) = rightTranslate g (A x) from ha g x]
  mul_mem' := fun ha hb => CommutesWithRightTranslations.comp ha hb

namespace GroupVonNeumannAlgebra

variable {ι G : Type*} [Group G]

abbrev Algebra (ι G : Type*) [Group G] := ↥(groupVonNeumannAlgebra ι G)

theorem commutes (A : Algebra ι G) : CommutesWithRightTranslations A.val := A.property

def adj (A : Algebra ι G) : Algebra ι G := ⟨A.val†, (commutes A).adjoint⟩

theorem adj_mul (A B : Algebra ι G) : adj (A * B) = adj B * adj A :=
  Subtype.ext (adjoint_comp _ _)

theorem adj_adj (A : Algebra ι G) : adj (adj A) = A := Subtype.ext (adjoint_adjoint _)

theorem adj_zero : adj (0 : Algebra ι G) = 0 := Subtype.ext (map_zero adjoint)

theorem left_cancel {A : Algebra ι G} (ha : A.val.ker = ⊥)
    {B C : Algebra ι G} (he : A * B = A * C) : B = C := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  have hh : A.val (B.val x) = A.val (C.val x) :=
    congrArg (fun T : Algebra ι G => T.val x) he
  have hz : B.val x - C.val x ∈ A.val.ker := by
    change A.val _ = 0
    rw [map_sub, hh, sub_self]
  rwa [ha, Submodule.mem_bot, sub_eq_zero] at hz

variable [Fintype ι]

theorem right_cancel {A : Algebra ι G} (ha : A.val.ker = ⊥)
    {B C : Algebra ι G} (he : B * A = C * A) : B = C := by
  have hh := congrArg adj he
  rw [adj_mul, adj_mul] at hh
  have he' := left_cancel (A := adj A) ((commutes A).ker_adjoint_of_ker ha) hh
  simpa only [adj_adj] using congrArg adj he'

theorem mem_nonZeroDivisors_iff (A : Algebra ι G) :
    A ∈ nonZeroDivisors (Algebra ι G) ↔ A.val.ker = ⊥ := by
  constructor
  · intro h
    have : CompleteSpace A.val.ker := A.val.isClosed_ker.completeSpace_coe
    let P : Algebra ι G :=
      ⟨A.val.ker.starProjection, starProjection_commutes _ (commutes A).invariant_ker⟩
    have he : A * P = 0 :=
      Subtype.ext (ContinuousLinearMap.ext fun x => A.val.ker.starProjection_apply_mem x)
    have hz : P = 0 := h.1 P he
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot, ← Submodule.starProjection_eq_self_iff.mpr hx]
    exact congrArg (fun T : Algebra ι G => T.val x) hz
  intro ha
  exact ⟨fun B h => left_cancel ha (h.trans (mul_zero A).symm),
    fun B h => right_cancel ha (h.trans (zero_mul A).symm)⟩

def denominators (ι G : Type*) [Group G] := nonZeroDivisors (Algebra ι G)

theorem exists_oreSet : Nonempty (OreSet (denominators ι G)) := by
  apply nonempty_oreSet_iff.mpr
  constructor
  · intro A B S he
    have hk := (mem_nonZeroDivisors_iff S.val).mp S.property
    exact ⟨1, by rw [right_cancel hk he]⟩
  intro A S
  have hk := (mem_nonZeroDivisors_iff S.val).mp S.property
  obtain ⟨B, T, hb, ht, hker, he⟩ :=
    (commutes A).left_denominator (commutes S.val) hk
  let t : Algebra ι G := ⟨T, ht⟩
  exact ⟨⟨B, hb⟩, ⟨t, (mem_nonZeroDivisors_iff t).mpr hker⟩, Subtype.ext he⟩

instance : OreSet (denominators ι G) := Classical.choice exists_oreSet

abbrev Affiliated (ι G : Type*) [Group G] [Fintype ι] :=
  OreLocalization (denominators ι G) (Algebra ι G)

def inclusion : Algebra ι G →+* Affiliated ι G := numeratorRingHom

theorem inclusion_injective : Function.Injective (inclusion (ι := ι) (G := G)) :=
  numeratorHom_inj (S := denominators ι G) inf_le_left

theorem isUnit_inclusion (A : Algebra ι G) (h : A.val.ker = ⊥) : IsUnit (inclusion A) :=
  numerator_isUnit (S := denominators ι G) ⟨A, (mem_nonZeroDivisors_iff A).mpr h⟩

theorem exists_denominator (x : Affiliated ι G) :
    ∃ S A : Algebra ι G, S.val.ker = ⊥ ∧ inclusion S * x = inclusion A := by
  induction x using OreLocalization.ind with
  | _ A S => exact ⟨S, A, (mem_nonZeroDivisors_iff S.val).mp S.property,
      OreLocalization.mul_cancel⟩

end GroupVonNeumannAlgebra

end B0194
