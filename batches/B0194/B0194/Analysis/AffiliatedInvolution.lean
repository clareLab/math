module

public import B0194.Analysis.GroupVonNeumannAlgebra
public import Mathlib.Algebra.Group.Units.Opposite

@[expose] public noncomputable section

namespace B0194.GroupVonNeumannAlgebra

open ContinuousLinearMap OreLocalization MulOpposite
open scoped InnerProductSpace InnerProduct

variable {ι G : Type*} [Group G] [Fintype ι]

theorem isUnit_inclusion_iff (A : Algebra ι G) : IsUnit (inclusion A) ↔ A.val.ker = ⊥ := by
  refine ⟨fun h => ?_, isUnit_inclusion A⟩
  apply (mem_nonZeroDivisors_iff A).mp
  constructor
  · intro B he
    apply inclusion_injective
    apply h.mul_left_cancel
    rw [← map_mul, he, map_zero, mul_zero]
  · intro B he
    apply inclusion_injective
    apply h.mul_right_cancel
    rw [← map_mul, he, map_zero, zero_mul]

omit [Fintype ι] in
theorem adj_add (A B : Algebra ι G) : adj (A + B) = adj A + adj B :=
  Subtype.ext (map_add adjoint A.val B.val)

def adjointHom : Algebra ι G →+* (Affiliated ι G)ᵐᵒᵖ where
  toFun A := op (inclusion (adj A))
  map_zero' := by rw [adj_zero, map_zero]; rfl
  map_one' := by
    rw [show adj (1 : Algebra ι G) = 1 from Subtype.ext adjoint_one, map_one]
    rfl
  map_add' A B := by
    rw [adj_add]
    exact congrArg op (inclusion.map_add' (adj A) (adj B))
  map_mul' A B := by rw [adj_mul, map_mul]; rfl

theorem isUnit_adjointHom (s : denominators ι G) : IsUnit (adjointHom s.val) := by
  have hs := (mem_nonZeroDivisors_iff s.val).mp s.property
  exact (isUnit_inclusion (adj s.val) ((commutes _).ker_adjoint_of_ker hs)).op

def adjointLocalization : Affiliated ι G →+* (Affiliated ι G)ᵐᵒᵖ :=
  universalHom adjointHom
    (IsUnit.liftRight (adjointHom.toMonoidHom.comp (denominators ι G).subtype)
      isUnit_adjointHom) (fun _ => rfl)

def involution (x : Affiliated ι G) : Affiliated ι G := unop (adjointLocalization x)

theorem involution_inclusion (A : Algebra ι G) : involution (inclusion A) = inclusion (adj A) :=
  congrArg unop (universalHom_commutes (r := A) adjointHom
    (IsUnit.liftRight (adjointHom.toMonoidHom.comp (denominators ι G).subtype)
      isUnit_adjointHom) (fun _ => rfl))

theorem involution_mul (x y : Affiliated ι G) :
    involution (x * y) = involution y * involution x := by
  rw [involution, map_mul]
  rfl

theorem involution_add (x y : Affiliated ι G) :
    involution (x + y) = involution x + involution y := by
  exact congrArg unop (adjointLocalization.map_add' x y)

theorem involution_involutive : Function.Involutive (involution (ι := ι) (G := G)) := by
  intro x
  obtain ⟨S, A, hs, he⟩ := exists_denominator x
  have hh := congrArg (fun y => involution (involution y)) he
  simp only [involution_mul, involution_inclusion, adj_adj] at hh
  exact (isUnit_inclusion S hs).mul_left_cancel (hh.trans he.symm)

theorem mul_involution_eq_zero {x : Affiliated ι G} (h : x * involution x = 0) : x = 0 := by
  obtain ⟨S, A, hs, he⟩ := exists_denominator x
  have hz : A * adj A = 0 := by
    apply inclusion_injective
    rw [map_mul, ← involution_inclusion, ← he, involution_mul, ← mul_assoc, mul_assoc _ x,
      h, mul_zero, zero_mul, map_zero]
  have ha : A = 0 := by
    have hh : A.val ∘L A.val† = 0 := congrArg Subtype.val hz
    have hh' : (A.val†)† ∘L A.val† = 0 := by rw [adjoint_adjoint, hh]
    have he' := adjoint_comp_self_eq_zero_iff.mp hh'
    apply Subtype.ext
    rw [← adjoint_adjoint A.val, he', map_zero]
    rfl
  apply (isUnit_inclusion S hs).mul_left_cancel
  rw [he, ha, map_zero, mul_zero]

instance : StarRing (Affiliated ι G) where
  star := involution
  star_involutive := involution_involutive
  star_mul := involution_mul
  star_add := involution_add

end B0194.GroupVonNeumannAlgebra
