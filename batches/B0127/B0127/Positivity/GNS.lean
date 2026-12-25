module

public import Mathlib.Algebra.Module.ULift
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion

@[expose] public section

namespace B0127

open scoped ComplexOrder InnerProductSpace
open UniformSpace Completion

universe w v

structure BoundedState (𝔇 : Type v) [Ring 𝔇] [StarRing 𝔇] [Algebra ℂ 𝔇] where
  toLinearMap : 𝔇 →ₗ[ℂ] ℂ
  nonneg : ∀ b, 0 ≤ toLinearMap (star b * b)
  map_star : ∀ a, toLinearMap (star a) = star (toLinearMap a)
  bound : ∀ a, ∃ r : ℝ, 0 ≤ r ∧ ∀ b,
    (toLinearMap (star (a * b) * (a * b))).re ≤ r * (toLinearMap (star b * b)).re

namespace BoundedState

variable {𝔇 : Type v} [Ring 𝔇] [StarRing 𝔇] [Algebra ℂ 𝔇]
  (s : BoundedState 𝔇)

def PreGNS (_s : BoundedState 𝔇) : Type (max v w) := ULift.{w} 𝔇

instance : AddCommGroup (PreGNS.{w} s) := inferInstanceAs (AddCommGroup (ULift.{w} 𝔇))

instance : Module ℂ (PreGNS.{w} s) := inferInstanceAs (Module ℂ (ULift.{w} 𝔇))

def toPreGNS (a : 𝔇) : PreGNS.{w} s := ULift.up a

def ofPreGNS (x : PreGNS.{w} s) : 𝔇 := ULift.down x

theorem ofPreGNS_add (x y : PreGNS.{w} s) : s.ofPreGNS (x + y) = s.ofPreGNS x + s.ofPreGNS y :=
  rfl

theorem ofPreGNS_smul (c : ℂ) (x : PreGNS.{w} s) : s.ofPreGNS (c • x) = c • s.ofPreGNS x := rfl

@[simp] theorem ofPreGNS_toPreGNS (a : 𝔇) : s.ofPreGNS (s.toPreGNS.{w} a) = a := rfl

@[simp] theorem toPreGNS_ofPreGNS (x : PreGNS.{w} s) : s.toPreGNS (s.ofPreGNS x) = x := rfl

@[simp] theorem toPreGNS_zero : s.toPreGNS.{w} (0 : 𝔇) = 0 := rfl

@[simp] theorem toPreGNS_add (a b : 𝔇) :
    s.toPreGNS.{w} (a + b) = s.toPreGNS a + s.toPreGNS b := rfl

@[simp] theorem toPreGNS_smul (c : ℂ) (a : 𝔇) : s.toPreGNS.{w} (c • a) = c • s.toPreGNS a := rfl

theorem preGNS_ext {x y : PreGNS.{w} s} (h : s.ofPreGNS x = s.ofPreGNS y) : x = y :=
  ULift.ext h

variable [StarModule ℂ 𝔇]

noncomputable abbrev core : PreInnerProductSpace.Core ℂ (PreGNS.{w} s) where
  inner a b := s.toLinearMap (star (s.ofPreGNS a) * s.ofPreGNS b)
  conj_inner_symm a b := by
    rw [← Complex.star_def, ← s.map_star, star_mul, star_star]
  re_inner_nonneg a := by
    simpa using (Complex.le_def.mp (s.nonneg (s.ofPreGNS a))).1
  add_left a b c := by
    rw [ofPreGNS_add, star_add, add_mul, map_add]
  smul_left a b c := by
    rw [ofPreGNS_smul, star_smul, smul_mul_assoc, map_smul, smul_eq_mul, Complex.star_def]

noncomputable instance : SeminormedAddCommGroup (PreGNS.{w} s) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := s.core)

noncomputable instance : InnerProductSpace ℂ (PreGNS.{w} s) :=
  InnerProductSpace.ofCore s.core

theorem preGNS_inner_def (a b : PreGNS.{w} s) :
    ⟪a, b⟫_ℂ = s.toLinearMap (star (s.ofPreGNS a) * s.ofPreGNS b) := rfl

theorem preGNS_norm_def (a : PreGNS.{w} s) :
    ‖a‖ = √(s.toLinearMap (star (s.ofPreGNS a) * s.ofPreGNS a)).re := rfl

noncomputable def leftMulLinear (a : 𝔇) : PreGNS.{w} s →ₗ[ℂ] PreGNS.{w} s where
  toFun x := s.toPreGNS (a * s.ofPreGNS x)
  map_add' _ _ := s.preGNS_ext (mul_add a _ _)
  map_smul' c _ := s.preGNS_ext (mul_smul_comm c a _)

noncomputable def leftMul (a : 𝔇) : PreGNS.{w} s →L[ℂ] PreGNS.{w} s :=
  (s.leftMulLinear a).mkContinuous (√(s.bound a).choose) fun x => by
    obtain ⟨hr, hb⟩ := (s.bound a).choose_spec
    rw [preGNS_norm_def, preGNS_norm_def, ← Real.sqrt_mul hr]
    exact Real.sqrt_le_sqrt (hb (s.ofPreGNS x))

theorem leftMul_apply (a : 𝔇) (x : PreGNS.{w} s) :
    s.leftMul a x = s.toPreGNS (a * s.ofPreGNS x) := rfl

abbrev GNS : Type (max v w) := Completion (PreGNS.{w} s)

noncomputable def rep : 𝔇 →⋆ₐ[ℂ] (s.GNS →L[ℂ] s.GNS) where
  toFun a := (s.leftMul.{w} a).completion
  map_one' := by
    ext b
    induction b using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih b => simp [leftMul_apply]
  map_mul' a b := by
    ext c
    induction c using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih c => simp [leftMul_apply, mul_assoc]
  map_zero' := by
    ext c
    induction c using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih c => simp [leftMul_apply]
  map_add' a b := by
    ext c
    induction c using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih c => simp [leftMul_apply, add_mul, Completion.coe_add]
  commutes' r := by
    ext c
    induction c using induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih c =>
      simp [leftMul_apply, Algebra.algebraMap_eq_smul_one, Completion.coe_smul]
  map_star' a := by
    refine (ContinuousLinearMap.eq_adjoint_iff (s.leftMul (star a)).completion
      (s.leftMul a).completion).mpr ?_
    intro x y
    induction x, y using induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y =>
      simp only [ContinuousLinearMap.completion_apply_coe, inner_coe, preGNS_inner_def,
        leftMul_apply, ofPreGNS_toPreGNS, star_mul, star_star, mul_assoc]

theorem rep_apply_coe (a : 𝔇) (x : PreGNS.{w} s) :
    s.rep.{w} a (x : s.GNS) = ((s.leftMul a x : PreGNS.{w} s) : s.GNS) := by
  simp [rep]

noncomputable def cyclicVector : s.GNS := ((s.toPreGNS.{w} 1 : PreGNS.{w} s) : s.GNS)

theorem inner_cyclicVector (a : 𝔇) :
    ⟪s.cyclicVector.{w}, s.rep a s.cyclicVector⟫_ℂ = s.toLinearMap a := by
  rw [cyclicVector, rep_apply_coe, inner_coe, preGNS_inner_def, leftMul_apply,
    ofPreGNS_toPreGNS, ofPreGNS_toPreGNS, star_one, one_mul, mul_one]

theorem norm_rep_cyclicVector_sq (a : 𝔇) :
    ‖s.rep.{w} a s.cyclicVector‖ ^ 2 = (s.toLinearMap (star a * a)).re := by
  rw [cyclicVector, rep_apply_coe, Completion.norm_coe, preGNS_norm_def, leftMul_apply,
    ofPreGNS_toPreGNS, ofPreGNS_toPreGNS, mul_one,
    Real.sq_sqrt (by simpa using (Complex.le_def.mp (s.nonneg a)).1)]

end BoundedState

end B0127
