module

public import B0188.LinearAlgebra.AugmentedComplex

@[expose] public section

noncomputable section

namespace B0188

open LinearMap

universe u v w

variable {R : Type u} [Ring R] {Z : Type v} [AddCommGroup Z] [Module R Z]
  {V : Type v} [AddCommGroup V] [Module R V]
  {W : Type v} [AddCommGroup W] [Module R W] {n : ℕ}

structure GradedDifferential (R : Type u) [Ring R] (n : ℕ) (Z : Type w) (V : Type v)
    [AddCommGroup Z] [Module R Z] [AddCommGroup V] [Module R V] where
  proj : ℕ → Module.End R V
  d : Module.End R V
  aug : V →ₗ[R] Z
  bound : ℕ
  idem : ∀ i x, proj i (proj i x) = proj i x
  bounded : ∀ i, bound < i → ∀ x, proj i x = 0
  nilpotent : d ^ (n + 1) = 0
  lower : ∀ m i x, proj i ((d ^ m) x) = (d ^ m) (proj (i + m) x)
  bottom : ∀ x, d (proj 0 x) = 0
  aug_d : ∀ x, aug (d x) = 0
  onto : ∀ z, ∃ x, proj 0 x = x ∧ aug x = z

namespace GradedDifferential

def exponent (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => n + 1 - exponent n i

def degree (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => degree n i + exponent n i

variable [NeZero n]

theorem exponent_bounds (i : ℕ) : 1 ≤ exponent n i ∧ exponent n i ≤ n := by
  induction i with
  | zero => exact ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)⟩
  | succ i ih =>
    rw [exponent]
    omega

theorem degree_ge (i : ℕ) : i ≤ degree n i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [degree]
    exact Nat.add_le_add ih (exponent_bounds i).1

variable (C : GradedDifferential R n Z V)

def space : ℕ → Type v
  | 0 => Z
  | i + 1 => range (C.proj (degree n i))

instance spaceAdd (i : ℕ) : AddCommGroup (C.space i) := by
  cases i <;> unfold space <;> infer_instance

instance spaceModule (i : ℕ) : Module R (C.space i) := by
  cases i <;> unfold space <;> infer_instance

omit [NeZero n] in
theorem fixed {i : ℕ} (x : range (C.proj i)) : C.proj i x.val = x.val := by
  obtain ⟨_, y, rfl⟩ := x
  exact C.idem i y

omit [NeZero n] in
def differential : ∀ i, C.space (i + 1) →ₗ[R] C.space i
  | 0 => C.aug.comp (range (C.proj (degree n 0))).subtype
  | i + 1 =>
    let f := (C.d ^ exponent n i).comp (range (C.proj (degree n (i + 1)))).subtype
    f.codRestrict (range (C.proj (degree n i))) fun x => by
      refine ⟨f x, ?_⟩
      change C.proj (degree n i) ((C.d ^ exponent n i) x.val) = _
      rw [C.lower, ← degree, C.fixed]
      rfl

theorem differential_squared (i : ℕ) (x : C.space (i + 2)) :
    C.differential i (C.differential (i + 1) x) = 0 := by
  cases i with
  | zero =>
    change C.aug ((C.d ^ 1) x.val) = 0
    rw [pow_one, C.aug_d]
  | succ i =>
    apply Subtype.ext
    change (C.d ^ exponent n i) ((C.d ^ exponent n (i + 1)) x.val) = 0
    have hh := exponent_bounds (n := n) i
    rw [← mul_apply_eq_comp, ← pow_add, exponent, Nat.add_sub_of_le (by omega),
      C.nilpotent, LinearMap.zero_apply]

def complex : AugmentedComplex R where
  X := C.space
  d := C.differential
  exact_zero := C.differential_squared

theorem complex_bounded (i : ℕ) (hi : C.bound + 1 ≤ i) (x : C.complex.X (i + 1)) :
    C.complex.d i x = 0 := by
  have hx : x = 0 := by
    obtain ⟨_, y, rfl⟩ := (show range (C.proj (degree n i)) from x)
    exact Subtype.ext (C.bounded _ (lt_of_lt_of_le hi (degree_ge i)) y)
  rw [hx, map_zero]

theorem complex_injective (hi : Module.Injective R V) (i : ℕ) :
    Module.Injective R (C.complex.X (i + 1)) := by
  change Module.Injective R (range (C.proj (degree n i)))
  constructor
  intro X Y _ _ _ _ f hf g
  let L := C.proj (degree n i)
  obtain ⟨h, hh⟩ := hi.out f hf ((range L).subtype ∘ₗ g)
  refine ⟨L.rangeRestrict ∘ₗ h, fun x => Subtype.ext ?_⟩
  change L (h (f x)) = _
  rw [hh]
  exact C.fixed _

end GradedDifferential

end B0188
