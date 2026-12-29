module

public import B0188.LinearAlgebra.GradedDifferential

@[expose] public section

noncomputable section

namespace B0188

open LinearMap

universe u v w

variable {R : Type u} [Ring R] {Z : Type v} [AddCommGroup Z] [Module R Z]
  {V : Type v} [AddCommGroup V] [Module R V]
  {W : Type v} [AddCommGroup W] [Module R W] {n : ℕ}

namespace GradedDifferential

structure Transition {Z : Type w} [AddCommGroup Z] [Module R Z]
    (C : GradedDifferential R n Z V) (D : GradedDifferential R n Z W) where
  map : V →ₗ[R] W
  comm : ∀ x, map (C.d x) = D.d (map x)
  projection : ∀ m x, map (C.proj m x) = D.proj m (map x)
  augmentation : ∀ x, D.aug (map x) = C.aug x

namespace Transition

section

variable {Z : Type w} [AddCommGroup Z] [Module R Z]
  {C : GradedDifferential R n Z V} {D : GradedDifferential R n Z W}
  (f : Transition C D)

def Vanishes : Prop :=
  ∀ (m a : ℕ), 0 < a → a ≤ n → ∀ x, C.proj m x = x →
    (C.d ^ a) x = 0 → (m = 0 → C.aug x = 0) →
      f.map x ∈ range (D.d ^ (n + 1 - a))

theorem comm_pow (a : ℕ) (x : V) : f.map ((C.d ^ a) x) = (D.d ^ a) (f.map x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, f.comm, ih, pow_succ', mul_apply_eq_comp]

end

variable {C : GradedDifferential R n Z V} {D : GradedDifferential R n Z W}
  (f : Transition C D)

def component : ∀ i, C.space i →ₗ[R] D.space i
  | 0 => LinearMap.id
  | i + 1 =>
    (f.map.comp (range (C.proj (degree n i))).subtype).codRestrict
      (range (D.proj (degree n i))) fun x =>
        ⟨f.map x.val, by rw [← f.projection, C.fixed]; rfl⟩

variable [NeZero n]

def toTransition : C.complex.Transition D.complex where
  map := f.component
  comm i x := by
    cases i with
    | zero => exact (f.augmentation x.val).symm
    | succ i => exact Subtype.ext (f.comm_pow _ x.val)
  bijective := Function.bijective_id

theorem toTransition_vanishes (hf : f.Vanishes) : f.toTransition.Vanishes := by
  intro i x hx
  cases i with
  | zero =>
    obtain ⟨y, hy, he⟩ := D.onto x
    exact ⟨(⟨y, y, hy⟩ : range (D.proj 0)), he⟩
  | succ i =>
    change range (C.proj (degree n i)) at x
    suffices f.map x.val ∈ range (D.d ^ exponent n i) by
      obtain ⟨y, hy⟩ := this
      let z : range (D.proj (degree n (i + 1))) :=
        ⟨D.proj (degree n (i + 1)) y, mem_range_self _ _⟩
      refine ⟨z, Subtype.ext ?_⟩
      change (D.d ^ exponent n i) (D.proj (degree n (i + 1)) y) = f.map x.val
      rw [degree, ← D.lower, hy, ← f.projection, C.fixed]
    cases i with
    | zero =>
      have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
      have hd : (C.d ^ n) x.val = 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        have hfix : C.proj 0 x.val = x.val := C.fixed x
        rw [show (C.d ^ n) = C.d ^ (m + 1) from congrArg (C.d ^ ·) hm, pow_succ,
          mul_apply_eq_comp, ← hfix, C.bottom, map_zero]
      have h := hf 0 n hn le_rfl _ (C.fixed x) hd (fun _ => hx)
      rw [show n + 1 - n = 1 by omega] at h
      exact h
    | succ i =>
      have hn := exponent_bounds (n := n) i
      change C.differential (i + 1) x = 0 at hx
      have hd : (C.d ^ exponent n i) x.val = 0 := congrArg Subtype.val hx
      apply hf (degree n (i + 1)) _ hn.1 hn.2 _ (C.fixed x) hd
      intro hi
      have hh := degree_ge (n := n) (i + 1)
      omega

end Transition

end GradedDifferential

end B0188
