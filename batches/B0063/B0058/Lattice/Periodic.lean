module

public import B0058.Lattice.Cocycle

@[expose] public section

namespace B0058

open Finset Function

variable {α : Type*} {n : ℕ}

def IsPeriodic (p : ℕ) (f : (Fin n → ℤ) → α) : Prop :=
  ∀ x i, f (x + (p : ℤ) • unitVector i) = f x

def periodize (p : ℕ) (f : (Fin n → ℤ) → α) (x : Fin n → ℤ) : α :=
  f (fun i => (((x i : ℤ) : ZMod p).val : ℤ))

theorem periodize_isPeriodic (p : ℕ) (f : (Fin n → ℤ) → α) : IsPeriodic p (periodize p f) := by
  intro x i
  unfold periodize
  congr 1
  funext l
  simp [unitVector]

theorem IsPeriodic.add_zsmul {p : ℕ} {f : (Fin n → ℤ) → α} (hf : IsPeriodic p f)
    (x : Fin n → ℤ) (i : Fin n) (z : ℤ) : f (x + (p * z) • unitVector i) = f x := by
  induction z generalizing x with
  | zero => simp
  | succ z ih =>
    have : x + ((p : ℤ) * (z + 1)) • unitVector i =
        (x + ((p : ℤ) * z) • unitVector i) + (p : ℤ) • unitVector i := by
      rw [mul_add, mul_one, add_smul, add_assoc]
    rw [this, hf, ih]
  | pred z ih =>
    have h1 := hf (x + ((p : ℤ) * (-z - 1)) • unitVector i) i
    have : x + ((p : ℤ) * (-z - 1)) • unitVector i + (p : ℤ) • unitVector i =
        x + ((p : ℤ) * -z) • unitVector i := by
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    rw [this, ih] at h1
    exact h1.symm

theorem IsPeriodic.add_smul {p : ℕ} {f : (Fin n → ℤ) → α} (hf : IsPeriodic p f)
    (x w : Fin n → ℤ) : f (x + (p : ℤ) • w) = f x := by
  have key : ∀ (s : Finset (Fin n)) (y : Fin n → ℤ),
      f (y + ∑ i ∈ s, ((p : ℤ) * w i) • unitVector i) = f y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro y
      rw [Finset.sum_insert hj, ← add_assoc, ih, hf.add_zsmul]
  have hw : (p : ℤ) • w = ∑ i, ((p : ℤ) * w i) • unitVector i := by
    conv_lhs => rw [eq_sum_unitVector w]
    rw [Finset.smul_sum]
    simp only [smul_smul]
  rw [hw, key]

theorem IsPeriodic.periodize_eq {p : ℕ} [NeZero p] {f : (Fin n → ℤ) → α} (hf : IsPeriodic p f) :
    periodize p f = f := by
  funext x
  unfold periodize
  have hx : x = (fun i => (((x i : ℤ) : ZMod p).val : ℤ)) + (p : ℤ) • fun i => x i / p := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZMod.val_intCast]
    rw [add_comm]
    exact (Int.mul_ediv_add_emod (x l) p).symm
  conv_rhs => rw [hx]
  exact (hf.add_smul _ _).symm

end B0058
