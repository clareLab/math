module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace B0171

noncomputable section

class HasFiniteFactorisations (M : Type*) [Mul M] : Prop where
  finite_factorisations : ∀ m : M, {p : M × M | p.1 * p.2 = m}.Finite

variable {R M : Type*}

def factorisations [Mul M] [HasFiniteFactorisations M] (m : M) : Finset (M × M) :=
  (HasFiniteFactorisations.finite_factorisations m).toFinset

theorem mem_factorisations [Mul M] [HasFiniteFactorisations M] {m : M} {p : M × M} :
    p ∈ factorisations m ↔ p.1 * p.2 = m :=
  Set.Finite.mem_toFinset _

def LargeMonoidAlgebra (R M : Type*) : Type _ := M → R

namespace LargeMonoidAlgebra

def coeff (f : LargeMonoidAlgebra R M) (m : M) : R := f m

def ofCoeff (f : M → R) : LargeMonoidAlgebra R M := f

@[simp] theorem coeff_ofCoeff (f : M → R) (m : M) : (ofCoeff f).coeff m = f m := rfl

@[ext]
theorem ext {f g : LargeMonoidAlgebra R M} (h : ∀ m, f.coeff m = g.coeff m) : f = g :=
  funext h

instance [AddCommGroup R] : AddCommGroup (LargeMonoidAlgebra R M) :=
  inferInstanceAs (AddCommGroup (M → R))

section Additive

variable [AddCommGroup R]

@[simp] theorem coeff_zero (m : M) : (0 : LargeMonoidAlgebra R M).coeff m = 0 := rfl

@[simp] theorem coeff_add (f g : LargeMonoidAlgebra R M) (m : M) :
    (f + g).coeff m = f.coeff m + g.coeff m := rfl

@[simp] theorem coeff_neg (f : LargeMonoidAlgebra R M) (m : M) : (-f).coeff m = -f.coeff m := rfl

@[simp] theorem coeff_sub (f g : LargeMonoidAlgebra R M) (m : M) :
    (f - g).coeff m = f.coeff m - g.coeff m := rfl

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → LargeMonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  Finset.sum_apply m s f

end Additive

variable [Ring R] [Monoid M] [HasFiniteFactorisations M]

instance : Mul (LargeMonoidAlgebra R M) :=
  ⟨fun f g m => ∑ p ∈ factorisations m, f.coeff p.1 * g.coeff p.2⟩

theorem coeff_mul (f g : LargeMonoidAlgebra R M) (m : M) :
    (f * g).coeff m = ∑ p ∈ factorisations m, f.coeff p.1 * g.coeff p.2 := rfl

open Classical in
instance : One (LargeMonoidAlgebra R M) :=
  ⟨fun m => if m = 1 then 1 else 0⟩

omit [HasFiniteFactorisations M] in
open Classical in
theorem coeff_one (m : M) : (1 : LargeMonoidAlgebra R M).coeff m = if m = 1 then 1 else 0 :=
  rfl

theorem mul_assoc' (f g h : LargeMonoidAlgebra R M) : f * g * h = f * (g * h) := by
  ext m
  calc ((f * g) * h).coeff m
      = ∑ p ∈ factorisations m, ∑ q ∈ factorisations p.1,
          f.coeff q.1 * g.coeff q.2 * h.coeff p.2 := by
        simp only [coeff_mul, Finset.sum_mul]
    _ = ∑ x ∈ (factorisations m).sigma fun p => factorisations p.1,
          f.coeff x.2.1 * g.coeff x.2.2 * h.coeff x.1.2 :=
          (Finset.sum_sigma (factorisations m) (fun p => factorisations p.1)
            (fun x => f.coeff x.2.1 * g.coeff x.2.2 * h.coeff x.1.2)).symm
    _ = ∑ y ∈ (factorisations m).sigma fun p => factorisations p.2,
          f.coeff y.1.1 * (g.coeff y.2.1 * h.coeff y.2.2) := by
        refine Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 * x.1.2), (x.2.2, x.1.2)⟩)
          (fun y => ⟨(y.1.1 * y.2.1, y.2.2), (y.1.1, y.2.1)⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
          obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hx
          simp only [mem_factorisations] at h1 h2
          refine Finset.mem_sigma.mpr ⟨mem_factorisations.mpr ?_, mem_factorisations.mpr rfl⟩
          show c * (d * b) = m
          rw [← mul_assoc, h2, h1]
        · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hy
          obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hy
          simp only [mem_factorisations] at h1 h2
          refine Finset.mem_sigma.mpr ⟨mem_factorisations.mpr ?_, mem_factorisations.mpr rfl⟩
          show a * c * d = m
          rw [mul_assoc, h2, h1]
        · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
          obtain ⟨-, h2⟩ := Finset.mem_sigma.mp hx
          simp only [mem_factorisations] at h2
          subst h2
          rfl
        · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hy
          obtain ⟨-, h2⟩ := Finset.mem_sigma.mp hy
          simp only [mem_factorisations] at h2
          subst h2
          rfl
        · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ -
          exact mul_assoc _ _ _
    _ = (f * (g * h)).coeff m := by
        simp only [coeff_mul, Finset.mul_sum]
        exact Finset.sum_sigma (factorisations m) (fun p => factorisations p.2)
          (fun y => f.coeff y.1.1 * (g.coeff y.2.1 * h.coeff y.2.2))

theorem one_mul' (f : LargeMonoidAlgebra R M) : 1 * f = f := by
  classical
  ext m
  rw [coeff_mul, Finset.sum_eq_single (1, m)]
  · simp [coeff_one]
  · rintro ⟨a, b⟩ hp hne
    have hp' : a * b = m := mem_factorisations.mp hp
    have ha : a ≠ 1 := by
      rintro rfl
      apply hne
      rw [← hp', one_mul]
    simp [coeff_one, ha]
  · intro h
    exact absurd (mem_factorisations.mpr (one_mul m)) h

theorem mul_one' (f : LargeMonoidAlgebra R M) : f * 1 = f := by
  classical
  ext m
  rw [coeff_mul, Finset.sum_eq_single (m, 1)]
  · simp [coeff_one]
  · rintro ⟨a, b⟩ hp hne
    have hp' : a * b = m := mem_factorisations.mp hp
    have hb : b ≠ 1 := by
      rintro rfl
      apply hne
      rw [← hp', mul_one]
    simp [coeff_one, hb]
  · intro h
    exact absurd (mem_factorisations.mpr (mul_one m)) h

theorem zero_mul' (f : LargeMonoidAlgebra R M) : 0 * f = 0 := by
  ext m
  simp [coeff_mul]

theorem mul_zero' (f : LargeMonoidAlgebra R M) : f * 0 = 0 := by
  ext m
  simp [coeff_mul]

theorem left_distrib' (f g h : LargeMonoidAlgebra R M) : f * (g + h) = f * g + f * h := by
  ext m
  simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]

theorem right_distrib' (f g h : LargeMonoidAlgebra R M) : (f + g) * h = f * h + g * h := by
  ext m
  simp only [coeff_mul, coeff_add, add_mul, Finset.sum_add_distrib]

instance : Ring (LargeMonoidAlgebra R M) :=
  { (inferInstance : AddCommGroup (LargeMonoidAlgebra R M)) with
    mul := (· * ·)
    one := 1
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := mul_one'
    zero_mul := zero_mul'
    mul_zero := mul_zero'
    left_distrib := left_distrib'
    right_distrib := right_distrib' }

end LargeMonoidAlgebra

end

end B0171
