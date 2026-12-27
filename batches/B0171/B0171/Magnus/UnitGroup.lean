module

public import B0171.Magnus.LargeAlgebra
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0171

noncomputable section

namespace LargeMonoidAlgebra

variable {R M : Type*} [Ring R]

def HasOrderAtLeast (ℓ : M → ℕ) (f : LargeMonoidAlgebra R M) (d : ℕ) : Prop :=
  ∀ m, ℓ m < d → f.coeff m = 0

variable {ℓ : M → ℕ}

theorem hasOrderAtLeast_zero (f : LargeMonoidAlgebra R M) : HasOrderAtLeast ℓ f 0 :=
  fun _ hm => absurd hm (Nat.not_lt_zero _)

theorem HasOrderAtLeast.neg {f : LargeMonoidAlgebra R M} {d : ℕ} (hf : HasOrderAtLeast ℓ f d) :
    HasOrderAtLeast ℓ (-f) d := fun m hm => by rw [coeff_neg, hf m hm, neg_zero]

theorem HasOrderAtLeast.sub {f g : LargeMonoidAlgebra R M} {d : ℕ} (hf : HasOrderAtLeast ℓ f d)
    (hg : HasOrderAtLeast ℓ g d) : HasOrderAtLeast ℓ (f - g) d := fun m hm => by
  rw [coeff_sub, hf m hm, hg m hm, sub_zero]

theorem HasOrderAtLeast.add {f g : LargeMonoidAlgebra R M} {d : ℕ} (hf : HasOrderAtLeast ℓ f d)
    (hg : HasOrderAtLeast ℓ g d) : HasOrderAtLeast ℓ (f + g) d := fun m hm => by
  rw [coeff_add, hf m hm, hg m hm, add_zero]

theorem HasOrderAtLeast.mono {f : LargeMonoidAlgebra R M} {d e : ℕ} (hf : HasOrderAtLeast ℓ f d)
    (hed : e ≤ d) : HasOrderAtLeast ℓ f e := fun m hm => hf m (lt_of_lt_of_le hm hed)

variable [Monoid M] [HasFiniteFactorisations M] (hℓ : ∀ a b, ℓ (a * b) = ℓ a + ℓ b)
include hℓ

theorem HasOrderAtLeast.mul {f g : LargeMonoidAlgebra R M} {d e : ℕ}
    (hf : HasOrderAtLeast ℓ f d) (hg : HasOrderAtLeast ℓ g e) :
    HasOrderAtLeast ℓ (f * g) (d + e) := by
  intro m hm
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' : p.1 * p.2 = m := mem_factorisations.mp hp
  have := hℓ p.1 p.2
  rw [hp'] at this
  by_cases h1 : ℓ p.1 < d
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem HasOrderAtLeast.pow {f : LargeMonoidAlgebra R M} (hf : HasOrderAtLeast ℓ f 1) (k : ℕ) :
    HasOrderAtLeast ℓ (f ^ k) k := by
  induction k with
  | zero => exact hasOrderAtLeast_zero _
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hℓ hf

omit hℓ in
variable (ℓ) in
def geometricInverse (x : LargeMonoidAlgebra R M) : LargeMonoidAlgebra R M :=
  ofCoeff fun m => ∑ k ∈ Finset.range (ℓ m + 1), ((-x) ^ k).coeff m

theorem hasOrderAtLeast_geometricInverse_sub {x : LargeMonoidAlgebra R M}
    (hx : HasOrderAtLeast ℓ x 1) (N : ℕ) :
    HasOrderAtLeast ℓ (geometricInverse ℓ x - ∑ k ∈ Finset.range (N + 1), (-x) ^ k) (N + 1) := by
  intro m hm
  rw [coeff_sub, geometricInverse, coeff_ofCoeff, coeff_sum, sub_eq_zero]
  refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr
    (by have := Finset.mem_range.mp hk; omega)) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  exact (hx.neg.pow hℓ k) m (by omega)

theorem mul_geometricInverse {x : LargeMonoidAlgebra R M} (hx : HasOrderAtLeast ℓ x 1) :
    (1 + x) * geometricInverse ℓ x = 1 := by
  ext m
  have h1 : (1 + x) * ∑ k ∈ Finset.range (ℓ m + 1), (-x) ^ k = 1 - (-x) ^ (ℓ m + 1) := by
    have := mul_neg_geom_sum (-x) (ℓ m + 1)
    rwa [sub_neg_eq_add] at this
  have h2 := ((hasOrderAtLeast_zero (1 + x)).mul hℓ
    (hasOrderAtLeast_geometricInverse_sub hℓ hx (ℓ m))) m (by omega)
  have h3 : (1 + x) * geometricInverse ℓ x = (1 + x) * ∑ k ∈ Finset.range (ℓ m + 1), (-x) ^ k +
      (1 + x) * (geometricInverse ℓ x - ∑ k ∈ Finset.range (ℓ m + 1), (-x) ^ k) := by
    noncomm_ring
  rw [h3, coeff_add, h2, add_zero, h1, coeff_sub, (hx.neg.pow hℓ (ℓ m + 1)) m (by omega),
    sub_zero]

theorem geometricInverse_mul {x : LargeMonoidAlgebra R M} (hx : HasOrderAtLeast ℓ x 1) :
    geometricInverse ℓ x * (1 + x) = 1 := by
  ext m
  have h1 : (∑ k ∈ Finset.range (ℓ m + 1), (-x) ^ k) * (1 + x) = 1 - (-x) ^ (ℓ m + 1) := by
    have := geom_sum_mul_neg (-x) (ℓ m + 1)
    rwa [sub_neg_eq_add] at this
  have h2 := ((hasOrderAtLeast_geometricInverse_sub hℓ hx (ℓ m)).mul hℓ
    (hasOrderAtLeast_zero (1 + x))) m (by omega)
  have h3 : geometricInverse ℓ x * (1 + x) = (∑ k ∈ Finset.range (ℓ m + 1), (-x) ^ k) * (1 + x) +
      (geometricInverse ℓ x - ∑ k ∈ Finset.range (ℓ m + 1), (-x) ^ k) * (1 + x) := by
    noncomm_ring
  rw [h3, coeff_add, h2, add_zero, h1, coeff_sub, (hx.neg.pow hℓ (ℓ m + 1)) m (by omega),
    sub_zero]

theorem hasOrderAtLeast_geometricInverse_sub_one {x : LargeMonoidAlgebra R M}
    (hx : HasOrderAtLeast ℓ x 1) : HasOrderAtLeast ℓ (geometricInverse ℓ x - 1) 1 := by
  intro m hm
  have h := (hasOrderAtLeast_geometricInverse_sub hℓ hx 0) m (by omega)
  rw [zero_add, Finset.sum_range_one, pow_zero] at h
  exact h

def unitOfHasOrderAtLeast (x : LargeMonoidAlgebra R M) (hx : HasOrderAtLeast ℓ x 1) :
    (LargeMonoidAlgebra R M)ˣ :=
  ⟨1 + x, geometricInverse ℓ x, mul_geometricInverse hℓ hx, geometricInverse_mul hℓ hx⟩

end LargeMonoidAlgebra

end

end B0171
