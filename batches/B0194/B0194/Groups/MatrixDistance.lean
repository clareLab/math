module

public import B0194.Groups.MixedDeterminant
public import B0194.Groups.FourPointTree

@[expose] public noncomputable section

namespace B0194.MixedDeterminant

open Multiplicative

variable {R : Type*} [CommRing R] (v : Valuation R (WithZero (Multiplicative ℤ)))

local notation "M" => Matrix.GeneralLinearGroup (Fin 2) R

theorem exists_degree (A B : M) : ∃ n : ℤ, maximum v A B = ↑(ofAdd n) := by
  generalize he : maximum v A B = x
  cases x using WithZero.cases_on with
  | zero => exact (maximum_ne_zero v A B he).elim
  | coe x => exact ⟨x.toAdd, rfl⟩

def degree (A B : M) : ℤ := (exists_degree v A B).choose

theorem maximum_eq (A B : M) : maximum v A B = ↑(ofAdd (degree v A B)) :=
  (exists_degree v A B).choose_spec

theorem degree_symm (A B : M) : degree v A B = degree v B A := by
  have h := maximum_comm v A B
  rw [maximum_eq, maximum_eq, WithZero.coe_inj] at h
  exact congrArg toAdd h

def distance (A B : M) : ℤ :=
  2 * degree v A B - degree v A A - degree v B B

theorem distance_self (A : M) : distance v A A = 0 := by unfold distance; omega

theorem distance_symm (A B : M) : distance v A B = distance v B A := by
  unfold distance
  rw [degree_symm v A B]
  omega

theorem four_point (A B C D : M) :
    distance v A B + distance v C D ≤
      max (distance v A C + distance v B D) (distance v A D + distance v B C) := by
  have h := maximum_mul_le v A B C D
  simp only [maximum_eq, ← WithZero.coe_mul, ← ofAdd_add, le_max_iff,
    WithZero.coe_le_coe, ofAdd_le] at h
  unfold distance
  omega

theorem degree_inv_mul (A B : M) :
    degree v A B = degree v A A + degree v 1 (A⁻¹ * B) := by
  have h := maximum_inv_mul v A B
  simp only [maximum_eq, ← WithZero.coe_mul, ← ofAdd_add, WithZero.coe_inj] at h
  exact congrArg toAdd h

theorem distance_eq (A B : M) :
    (↑(ofAdd (distance v A B)) : WithZero (Multiplicative ℤ)) =
      maximum v 1 (A⁻¹ * B) * maximum v 1 (B⁻¹ * A) := by
  have h := degree_inv_mul v A B
  have h' := degree_inv_mul v B A
  rw [degree_symm v B A] at h'
  rw [maximum_eq, maximum_eq, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  unfold distance
  omega

def coefficient (X : M) (i j k l : Fin 2) : R :=
  X.val i j * (X⁻¹).val k l

theorem coefficient_le (A B : M) (i j k l : Fin 2) :
    v (coefficient (A⁻¹ * B) i j k l) ≤ ↑(ofAdd (distance v A B)) := by
  rw [distance_eq, coefficient, map_mul, mul_inv_rev, inv_inv]
  exact mul_le_mul (entry_le v _ _ _) (entry_le v _ _ _) zero_le zero_le

theorem distance_attained (A B : M) : ∃ i j k l,
    (↑(ofAdd (distance v A B)) : WithZero (Multiplicative ℤ)) =
      v (coefficient (A⁻¹ * B) i j k l) := by
  obtain ⟨i, j, h⟩ := entry_attained v (A⁻¹ * B)
  obtain ⟨k, l, h'⟩ := entry_attained v (B⁻¹ * A)
  exact ⟨i, j, k, l, by rw [distance_eq, h, h', coefficient, map_mul, mul_inv_rev, inv_inv]⟩

theorem distance_le_of_coefficients {A B C D : M}
    (h : ∀ i j k l, coefficient (A⁻¹ * B) i j k l = coefficient (C⁻¹ * D) i j k l) :
    distance v A B ≤ distance v C D := by
  obtain ⟨i, j, k, l, he⟩ := distance_attained v A B
  rw [← ofAdd_le, ← WithZero.coe_le_coe, he, h]
  exact coefficient_le v C D i j k l

theorem exists_tree_of_coefficients {G : Type*} [Group G] (f : G → M)
    (hf : ∀ a b i j k l, coefficient ((f a)⁻¹ * f b) i j k l =
      coefficient (f (a⁻¹ * b)) i j k l) :
    ∃ T : TreeAction G, ∀ x, ∃ b : ℤ, ∀ g ∈ T.stab x, ∀ i j k l,
      v (coefficient (f g) i j k l) ≤ ↑(ofAdd b) := by
  have he (g a b : G) (i j k l : Fin 2) :
      coefficient ((f (g * a))⁻¹ * f (g * b)) i j k l =
        coefficient ((f a)⁻¹ * f b) i j k l := by
    rw [hf, hf, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let D : FourPointDistance G := {
    d a b := distance v (f a) (f b)
    self a := distance_self v _
    symm a b := distance_symm v _ _
    invariant g a b := le_antisymm (distance_le_of_coefficients v (he g a b))
      (distance_le_of_coefficients v (fun i j k l => (he g a b i j k l).symm))
    four a b c e := four_point v _ _ _ _ }
  refine ⟨D.tree, fun x => ?_⟩
  obtain ⟨b, hb⟩ := D.stabilizer_bound x
  refine ⟨b, fun g hg i j k l => ?_⟩
  have h := coefficient_le v (f 1) (f g) i j k l
  rw [hf, inv_one, one_mul, distance_symm] at h
  exact h.trans (WithZero.coe_le_coe.mpr (ofAdd_le.mpr (hb g hg)))

end B0194.MixedDeterminant
