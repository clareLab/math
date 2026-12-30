module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace B0194

open Matrix

namespace MixedDeterminant

variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation R Γ)

local notation "M" => GeneralLinearGroup (Fin 2) R

def minor (A B : M) (i j : Fin 2) : R :=
  A.val 0 i * B.val 1 j - A.val 1 i * B.val 0 j

theorem plucker (A B C D : M) (i j k l : Fin 2) :
    minor A B i j * minor C D k l =
      minor A C i k * minor B D j l - minor A D i l * minor B C j k := by
  unfold minor
  ring

def maximum (A B : M) : Γ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin 2 × Fin 2 => v (minor A B p.1 p.2))

theorem attained (A B : M) : ∃ i j, maximum v A B = v (minor A B i j) := by
  obtain ⟨⟨i, j⟩, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Fin 2 × Fin 2 => v (minor A B p.1 p.2))
  exact ⟨i, j, he⟩

theorem le_maximum (A B : M) (i j : Fin 2) :
    v (minor A B i j) ≤ maximum v A B :=
  Finset.le_sup' (fun p : Fin 2 × Fin 2 => v (minor A B p.1 p.2))
    (Finset.mem_univ (i, j))

theorem maximum_comm (A B : M) : maximum v A B = maximum v B A := by
  suffices ∀ X Y : M, maximum v X Y ≤ maximum v Y X from
    le_antisymm (this A B) (this B A)
  intro X Y
  obtain ⟨i, j, h⟩ := attained v X Y
  rw [h, show minor X Y i j = -minor Y X j i by unfold minor; ring, v.map_neg]
  exact le_maximum v Y X _ _

theorem maximum_mul_le (A B C D : M) :
    maximum v A B * maximum v C D ≤
      max (maximum v A C * maximum v B D) (maximum v A D * maximum v B C) := by
  obtain ⟨i, j, h⟩ := attained v A B
  obtain ⟨k, l, h'⟩ := attained v C D
  rw [h, h', ← map_mul, plucker, sub_eq_add_neg]
  apply (v.map_add _ _).trans
  rw [v.map_neg, map_mul, map_mul]
  exact max_le_max
    (mul_le_mul (le_maximum v A C i k) (le_maximum v B D j l) zero_le zero_le)
    (mul_le_mul (le_maximum v A D i l) (le_maximum v B C j k) zero_le zero_le)

theorem minor_mul (X A B : M) (i j : Fin 2) :
    minor (X * A) (X * B) i j = X.val.det * minor A B i j := by
  simp only [minor, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, det_fin_two]
  ring

theorem maximum_mul (X A B : M) :
    maximum v (X * A) (X * B) = v X.val.det * maximum v A B := by
  apply le_antisymm
  · obtain ⟨i, j, h⟩ := attained v (X * A) (X * B)
    rw [h, minor_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (le_maximum v A B i j) zero_le
  obtain ⟨i, j, h⟩ := attained v A B
  rw [h, ← map_mul, ← minor_mul]
  exact le_maximum v _ _ _ _

theorem entry_le (A : M) (i j : Fin 2) : v (A.val i j) ≤ maximum v 1 A := by
  fin_cases i
  · simpa [minor] using le_maximum v 1 A 1 j
  simpa [minor] using le_maximum v 1 A 0 j

theorem entry_attained (A : M) : ∃ i j, maximum v 1 A = v (A.val i j) := by
  obtain ⟨i, j, h⟩ := attained v 1 A
  fin_cases i
  · exact ⟨1, j, by simpa [minor] using h⟩
  exact ⟨0, j, by simpa [minor] using h⟩

theorem maximum_one : maximum v (1 : M) 1 = 1 := by
  apply le_antisymm
  · obtain ⟨i, j, h⟩ := entry_attained v (1 : M)
    rw [h, Units.val_one, Matrix.one_apply]
    split <;> simp
  simpa using entry_le v (1 : M) 0 0

theorem maximum_self (A : M) : maximum v A A = v A.val.det := by
  simpa [maximum_one] using maximum_mul v A 1 1

theorem maximum_ne_zero (A B : M) : maximum v A B ≠ 0 := by
  have h := maximum_mul_le v A A B B
  rw [maximum_self, maximum_self, max_self] at h
  have hu (X : M) : v X.val.det ≠ 0 := (X.det.isUnit.map v).ne_zero
  intro he
  rw [he, zero_mul] at h
  exact (mul_ne_zero (hu A) (hu B)) (le_antisymm h zero_le)

theorem maximum_inv_mul (A B : M) :
    maximum v A B = maximum v A A * maximum v 1 (A⁻¹ * B) := by
  rw [maximum_self, ← maximum_mul, mul_one, mul_inv_cancel_left]

end MixedDeterminant

end B0194
