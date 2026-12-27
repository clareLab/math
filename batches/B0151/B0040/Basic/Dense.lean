module

public import B0040.Basic.LinSys

@[expose] public section

namespace B0040

open scoped commutatorElement

namespace IntSys

variable (m : ℕ) {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℤ) (b : Fin k → ℤ)

theorem pow_x (j : Fin n) : (PresentedGroup.of (some j) : Γ m A b) ^ m = 1 := by
  rw [PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))

theorem pow_J : J m A b ^ m = 1 := by
  rw [J, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inl (Or.inl rfl))))

theorem comm_J (j : Fin n) : Commute (PresentedGroup.of (some j) : Γ m A b) (J m A b) := by
  rw [← commutatorElement_eq_one_iff_commute, J, PresentedGroup.of, PresentedGroup.of,
    ← map_commutatorElement]
  exact PresentedGroup.one_of_mem (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))

theorem comm_rel {i : Fin k} {j l : Fin n} (hj : A i j ≠ 0) (hl : A i l ≠ 0) :
    Commute (PresentedGroup.of (some j) : Γ m A b) (PresentedGroup.of (some l)) := by
  rw [← commutatorElement_eq_one_iff_commute, PresentedGroup.of, PresentedGroup.of,
    ← map_commutatorElement]
  exact PresentedGroup.one_of_mem (Or.inl (Or.inr ⟨i, j, l, hj, hl, rfl⟩))

theorem row_rel (i : Fin k) :
    ((List.finRange n).map fun j => (PresentedGroup.of (some j) : Γ m A b) ^ A i j).prod =
      J m A b ^ b i := by
  have h := PresentedGroup.one_of_mem (rels := rels m A b) (Or.inr ⟨i, rfl⟩)
  rw [map_mul, map_inv, mul_inv_eq_one, map_list_prod, map_zpow, List.map_map] at h
  simpa [Function.comp_def, map_zpow, PresentedGroup.of, J] using h

end IntSys

end B0040
