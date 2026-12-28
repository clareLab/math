module

public import B0173.Classification.SparsificationNumber
public import B0173.Qubit.SiteOperatorAlgebra

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

theorem hamiltonian_kronecker_comm (A C : Matrix (Fin 2) (Fin 2) ℂ)
    (w : Matrix (Fin n) (Fin n) ℝ) : hamiltonian (A ⊗ₖ C) w = hamiltonian (C ⊗ₖ A) wᵀ := by
  unfold hamiltonian
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [pairOperator_kronecker_swap, transpose_apply]
  by_cases h : i = j
  · rw [ite_eq_right (not_not.2 h), ite_eq_right (not_not.2 h.symm)]
  · rw [ite_eq_left h, ite_eq_left (Ne.symm h)]

theorem supportCount_transpose (w : Matrix (Fin n) (Fin n) ℝ) :
    supportCount wᵀ = supportCount w := by
  unfold supportCount
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro e he
    have h := (mem_filter.1 (mem_coe.1 he)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, Ne.symm h.1, h.2⟩)
  · intro e he
    have h := (mem_filter.1 (mem_coe.1 he)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, Ne.symm h.1, h.2⟩)

theorem isSparsifier_kronecker_comm {A C : Matrix (Fin 2) (Fin 2) ℂ} {ε : ℝ}
    {w w' : Matrix (Fin n) (Fin n) ℝ} (h : IsSparsifier (A ⊗ₖ C) ε w w') :
    IsSparsifier (C ⊗ₖ A) ε wᵀ w'ᵀ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i j => h1 j i, fun i j hij hw => h2 j i (Ne.symm hij) hw, ?_, ?_⟩
  · rwa [← hamiltonian_kronecker_comm, ← hamiltonian_kronecker_comm]
  · rwa [← hamiltonian_kronecker_comm, ← hamiltonian_kronecker_comm]

theorem minSparsifierSize_kronecker_comm (A C : Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (w : Matrix (Fin n) (Fin n) ℝ) :
    minSparsifierSize (A ⊗ₖ C) ε w = minSparsifierSize (C ⊗ₖ A) ε wᵀ := by
  unfold minSparsifierSize
  congr 1
  ext k
  constructor
  · rintro ⟨w', hw', rfl⟩
    exact ⟨w'ᵀ, isSparsifier_kronecker_comm hw', supportCount_transpose w'⟩
  · rintro ⟨w', hw', rfl⟩
    refine ⟨w'ᵀ, ?_, supportCount_transpose w'⟩
    have h := isSparsifier_kronecker_comm hw'
    rwa [transpose_transpose] at h

theorem sparsificationNumber_kronecker_comm (A C : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) (ε : ℝ) :
    sparsificationNumber (A ⊗ₖ C) n ε = sparsificationNumber (C ⊗ₖ A) n ε := by
  unfold sparsificationNumber
  congr 1
  ext k
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨wᵀ, fun i j => hw j i, (minSparsifierSize_kronecker_comm A C ε w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨wᵀ, fun i j => hw j i, ?_⟩
    rw [minSparsifierSize_kronecker_comm, transpose_transpose]

end

end B0173
