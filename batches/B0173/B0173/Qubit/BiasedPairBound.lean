module

public import B0173.Qubit.BiasedPairOperator
public import B0173.Qubit.HamiltonianBounds
public import B0173.Matrix.SpectralTrace

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

theorem posSemidef_trace_smul_one_sub {m : Type} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    ((((trace A).re : ℝ) : ℂ) • (1 : Matrix m m ℂ) - A).PosSemidef := by
  refine posSemidef_smul_one_sub hA.1 fun k => ?_
  have h := trace_pow_re hA.1 1
  simp only [pow_one] at h
  rw [h]
  exact single_le_sum (f := fun k => hA.1.eigenvalues k) (fun k _ => hA.eigenvalues_nonneg k)
    (mem_univ k)

theorem re_trace_biasedVector (a b : ℝ) :
    (trace (vecMulVec (biasedVector a b) (star (biasedVector a b)))).re = a ^ 2 + b ^ 2 := by
  rw [trace_vecMulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp [biasedVector, Pi.star_apply]
  ring

theorem posSemidef_smul_one_sub_biasedPairOperator (s : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ((((s i) ^ 2 + (s j) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) -
      biasedPairOperator s i j).PosSemidef := by
  have h := posSemidef_trace_smul_one_sub
    (posSemidef_vecMulVec_self_star (biasedVector (s i) (s j)))
  rw [re_trace_biasedVector] at h
  have h2 := posSemidef_pairOperator h i j
  rwa [pairOperator_sub, pairOperator_smul, pairOperator_one hij] at h2

end

end B0173
