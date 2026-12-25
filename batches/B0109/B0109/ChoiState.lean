module

public import B0109.Statements.Main
public import B0059.ControlledPhase.Chars

@[expose] public section

namespace B0109

open Matrix B0059.Statements B0109.Statements
open scoped Kronecker

def kroneckerVector {X Y : Type} (v : X → ℂ) (w : Y → ℂ) : X × Y → ℂ := fun x => v x.1 * w x.2

theorem star_kroneckerVector {X Y : Type} (v : X → ℂ) (w : Y → ℂ) :
    star (kroneckerVector v w) = kroneckerVector (star v) (star w) := by
  funext x
  simp only [kroneckerVector, Pi.star_apply, star_mul']

theorem dotProduct_kroneckerVector {X Y : Type} [Fintype X] [Fintype Y] (v v' : X → ℂ)
    (w w' : Y → ℂ) :
    kroneckerVector v w ⬝ᵥ kroneckerVector v' w' = (v ⬝ᵥ v') * (w ⬝ᵥ w') := by
  simp only [dotProduct, kroneckerVector, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem vecMulVec_kroneckerVector {X Y : Type} (v v' : X → ℂ) (w w' : Y → ℂ) :
    vecMulVec (kroneckerVector v w) (kroneckerVector v' w') =
      vecMulVec v v' ⊗ₖ vecMulVec w w' := by
  ext x y
  simp only [vecMulVec_apply, kroneckerVector, kroneckerMap_apply]
  ring

theorem vecMulVec_sum_star {ι κ : Type} [Fintype κ] (v : κ → ι → ℂ) :
    vecMulVec (∑ j, v j) (star (∑ j, v j)) = ∑ j, ∑ k, vecMulVec (v j) (star (v k)) := by
  ext x y
  simp only [vecMulVec_apply, Finset.sum_apply, star_sum, Pi.star_apply, Finset.sum_mul_sum,
    Matrix.sum_apply]

def diagonalBasisVector (j : Fin 4) : Fin 4 × Fin 4 → ℂ := fun x => if x = (j, j) then 1 else 0

noncomputable def phaseVector (j : Fin 4) : Target × Target → ℂ :=
  fun x => if x.1 = x.2 then phase x.2 j / 8 else 0

theorem star_dotProduct_diagonalBasisVector (j k : Fin 4) :
    star (diagonalBasisVector j) ⬝ᵥ diagonalBasisVector k = if j = k then 1 else 0 := by
  rw [dotProduct, Finset.sum_eq_single (j, j)]
  · by_cases h : j = k
    · subst h
      simp [diagonalBasisVector]
    · simp [diagonalBasisVector, h]
  · intro x _ hx
    simp [diagonalBasisVector, hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem star_dotProduct_phaseVector (j k : Fin 4) :
    star (phaseVector j) ⬝ᵥ phaseVector k = if j = k then 1 else 0 := by
  have h : ∀ x : Target × Target, star (phaseVector j) x * phaseVector k x =
      if x.1 = x.2 then star (phase x.2 j) * phase x.2 k / 64 else 0 := by
    intro x
    by_cases hx : x.1 = x.2
    · simp only [phaseVector, Pi.star_apply, ite_eq_left hx]
      rw [star_div₀, star_ofNat]
      ring
    · simp only [phaseVector, Pi.star_apply, ite_eq_right hx, star_zero, zero_mul]
  rw [dotProduct, Finset.sum_congr rfl fun x _ => h x, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_div, B0059.sum_phase2]
  split_ifs <;> norm_num

noncomputable def schmidtVector : (Fin 4 × Fin 4) × (Target × Target) → ℂ :=
  ∑ j, kroneckerVector (diagonalBasisVector j) (phaseVector j)

theorem schmidtVector_apply (x : (Fin 4 × Fin 4) × (Target × Target)) :
    schmidtVector x = controlledPhase (x.1.2, x.2.2) (x.1.1, x.2.1) / 8 := by
  obtain ⟨⟨a', a⟩, ⟨b', b⟩⟩ := x
  rw [schmidtVector, Finset.sum_apply, Finset.sum_eq_single a]
  · simp only [kroneckerVector, diagonalBasisVector, phaseVector, B0059.controlledPhase_apply]
    by_cases ha : a' = a
    · subst ha
      by_cases hb : b' = b
      · subst hb
        simp
      · simp [hb, Ne.symm hb]
    · simp [ha, Ne.symm ha]
  · intro j _ hj
    simp [kroneckerVector, diagonalBasisVector, Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem choiState_eq :
    choiState controlledPhase = (1 / 4 : ℂ) • vecMulVec schmidtVector (star schmidtVector) := by
  have hc : ((Fintype.card (Fin 4) * Fintype.card Target : ℕ) : ℂ) = 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  ext x y
  simp only [choiState, hc, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
    schmidtVector_apply, star_div₀, star_ofNat, smul_eq_mul]
  ring

noncomputable def choiComponent (j k : Fin 4) :
    Matrix ((Fin 4 × Fin 4) × (Target × Target)) ((Fin 4 × Fin 4) × (Target × Target)) ℂ :=
  vecMulVec (diagonalBasisVector j) (star (diagonalBasisVector k)) ⊗ₖ
    vecMulVec (phaseVector j) (star (phaseVector k))

theorem choiState_eq_sum :
    choiState controlledPhase = ∑ j, ∑ k, (1 / 4 : ℂ) • choiComponent j k := by
  rw [choiState_eq, schmidtVector, vecMulVec_sum_star, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [choiComponent, star_kroneckerVector, vecMulVec_kroneckerVector]

theorem star_dotProduct_schmidtVector : star schmidtVector ⬝ᵥ schmidtVector = 4 := by
  simp only [schmidtVector, star_sum, sum_dotProduct, dotProduct_sum, star_kroneckerVector,
    dotProduct_kroneckerVector, star_dotProduct_diagonalBasisVector, star_dotProduct_phaseVector]
  norm_num [Fin.sum_univ_four]

end B0109
