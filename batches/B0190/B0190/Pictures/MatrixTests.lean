module

public import B0190.Pictures.Relators
public import B0187.Groups.UniformSeparation
public import B0187.Rank.Approximation

@[expose] public section

namespace B0190

open B0187

noncomputable section

open Matrix
open scoped Kronecker

variable {H k : Type*} [Group H] [Field k] {m n : ℕ}

def matrixLength (A : GL (Fin n) k) : ℝ := ((A.val - 1).rank : ℝ)

theorem rank_mul_unit (A : Matrix (Fin n) (Fin n) k) (B : GL (Fin n) k) :
    (A * B.val).rank = A.rank := by
  refine le_antisymm (rank_mul_le_left _ _) ?_
  have h := rank_mul_le_left (A * B.val) (B⁻¹).val
  rwa [mul_assoc, Units.mul_inv, mul_one] at h

theorem rank_unit_mul (A : GL (Fin n) k) (B : Matrix (Fin n) (Fin n) k) :
    (A.val * B).rank = B.rank := by
  refine le_antisymm (rank_mul_le_right _ _) ?_
  have h := rank_mul_le_right (A⁻¹).val (A.val * B)
  rwa [← mul_assoc, Units.inv_mul, one_mul] at h

theorem matrixLength_mul_inv (A B : GL (Fin n) k) :
    matrixLength (A * B⁻¹) = ((B.val - A.val).rank : ℝ) := by
  rw [matrixLength, ← rank_mul_unit _ B, sub_mul, Units.val_mul, mul_assoc,
    Units.inv_mul, mul_one, one_mul, ← neg_sub, rank_neg_real]

theorem isInvariantLength_matrix (φ : H →* GL (Fin n) k) :
    IsInvariantLength (matrixLength ∘ φ) where
  one := by simp [matrixLength]
  inv x := by
    rw [Function.comp_apply, Function.comp_apply, map_inv, ← one_mul (φ x)⁻¹,
      matrixLength_mul_inv]
    rfl
  mul x y := by
    simp only [Function.comp_apply, map_mul, matrixLength, Units.val_mul]
    have h := rank_add_le_real ((φ x).val - 1) ((φ x).val * ((φ y).val - 1))
    rwa [rank_unit_mul, mul_sub, mul_one, show (φ x).val - 1 +
      ((φ x).val * (φ y).val - (φ x).val) = (φ x).val * (φ y).val - 1 by abel] at h
  conj x y := by
    simp only [Function.comp_apply, map_mul, map_inv, matrixLength_mul_inv, Units.val_mul]
    rw [← neg_sub, rank_neg_real]
    rw [show (φ x).val * (φ y).val - (φ x).val =
        (φ x).val * ((φ y).val - 1) by rw [mul_sub, mul_one], rank_unit_mul]
    rfl

abbrev TensorIndex (m n : ℕ) := (Fin m × Fin 3) × (Fin n × Fin 3)

def tensorHom (φ : H →* GL (Fin m) k) (ψ : H →* GL (Fin n) k) :
    H →* GL (Fin (Fintype.card (TensorIndex m n))) k :=
  MonoidHom.toHomUnits
    ((reindexAlgEquiv k k (Fintype.equivFin (TensorIndex m n))).toMonoidHom.comp
      ({ toFun := fun x => padding (φ x).val ⊗ₖ padding (ψ x).val
         map_one' := by simp [padding_one]
         map_mul' := by
           intro x y
           simp only [map_mul, Units.val_mul, ← padding_mul, mul_kronecker_mul] } :
        H →* Matrix (TensorIndex m n) (TensorIndex m n) k))

theorem matrixLength_tensorHom (φ : H →* GL (Fin m) k) (ψ : H →* GL (Fin n) k) (x : H) :
    matrixLength (tensorHom φ ψ x) =
      ((padding (φ x).val ⊗ₖ padding (ψ x).val - 1).rank : ℝ) := by
  change (((reindexAlgEquiv k k (Fintype.equivFin (TensorIndex m n))
    (padding (φ x).val ⊗ₖ padding (ψ x).val) - 1).rank : ℝ)) = _
  rw [← map_one (reindexAlgEquiv k k (Fintype.equivFin (TensorIndex m n))), ← map_sub,
    coe_reindexAlgEquiv, rank_reindex]

theorem tensorHom_upper (φ : H →* GL (Fin m) k) (ψ : H →* GL (Fin n) k) (x : H) :
    matrixLength (tensorHom φ ψ x) ≤ matrixLength (φ x) * (n * 3) +
      (m * 3 : ℝ) * matrixLength (ψ x) := by
  let A := padding (φ x).val
  let B := padding (ψ x).val
  have he : A ⊗ₖ B - 1 = (A - 1) ⊗ₖ B + 1 ⊗ₖ (B - 1) := by
    simpa only [one_kronecker_one] using kronecker_sub_kronecker A 1 B 1
  have h := (rank_add_le ((A - 1) ⊗ₖ B) (1 ⊗ₖ (B - 1))).trans
    (Nat.add_le_add (rank_kronecker_le (A - 1) B)
      (rank_kronecker_le' (1 : Matrix (Fin m × Fin 3) (Fin m × Fin 3) k) (B - 1)))
  rw [← he] at h
  simp only [A, B, Fintype.card_prod, Fintype.card_fin, rank_padding_sub_one] at h
  rw [matrixLength_tensorHom, matrixLength, matrixLength]
  exact_mod_cast h

theorem tensorHom_lower (φ : H →* GL (Fin m) k) (ψ : H →* GL (Fin n) k) (x : H) :
    matrixLength (φ x) * n + m * matrixLength (ψ x) ≤ matrixLength (tensorHom φ ψ x) := by
  have h := rank_kronecker_sub_one (padding (φ x).val) (padding (ψ x).val)
  simp only [Fintype.card_prod, Fintype.card_fin, rank_padding_sub_one] at h
  have hm := rank_le_card_height ((φ x).val - 1)
  have hn := rank_le_card_height ((ψ x).val - 1)
  rw [Fintype.card_fin] at hm hn
  rw [matrixLength_tensorHom, matrixLength, matrixLength]
  have h₁ : n ≤ n * 3 - ((ψ x).val - 1).rank := by omega
  have h₂ : m ≤ m * 3 - 2 * ((φ x).val - 1).rank := by omega
  exact_mod_cast (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_right _ h₂)).trans h

end

end B0190
