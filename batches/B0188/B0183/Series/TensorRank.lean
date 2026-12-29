module

public import B0183.Series.TriangularAction

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series.FiniteAction

open LinearMap Module
open scoped TensorProduct

universe u w

variable {k : Type u} [Field k] {X : Type w} (P Q : FiniteAction k X)
  [Fintype X] {a c : ℕ}

theorem rank_tensor_left (A : Mat (Series k X) a c) :
    Q.dim * P.rank A ≤ (P.tensor Q).rank A := by
  obtain ⟨b, hb⟩ := exists_triangular_basis Q.length Q.dim Q.V Q.generator
    (fun l hl => Q.nilpotent l hl.ge) rfl
  let π := fun φ : Q.V →ₗ[k] k =>
    (TensorProduct.rid k P.V).toLinearMap ∘ₗ TensorProduct.map LinearMap.id φ
  exact triangular_rank P Q (P.tensor Q) (TensorProduct.mk k P.V Q.V)
    (fun x v z => by rw [generator_tensor]; exact tensorGenerator_apply P Q x v z)
    π (fun φ v z => by
      change (TensorProduct.rid k P.V)
        (TensorProduct.map LinearMap.id φ (v ⊗ₜ[k] z)) = _
      simp) b hb A

theorem rank_tensor_right (A : Mat (Series k X) a c) :
    P.dim * Q.rank A ≤ (P.tensor Q).rank A := by
  obtain ⟨b, hb⟩ := exists_triangular_basis P.length P.dim P.V P.generator
    (fun l hl => P.nilpotent l hl.ge) rfl
  let π := fun φ : P.V →ₗ[k] k =>
    (TensorProduct.lid k Q.V).toLinearMap ∘ₗ TensorProduct.map φ LinearMap.id
  exact triangular_rank Q P (P.tensor Q) (TensorProduct.mk k P.V Q.V).flip
    (fun x v z => by
      rw [generator_tensor, add_comm]
      exact tensorGenerator_apply P Q x z v)
    π (fun φ v z => by
      change (TensorProduct.lid k Q.V)
        (TensorProduct.map φ LinearMap.id (z ⊗ₜ[k] v)) = _
      simp) b hb A

theorem ratio_tensor_left (A : Mat (Series k X) a c) :
    P.ratio A ≤ (P.tensor Q).ratio A := by
  unfold ratio
  rw [div_le_div_iff₀ (by exact_mod_cast P.dim_pos) (by exact_mod_cast (P.tensor Q).dim_pos),
    dim_tensor]
  exact_mod_cast (show P.rank A * (P.dim * Q.dim) ≤ (P.tensor Q).rank A * P.dim by
    calc
      _ = Q.dim * P.rank A * P.dim := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (P.rank_tensor_left Q A))

theorem ratio_tensor_right (A : Mat (Series k X) a c) :
    Q.ratio A ≤ (P.tensor Q).ratio A := by
  unfold ratio
  rw [div_le_div_iff₀ (by exact_mod_cast Q.dim_pos) (by exact_mod_cast (P.tensor Q).dim_pos),
    dim_tensor]
  exact_mod_cast (show Q.rank A * (P.dim * Q.dim) ≤ (P.tensor Q).rank A * Q.dim by
    calc
      _ = P.dim * Q.rank A * Q.dim := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (P.rank_tensor_right Q A))

end B0183.Series.FiniteAction
