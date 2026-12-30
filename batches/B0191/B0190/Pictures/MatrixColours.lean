module

public import B0190.Pictures.GraphBases
public import B0190.Pictures.MatrixLabelModels

@[expose] public section

namespace B0190

open B0187

noncomputable section

open Matrix

variable {k H : Type*} [Field k] [Group H] {m q t : ℕ}

abbrev ColourSpace (m q : ℕ) := Fin (m + m) × Fin q

def colourRepresentation (B : Fin q → DoubleBasis k m) :
    GL (Fin m) k →* GL (ColourSpace m q) k :=
  MonoidHom.toHomUnits {
    toFun A := blockDiagonal fun j => stabilizedMatrix (B j) A.val
    map_one' := by
      simp only [Units.val_one, stabilizedMatrix_one]
      exact blockDiagonal_one
    map_mul' := by
      intro A C
      simp only [Units.val_mul, stabilizedMatrix_mul]
      exact blockDiagonal_mul _ _ }

theorem colourRepresentation_val (B : Fin q → DoubleBasis k m) (A : GL (Fin m) k) :
    (colourRepresentation B A).val = blockDiagonal fun j => stabilizedMatrix (B j) A.val :=
  rfl

theorem rank_colourRepresentation_sub_le (B : Fin q → DoubleBasis k m) (A C : GL (Fin m) k) :
    (((colourRepresentation B A).val - (colourRepresentation B C).val).rank : ℝ) ≤
      q * ((A.val - C.val).rank : ℝ) := by
  rw [colourRepresentation_val, colourRepresentation_val, ← blockDiagonal_sub,
    rank_blockDiagonal_real]
  calc
    _ ≤ ∑ _ : Fin q, ((A.val - C.val).rank : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact_mod_cast rank_stabilizedMatrix_sub_le (B i) A.val C.val
    _ = _ := by simp

theorem IsMatrixApproximation.colourRepresentation {σ : H → GL (Fin m) k}
    {F : Finset H} {ε : ℝ} (h : IsMatrixApproximation F ε σ) (hε : 0 ≤ ε)
    (B : Fin q → DoubleBasis k m) :
    IsMatrixApproximation F ε (B0190.colourRepresentation B ∘ σ) := by
  refine ⟨by simp [h.1], fun x hx y hy => ?_⟩
  simp only [Function.comp_apply, ← map_mul]
  refine (rank_colourRepresentation_sub_le B _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.2 x hx y hy) (Nat.cast_nonneg q)).trans ?_
  simp only [ColourSpace, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add]
  rw [mul_comm (q : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) hε

theorem colourRepresentation_column (B : Fin q → DoubleBasis k m) (A : GL (Fin m) k)
    (j : Fin q) (u v : Fin (m + m))
    (h : (A.val.mulVecLin.prodMap (LinearMap.id : (Fin m → k) →ₗ[k] (Fin m → k)))
      (B j u) = B j v) (i : ColourSpace m q) :
    (colourRepresentation B A).val i (u, j) = if i = (v, j) then 1 else 0 := by
  obtain ⟨x, y⟩ := i
  rw [colourRepresentation_val]
  by_cases hy : y = j
  · subst y
    rw [blockDiagonal_apply_eq, stabilizedMatrix, LinearMap.toMatrix_apply, h]
    simp [Finsupp.single_apply, eq_comm]
  · rw [blockDiagonal_apply_ne _ _ _ hy, ite_eq_right fun he => hy (congrArg Prod.snd he)]

theorem sumIndex_injective (b : Bool) :
    Function.Injective (sumIndex (t := t) b) := by
  cases b <;> intro i j h <;> simpa [sumIndex] using h

def colourEmbedding (j : Fin q) (e : Fin t ⊕ Fin t ↪ Fin (m + m)) (b : Bool) :
    Fin t ↪ ColourSpace m q where
  toFun i := (e (sumIndex b i), j)
  inj' _ _ h := sumIndex_injective b (e.injective (congrArg Prod.fst h))

theorem colourEmbedding_disjoint {s : ℕ} (j l : Fin q)
    (e : Fin t ⊕ Fin t ↪ Fin (m + m)) (f : Fin s ⊕ Fin s ↪ Fin (m + m))
    (b c : Bool) (x : ColourSpace m q)
    (hx : x ∈ Set.range (colourEmbedding j e b))
    (hy : x ∈ Set.range (colourEmbedding l f c)) : j = l := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨i', h⟩ := hy
  exact congrArg Prod.snd h.symm

theorem colourEmbedding_unique (j : Fin q) (e : Fin t ⊕ Fin t ↪ Fin (m + m))
    (b c : Bool) (x : ColourSpace m q)
    (hx : x ∈ Set.range (colourEmbedding j e b))
    (hy : x ∈ Set.range (colourEmbedding j e c)) : b = c := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨i', h⟩ := hy
  have he : sumIndex c i' = sumIndex b i := e.injective (congrArg Prod.fst h)
  cases b <;> cases c <;> simp_all [sumIndex]

end

end B0190
