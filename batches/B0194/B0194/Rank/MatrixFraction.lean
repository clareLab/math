module

public import B0194.Lemmas
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public noncomputable section

namespace B0194.HasMatrixFraction

open Matrix

variable {R L : Type*} [Ring R] [Ring L] {i : R →+* L}
variable {α β γ : Type} {X Y : Matrix α β L} {Z : Matrix β γ L}

theorem of_map (i : R →+* L) [Fintype β] [DecidableEq β] (M : Matrix α β R) :
    HasMatrixFraction i (M.map i) := by
  refine ⟨β, inferInstance, inferInstance, M, 1, 1, 1, ?_, ?_, ?_⟩ <;>
    simp [Matrix.map_one _ (map_zero i) (map_one i)]

theorem of_inverse [Fintype α] [DecidableEq α] (U : Matrix α α R) (V : Matrix α α L)
    (h : U.map i * V = 1) (h' : V * U.map i = 1) : HasMatrixFraction i V := by
  refine ⟨α, inferInstance, inferInstance, 1, U, 1, V, h, h', ?_⟩
  rw [Matrix.map_one _ (map_zero i) (map_one i), Matrix.one_mul, Matrix.mul_one]

theorem neg (hx : HasMatrixFraction i X) : HasMatrixFraction i (-X) := by
  obtain ⟨δ, _, _, B, U, C, V, h, h', rfl⟩ := hx
  refine ⟨δ, inferInstance, inferInstance, -B, U, C, V, h, h', ?_⟩
  rw [show (-B).map i = -B.map i from Matrix.ext fun _ _ => map_neg i _,
    Matrix.neg_mul, Matrix.neg_mul]

theorem add (hx : HasMatrixFraction i X) (hy : HasMatrixFraction i Y) :
    HasMatrixFraction i (X + Y) := by
  obtain ⟨δ, _, _, B, U, C, V, h, h', rfl⟩ := hx
  obtain ⟨ε, _, _, D, W, E, T, k, k', rfl⟩ := hy
  refine ⟨δ ⊕ ε, inferInstance, inferInstance, fromCols B D, fromBlocks U 0 0 W,
    fromRows C E, fromBlocks V 0 0 T, ?_, ?_, ?_⟩
  · simp [fromBlocks_map, Matrix.map_zero _ (map_zero i), fromBlocks_multiply, h, k]
  · simp [fromBlocks_map, Matrix.map_zero _ (map_zero i), fromBlocks_multiply, h', k']
  · simp [fromCols_map, fromRows_map, fromCols_mul_fromBlocks, fromCols_mul_fromRows]

theorem mul [Fintype β] (hx : HasMatrixFraction i X) (hz : HasMatrixFraction i Z) :
    HasMatrixFraction i (X * Z) := by
  obtain ⟨δ, _, _, B, U, C, V, h, h', rfl⟩ := hx
  obtain ⟨ε, _, _, D, W, E, T, k, k', rfl⟩ := hz
  let A := C.map i * D.map i
  have he : (-(C * D)).map i = -A := by
    unfold A
    rw [← Matrix.map_mul]
    exact Matrix.ext fun _ _ => map_neg i _
  refine ⟨δ ⊕ ε, inferInstance, inferInstance, fromCols B 0, fromBlocks U (-(C * D)) 0 W,
    fromRows 0 E, fromBlocks V (V * A * T) 0 T, ?_, ?_, ?_⟩
  · have hh : U.map i * (V * A * T) = A * T := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul]
    simp [fromBlocks_map, Matrix.map_zero _ (map_zero i), he, fromBlocks_multiply, h, k, hh]
  · have hh : V * A * T * W.map i = V * A := by
      rw [Matrix.mul_assoc, k', Matrix.mul_one]
    simp [fromBlocks_map, Matrix.map_zero _ (map_zero i), he, fromBlocks_multiply, h', k', hh]
  · simp [fromCols_map, fromRows_map, Matrix.map_zero _ (map_zero i), fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
    simp [A, Matrix.mul_assoc]

end B0194.HasMatrixFraction
