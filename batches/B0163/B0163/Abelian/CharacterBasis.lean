module

public import B0163.Abelian.Characters
public import B0163.Abelian.CharacterFiltration

@[expose] public section

namespace B0163

open Matrix Module

variable {k : Type*} [Field k] {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
variable (n : Type*) [Fintype n] [DecidableEq n] {m : ℕ}

def characterBasis (e : Fin m ≃ (Multiplicative K →* kˣ)) : Matrix (n × K) (Fin m × n) k :=
  Matrix.of fun z w => characterEmbedding n (e w.1) z w.2

def characterBasisInv (e : Fin m ≃ (Multiplicative K →* kˣ)) : Matrix (Fin m × n) (n × K) k :=
  Matrix.of fun w z => characterProjection n (e w.1) w.2 z

variable {n}

omit [DecidableEq K] in
theorem characterBasisInv_mul_mul_apply (e : Fin m ≃ (Multiplicative K →* kˣ))
    (N : Matrix (n × K) (n × K) k) (i j : Fin m) (x y : n) :
    (characterBasisInv n e * N * characterBasis n e) (i, x) (j, y) =
      (characterProjection n (e i) * N * characterEmbedding n (e j)) x y :=
  rfl

theorem characterBasisInv_mul_characterBasis (hK : (Fintype.card K : k) ≠ 0)
    (e : Fin m ≃ (Multiplicative K →* kˣ)) :
    characterBasisInv n e * characterBasis n e = 1 := by
  classical
  ext ⟨i, x⟩ ⟨j, y⟩
  have h := characterBasisInv_mul_mul_apply e 1 i j x y
  rw [Matrix.mul_one, Matrix.mul_one] at h
  rw [h, characterProjection_mul_characterEmbedding n hK]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply]
  · rw [ite_eq_right (fun h' => hij (e.injective h')), Matrix.zero_apply, Matrix.one_apply,
      ite_eq_right (fun h' => hij (congrArg Prod.fst h'))]

theorem characterBasis_mul_characterBasisInv [IsAlgClosed k] (hK : (Fintype.card K : k) ≠ 0)
    [Fintype (Multiplicative K →* kˣ)] (e : Fin m ≃ (Multiplicative K →* kˣ)) :
    characterBasis n e * characterBasisInv n e = 1 := by
  have h := sum_characterEmbedding_mul_characterProjection (n := n) hK
  rw [← Equiv.sum_comp e] at h
  rw [← h]
  ext z z'
  simp only [Matrix.mul_apply, Matrix.sum_apply, characterBasis, characterBasisInv,
    Matrix.of_apply, Fintype.sum_prod_type]

theorem blockTriangular_characterBasisInv_mul_mul (hK : (Fintype.card K : k) ≠ 0)
    (e : Fin m ≃ (Multiplicative K →* kˣ)) (N : Matrix (n × K) (n × K) k)
    (hN : ∀ x : K, blockTranslation x (fun _ => (1 : Matrix n n k)) * N =
      N * blockTranslation x (fun _ => (1 : Matrix n n k))) :
    (characterBasisInv n e * N * characterBasis n e).BlockTriangular Prod.fst := by
  classical
  rintro ⟨i, x⟩ ⟨j, y⟩ hij
  have hne : i ≠ j := fun h => (lt_irrefl j) (h ▸ hij)
  rw [characterBasisInv_mul_mul_apply, Matrix.mul_assoc, mul_characterEmbedding n hK _ N hN,
    ← Matrix.mul_assoc, characterProjection_mul_characterEmbedding n hK,
    ite_eq_right (fun h' => hne (e.injective h')), Matrix.zero_mul, Matrix.zero_apply]

omit [DecidableEq K] in
theorem diagonalBlock_characterBasisInv_mul_mul (e : Fin m ≃ (Multiplicative K →* kˣ))
    (N : Matrix (n × K) (n × K) k) (i : Fin m) :
    diagonalBlock (characterBasisInv n e * N * characterBasis n e) i =
      characterProjection n (e i) * N * characterEmbedding n (e i) := by
  ext x y
  rfl

end B0163
