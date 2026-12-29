module

public import B0189.Haemers.Monotone

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open Module

variable {K L : Type} [Field K] [Field L]

theorem fractionalHaemersBound_le_of_representation {d : ℕ} (hd : 0 < d)
    (φ : L →+* Matrix (Fin d) (Fin d) K) (G : Graph) :
    fractionalHaemersBound K G ≤ fractionalHaemersBound L G := by
  refine le_csInf (fractionalHaemersValues_nonempty L G) ?_
  rintro _ ⟨t, ht, M, hM, rfl⟩
  obtain ⟨X, Y, h, ho⟩ := exists_factorization_of_fit hM
  refine fractionalHaemersBound_le_of_blocks hd ht (fun v => (X v).map φ) (fun v => (Y v).map φ)
    (fun v => ?_) (fun v w hvw => ?_)
  · rw [← Matrix.map_mul, h]
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  · rw [← Matrix.map_mul, ho v w hvw]
    ext i j
    simp

theorem fractionalHaemersBound_le_of_hom (φ : K →+* L) (G : Graph) :
    fractionalHaemersBound L G ≤ fractionalHaemersBound K G := by
  refine le_csInf (fractionalHaemersValues_nonempty K G) ?_
  rintro _ ⟨t, ht, M, hM, rfl⟩
  obtain ⟨X, Y, h, ho⟩ := exists_factorization_of_fit hM
  refine fractionalHaemersBound_le_of_factorization ht (fun v => (X v).map φ) (fun v => (Y v).map φ)
    (fun v => ?_) (fun v w hvw => ?_)
  · rw [← Matrix.map_mul, h]
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  · rw [← Matrix.map_mul, ho v w hvw]
    ext i j
    simp

theorem fractionalHaemersBound_eq_of_finite_extension (K L : Type) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] :
    fractionalHaemersBound K = fractionalHaemersBound L := by
  funext G
  exact le_antisymm (fractionalHaemersBound_le_of_representation (finrank_pos : 0 < finrank K L)
    (Algebra.leftMulMatrix (Module.finBasis K L)).toRingHom G)
    (fractionalHaemersBound_le_of_hom (algebraMap K L) G)

theorem real_fractionalHaemersBound_eq_complex :
    fractionalHaemersBound ℝ = fractionalHaemersBound ℂ :=
  fractionalHaemersBound_eq_of_finite_extension ℝ ℂ

end B0189

end
