module

public import B0189.Incidence.Obstruction
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace B0189.Length

open CategoryTheory CategoryTheory.Limits Matrix

variable {C : Type} [SmallCategory C] [Abelian C] [Linear ℂ C] {W K D M : C}

def column (x : Fin 4 → (K ⟶ D)) (A : K ⟶ K) (i : Fin 4) : K ⟶ D :=
  (∑ j, x j) + A ≫ x i

def row (y : Fin 4 → (D ⟶ K)) (B : K ⟶ K) (j : Fin 4) : D ⟶ K :=
  (∑ i, y i) + y j ≫ B

theorem quadratic (U : K ⟶ K) (hu : U ≫ U + 𝟙 K = (6 : ℂ) • U) :
    let A := (2 : ℂ) • U - (14 : ℂ) • 𝟙 K
    let B := (-2 : ℂ) • U - (2 : ℂ) • 𝟙 K
    A + B = (-16 : ℂ) • 𝟙 K ∧ A ≫ B = (32 : ℂ) • 𝟙 K := by
  dsimp only
  constructor
  · module
  · rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp,
      eq_sub_of_add_eq hu]
    module

theorem gram (x : Fin 4 → (K ⟶ D)) (y : Fin 4 → (D ⟶ K)) (A B : K ⟶ K)
    (hxy : ∀ i j, x i ≫ y j = if i = j then 𝟙 K else 0)
    (hs : A + B = (-16 : ℂ) • 𝟙 K) (hm : A ≫ B = (32 : ℂ) • 𝟙 K) (i j : Fin 4) :
    column x A i ≫ row y B j = constantOffDiagonal (20 : ℂ) (-12) i j • 𝟙 K := by
  have hc (k : Fin 4) : (∑ l, x l) ≫ y k = 𝟙 K := by simp [Preadditive.sum_comp, hxy]
  have hr (k : Fin 4) : x k ≫ (∑ l, y l) = 𝟙 K := by simp [Preadditive.comp_sum, hxy]
  have ht : (∑ l, x l) ≫ (∑ l, y l) = (4 : ℂ) • 𝟙 K := by
    rw [Preadditive.comp_sum]
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℂ 4 (𝟙 K)).symm
  rw [column, row, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
    ht, ← Category.assoc _ (y j), hc, Category.id_comp, Category.assoc, hr, Category.comp_id,
    Category.assoc, ← Category.assoc (x i), hxy, constantOffDiagonal, Matrix.of_apply]
  have he := eq_sub_of_add_eq hs
  split
  · rw [Category.id_comp, hm, he]
    module
  · rw [zero_comp, comp_zero, he]
    module

omit [Linear ℂ C] in
theorem column_zero (x : Fin 4 → (K ⟶ D)) (A : K ⟶ K) (p : D ⟶ K)
    (hx : ∀ i, x i ≫ p = 0) (i : Fin 4) : column x A i ≫ p = 0 := by
  simp [column, Preadditive.add_comp, Preadditive.sum_comp, Category.assoc, hx]

omit [Linear ℂ C] in
theorem row_zero (y : Fin 4 → (D ⟶ K)) (B : K ⟶ K) (e : K ⟶ D)
    (hy : ∀ i, e ≫ y i = 0) (i : Fin 4) : e ≫ row y B i = 0 := by
  simp [row, Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc, hy]

end B0189.Length

end
