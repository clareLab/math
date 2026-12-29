module

public import B0189.Incidence.Factorization

@[expose] public section

noncomputable section

namespace B0189.Length

open CategoryTheory CategoryTheory.Limits Matrix

variable {C : Type} [SmallCategory C] [Abelian C] [Linear ℂ C] {W K D M : C}

def tetrahedronMap {A B : C} (x : Fin 3 → (A ⟶ B)) (i : Fin 4) : A ⟶ B :=
  ∑ j, tetrahedronMatrix ℂ i j • x j

theorem tetrahedronMap_comp (x : Fin 3 → (M ⟶ K)) (y : Fin 3 → (K ⟶ M))
    (h : ∀ i j, x i ≫ y j = if i = j then 𝟙 M else 0) (i j : Fin 4) :
    tetrahedronMap x i ≫ tetrahedronMap y j =
      (tetrahedronMatrix ℂ * (tetrahedronMatrix ℂ)ᵀ) i j • 𝟙 M := by
  rw [tetrahedronMap, tetrahedronMap, Preadditive.sum_comp, Matrix.mul_apply, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Preadditive.comp_sum, Finset.sum_eq_single k]
  · rw [Linear.smul_comp, Linear.comp_smul, h, ite_eq_left rfl, smul_smul, transpose_apply]
  · intro l _ hl
    rw [Linear.smul_comp, Linear.comp_smul, h, ite_eq_right (Ne.symm hl), smul_zero, smul_zero]
  · simp

theorem third_of_sum {P Q : K ⟶ K} (h : P + P + P = Q) : P = (3 : ℂ)⁻¹ • Q := by
  have he : (3 : ℂ) • P = Q := by
    rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul, h]
  rw [← he, inv_smul_smul₀ (by norm_num : (3 : ℂ) ≠ 0)]

theorem exceptional_bound (l : Length C)
    (r : Fin 4 → (K ⟶ D)) (w : Fin 4 → (D ⟶ K)) (e : K ⟶ D) (p : D ⟶ K)
    (x : Fin 3 → (M ⟶ K)) (y : Fin 3 → (K ⟶ M)) (P : Fin 4 → (K ⟶ K))
    (a : W ⟶ D) (b : D ⟶ W) (hd : l.val D ≤ 5 * l.val K)
    (h : ∀ i j, r i ≫ w j = constantOffDiagonal (20 : ℂ) (-12) i j • 𝟙 K)
    (he : e ≫ p = 𝟙 K) (hp : ∀ i, r i ≫ p = 0) (hw : ∀ i, e ≫ w i = 0)
    (ha : a ≫ p = 0) (hb : e ≫ b = 0) (hk : l.val K = 3 * l.val M)
    (hxy : ∀ i j, x i ≫ y j = if i = j then 𝟙 M else 0)
    (hP : ∀ i, P i + P i + P i = tetrahedronMap y i ≫ tetrahedronMap x i)
    (hu : ∀ i, a ≫ (w i ≫ (𝟙 K - P i) + p ≫ P i) = 0)
    (hv : ∀ j, ((𝟙 K - P j) ≫ r j + P j ≫ e) ≫ b = 0) :
    l.val (image (a ≫ b)) ≤ l.val K / 3 := by
  rw [hk, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  apply l.tetrahedron_bound r w e p _ _ a b hd h he hp hw ha (tetrahedronMap_comp x y hxy)
  · intro i
    have hh := hu i
    rw [Preadditive.comp_add, ← Category.assoc a p, ha, zero_comp, add_zero,
      Preadditive.comp_sub, Category.comp_id, Preadditive.comp_sub, sub_eq_zero,
      third_of_sum (hP i), Linear.comp_smul, Linear.comp_smul, ← Category.assoc,
      ← Category.assoc, ← Linear.smul_comp] at hh
    exact ⟨_, hh⟩
  · intro j
    have hh := hv j
    rw [Preadditive.add_comp, Category.assoc (P j), hb, comp_zero, add_zero,
      Preadditive.sub_comp, Category.id_comp, Preadditive.sub_comp, sub_eq_zero,
      third_of_sum (hP j), Linear.smul_comp, Linear.smul_comp, Category.assoc,
      Category.assoc, ← Linear.comp_smul] at hh
    exact ⟨_, hh⟩

end B0189.Length

end
