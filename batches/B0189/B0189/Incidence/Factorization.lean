module

public import B0189.Incidence.Pairing

@[expose] public section

namespace B0189.Length

open CategoryTheory CategoryTheory.Limits Matrix

variable {C : Type} [SmallCategory C] [Abelian C] [Linear ℂ C] {W K D M : C}

theorem tetrahedron_factorization (r : Fin 4 → (K ⟶ D)) (w : Fin 4 → (D ⟶ K))
    (s : Fin 4 → (M ⟶ K)) (t : Fin 4 → (K ⟶ M)) (a : W ⟶ D) (b : D ⟶ W)
    (u : Fin 4 → (W ⟶ M)) (v : Fin 4 → (M ⟶ W))
    (he : a = ∑ i, a ≫ w i ≫ ∑ j, inverseGram i j • r j)
    (hs : ∀ i j, s i ≫ t j = (tetrahedronMatrix ℂ * (tetrahedronMatrix ℂ)ᵀ) i j • 𝟙 M)
    (hu : ∀ i, a ≫ w i = u i ≫ s i) (hv : ∀ j, r j ≫ b = t j ≫ v j) :
    a ≫ b = (∑ i, u i) ≫ (((128 : ℂ)⁻¹ * 3) • ∑ j, v j) := by
  conv_lhs => lhs; rw [he]
  rw [Preadditive.sum_comp, Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Category.assoc a, hu, Category.assoc, Category.assoc, Preadditive.sum_comp,
    Preadditive.comp_sum, Preadditive.comp_sum, Finset.smul_sum, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Linear.smul_comp, hv, Linear.comp_smul, ← Category.assoc (s i), hs,
    Linear.smul_comp, Category.id_comp, smul_smul, inverseGram_pairing]

theorem tetrahedron_bound (l : Length C) (r : Fin 4 → (K ⟶ D)) (w : Fin 4 → (D ⟶ K))
    (e : K ⟶ D) (p : D ⟶ K) (s : Fin 4 → (M ⟶ K)) (t : Fin 4 → (K ⟶ M))
    (a : W ⟶ D) (b : D ⟶ W) (hd : l.val D ≤ 5 * l.val K)
    (h : ∀ i j, r i ≫ w j = constantOffDiagonal (20 : ℂ) (-12) i j • 𝟙 K)
    (he : e ≫ p = 𝟙 K) (hp : ∀ i, r i ≫ p = 0) (hw : ∀ i, e ≫ w i = 0) (ha : a ≫ p = 0)
    (hs : ∀ i j, s i ≫ t j = (tetrahedronMatrix ℂ * (tetrahedronMatrix ℂ)ᵀ) i j • 𝟙 M)
    (hu : ∀ i, ∃ u, a ≫ w i = u ≫ s i) (hv : ∀ j, ∃ v, r j ≫ b = t j ≫ v) :
    l.val (image (a ≫ b)) ≤ l.val M := by
  choose u hu using hu
  choose v hv using hv
  have hex := l.expansion_gram r w e p hd h he hp hw a ha
  rw [tetrahedron_factorization r w s t a b u v hex hs hu hv]
  exact l.image_comp_le _ _

end B0189.Length
