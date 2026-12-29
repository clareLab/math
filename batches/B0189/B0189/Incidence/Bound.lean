module

public import B0189.Incidence.Expansion

@[expose] public section

namespace B0189.Length

open CategoryTheory CategoryTheory.Limits

variable {C : Type} [SmallCategory C] [Abelian C] [Linear ℂ C] {W K D M : C}

theorem exceptional_bound_of_incidence (l : Length C)
    (x : Fin 4 → (K ⟶ D)) (y : Fin 4 → (D ⟶ K)) (e : K ⟶ D) (p : D ⟶ K)
    (hx : Decomposition x y e p) (hd : l.val D ≤ 5 * l.val K)
    (s : Fin 3 → (M ⟶ K)) (t : Fin 3 → (K ⟶ M)) (hk : l.val K = 3 * l.val M)
    (hst : ∀ i j, s i ≫ t j = if i = j then 𝟙 M else 0)
    (P : Fin 4 → (K ⟶ K)) (hP : ∀ i, P i ≫ P i = P i)
    (ht : ∀ i, P i + P i + P i = tetrahedronMap t i ≫ tetrahedronMap s i)
    (U : K ⟶ K) (hU : U ≫ U + 𝟙 K = (6 : ℂ) • U)
    (z : Fin 4 → (K ⟶ D)) (u : Fin 4 → (D ⟶ K)) (hs : ∀ i, z i ≫ u i = 𝟙 K)
    (k : Fin 4 → Fin 4) (hki : ∀ i, i ≠ k i)
    (hz : ∀ i j, j ≠ k i → z i ≫ (y j - y (k i) ≫
      (if i = j then (2 : ℂ) • U - (13 : ℂ) • 𝟙 K else 𝟙 K)) = 0)
    (hu : ∀ i j, j ≠ k i → (x j -
      (if i = j then (-2 : ℂ) • U - 𝟙 K else 𝟙 K) ≫ x (k i)) ≫ u i = 0)
    (hv : ∀ i, z i ≫ (y (k i) ≫ P i + p ≫ (𝟙 K - P i)) = 0)
    (hw : ∀ i, (P i ≫ x (k i) + (𝟙 K - P i) ≫ e) ≫ u i = 0)
    (a : W ⟶ D) (b : D ⟶ W) (ha : a ≫ p = 0) (hb : e ≫ b = 0)
    (hau : ∀ i, a ≫ u i = 0) (hzb : ∀ i, z i ≫ b = 0) :
    l.val (image (a ≫ b)) ≤ l.val K / 3 := by
  let A := (2 : ℂ) • U - (14 : ℂ) • 𝟙 K
  let B := (-2 : ℂ) • U - (2 : ℂ) • 𝟙 K
  have heA : (2 : ℂ) • U - (13 : ℂ) • 𝟙 K = 𝟙 K + A := by unfold A; module
  have heB : (-2 : ℂ) • U - 𝟙 K = 𝟙 K + B := by unfold B; module
  obtain ⟨h1, h2⟩ := quadratic U hU
  apply l.exceptional_bound (column x A) (row y B) e p s t P a b hd
    (gram x y A B hx.xy h1 h2) hx.ep (column_zero x A p hx.xp) (row_zero y B e hx.ey)
    ha hb hk hst ht
  · intro i
    have := epi_of_epi_fac (hs i)
    apply l.row_transfer _ _ p e _ (x (k i) ≫ u i) _ (hP i) _ _ (hau i)
    · apply hx.row_eq l hd
      intro j
      by_cases hj : j = k i
      · subst j
        rw [ite_eq_right (hki i), add_zero]
      have h := hu i j hj
      rw [Preadditive.sub_comp, sub_eq_zero, Category.assoc] at h
      rw [h]
      split
      · rw [heB, Preadditive.add_comp, Category.id_comp]
      · rw [Category.id_comp, add_zero]
    · have h := hw i
      rwa [Preadditive.add_comp, Category.assoc, Category.assoc] at h
  · intro i
    have := mono_of_mono_fac (hs i)
    apply l.column_transfer _ _ e p _ (z i ≫ y (k i)) _ (hP i) _ _ (hzb i)
    · apply hx.column_eq l hd
      intro j
      by_cases hj : j = k i
      · subst j
        rw [ite_eq_right (hki i), add_zero]
      have h := hz i j hj
      rw [Preadditive.comp_sub, sub_eq_zero, ← Category.assoc] at h
      rw [h]
      split
      · rw [heA, Preadditive.comp_add, Category.comp_id]
      · rw [Category.comp_id, add_zero]
    · have h := hv i
      rwa [Preadditive.comp_add, ← Category.assoc, ← Category.assoc] at h

end B0189.Length
