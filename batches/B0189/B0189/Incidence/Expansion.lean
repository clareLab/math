module

public import B0189.Incidence.Neighbour

@[expose] public section

namespace B0189.Length

open CategoryTheory CategoryTheory.Limits

variable {C : Type} [SmallCategory C] [Abelian C] {K D : C}

structure Decomposition (x : Fin 4 → (K ⟶ D)) (y : Fin 4 → (D ⟶ K))
    (e : K ⟶ D) (p : D ⟶ K) : Prop where
  xy : ∀ i j, x i ≫ y j = if i = j then 𝟙 K else 0
  ep : e ≫ p = 𝟙 K
  xp : ∀ i, x i ≫ p = 0
  ey : ∀ i, e ≫ y i = 0

namespace Decomposition

variable {x : Fin 4 → (K ⟶ D)} {y : Fin 4 → (D ⟶ K)} {e : K ⟶ D} {p : D ⟶ K}
  (h : Decomposition x y e p) (l : Length C)

include h

theorem total (hd : l.val D ≤ 5 * l.val K) :
    𝟙 D = (∑ i, y i ≫ x i) + p ≫ e := by
  have hh : (𝟙 D - p ≫ e) ≫ p = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, h.ep, Category.comp_id, sub_self]
  have he := l.expansion x y e p (by norm_num; exact hd) h.xy h.ep h.xp h.ey _ hh
  apply sub_eq_iff_eq_add.mp
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, ← Category.assoc e, h.ey,
    zero_comp, comp_zero, sub_zero]

theorem column_eq (hd : l.val D ≤ 5 * l.val K) (z : K ⟶ D) (A v : K ⟶ K) (i : Fin 4)
    (hz : ∀ j, z ≫ y j = v + if i = j then v ≫ A else 0) :
    z = v ≫ column x A i + (z ≫ p) ≫ e := by
  calc
    z = z ≫ 𝟙 D := (Category.comp_id _).symm
    _ = _ := by
      rw [h.total l hd, Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc z p,
        column, Preadditive.comp_add, Preadditive.comp_sum, ← Category.assoc v]
      simp only [← Category.assoc z, hz, Preadditive.add_comp, ite_comp, zero_comp,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem row_eq (hd : l.val D ≤ 5 * l.val K) (u : D ⟶ K) (B v : K ⟶ K) (i : Fin 4)
    (hu : ∀ j, x j ≫ u = v + if i = j then B ≫ v else 0) :
    u = row y B i ≫ v + p ≫ e ≫ u := by
  calc
    u = 𝟙 D ≫ u := (Category.id_comp _).symm
    _ = _ := by
      rw [h.total l hd, Preadditive.add_comp, Preadditive.sum_comp, Category.assoc p,
        row, Preadditive.add_comp, Preadditive.sum_comp, Category.assoc (y i)]
      simp only [Category.assoc, hu, Preadditive.comp_add, comp_ite, comp_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Decomposition

end B0189.Length
