module

public import B0189.Incidence.CliqueCover
public import B0189.MagicSquare.Tetrahedron

@[expose] public section

noncomputable section

namespace B0189.Length

open CategoryTheory CategoryTheory.Limits Matrix

variable {C : Type} [SmallCategory C] [Abelian C] {W K D : C} (l : Length C)

theorem expansion {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → (K ⟶ D))
    (w : ι → (D ⟶ K)) (e : K ⟶ D) (p : D ⟶ K)
    (hd : l.val D ≤ ((Fintype.card ι : ℝ) + 1) * l.val K)
    (h : ∀ i j, q i ≫ w j = if i = j then 𝟙 K else 0)
    (he : e ≫ p = 𝟙 K) (hp : ∀ i, q i ≫ p = 0) (hw : ∀ i, e ≫ w i = 0)
    (a : W ⟶ D) (ha : a ≫ p = 0) : a = ∑ i, a ≫ w i ≫ q i := by
  let f : Option ι → (K ⟶ D) := fun j => j.elim e q
  let g : Option ι → (D ⟶ K) := fun j => j.elim p w
  have hh : IsDiagonal (𝟙 K) f g := by
    constructor
    · intro i
      cases i with
      | none => exact he
      | some i => exact (h i i).trans (ite_eq_left rfl)
    · intro i j hij
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact hw _
      · exact hp _
      · exact (h _ _).trans (ite_eq_right (fun h => hij (congrArg some h)))
  have ht : l.val D ≤ (Fintype.card (Option ι) : ℝ) * l.val (image (𝟙 K)) := by
    have hk : l.val (image (𝟙 K)) = l.val K := l.dim_one K
    rw [hk, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    exact hd
  apply sub_eq_zero.mp
  apply hh.joint_mono l ht
  intro i
  cases i with
  | none =>
    change (_ - _) ≫ p = 0
    simp [Preadditive.sub_comp, Preadditive.sum_comp, Category.assoc, hp, ha]
  | some i =>
    change (_ - _) ≫ w i = 0
    simp [Preadditive.sub_comp, Preadditive.sum_comp, Category.assoc, h, comp_ite]

variable [Linear ℂ C]

def inverseGram : Matrix (Fin 4) (Fin 4) ℂ :=
  (128 : ℂ)⁻¹ • constantOffDiagonal 1 (-3)

theorem inverseGram_mul : inverseGram * constantOffDiagonal 20 (-12) = 1 := by
  rw [inverseGram, Matrix.smul_mul, constantOffDiagonal_mul]
  ext i j
  simp only [Matrix.smul_apply, constantOffDiagonal, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul]
  split <;> norm_num

theorem inverseGram_pairing (i j : Fin 4) :
    inverseGram i j * (tetrahedronMatrix ℂ * (tetrahedronMatrix ℂ)ᵀ) i j = (128 : ℂ)⁻¹ * 3 := by
  rw [inverseGram, Matrix.smul_apply, smul_eq_mul, mul_assoc, tetrahedron_pairing]

theorem expansion_gram (r : Fin 4 → (K ⟶ D)) (w : Fin 4 → (D ⟶ K)) (e : K ⟶ D) (p : D ⟶ K)
    (hd : l.val D ≤ 5 * l.val K)
    (h : ∀ i j, r i ≫ w j = constantOffDiagonal (20 : ℂ) (-12) i j • 𝟙 K)
    (he : e ≫ p = 𝟙 K) (hp : ∀ i, r i ≫ p = 0) (hw : ∀ i, e ≫ w i = 0)
    (a : W ⟶ D) (ha : a ≫ p = 0) :
    a = ∑ i, a ≫ w i ≫ ∑ j, inverseGram i j • r j := by
  apply l.expansion _ w e p _ _ he _ hw a ha
  · norm_num
    exact hd
  · intro i j
    simp only [Preadditive.sum_comp, Linear.smul_comp, h, smul_smul, ← Finset.sum_smul,
      ← Matrix.mul_apply, inverseGram_mul, Matrix.one_apply]
    split <;> simp
  · intro i
    simp [Preadditive.sum_comp, Linear.smul_comp, hp]

end B0189.Length

end
