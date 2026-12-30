module

public import B0194.Rank.LaurentUniqueness

@[expose] public noncomputable section

namespace B0194

variable {G E U : Type*} [Group G] [DivisionRing E] [Ring U]
  {φ : MonoidAlgebra E G →+* U} {H : Subgroup G} {χ : H →* Multiplicative ℤ}
  {x y : U} {X Y : ℤ → U}

def laurentMonomial (d : ℤ) (x : U) : ℤ → U := fun i => if i = d then x else 0

theorem laurentMonomial_add (d : ℤ) (x y : U) :
    laurentMonomial d x + laurentMonomial d y = laurentMonomial d (x + y) := by
  ext i
  simp only [Pi.add_apply, laurentMonomial]
  split <;> simp

theorem laurentProduct_constant (x : U) (Y : ℤ → U) (b : ℕ)
    (hb : ∀ i : ℤ, i < -(b : ℤ) → Y i = 0) :
    laurentProduct (laurentMonomial 0 x) Y 0 b = fun i => x * Y i := by
  ext i
  simp only [laurentProduct, Nat.cast_zero, add_zero]
  by_cases hi : i < -(b : ℤ)
  · rw [Finset.Icc_eq_empty (not_le.mpr hi), Finset.sum_empty, hb i hi, mul_zero]
  · have hm : i ∈ Finset.Icc (-(b : ℤ)) i := Finset.mem_Icc.mpr ⟨le_of_not_gt hi, le_rfl⟩
    rw [Finset.sum_eq_single_of_mem i hm]
    · simp [laurentMonomial]
    · intro k _ hki
      simp [laurentMonomial, sub_eq_zero, Ne.symm hki]

namespace LaurentEvaluation

theorem mul_constant (hx : LaurentEvaluation φ χ x (laurentMonomial 0 x))
    (hy : LaurentEvaluation φ χ y Y) :
    LaurentEvaluation φ χ (x * y) (fun i => x * Y i) := by
  obtain ⟨b, hb⟩ := hy.boundedBelow
  rw [← laurentProduct_constant x Y b hb]
  exact hx.mul 0 b hy (fun i hi => ite_eq_right (by omega)) hb

theorem inv_constant (hx : LaurentEvaluation φ χ x (laurentMonomial 0 x))
    (hxy : x * y = 1) (hyx : y * x = 1) :
    LaurentEvaluation φ χ y (laurentMonomial 0 y) := by
  have hb : ∀ i : ℤ, i < -((0 : ℕ) : ℤ) → laurentMonomial 0 y i = 0 :=
    fun i hi => ite_eq_right (by omega)
  refine hx.inv 0 0 hxy hyx (fun i hi => ite_eq_right (by omega)) hb fun d => ?_
  change laurentProduct _ _ 0 0 d = _
  rw [laurentProduct_constant x _ 0 hb]
  simp [laurentMonomial, mul_ite, hxy]

end LaurentEvaluation

end B0194
