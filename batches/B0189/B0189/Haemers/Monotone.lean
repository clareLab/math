module

public import B0189.Haemers.Product
public import B0189.Haemers.Resolution

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

theorem fractionalHaemersBound_le_of_blocks {K : Type} [Field K] {G : Graph} {m t d : ℕ}
    (hm : 0 < m) (ht : 0 < t)
    (X : Fin G.n → Matrix (Fin t) (Fin d) (Matrix (Fin m) (Fin m) K))
    (Y : Fin G.n → Matrix (Fin d) (Fin t) (Matrix (Fin m) (Fin m) K))
    (h : ∀ v, X v * Y v = 1) (ho : ∀ v w, ¬ G.rel v w → X v * Y w = 0) :
    fractionalHaemersBound K G ≤ (d : ℝ) / t := by
  let L : Fin G.n → Matrix (Fin t × Fin m) (Fin d × Fin m) K :=
    fun v => of fun i j => X v i.1 j.1 i.2 j.2
  let R : Fin G.n → Matrix (Fin d × Fin m) (Fin t × Fin m) K :=
    fun v => of fun i j => Y v i.1 j.1 i.2 j.2
  have he : ∀ v w i j a b, (L v * R w) (i, a) (j, b) = (X v * Y w) i j a b := by
    intro v w i j a b
    simp only [L, R, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.of_apply]
  have hL : ∀ v, L v * R v = 1 := by
    intro v
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [he, h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hR : ∀ v w, ¬ G.rel v w → L v * R w = 0 := by
    intro v w hvw
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [he, ho v w hvw]
    rfl
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h1 := fractionalHaemersBound_le_of_matrices L R hL hR
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h1
  rwa [mul_div_mul_right _ _ (by positivity : (m : ℝ) ≠ 0)] at h1

open scoped Matrix.Norms.L2Operator in
theorem fractionalHaemersMonotone : FractionalHaemersMonotone := by
  rintro G H ⟨m, hm, P, hP⟩
  refine le_csInf (fractionalHaemersValues_nonempty ℂ H) ?_
  rintro _ ⟨t, ht, M, hM, rfl⟩
  obtain ⟨X, Y, h, ho⟩ := exists_factorization_of_fit hM
  obtain ⟨B, C, hB, hC⟩ := resolution_factorization hP X Y h ho
  exact fractionalHaemersBound_le_of_blocks hm ht B C hB hC

end B0189

end
