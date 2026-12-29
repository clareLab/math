module

public import B0189.Haemers.Resolution

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

variable {A : Type} [CStarAlgebra A] {G : Graph} {m t d : ℕ}

theorem card_le_of_exceptional_row (τ : TracialState A) {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) (X : Matrix ι (Fin d) A) (Y : Matrix (Fin d) ι A)
    (h : ∀ i j, ¬ p i ∨ p j → (X * Y) i j = (1 : Matrix ι ι A) i j) :
    Fintype.card ι ≤ d := by
  let N := X * Y - 1
  have hn : N * N = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : p k
    · have he : N i k = 0 := sub_eq_zero.2 (h i k (.inr hk))
      rw [he, zero_mul]
    · have he : N k j = 0 := sub_eq_zero.2 (h k j (.inl hk))
      rw [he, mul_zero]
  have he : (1 - N) * X * Y = 1 := by
    have hxy : X * Y = N + 1 := (sub_add_cancel _ _).symm
    rw [Matrix.mul_assoc, hxy, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, hn,
      Matrix.mul_one, zero_add, add_sub_cancel_left]
  exact card_le_of_matrix_rightInverse τ he

theorem fractionalHaemersBound_of_exceptional_row (τ : TracialState A)
    (P : Fin m → Fin G.n → A) (x : Fin m) (hs : ∀ v, ∑ y, P v y = 1)
    (hp : ∀ v y z, P v y * P v z = if y = z then P v y else 0)
    (ho : ∀ v w y z, v ≠ x → v ≠ w → G.rel y z → P v y * P w z = 0) :
    (m : ℝ) ≤ fractionalHaemersBound ℂ G := by
  refine le_csInf (fractionalHaemersValues_nonempty ℂ G) ?_
  rintro _ ⟨t, ht, M, hM, rfl⟩
  obtain ⟨X, Y, h, hzero⟩ := exists_factorization_of_fit hM
  let L : Matrix (Fin m × Fin t) (Fin M.rank) A :=
    of fun i k => matrixSum (H := G) X (P i.1) i.2 k
  let R : Matrix (Fin M.rank) (Fin m × Fin t) A :=
    of fun k j => matrixSum (H := G) Y (P j.1) k j.2
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < t)]
  suffices Fintype.card (Fin m × Fin t) ≤ M.rank by
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    exact_mod_cast this
  refine card_le_of_exceptional_row τ (fun i => i.1 = x) L R ?_
  rintro ⟨v, i⟩ ⟨w, j⟩ hvw
  change v ≠ x ∨ w = x at hvw
  change (matrixSum (H := G) X (P v) * matrixSum (H := G) Y (P w)) i j = _
  rw [matrixSum_mul]
  by_cases hvw' : v = w
  · subst w
    have he : ∀ y, ∑ z, (X y * Y z) i j • (P v y * P v z) =
        (1 : Matrix (Fin t) (Fin t) ℂ) i j • P v y := by
      intro y
      rw [Finset.sum_eq_single y]
      · simp [h, hp]
      · intro z _ hzy
        simp [hp, Ne.symm hzy]
      · simp
    simp only [he, ← Finset.smul_sum, hs, Matrix.one_apply, Prod.mk.injEq, true_and]
    split <;> simp
  · have hv : v ≠ x := hvw.elim id fun hw => hw ▸ hvw'
    have he : (1 : Matrix (Fin m × Fin t) (Fin m × Fin t) A) (v, i) (w, j) = 0 := by
      simp [hvw']
    rw [he]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hyz : G.rel y z
    · rw [ho v w y z hv hvw' hyz, smul_zero]
    · rw [hzero y z hyz, Matrix.zero_apply, zero_smul]

end B0189

end
