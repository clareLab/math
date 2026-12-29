module

public import B0189.Haemers.Factorization
public import B0189.ProjectiveRank.Laws

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open scoped Kronecker

variable {K : Type} [Field K] {G H : Graph}

theorem fractionalHaemersBound_le_of_matrices {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [Nonempty ι] (X : Fin G.n → Matrix ι κ K) (Y : Fin G.n → Matrix κ ι K)
    (h : ∀ v, X v * Y v = 1) (ho : ∀ v w, ¬ G.rel v w → X v * Y w = 0) :
    fractionalHaemersBound K G ≤ (Fintype.card κ : ℝ) / Fintype.card ι := by
  let e := (Fintype.equivFin ι).symm
  let f := (Fintype.equivFin κ).symm
  refine fractionalHaemersBound_le_of_factorization Fintype.card_pos
    (fun v => (X v).submatrix e f) (fun v => (Y v).submatrix f e)
    (fun v => ?_) (fun v w hvw => ?_)
  · rw [submatrix_mul_equiv, h, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, ho v w hvw]
    rfl

theorem fractionalHaemersBound_strongProduct_le (K : Type) [Field K] (G H : Graph) :
    fractionalHaemersBound K (strongProduct G H) ≤
      fractionalHaemersBound K G * fractionalHaemersBound K H := by
  refine le_mul_csInf (fractionalHaemersValues_nonempty K H)
    (fractionalHaemersBound_nonneg _ _) ?_
  intro b hb
  rw [mul_comm]
  refine le_mul_csInf (fractionalHaemersValues_nonempty K G)
    (fractionalHaemersValues_nonneg hb) ?_
  rintro _ ⟨s, hs, M, hM, rfl⟩
  obtain ⟨t, ht, N, hN, rfl⟩ := hb
  obtain ⟨X, Y, h, ho⟩ := exists_factorization_of_fit hM
  obtain ⟨Z, W, h', ho'⟩ := exists_factorization_of_fit hN
  let e : Fin (strongProduct G H).n ≃ Fin G.n × Fin H.n :=
    (Fintype.equivFin (Fin G.n × Fin H.n)).symm
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let B := fun i => X (e i).1 ⊗ₖ Z (e i).2
  let C := fun i => Y (e i).1 ⊗ₖ W (e i).2
  have hB : ∀ i, B i * C i = 1 := fun i => by
    unfold B C
    rw [← mul_kronecker_mul, h, h', one_kronecker_one]
  have hC : ∀ i j, ¬ (strongProduct G H).rel i j → B i * C j = 0 := by
    intro i j hij
    change ¬ (G.rel (e i).1 (e j).1 ∧ H.rel (e i).2 (e j).2) at hij
    unfold B C
    rw [← mul_kronecker_mul]
    by_cases h₁ : G.rel (e i).1 (e j).1
    · rw [ho' _ _ (fun h₂ => hij ⟨h₁, h₂⟩), kronecker_zero]
    · rw [ho _ _ h₁, zero_kronecker]
  have hle := fractionalHaemersBound_le_of_matrices B C hB hC
  rw [mul_comm, div_mul_div_comm]
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hle

theorem fractionalHaemersBound_strongPower_le (K : Type) [Field K] (G : Graph) (n : ℕ) :
    fractionalHaemersBound K (strongPower G n) ≤ fractionalHaemersBound K G ^ n := by
  induction n with
  | zero =>
    rw [strongPower, pow_zero]
    have h := fractionalHaemersBound_le one_pos (isFittingMatrix_one (K := K) (edgeless 1) 1)
    refine h.trans ?_
    have he := (1 : Matrix (Fin (edgeless 1).n × Fin 1) (Fin (edgeless 1).n × Fin 1) K
      ).rank_le_card_width
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_one] at he
    rw [Nat.cast_one, div_one]
    exact_mod_cast (show _ ≤ 1 from he)
  | succ n ih =>
    rw [strongPower, pow_succ]
    exact (fractionalHaemersBound_strongProduct_le _ _ _).trans
      (mul_le_mul_of_nonneg_right ih (fractionalHaemersBound_nonneg _ _))

end B0189

end
