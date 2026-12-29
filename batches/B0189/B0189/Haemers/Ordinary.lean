module

public import B0189.Haemers.Product
public import B0189.Spectrum.Order

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {G H : Graph}

theorem haemersBound_le_of_matrices {ι : Type} [Fintype ι]
    (X : Fin G.n → ι → ℂ) (Y : Fin G.n → ι → ℂ)
    (h : ∀ v, ∑ i, X v i * Y v i = 1)
    (ho : ∀ v w, ¬ G.rel v w → ∑ i, X v i * Y w i = 0) :
    haemersBound G ≤ Fintype.card ι := by
  let A : Matrix (Fin G.n × Fin 1) ι ℂ := of fun v i => X v.1 i
  let B : Matrix ι (Fin G.n × Fin 1) ℂ := of fun i w => Y w.1 i
  have hf : IsFittingMatrix G 1 (A * B) := by
    refine ⟨fun v i j => ?_, fun v w hvw i j => ho v w hvw⟩
    rw [ite_eq_left (Subsingleton.elim i j)]
    exact h v
  have hr := (rank_mul_le_left A B).trans A.rank_le_card_width
  unfold haemersBound
  refine le_trans (b := ((A * B).rank : ℝ)) (csInf_le ?_ ⟨A * B, hf, rfl⟩) ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨M, _, rfl⟩
    positivity
  · exact_mod_cast hr

theorem haemersBound_nonneg (G : Graph) : 0 ≤ haemersBound G :=
  (fractionalHaemersBound_nonneg ℂ G).trans (fractionalHaemersBound_le_haemersBound G)

theorem one_le_haemersBound (hG : 0 < G.n) : 1 ≤ haemersBound G :=
  (one_le_spectralPoint (quantumSpectrum_subset_classicalSpectrum
    fractionalHaemersBound_mem_quantumSpectrum) hG).trans (fractionalHaemersBound_le_haemersBound G)

theorem haemersBound_strongProduct_le (G H : Graph) :
    haemersBound (strongProduct G H) ≤ haemersBound G * haemersBound H := by
  unfold haemersBound
  refine le_mul_csInf ⟨_, 1, isFittingMatrix_one H 1, rfl⟩ (haemersBound_nonneg G) ?_
  rintro _ ⟨N, hN, rfl⟩
  rw [mul_comm]
  refine le_mul_csInf ⟨_, 1, isFittingMatrix_one G 1, rfl⟩ (Nat.cast_nonneg _) ?_
  rintro _ ⟨M, hM, rfl⟩
  obtain ⟨X, Y, h, ho⟩ := exists_factorization_of_fit hM
  obtain ⟨Z, W, h', ho'⟩ := exists_factorization_of_fit hN
  let e : Fin (strongProduct G H).n ≃ Fin G.n × Fin H.n := (Fintype.equivFin _).symm
  let A := fun i => X (e i).1 ⊗ₖ Z (e i).2
  let B := fun i => Y (e i).1 ⊗ₖ W (e i).2
  rw [mul_comm, ← Nat.cast_mul]
  have hc : M.rank * N.rank = Fintype.card (Fin M.rank × Fin N.rank) := by simp
  rw [hc]
  refine haemersBound_le_of_matrices (fun i => A i (0, 0)) (fun j k => B j k (0, 0)) ?_ ?_
  · intro i
    change (A i * B i) (0, 0) (0, 0) = 1
    unfold A B
    rw [← mul_kronecker_mul, h, h', one_kronecker_one, one_apply_eq]
  · intro i j hij
    change (A i * B j) (0, 0) (0, 0) = 0
    change ¬ (G.rel (e i).1 (e j).1 ∧ H.rel (e i).2 (e j).2) at hij
    unfold A B
    rw [← mul_kronecker_mul]
    by_cases h₁ : G.rel (e i).1 (e j).1
    · rw [ho' _ _ (fun h₂ => hij ⟨h₁, h₂⟩), kronecker_zero, Matrix.zero_apply]
    · rw [ho _ _ h₁, zero_kronecker, Matrix.zero_apply]

theorem haemersBound_strongPower_le (G : Graph) (n : ℕ) :
    haemersBound (strongPower G n) ≤ haemersBound G ^ n := by
  induction n with
  | zero =>
    rw [strongPower, pow_zero]
    have h := haemersBound_le_of_matrices (G := edgeless 1)
      (fun _ _ : Fin 1 => (1 : ℂ)) (fun _ _ => 1) (fun _ => by simp)
      (fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim)
    simpa using h
  | succ n ih =>
    rw [strongPower, pow_succ]
    exact (haemersBound_strongProduct_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (haemersBound_nonneg G))

end B0189

end
