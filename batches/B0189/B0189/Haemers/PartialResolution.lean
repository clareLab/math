module

public import B0189.Haemers.Resolution
public import B0189.TracialRank.Spectrum

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

variable {A : Type} [CStarAlgebra A] {G H : Graph} {m : ℕ}

def PartialResolution (G H : Graph) (P : Fin G.n → Fin H.n → A) : Prop :=
  (∀ i y, IsStarProjection (P i y)) ∧ (∀ i y z, y ≠ z → P i y * P i z = 0) ∧
  ∀ i j y z, ¬ G.rel i j → H.rel y z → P i y * P j z = 0

def HasPartialResolution (G H : Graph) (r : ℝ) : Prop :=
  ∃ (A : Type) (_ : CStarAlgebra A) (τ : TracialState A) (P : Fin G.n → Fin H.n → A),
    PartialResolution G H P ∧ ∀ i, r ≤ ∑ y, (τ.toLinearMap (P i y)).re

theorem trace_le_of_diagonal {d : ℕ} (τ : TracialState A)
    (X : Matrix (Fin m) (Fin d) A) (Y : Matrix (Fin d) (Fin m) A)
    (h : ∀ i j, i ≠ j → (X * Y) i j = 0) (he : ∀ i, IsIdempotentElem ((X * Y) i i)) :
    ∑ i, (τ.toLinearMap ((X * Y) i i)).re ≤ d := by
  have hp : X * Y * (X * Y) = X * Y := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst j
        exact (he i).eq
      · rw [h i j hij, mul_zero]
    · intro k _ hki
      rw [h i k hki.symm, zero_mul]
    · simp
  let Z := Y * (X * Y)
  have hz : IsIdempotentElem (Z * X) := by
    change Y * (X * Y) * X * (Y * (X * Y) * X) = Y * (X * Y) * X
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ X, ← Matrix.mul_assoc X, hp,
      Matrix.mul_assoc Y, hp]
  have ht := trace_idempotent_le τ hz
  have htr : ∑ i, τ.toLinearMap ((Z * X) i i) = ∑ j, τ.toLinearMap ((X * Z) j j) := by
    simp only [Matrix.mul_apply, map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => τ.map_mul_comm _ _
  rw [htr, show X * Z = X * Y by unfold Z; rw [← Matrix.mul_assoc, hp], Complex.re_sum] at ht
  exact ht

theorem trace_le_haemersBound {r : ℝ} (h : HasPartialResolution (edgeless m) H r) :
    (m : ℝ) * r ≤ haemersBound H := by
  obtain ⟨A, _, τ, P, ⟨hp, ho, hf⟩, htr⟩ := h
  unfold haemersBound
  refine le_csInf ⟨_, 1, isFittingMatrix_one H 1, rfl⟩ ?_
  rintro _ ⟨M, hM, rfl⟩
  obtain ⟨U, V, hd, hn⟩ := exists_factorization_of_fit hM
  let B := fun i => matrixSum (H := H) U (P i)
  let C := fun i => matrixSum (H := H) V (P i)
  let X : Matrix (Fin m) (Fin M.rank) A := of fun i k => B i 0 k
  let Y : Matrix (Fin M.rank) (Fin m) A := of fun k i => C i k 0
  have he (i j) : (X * Y) i j =
      ∑ y, ∑ z, (U y * V z) 0 0 • (P i y * P j z) :=
    matrixSum_mul (H := H) U V (P i) (P j) 0 0
  have hx (i j) (hij : i ≠ j) : (X * Y) i j = 0 := by
    rw [he]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hyz : H.rel y z
    · rw [hf i j y z hij hyz, smul_zero]
    · rw [hn _ _ hyz, Matrix.zero_apply, zero_smul]
  have hy (i) : (X * Y) i i = ∑ y, P i y := by
    rw [he]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [hd, Matrix.one_apply_eq, one_smul, (hp i y).isIdempotentElem.eq]
    · intro z _ hzy
      rw [ho i y z hzy.symm, smul_zero]
    · simp
  have hi (i) : IsIdempotentElem ((X * Y) i i) := by
    rw [hy, IsIdempotentElem, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single y]
    · exact (hp i y).isIdempotentElem.eq
    · exact fun z _ hzy => ho i y z hzy.symm
    · simp
  refine le_trans ?_ (trace_le_of_diagonal τ X Y hx hi)
  simp only [hy, map_sum, Complex.re_sum]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => htr i)

end B0189

end
