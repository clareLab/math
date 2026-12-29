module

public import B0189.Haemers.Factorization
public import B0189.Haemers.Tracial

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

variable {A : Type} [CStarAlgebra A] {G H : Graph} {t d : ℕ}

def matrixSum {m n : ℕ} (X : Fin H.n → Matrix (Fin m) (Fin n) ℂ)
    (P : Fin H.n → A) : Matrix (Fin m) (Fin n) A :=
  of fun i j => ∑ y, X y i j • P y

theorem matrixSum_mul (X : Fin H.n → Matrix (Fin t) (Fin d) ℂ)
    (Y : Fin H.n → Matrix (Fin d) (Fin t) ℂ) (P Q : Fin H.n → A) (i j : Fin t) :
    (matrixSum (H := H) X P * matrixSum (H := H) Y Q) i j =
      ∑ y, ∑ z, (X y * Y z) i j • (P y * Q z) := by
  simp only [Matrix.mul_apply, matrixSum, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_smul, smul_mul_smul_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

theorem resolution_factorization {P : Fin G.n → Fin H.n → A} (hP : IsResolution G H P)
    (X : Fin H.n → Matrix (Fin t) (Fin d) ℂ) (Y : Fin H.n → Matrix (Fin d) (Fin t) ℂ)
    (h : ∀ v, X v * Y v = 1) (ho : ∀ v w, ¬ H.rel v w → X v * Y w = 0) :
    ∃ (B : Fin G.n → Matrix (Fin t) (Fin d) A)
      (C : Fin G.n → Matrix (Fin d) (Fin t) A),
      (∀ v, B v * C v = 1) ∧ ∀ v w, ¬ G.rel v w → B v * C w = 0 := by
  refine ⟨fun v => matrixSum (H := H) X (P v), fun v => matrixSum (H := H) Y (P v),
    fun v => ?_, fun v w hvw => ?_⟩
  · ext i j
    rw [matrixSum_mul]
    have he : ∀ y, ∑ z, (X y * Y z) i j • (P v y * P v z) =
        (1 : Matrix (Fin t) (Fin t) ℂ) i j • P v y := by
      intro y
      rw [Finset.sum_eq_single y]
      · simp [h, hP.2.1]
      · intro z _ hzy
        simp [hP.2.1, Ne.symm hzy]
      · simp
    simp only [he, ← Finset.smul_sum, hP.1, Matrix.one_apply]
    split <;> simp
  · ext i j
    rw [matrixSum_mul, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    by_cases hyz : H.rel y z
    · rw [hP.2.2 v w y z hvw hyz, smul_zero]
    · rw [ho y z hyz, Matrix.zero_apply, zero_smul]

theorem resolution_size_le {m : ℕ} (τ : TracialState A)
    {P : Fin (edgeless m).n → Fin G.n → A} (hP : IsResolution (edgeless m) G P)
    (X : Fin G.n → Matrix (Fin t) (Fin d) ℂ) (Y : Fin G.n → Matrix (Fin d) (Fin t) ℂ)
    (h : ∀ v, X v * Y v = 1) (ho : ∀ v w, ¬ G.rel v w → X v * Y w = 0) :
    m * t ≤ d := by
  obtain ⟨B, C, hB, hC⟩ := resolution_factorization hP X Y h ho
  let L : Matrix (Fin m × Fin t) (Fin d) A := of fun i k => B i.1 i.2 k
  let R : Matrix (Fin d) (Fin m × Fin t) A := of fun k i => C i.1 k i.2
  have he : L * R = 1 := by
    ext ⟨v, i⟩ ⟨w, j⟩
    change (B v * C w) i j = _
    by_cases hvw : v = w
    · subst w
      rw [hB v]
      simp [Matrix.one_apply]
    · rw [hC v w hvw]
      simp [hvw]
  simpa using card_le_of_matrix_rightInverse τ he

theorem le_fractionalHaemersBound_of_resolution {m : ℕ} (τ : TracialState A)
    {P : Fin (edgeless m).n → Fin G.n → A} (hP : IsResolution (edgeless m) G P) :
    (m : ℝ) ≤ fractionalHaemersBound ℂ G := by
  refine le_csInf (fractionalHaemersValues_nonempty ℂ G) ?_
  rintro _ ⟨t, ht, M, hM, rfl⟩
  obtain ⟨X, Y, h, ho⟩ := exists_factorization_of_fit hM
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < t)]
  exact_mod_cast resolution_size_le τ hP X Y h ho

theorem commutingQuantumIndependenceNumber_le (G : Graph) :
    (independenceNumber CommutingQuantumCohomomorphism G : ℝ) ≤ fractionalHaemersBound ℂ G := by
  let S := {m | CommutingQuantumCohomomorphism (edgeless m) G}
  have hub : ∀ m ∈ S, (m : ℝ) ≤ fractionalHaemersBound ℂ G := by
    rintro m ⟨A, _, τ, P, hP, _⟩
    exact le_fractionalHaemersBound_of_resolution τ hP
  rcases S.eq_empty_or_nonempty with h | h
  · change (↑(sSup S) : ℝ) ≤ _
    rw [h, show sSup (∅ : Set ℕ) = 0 by simp, Nat.cast_zero]
    exact fractionalHaemersBound_nonneg _ _
  have hb : BddAbove S :=
    ⟨⌈fractionalHaemersBound ℂ G⌉₊, fun m hm => by
      exact_mod_cast (hub m hm).trans (Nat.le_ceil _)⟩
  exact hub _ (Nat.sSup_mem h hb)

end B0189

end
