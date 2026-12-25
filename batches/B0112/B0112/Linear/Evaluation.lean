module

public import B0112.Linear.Rank
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section

namespace B0112

open Matrix MvPolynomial

variable {F : Type*} [Field F] {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
  [DecidableEq p]

noncomputable def orderedEval (f : MvPolynomial (Fin 2) F) (A B : Matrix n n F) : Matrix n n F :=
  ∑ σ ∈ f.support, f.coeff σ • (A ^ σ 0 * B ^ σ 1)

def degreeSum (f : MvPolynomial (Fin 2) F) : ℕ :=
  ∑ σ ∈ f.support, (σ 0 + σ 1)

theorem rank_orderedEval_sub_le (f : MvPolynomial (Fin 2) F) (A B C D : Matrix n n F) (l : ℕ)
    (hA : (A - C).rank ≤ l) (hB : (B - D).rank ≤ l) :
    (orderedEval f A B - orderedEval f C D).rank ≤ degreeSum f * l := by
  unfold orderedEval degreeSum
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [← smul_sub]
  refine (rank_smul_le _ _).trans ?_
  refine (rank_mul_sub_mul_le _ _ _ _).trans ?_
  have h₁ := (rank_pow_sub_pow_le A C (σ 0)).trans (Nat.mul_le_mul_left (σ 0) hA)
  have h₂ := (rank_pow_sub_pow_le B D (σ 1)).trans (Nat.mul_le_mul_left (σ 1) hB)
  calc _ ≤ σ 0 * l + σ 1 * l := add_le_add h₁ h₂
    _ = (σ 0 + σ 1) * l := by ring

theorem rank_orderedEval_le (f : MvPolynomial (Fin 2) F) (A B C D : Matrix n n F) (l : ℕ)
    (hA : (A - C).rank ≤ l) (hB : (B - D).rank ≤ l) :
    (orderedEval f C D).rank ≤ (orderedEval f A B).rank + degreeSum f * l := by
  have e : orderedEval f C D = orderedEval f A B - (orderedEval f A B - orderedEval f C D) := by
    abel
  rw [e]
  exact (rank_sub_le _ _).trans (Nat.add_le_add_left (rank_orderedEval_sub_le f A B C D l hA hB) _)

theorem commute_orderedEval_left (f : MvPolynomial (Fin 2) F) (C D : Matrix n n F)
    (h : C * D = D * C) : Commute C (orderedEval f C D) := by
  unfold orderedEval
  refine Commute.sum_right _ _ _ fun σ _ => Commute.smul_right ?_ _
  exact ((Commute.refl C).pow_right _).mul_right ((show Commute C D from h).pow_right _)

theorem commute_orderedEval_right (f : MvPolynomial (Fin 2) F) (C D : Matrix n n F)
    (h : C * D = D * C) : Commute D (orderedEval f C D) := by
  unfold orderedEval
  refine Commute.sum_right _ _ _ fun σ _ => Commute.smul_right ?_ _
  exact ((show Commute D C from h.symm).pow_right _).mul_right ((Commute.refl D).pow_right _)

theorem mul_pow_of_intertwine (Φ : Matrix n p F) (C : Matrix n n F) (C₀ : Matrix p p F)
    (h : Φ * C₀ = C * Φ) (a : ℕ) : Φ * C₀ ^ a = C ^ a * Φ := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc Φ * C₀ ^ (a + 1) = (Φ * C₀ ^ a) * C₀ := by rw [pow_succ, Matrix.mul_assoc]
      _ = C ^ a * (Φ * C₀) := by rw [ih, Matrix.mul_assoc]
      _ = C ^ (a + 1) * Φ := by rw [h, ← Matrix.mul_assoc, pow_succ]

theorem mul_orderedEval_of_intertwine (f : MvPolynomial (Fin 2) F) (Φ : Matrix n p F)
    (C D : Matrix n n F) (C₀ D₀ : Matrix p p F) (hC : Φ * C₀ = C * Φ) (hD : Φ * D₀ = D * Φ) :
    Φ * orderedEval f C₀ D₀ = orderedEval f C D * Φ := by
  unfold orderedEval
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, mul_pow_of_intertwine Φ C C₀ hC,
    Matrix.mul_assoc, mul_pow_of_intertwine Φ D D₀ hD, Matrix.mul_assoc]

end B0112
