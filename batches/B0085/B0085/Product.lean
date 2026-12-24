module

public import B0085.Entropy
public import Mathlib.Algebra.Star.BigOperators

@[expose] public section

namespace B0085

open Matrix
open scoped ComplexOrder

theorem ofReal_smul_eq {β : Type} (r : ℝ) (M : Matrix β β ℂ) : (r : ℂ) • M = r • M := by
  ext i j
  simp [Complex.real_smul]

section Kronecker

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

def piKronecker (A : Fin n → Matrix α α ℂ) : Matrix (Fin n → α) (Fin n → α) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

omit [Fintype α] [DecidableEq α] in
theorem piKronecker_apply (A : Fin n → Matrix α α ℂ) (x y : Fin n → α) :
    piKronecker A x y = ∏ i, A i (x i) (y i) :=
  rfl

omit [DecidableEq α] in
theorem piKronecker_mul (A B : Fin n → Matrix α α ℂ) :
    piKronecker A * piKronecker B = piKronecker (fun i => A i * B i) := by
  ext x z
  rw [Matrix.mul_apply, piKronecker_apply]
  simp only [piKronecker_apply, ← Finset.prod_mul_distrib, Matrix.mul_apply]
  exact (Fintype.prod_sum (fun i y => A i (x i) y * B i y (z i))).symm

omit [Fintype α] [DecidableEq α] in
theorem conjTranspose_piKronecker (A : Fin n → Matrix α α ℂ) :
    (piKronecker A)ᴴ = piKronecker (fun i => (A i)ᴴ) := by
  ext x y
  rw [Matrix.conjTranspose_apply, piKronecker_apply, piKronecker_apply, star_prod]
  rfl

omit [Fintype α] in
theorem piKronecker_one : piKronecker (fun _ : Fin n => (1 : Matrix α α ℂ)) = 1 := by
  ext x y
  rw [piKronecker_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      exact h (funext fun j => not_not.mp fun hj => hc ⟨j, hj⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp [h]

omit [DecidableEq α] in
theorem trace_piKronecker (A : Fin n → Matrix α α ℂ) :
    (piKronecker A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, piKronecker_apply]
  exact (Fintype.prod_sum (fun i j => A i j j)).symm

omit [Fintype α] [DecidableEq α] in
theorem piKronecker_sum {κ : Type} [Fintype κ] [DecidableEq κ] (F : Fin n → κ → Matrix α α ℂ) :
    piKronecker (fun i => ∑ j, F i j) = ∑ J : Fin n → κ, piKronecker (fun i => F i (J i)) := by
  ext x y
  rw [Matrix.sum_apply, piKronecker_apply]
  simp only [piKronecker_apply, Matrix.sum_apply]
  exact Fintype.prod_sum (fun i j => F i j (x i) (y i))

omit [Fintype α] [DecidableEq α] in
theorem piKronecker_smul (c : Fin n → ℂ) (A : Fin n → Matrix α α ℂ) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext x y
  rw [Matrix.smul_apply, piKronecker_apply, piKronecker_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  rfl

end Kronecker

section Orthogonal

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
theorem sum_smul_mul_sum_smul (p : ι → Matrix β β ℂ)
    (hp : ∀ J K, p J * p K = if J = K then p J else 0) (a b : ι → ℂ) :
    (∑ J, a J • p J) * (∑ K, b K • p K) = ∑ J, (a J * b J) • p J := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have h : ∀ K, (a J • p J) * (b K • p K) = if J = K then (a J * b J) • p J else 0 := fun K => by
    rw [Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul]
    split_ifs with hJK
    · subst hJK
      rfl
    · simp
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq ι] [Fintype β] [DecidableEq β] in
theorem conjTranspose_sum_smul (p : ι → Matrix β β ℂ) (hp : ∀ J, (p J)ᴴ = p J) (a : ι → ℝ) :
    (∑ J, (a J : ℂ) • p J)ᴴ = ∑ J, (a J : ℂ) • p J := by
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [conjTranspose_smul, hp, Complex.star_def, Complex.conj_ofReal]

omit [DecidableEq ι] [Fintype β] [DecidableEq β] in
theorem posSemidef_sum_smul (p : ι → Matrix β β ℂ) (hp : ∀ J, (p J).PosSemidef) (a : ι → ℝ)
    (ha : ∀ J, 0 ≤ a J) : (∑ J, (a J : ℂ) • p J).PosSemidef := by
  refine posSemidef_sum _ fun J _ => ?_
  rw [ofReal_smul_eq]
  exact (hp J).smul (ha J)

end Orthogonal

end B0085
