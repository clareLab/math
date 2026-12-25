module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n : ℕ}

theorem sum_mul_eq_trace (M N : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, M i j * N i j = trace (Mᵀ * N) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem sum_mul_conj_eq {U : Matrix (Fin n) (Fin n) ℝ} (hU : U * Uᵀ = 1)
    (M N : Matrix (Fin n) (Fin n) ℝ) :
    ∑ a, ∑ b, (Uᵀ * M * U) a b * (Uᵀ * N * U) a b = ∑ i, ∑ j, M i j * N i j := by
  rw [sum_mul_eq_trace (Uᵀ * M * U) (Uᵀ * N * U), sum_mul_eq_trace M N]
  have e : (Uᵀ * M * U)ᵀ * (Uᵀ * N * U) = Uᵀ * (Mᵀ * N) * U := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Uᵀ * (Mᵀ * U) * (Uᵀ * N * U) = Uᵀ * Mᵀ * (U * Uᵀ) * N * U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc Uᵀ Mᵀ N]
  rw [e, Matrix.trace_mul_comm (Uᵀ * (Mᵀ * N)) U, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem conj_conj {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (M : Matrix (Fin n) (Fin n) ℝ) : Uᵀ * (U * M * Uᵀ) * U = M := by
  calc Uᵀ * (U * M * Uᵀ) * U = Uᵀ * U * M * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hU, Matrix.one_mul, Matrix.mul_one]

theorem conj_mul_conj {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (M N : Matrix (Fin n) (Fin n) ℝ) : U * M * Uᵀ * (U * N * Uᵀ) = U * (M * N) * Uᵀ := by
  calc U * M * Uᵀ * (U * N * Uᵀ) = U * M * (Uᵀ * U) * N * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U M N]

theorem commutator_apply (f : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (diagonal f * M - M * diagonal f) i j = (f i - f j) * M i j := by
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem conj_commutator {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (f d : Fin n → ℝ) :
    Uᵀ * (diagonal f * (U * diagonal d * Uᵀ) - U * diagonal d * Uᵀ * diagonal f) * U =
      Uᵀ * diagonal f * U * diagonal d - diagonal d * (Uᵀ * diagonal f * U) := by
  rw [Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  · calc Uᵀ * (diagonal f * (U * diagonal d * Uᵀ)) * U
        = Uᵀ * diagonal f * U * diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one]
  · calc Uᵀ * (U * diagonal d * Uᵀ * diagonal f) * U
        = Uᵀ * U * diagonal d * (Uᵀ * diagonal f * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul]

theorem sq_sqrt_sub_sqrt_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt b - Real.sqrt a) ^ 2 ≤ (b - a) ^ 2 / (a + b) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · rw [le_div_iff₀ h]
    have hsa := Real.sq_sqrt ha
    have hsb := Real.sq_sqrt hb
    have e : (b - a) ^ 2 =
        (Real.sqrt b - Real.sqrt a) ^ 2 * (Real.sqrt b + Real.sqrt a) ^ 2 := by
      rw [← mul_pow]
      congr 1
      linear_combination hsa - hsb
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

theorem sum_sq_mul_sub_sq_le_of_spectral {B U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hlam : ∀ a, 0 ≤ lam a) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hB : B = U * diagonal lam * Uᵀ) (f : Fin n → ℝ) {c E : ℝ} (hE : 0 ≤ E)
    (h : ∀ X : Matrix (Fin n) (Fin n) ℝ, Xᵀ = -X →
      (∑ i, ∑ j, X i j * ((f i - f j) * B i j)) ^ 2 ≤
        c ^ 2 * E * (2 * ∑ i, ∑ j, X i j * (B * X) i j)) :
    ∑ i, ∑ j, (U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ) i j ^ 2 * (f i - f j) ^ 2 ≤
      c ^ 2 * E := by
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin n) (Fin n) ℝ, Uᵀ * diagonal f * U = G := ⟨_, rfl⟩
  have hGt : Gᵀ = G := by
    rw [← hG, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hGs : ∀ a b, G b a = G a b := fun a b => by
    rw [← Matrix.transpose_apply G a b, hGt]
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin n) (Fin n) ℝ,
      ∀ a b, Y a b = G a b * (lam b - lam a) / (lam a + lam b) :=
    ⟨Matrix.of fun a b => G a b * (lam b - lam a) / (lam a + lam b), fun _ _ => rfl⟩
  have hYs : ∀ a b, Y b a = -Y a b := by
    intro a b
    rw [hY b a, hY a b, hGs a b, add_comm (lam b)]
    ring
  have hYt : Yᵀ = -Y := by
    ext a b
    rw [Matrix.transpose_apply, Matrix.neg_apply, hYs a b]
  have hX : (U * Y * Uᵀ)ᵀ = -(U * Y * Uᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hYt,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hT : ∀ a b, Y a b * (G a b * (lam b - lam a)) =
      G a b ^ 2 * ((lam b - lam a) ^ 2 / (lam a + lam b)) := by
    intro a b
    rw [hY]
    ring
  have hT0 : 0 ≤ ∑ a, ∑ b, Y a b * (G a b * (lam b - lam a)) := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    rw [hT]
    exact mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (add_nonneg (hlam a) (hlam b)))
  have hCB : Uᵀ * (diagonal f * B - B * diagonal f) * U =
      G * diagonal lam - diagonal lam * G := by
    rw [hB, conj_commutator hU, hG]
  have e1 := sum_mul_conj_eq hU' (U * Y * Uᵀ) (diagonal f * B - B * diagonal f)
  rw [conj_conj hU, hCB] at e1
  have key1 : ∑ i, ∑ j, (U * Y * Uᵀ) i j * ((f i - f j) * B i j) =
      ∑ a, ∑ b, Y a b * (G a b * (lam b - lam a)) := by
    have hc : ∀ i j, (f i - f j) * B i j = (diagonal f * B - B * diagonal f) i j :=
      fun i j => (commutator_apply f B i j).symm
    simp only [hc]
    rw [← e1]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hBX : Uᵀ * (B * (U * Y * Uᵀ)) * U = diagonal lam * Y := by
    rw [hB, conj_mul_conj hU, conj_conj hU]
  have e2 := sum_mul_conj_eq hU' (U * Y * Uᵀ) (B * (U * Y * Uᵀ))
  rw [conj_conj hU, hBX] at e2
  have hsym : ∑ a, ∑ b, Y a b * (lam b * Y a b) = ∑ a, ∑ b, Y a b * (lam a * Y a b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hYs a b]
    ring
  have key2 : 2 * ∑ i, ∑ j, (U * Y * Uᵀ) i j * (B * (U * Y * Uᵀ)) i j =
      ∑ a, ∑ b, Y a b * (G a b * (lam b - lam a)) := by
    rw [← e2]
    simp only [Matrix.diagonal_mul]
    rw [two_mul]
    nth_rewrite 2 [← hsym]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hY]
    by_cases hz : lam a + lam b = 0
    · simp [hz]
    · field_simp
  have hCR : Uᵀ * (diagonal f * (U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ) -
      U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ * diagonal f) * U =
      G * diagonal (fun a => Real.sqrt (lam a)) - diagonal (fun a => Real.sqrt (lam a)) * G := by
    rw [conj_commutator hU, hG]
  have e3 := sum_mul_conj_eq hU'
    (diagonal f * (U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ) -
      U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ * diagonal f)
    (diagonal f * (U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ) -
      U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ * diagonal f)
  rw [hCR] at e3
  have key3 : ∑ i, ∑ j, (U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ) i j ^ 2 *
      (f i - f j) ^ 2 = ∑ a, ∑ b, (G a b * (Real.sqrt (lam b) - Real.sqrt (lam a))) ^ 2 := by
    have hc : ∀ i j, (U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ) i j ^ 2 *
        (f i - f j) ^ 2 =
        (diagonal f * (U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ) -
          U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ * diagonal f) i j *
        (diagonal f * (U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ) -
          U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ * diagonal f) i j := by
      intro i j
      rw [commutator_apply]
      ring
    simp only [hc]
    rw [← e3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hRle : ∑ a, ∑ b, (G a b * (Real.sqrt (lam b) - Real.sqrt (lam a))) ^ 2 ≤
      ∑ a, ∑ b, Y a b * (G a b * (lam b - lam a)) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    rw [hT, mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_sqrt_sub_sqrt_le _ _ (hlam a) (hlam b)) (sq_nonneg _)
  have hmain := h (U * Y * Uᵀ) hX
  rw [key1, key2] at hmain
  have hfin : ∑ a, ∑ b, Y a b * (G a b * (lam b - lam a)) ≤ c ^ 2 * E := by
    rcases hT0.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (sq_nonneg c) hE
    · have hmul : (∑ a, ∑ b, Y a b * (G a b * (lam b - lam a))) *
          (∑ a, ∑ b, Y a b * (G a b * (lam b - lam a))) ≤
          c ^ 2 * E * ∑ a, ∑ b, Y a b * (G a b * (lam b - lam a)) := by
        nlinarith [hmain]
      exact le_of_mul_le_mul_right hmul hpos
  rw [key3]
  exact hRle.trans hfin

end

end B0118
