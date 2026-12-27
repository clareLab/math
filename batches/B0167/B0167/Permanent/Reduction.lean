module

public import B0167.Entropy.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ}

theorem sum_mul_comp_eq_sum_rowMarginal (ν : Equiv.Perm (Fin n) → ℝ) (i : Fin n)
    (g : Fin n → ℝ) : ∑ σ, ν σ * g (σ i) = ∑ j, rowMarginal ν i j * g j := by
  simp only [rowMarginal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem sum_rowMarginal (ν : Equiv.Perm (Fin n) → ℝ) (i : Fin n) :
    ∑ j, rowMarginal ν i j = ∑ σ, ν σ := by
  have h := sum_mul_comp_eq_sum_rowMarginal ν i fun _ => 1
  simp only [mul_one] at h
  exact h.symm

theorem rowMarginal_nonneg {ν : Equiv.Perm (Fin n) → ℝ} (hν : ∀ σ, 0 ≤ ν σ) (i j : Fin n) :
    0 ≤ rowMarginal ν i j :=
  Finset.sum_nonneg fun σ _ => by
    split_ifs
    · exact hν σ
    · exact le_rfl

theorem le_rowMarginal {ν : Equiv.Perm (Fin n) → ℝ} (hν : ∀ σ, 0 ≤ ν σ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : ν σ ≤ rowMarginal ν i (σ i) := by
  have h := Finset.single_le_sum (f := fun τ => if τ i = σ i then ν τ else 0)
    (fun τ _ => ite_nonneg (hν τ) le_rfl) (mem_univ σ)
  rw [ite_eq_left rfl] at h
  exact h

theorem prod_pos_of_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    (σ : Equiv.Perm (Fin n)) : 0 < ∏ i, A i (σ i) :=
  Finset.prod_pos fun i _ => hA i (σ i)

theorem permanentLaw_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    (σ : Equiv.Perm (Fin n)) : 0 < permanentLaw A σ :=
  div_pos (prod_pos_of_pos hA σ)
    (Finset.sum_pos (fun τ _ => prod_pos_of_pos hA τ) ⟨1, mem_univ _⟩)

theorem isLaw_permanentLaw {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j) :
    IsLaw (permanentLaw A) := by
  refine ⟨fun σ => (permanentLaw_pos hA σ).le, ?_⟩
  unfold permanentLaw
  rw [← Finset.sum_div, div_self
    (Finset.sum_pos (fun τ _ => prod_pos_of_pos hA τ) ⟨1, mem_univ _⟩).ne']

theorem rowMarginal_permanentLaw_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    (i j : Fin n) : 0 < rowMarginal (permanentLaw A) i j := by
  have h := le_rowMarginal (fun σ => (permanentLaw_pos hA σ).le) (Equiv.swap i j) i
  rw [Equiv.swap_apply_left] at h
  exact lt_of_lt_of_le (permanentLaw_pos hA _) h

def IsRowFeasible (A X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧ ∀ i, ∑ j, rowMarginal (permanentLaw A) i j * X i j = 1

def extremalValue (A X : Matrix (Fin n) (Fin n) ℝ) (C : ℝ) : ℝ :=
  ∑ σ, permanentLaw A σ * ∏ i, X i (σ i) ^ (1 / C)

theorem sum_rowMarginal_relEntropy_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    {C : ℝ} (hC : 0 < C) (hext : ∀ X, IsRowFeasible A X → extremalValue A X C ≤ 1)
    {ν : Equiv.Perm (Fin n) → ℝ} (hν : IsLaw ν) :
    ∑ i, relEntropy (rowMarginal ν i) (rowMarginal (permanentLaw A) i) ≤
      C * relEntropy ν (permanentLaw A) := by
  set μ := permanentLaw A with hμ
  have hμlaw : IsLaw μ := isLaw_permanentLaw hA
  have hμi := rowMarginal_permanentLaw_pos hA
  set X : Matrix (Fin n) (Fin n) ℝ := fun i j => rowMarginal ν i j / rowMarginal μ i j with hX
  have hXnn : ∀ i j, 0 ≤ X i j := fun i j =>
    div_nonneg (rowMarginal_nonneg hν.1 i j) (hμi i j).le
  have hfeas : IsRowFeasible A X := by
    refine ⟨hXnn, fun i => ?_⟩
    have e : ∀ j, rowMarginal (permanentLaw A) i j * X i j = rowMarginal ν i j := fun j => by
      rw [hX]
      exact mul_div_cancel₀ _ (hμi i j).ne'
    rw [Finset.sum_congr rfl fun j _ => e j, sum_rowMarginal, hν.2]
  set h : Equiv.Perm (Fin n) → ℝ := fun σ => ∏ i, X i (σ i) ^ (1 / C) with hh
  have hhnn : ∀ σ, 0 ≤ h σ := fun σ =>
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hXnn i (σ i)) _
  have hXpos : ∀ σ, 0 < ν σ → ∀ i, 0 < X i (σ i) := fun σ hσ i =>
    div_pos (lt_of_lt_of_le hσ (le_rowMarginal hν.1 σ i)) (hμi i (σ i))
  have hpos : ∀ σ, 0 < ν σ → 0 < h σ ∧ 0 < μ σ := fun σ hσ =>
    ⟨Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hXpos σ hσ i) _, permanentLaw_pos hA σ⟩
  have hDV := sum_mul_log_le_relEntropy_add hν hμlaw hhnn hpos
  have hZ : ∑ σ, μ σ * h σ ≤ 1 := hext X hfeas
  have hZpos : 0 < ∑ σ, μ σ * h σ := by
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ, 0 < ν σ := by
      by_contra hne
      simp only [not_exists, not_lt] at hne
      have : ∑ σ, ν σ = 0 := Finset.sum_eq_zero fun σ _ => le_antisymm (hne σ) (hν.1 σ)
      rw [hν.2] at this
      exact one_ne_zero this
    have hle : μ σ₀ * h σ₀ ≤ ∑ σ, μ σ * h σ :=
      Finset.single_le_sum (f := fun σ => μ σ * h σ)
        (fun σ _ => mul_nonneg (hμlaw.1 σ) (hhnn σ)) (mem_univ σ₀)
    have := mul_pos (hpos σ₀ hσ₀).2 (hpos σ₀ hσ₀).1
    linarith
  have hlog : log (∑ σ, μ σ * h σ) ≤ 0 := Real.log_nonpos hZpos.le hZ
  have hleft : ∑ σ, ν σ * log (h σ) =
      (1 / C) * ∑ i, relEntropy (rowMarginal ν i) (rowMarginal μ i) := by
    have hterm : ∀ σ, ν σ * log (h σ) = (1 / C) * ∑ i, ν σ * log (X i (σ i)) := by
      intro σ
      rcases (hν.1 σ).eq_or_lt with h0 | hσ
      · rw [← h0]
        simp
      · simp only [hh]
        rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hXpos σ hσ i) _).ne')]
        simp only [Real.log_rpow (hXpos σ hσ _), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl fun σ _ => hterm σ, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_mul_comp_eq_sum_rowMarginal ν i fun j => log (X i j)]
    rfl
  rw [hleft] at hDV
  have h1 : (1 / C) * ∑ i, relEntropy (rowMarginal ν i) (rowMarginal μ i) ≤ relEntropy ν μ := by
    linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC] at h1
  linarith

end

end B0167
