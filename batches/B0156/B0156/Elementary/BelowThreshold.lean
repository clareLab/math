module

public import B0156.Elementary.AboveThreshold
public import B0156.Elementary.PairFamily

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

lemma two_level_count {a b ε m s Z : ℝ} (ha : 0 < a) (hb : 0 < b) (hε0 : 0 < ε)
    (hf : (1 + ε) * a ^ 2 < (1 - ε) * b ^ 2)
    (h1 : (1 - ε) * (a * s + b * (m - s)) ≤ a * Z)
    (h2 : b * Z ≤ (1 + ε) * (b * s + a * (m - s))) :
    ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
        ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) * m ≤ s := by
  have hd : 0 < (1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b := by
    nlinarith [mul_pos (mul_pos hε0 ha) hb]
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_left h1 hb.le, mul_le_mul_of_nonneg_left h2 ha.le]

lemma sum_ite_fin {m : ℕ} (P : Fin m → Prop) [DecidablePred P] (x y : ℝ) :
    ∑ k, (if P k then x else y) =
      x * (univ.filter P).card + y * (m - (univ.filter P).card) := by
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) P
  rw [card_univ, Fintype.card_fin] at hc
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have e : ((univ.filter fun k => ¬ P k).card : ℝ) = m - (univ.filter P).card := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast hc
  rw [e]
  ring

lemma expectation_pairVector_eigen (M : TwoQubitMatrix) (χ : Fin (n / 2) → Fin 2 × Fin 2 → ℂ)
    (σ : Fin (n / 2) → ℝ) (hχ : ∀ k, χ k ≠ 0) (hMχ : ∀ k, M *ᵥ χ k = (σ k : ℂ) • χ k)
    (k : Fin (n / 2)) :
    expectation (localTerm M (pairFirst k) (pairSecond k)) (pairVector χ) =
      σ k * expectation 1 (pairVector χ) := by
  have e := expectation_pairVector M χ k
  rw [re_dotProduct_eigen (hMχ k)] at e
  have hp := re_dotProduct_star_self_pos (hχ k)
  exact mul_right_cancel₀ hp.ne' (by rw [e]; ring)

lemma expectation_hamiltonian_pairSet (M : TwoQubitMatrix) (v : Fin n × Fin n → ℝ)
    (χ : Fin (n / 2) → Fin 2 × Fin 2 → ℂ) (σ : Fin (n / 2) → ℝ) (hχ : ∀ k, χ k ≠ 0)
    (hMχ : ∀ k, M *ᵥ χ k = (σ k : ℂ) • χ k) :
    expectation (hamiltonian M (pairSet n) v) (pairVector χ) =
      (∑ k, v (pairFirst k, pairSecond k) * σ k) * expectation 1 (pairVector χ) := by
  rw [expectation_hamiltonian, pairSet, sum_image (fun x _ y _ h => pair_injective h), sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [expectation_pairVector_eigen M χ σ hχ hMχ k]
  ring

theorem positiveDefiniteBelowThreshold : PositiveDefiniteBelowThreshold := by
  intro M a b ε hM hab hε0 hε1 hT n hn
  obtain ⟨ha, -, hb⟩ := eigen_data hM hab
  obtain ⟨-, -, ⟨ea, hea, hMa⟩, ⟨eb, heb, hMb⟩⟩ := hab
  refine ⟨pairSet n, distinctPairs_pairSet, fun w hw => ?_⟩
  rw [supportCard_pairSet_eq]
  set P : Fin (n / 2) → Prop := fun k => w (pairFirst k, pairSecond k) ≠ 0 with hP
  let χ₁ : Fin (n / 2) → Fin 2 × Fin 2 → ℂ := fun k => if P k then ea else eb
  let χ₂ : Fin (n / 2) → Fin 2 × Fin 2 → ℂ := fun k => if P k then eb else ea
  let σ₁ : Fin (n / 2) → ℝ := fun k => if P k then a else b
  let σ₂ : Fin (n / 2) → ℝ := fun k => if P k then b else a
  have h₁ : ∀ k, χ₁ k ≠ 0 := fun k => by
    simp only [χ₁]
    split_ifs
    exacts [hea, heb]
  have h₂ : ∀ k, χ₂ k ≠ 0 := fun k => by
    simp only [χ₂]
    split_ifs
    exacts [heb, hea]
  have hM₁ : ∀ k, M *ᵥ χ₁ k = (σ₁ k : ℂ) • χ₁ k := fun k => by
    simp only [χ₁, σ₁]
    split_ifs
    exacts [hMa, hMb]
  have hM₂ : ∀ k, M *ᵥ χ₂ k = (σ₂ k : ℂ) • χ₂ k := fun k => by
    simp only [χ₂, σ₂]
    split_ifs
    exacts [hMb, hMa]
  have c₁ := expectation_one_pos (pairVector_ne_zero χ₁ h₁)
  have c₂ := expectation_one_pos (pairVector_ne_zero χ₂ h₂)
  have low := expectation_mono hw.2.2.1 (pairVector χ₁)
  have upp := expectation_mono hw.2.2.2 (pairVector χ₂)
  rw [expectation_smul, expectation_hamiltonian_pairSet M _ χ₁ σ₁ h₁ hM₁,
    expectation_hamiltonian_pairSet M _ χ₁ σ₁ h₁ hM₁] at low
  rw [expectation_smul, expectation_hamiltonian_pairSet M _ χ₂ σ₂ h₂ hM₂,
    expectation_hamiltonian_pairSet M _ χ₂ σ₂ h₂ hM₂] at upp
  simp only [Pi.one_apply, one_mul] at low upp
  have low' : (1 - ε) * ∑ k, σ₁ k ≤ ∑ k, w (pairFirst k, pairSecond k) * σ₁ k :=
    le_of_mul_le_mul_right (by linarith [low]) c₁
  have upp' : ∑ k, w (pairFirst k, pairSecond k) * σ₂ k ≤ (1 + ε) * ∑ k, σ₂ k :=
    le_of_mul_le_mul_right (by linarith [upp]) c₂
  have hw₁ : ∑ k, w (pairFirst k, pairSecond k) * σ₁ k =
      a * ∑ k, w (pairFirst k, pairSecond k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [σ₁]
    split_ifs with h
    · ring
    · simp only [hP, not_not] at h
      rw [h]
      ring
  have hw₂ : ∑ k, w (pairFirst k, pairSecond k) * σ₂ k =
      b * ∑ k, w (pairFirst k, pairSecond k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [σ₂]
    split_ifs with h
    · ring
    · simp only [hP, not_not] at h
      rw [h]
      ring
  rw [hw₁, show ∑ k, σ₁ k = _ from sum_ite_fin P a b] at low'
  rw [hw₂, show ∑ k, σ₂ k = _ from sum_ite_fin P b a] at upp'
  exact two_level_count ha hb hε0 hT low' upp'

end B0156
