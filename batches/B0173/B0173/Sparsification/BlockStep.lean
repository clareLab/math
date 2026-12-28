module

public import B0173.Matrix.BandLeverage
public import B0173.Qubit.BiasedPairBound

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {v : ℕ}

def supportPairs (x : Matrix (Fin v) (Fin v) ℝ) : Finset (Fin v × Fin v) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ x e.1 e.2 ≠ 0

theorem card_supportPairs (x : Matrix (Fin v) (Fin v) ℝ) :
    (supportPairs x).card = supportCount x := rfl

def pairTerm (s : Fin v → ℝ) (x : Matrix (Fin v) (Fin v) ℝ) (e : supportPairs x) :
    Matrix (Fin v → Fin 2) (Fin v → Fin 2) ℂ :=
  ((x e.1.1 e.1.2 : ℝ) : ℂ) • biasedPairOperator s e.1.1 e.1.2

theorem posSemidef_pairTerm (s : Fin v → ℝ) {x : Matrix (Fin v) (Fin v) ℝ}
    (hx : ∀ i j, 0 ≤ x i j) (e : supportPairs x) : (pairTerm s x e).PosSemidef :=
  (posSemidef_biasedPairOperator s _ _).smul (Complex.zero_le_real.2 (hx _ _))

theorem biasedHamiltonian_eq_sum_pairTerm (s : Fin v → ℝ) (x : Matrix (Fin v) (Fin v) ℝ) :
    biasedHamiltonian s x = ∑ e : supportPairs x, pairTerm s x e := by
  unfold biasedHamiltonian
  rw [← Fintype.sum_prod_type' (fun i j =>
    if i ≠ j then ((x i j : ℝ) : ℂ) • biasedPairOperator s i j else 0)]
  have h : ∀ e : Fin v × Fin v, (if e.1 ≠ e.2 then ((x e.1 e.2 : ℝ) : ℂ) •
      biasedPairOperator s e.1 e.2 else 0) = if e ∈ supportPairs x then
        ((x e.1 e.2 : ℝ) : ℂ) • biasedPairOperator s e.1 e.2 else 0 := by
    intro e
    by_cases h1 : e.1 ≠ e.2
    · by_cases h2 : x e.1 e.2 = 0
      · rw [ite_eq_left h1, h2, Complex.ofReal_zero, zero_smul, ite_self]
      · have hm : e ∈ supportPairs x := mem_filter.2 ⟨mem_univ _, h1, h2⟩
        rw [ite_eq_left h1, ite_eq_left hm]
    · have hm : e ∉ supportPairs x := fun h => h1 (mem_filter.1 h).2.1
      rw [ite_eq_right h1, ite_eq_right hm]
  rw [sum_congr rfl fun e _ => h e, ← sum_filter, filter_mem_eq_inter, univ_inter,
    ← sum_coe_sort]
  rfl

theorem biasedHamiltonian_eq_sum_of_subset (s : Fin v → ℝ) (y : Matrix (Fin v) (Fin v) ℝ)
    (S : Finset (Fin v × Fin v)) (hS : ∀ e ∈ S, e.1 ≠ e.2)
    (hy : ∀ i j, i ≠ j → (i, j) ∉ S → y i j = 0) :
    biasedHamiltonian s y = ∑ e : S, ((y e.1.1 e.1.2 : ℝ) : ℂ) •
      biasedPairOperator s e.1.1 e.1.2 := by
  unfold biasedHamiltonian
  rw [← Fintype.sum_prod_type' (fun i j =>
    if i ≠ j then ((y i j : ℝ) : ℂ) • biasedPairOperator s i j else 0)]
  have h : ∀ e : Fin v × Fin v, (if e.1 ≠ e.2 then ((y e.1 e.2 : ℝ) : ℂ) •
      biasedPairOperator s e.1 e.2 else 0) = if e ∈ S then
        ((y e.1 e.2 : ℝ) : ℂ) • biasedPairOperator s e.1 e.2 else 0 := by
    intro e
    by_cases hm : e ∈ S
    · rw [ite_eq_left (hS e hm), ite_eq_left hm]
    · rw [ite_eq_right hm]
      by_cases h1 : e.1 ≠ e.2
      · rw [ite_eq_left h1, hy e.1 e.2 h1 hm, Complex.ofReal_zero, zero_smul]
      · rw [ite_eq_right h1]
  rw [sum_congr rfl fun e _ => h e, ← sum_filter, filter_mem_eq_inter, univ_inter,
    ← sum_coe_sort]

def roundWeight (x : Matrix (Fin v) (Fin v) ℝ) (σ : supportPairs x → Bool) :
    Matrix (Fin v) (Fin v) ℝ :=
  fun i j => if h : (i, j) ∈ supportPairs x then (if σ ⟨(i, j), h⟩ then 2 * x i j else 0) else 0

theorem roundWeight_apply (x : Matrix (Fin v) (Fin v) ℝ) (σ : supportPairs x → Bool)
    (e : supportPairs x) : roundWeight x σ e.1.1 e.1.2 = if σ e then 2 * x e.1.1 e.1.2 else 0 := by
  unfold roundWeight
  rw [dite_eq_left e.2]

theorem roundWeight_eq_zero_of_notMem (x : Matrix (Fin v) (Fin v) ℝ) (σ : supportPairs x → Bool)
    {i j : Fin v} (h : (i, j) ∉ supportPairs x) : roundWeight x σ i j = 0 := by
  unfold roundWeight
  rw [dite_eq_right h]

theorem biasedHamiltonian_roundWeight (s : Fin v → ℝ) (x : Matrix (Fin v) (Fin v) ℝ)
    (σ : supportPairs x → Bool) :
    biasedHamiltonian s (roundWeight x σ) =
      biasedHamiltonian s x + signedSum (pairTerm s x) σ := by
  have hS : ∀ e ∈ supportPairs x, e.1 ≠ e.2 := fun e he => (mem_filter.1 he).2.1
  rw [biasedHamiltonian_eq_sum_of_subset s _ (supportPairs x) hS fun i j _ h =>
    roundWeight_eq_zero_of_notMem x σ h, biasedHamiltonian_eq_sum_pairTerm, signedSum,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [roundWeight_apply, pairTerm]
  rcases Bool.eq_false_or_eq_true (σ e) with h | h <;> simp [h, signValue, two_mul, add_smul]

theorem supportCount_roundWeight_le (x : Matrix (Fin v) (Fin v) ℝ) (σ : supportPairs x → Bool) :
    supportCount (roundWeight x σ) ≤ (univ.filter fun e => σ e = true).card := by
  rw [← card_supportPairs, ← card_map (Function.Embedding.subtype _)]
  refine card_le_card fun e he => ?_
  obtain ⟨-, -, h2⟩ := mem_filter.1 he
  have hm : e ∈ supportPairs x := by
    by_contra hm
    exact h2 (roundWeight_eq_zero_of_notMem x σ hm)
  refine mem_map.2 ⟨⟨e, hm⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
  by_contra hσ
  apply h2
  have := roundWeight_apply x σ ⟨e, hm⟩
  rw [ite_eq_right hσ] at this
  exact this

end

end B0173
