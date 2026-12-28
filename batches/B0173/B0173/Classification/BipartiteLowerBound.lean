module

public import B0173.Classification.SparsificationNumber
public import B0173.Classification.SupportLowerBound
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace B0173

open Finset Matrix
open scoped Kronecker

noncomputable section

variable {n : ℕ}

def firstHalf (n : ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n => (i : ℕ) < n / 2

def secondHalf (n : ℕ) : Finset (Fin n) :=
  univ.filter fun j : Fin n => ¬ (j : ℕ) < n / 2

theorem mem_firstHalf {i : Fin n} : i ∈ firstHalf n ↔ (i : ℕ) < n / 2 := by
  simp [firstHalf]

theorem mem_secondHalf {j : Fin n} : j ∈ secondHalf n ↔ ¬ (j : ℕ) < n / 2 := by
  simp [secondHalf]

theorem card_firstHalf (n : ℕ) : (firstHalf n).card = n / 2 := by
  unfold firstHalf
  rw [Fin.card_filter_val_lt]
  omega

theorem card_secondHalf (n : ℕ) : (secondHalf n).card = n - n / 2 := by
  have h : (firstHalf n).card + (secondHalf n).card = n := by
    unfold firstHalf secondHalf
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  rw [card_firstHalf] at h
  omega

def completeBipartiteWeight (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) < n / 2 ∧ ¬ (j : ℕ) < n / 2 then 1 else 0

theorem completeBipartiteWeight_nonneg (n : ℕ) (i j : Fin n) :
    0 ≤ completeBipartiteWeight n i j := by
  unfold completeBipartiteWeight
  split_ifs <;> norm_num

theorem dotProduct_mulVec_hamiltonian_kronecker_bipartite {P B : Matrix (Fin 2) (Fin 2) ℂ}
    {φ : Fin n → Fin 2 → ℂ} (hφ : ∀ x, star (φ x) ⬝ᵥ φ x = 1) {i₀ : Fin n}
    (hi₀ : (i₀ : ℕ) < n / 2) {μ : ℝ} (hP₀ : star (φ i₀) ⬝ᵥ (P *ᵥ φ i₀) = μ)
    (hP : ∀ x : Fin n, x ≠ i₀ → (x : ℕ) < n / 2 → star (φ x) ⬝ᵥ (P *ᵥ φ x) = 0)
    {b : Fin n → ℝ} (hB : ∀ x : Fin n, ¬ (x : ℕ) < n / 2 → star (φ x) ⬝ᵥ (B *ᵥ φ x) = b x)
    {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j : Fin n, i ≠ j → ¬ ((i : ℕ) < n / 2 ∧ ¬ (j : ℕ) < n / 2) → w i j = 0) :
    star (productVector φ) ⬝ᵥ (hamiltonian (P ⊗ₖ B) w *ᵥ productVector φ) =
      ((∑ j ∈ secondHalf n, w i₀ j * μ * b j : ℝ) : ℂ) := by
  rw [dotProduct_mulVec_hamiltonian]
  have hrow : ∀ i, (∑ j, if i ≠ j then (w i j : ℂ) * (star (productVector φ) ⬝ᵥ
      (pairOperator (P ⊗ₖ B) i j *ᵥ productVector φ)) else 0) =
      if i = i₀ then
        ∑ j : Fin n, (((if ¬ (j : ℕ) < n / 2 then w i₀ j * μ * b j else 0 : ℝ)) : ℂ) else 0 := by
    intro i
    split_ifs with hi
    · rw [hi]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : (j : ℕ) < n / 2
      · rw [ite_eq_right (not_not.2 hj)]
        by_cases hij : i₀ = j
        · rw [ite_eq_right (not_not.2 hij), Complex.ofReal_zero]
        · rw [ite_eq_left hij, hw i₀ j hij (fun h => h.2 hj)]
          simp
      · have hij : i₀ ≠ j := fun h => hj (h ▸ hi₀)
        rw [ite_eq_left hij, ite_eq_left hj,
            dotProduct_mulVec_pairOperator_kronecker P B φ hφ hij, hP₀,
          hB j hj]
        push_cast
        ring
    · refine sum_eq_zero fun j _ => ?_
      by_cases hij : i = j
      · rw [ite_eq_right (not_not.2 hij)]
      · rw [ite_eq_left hij]
        by_cases hiL : (i : ℕ) < n / 2
        · rw [dotProduct_mulVec_pairOperator_kronecker P B φ hφ hij, hP i hi hiL]
          simp
        · rw [hw i j hij (fun h => hiL h.1)]
          simp
  rw [sum_congr rfl fun i _ => hrow i, sum_ite_eq' univ i₀, ite_eq_left (mem_univ _), secondHalf,
    sum_filter, Complex.ofReal_sum]

theorem sum_card_filter_le_supportCount (w : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i ∈ firstHalf n, ((secondHalf n).filter fun j => 0 < w i j).card ≤ supportCount w := by
  have h1 : ∑ i ∈ firstHalf n, ((secondHalf n).filter fun j => 0 < w i j).card =
      ((firstHalf n ×ˢ secondHalf n).filter fun e : Fin n × Fin n => 0 < w e.1 e.2).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [card_filter]
  rw [h1]
  unfold supportCount
  refine card_le_card fun e he => ?_
  rw [mem_filter, mem_product, mem_firstHalf, mem_secondHalf] at he
  obtain ⟨⟨h3, h4⟩, h5⟩ := he
  rw [mem_filter]
  refine ⟨mem_univ _, fun h => ?_, h5.ne'⟩
  have h2 := congrArg Fin.val h
  omega

theorem le_supportCount_of_isSparsifier_bipartite {P B : Matrix (Fin 2) (Fin 2) ℂ}
    {p q u v : Fin 2 → ℂ} {μ α β ε : ℝ} (hμ : 0 < μ) (hα : 0 ≤ α) (hβ : 0 < β) (hε : 0 ≤ ε)
    (hD : 0 < (1 - ε) * β ^ 2 - (1 + ε) * α ^ 2)
    (hp : star p ⬝ᵥ p = 1) (hq : star q ⬝ᵥ q = 1) (hu : star u ⬝ᵥ u = 1)
    (hv : star v ⬝ᵥ v = 1) (hPp : star p ⬝ᵥ (P *ᵥ p) = μ) (hPq : star q ⬝ᵥ (P *ᵥ q) = 0)
    (hBu : star u ⬝ᵥ (B *ᵥ u) = α) (hBv : star v ⬝ᵥ (B *ᵥ v) = β)
    {w' : Matrix (Fin n) (Fin n) ℝ}
    (hw' : IsSparsifier (P ⊗ₖ B) ε (completeBipartiteWeight n) w') :
    ((1 - ε) * β ^ 2 - (1 + ε) * α ^ 2) /
        ((1 - ε) * β ^ 2 - (1 + ε) * α ^ 2 + 2 * ε * α * β) * ((n ^ 2 / 4 : ℕ) : ℝ) ≤
      supportCount w' ∧
    n / 2 * ⌈((1 - ε) * β ^ 2 - (1 + ε) * α ^ 2) /
      ((1 - ε) * β ^ 2 - (1 + ε) * α ^ 2 + 2 * ε * α * β) * (n - n / 2 : ℕ)⌉₊ ≤
      supportCount w' := by
  set D := (1 - ε) * β ^ 2 - (1 + ε) * α ^ 2 with hDdef
  have hD' : 0 < D + 2 * ε * α * β := by
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε) hα) hβ.le
    linarith
  have hsupp : ∀ i j : Fin n, i ≠ j → ¬ ((i : ℕ) < n / 2 ∧ ¬ (j : ℕ) < n / 2) → w' i j = 0 := by
    intro i j hij h
    refine hw'.2.1 i j hij ?_
    unfold completeBipartiteWeight
    rw [ite_eq_right h]
  have hsupp' : ∀ i j : Fin n, i ≠ j → ¬ ((i : ℕ) < n / 2 ∧ ¬ (j : ℕ) < n / 2) →
      completeBipartiteWeight n i j = 0 := by
    intro i j _ h
    unfold completeBipartiteWeight
    rw [ite_eq_right h]
  have hrow : ∀ i₀ ∈ firstHalf n, D * (secondHalf n).card ≤
      (D + 2 * ε * α * β) * ((secondHalf n).filter fun j => 0 < w' i₀ j).card := by
    intro i₀ hi₀
    have hi₀' : (i₀ : ℕ) < n / 2 := mem_firstHalf.1 hi₀
    have hbounds : ∀ b : Fin n → ℝ, (∀ j, b j = α ∨ b j = β) →
        (1 - ε) * ∑ j ∈ secondHalf n, b j ≤ ∑ j ∈ secondHalf n, w' i₀ j * b j ∧
          ∑ j ∈ secondHalf n, w' i₀ j * b j ≤ (1 + ε) * ∑ j ∈ secondHalf n, b j := by
      intro b hb
      set φ : Fin n → Fin 2 → ℂ := fun x =>
        if x = i₀ then p else if (x : ℕ) < n / 2 then q else if b x = β then v else u with hφ
      have hφu : ∀ x, star (φ x) ⬝ᵥ φ x = 1 := by
        intro x
        simp only [hφ]
        split_ifs
        · exact hp
        · exact hq
        · exact hv
        · exact hu
      have hP₀ : star (φ i₀) ⬝ᵥ (P *ᵥ φ i₀) = μ := by
        simp only [hφ, ite_eq_left rfl]
        exact hPp
      have hP : ∀ x : Fin n, x ≠ i₀ → (x : ℕ) < n / 2 → star (φ x) ⬝ᵥ (P *ᵥ φ x) = 0 := by
        intro x hx hxL
        simp only [hφ, ite_eq_right hx, ite_eq_left hxL]
        exact hPq
      have hB : ∀ x : Fin n, ¬ (x : ℕ) < n / 2 → star (φ x) ⬝ᵥ (B *ᵥ φ x) = b x := by
        intro x hxL
        have hx : x ≠ i₀ := fun h => hxL (h ▸ hi₀')
        simp only [hφ, ite_eq_right hx, ite_eq_right hxL]
        by_cases hbx : b x = β
        · rw [ite_eq_left hbx, hBv, hbx]
        · rw [ite_eq_right hbx, hBu, (hb x).resolve_right hbx]
      have h1 := dotProduct_mulVec_hamiltonian_kronecker_bipartite hφu hi₀' hP₀ hP hB hsupp'
      have h2 := dotProduct_mulVec_hamiltonian_kronecker_bipartite hφu hi₀' hP₀ hP hB hsupp
      obtain ⟨h3, h4⟩ := sparsifier_bounds hw' _ h1 h2
      have e1 : ∑ j ∈ secondHalf n, completeBipartiteWeight n i₀ j * μ * b j =
          μ * ∑ j ∈ secondHalf n, b j := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        unfold completeBipartiteWeight
        rw [ite_eq_left ⟨hi₀', mem_secondHalf.1 hj⟩]
        ring
      have e2 : ∑ j ∈ secondHalf n, w' i₀ j * μ * b j =
          μ * ∑ j ∈ secondHalf n, w' i₀ j * b j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [e1, e2] at h3 h4
      constructor
      · refine le_of_mul_le_mul_left ?_ hμ
        linarith
      · refine le_of_mul_le_mul_left ?_ hμ
        linarith
    exact le_card_filter_pos_of_two_value_bounds (secondHalf n) hα hβ (fun j => w' i₀ j)
      (fun j _ => hw'.1 i₀ j) (fun b hb => (hbounds b hb).1) (fun b hb => (hbounds b hb).2)
  constructor
  case right =>
    rw [← card_secondHalf n, ← card_firstHalf n, ← smul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum ?_) (sum_card_filter_le_supportCount w')
    intro i hi
    rw [Nat.ceil_le, div_mul_eq_mul_div, div_le_iff₀ hD', mul_comm _ (D + 2 * ε * α * β)]
    exact hrow i hi
  have hsum : ((firstHalf n).card : ℝ) * (D * (secondHalf n).card) ≤
      (D + 2 * ε * α * β) * supportCount w' := by
    have h1 : ∑ i ∈ firstHalf n, D * ((secondHalf n).card : ℝ) ≤
        ∑ i ∈ firstHalf n,
          (D + 2 * ε * α * β) * (((secondHalf n).filter fun j => 0 < w' i j).card : ℝ) :=
      sum_le_sum hrow
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at h1
    have h2 : (∑ i ∈ firstHalf n, (((secondHalf n).filter fun j => 0 < w' i j).card : ℝ)) ≤
        supportCount w' := by
      exact_mod_cast sum_card_filter_le_supportCount w'
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hD'.le)
  rw [← mul_sub_half_eq n, div_mul_eq_mul_div, div_le_iff₀ hD', Nat.cast_mul,
    ← card_secondHalf n, ← card_firstHalf n]
  calc D * (((firstHalf n).card : ℝ) * ((secondHalf n).card : ℝ)) =
        ((firstHalf n).card : ℝ) * (D * (secondHalf n).card) := by ring
    _ ≤ (D + 2 * ε * α * β) * supportCount w' := hsum
    _ = supportCount w' * (D + 2 * ε * α * β) := by ring

end

end B0173
