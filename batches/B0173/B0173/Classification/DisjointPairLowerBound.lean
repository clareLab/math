module

public import B0173.Classification.SparsificationNumber

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

def disjointPairWeight (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1 then 1 else 0

theorem disjointPairWeight_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ disjointPairWeight n i j := by
  unfold disjointPairWeight
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem sum_sum_eq_of_eq_zero {M : Type*} [AddCommMonoid M] (F : Fin n → Fin n → M)
    (i₀ j₀ : Fin n) (h : ∀ i j, ¬ (i = i₀ ∧ j = j₀) → F i j = 0) :
    ∑ i, ∑ j, F i j = F i₀ j₀ := by
  rw [sum_eq_single i₀, sum_eq_single j₀]
  · exact fun j _ hj => h i₀ j fun h' => hj h'.2
  · simp
  · exact fun i _ hi => sum_eq_zero fun j _ => h i j fun h' => hi h'.1
  · simp

theorem dotProduct_mulVec_hamiltonian_kronecker_productVector (P B : Matrix (Fin 2) (Fin 2) ℂ)
    {φ : Fin n → Fin 2 → ℂ} (hφ : ∀ x, star (φ x) ⬝ᵥ φ x = 1) (w : Matrix (Fin n) (Fin n) ℝ) :
    star (productVector φ) ⬝ᵥ (hamiltonian (P ⊗ₖ B) w *ᵥ productVector φ) =
      ∑ i, ∑ j, if i ≠ j then (w i j : ℂ) *
        ((star (φ i) ⬝ᵥ (P *ᵥ φ i)) * (star (φ j) ⬝ᵥ (B *ᵥ φ j))) else 0 := by
  rw [dotProduct_mulVec_hamiltonian]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [dotProduct_mulVec_pairOperator_kronecker P B φ hφ hij]
  · rfl

theorem dotProduct_mulVec_hamiltonian_kronecker_disjointPair {P B : Matrix (Fin 2) (Fin 2) ℂ}
    {p q v : Fin 2 → ℂ} {μ β : ℝ} (hp : star p ⬝ᵥ p = 1) (hq : star q ⬝ᵥ q = 1)
    (hv : star v ⬝ᵥ v = 1) (hPp : star p ⬝ᵥ (P *ᵥ p) = μ) (hPq : star q ⬝ᵥ (P *ᵥ q) = 0)
    (hBv : star v ⬝ᵥ (B *ᵥ v) = β) {i₀ j₀ : Fin n} (hi₀ : (i₀ : ℕ) % 2 = 0)
    (hj₀ : (j₀ : ℕ) = i₀ + 1) {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j : Fin n, i ≠ j → ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1) → w i j = 0) :
    star (productVector fun x => if x = i₀ then p else if x = j₀ then v else q) ⬝ᵥ
      (hamiltonian (P ⊗ₖ B) w *ᵥ
        productVector fun x => if x = i₀ then p else if x = j₀ then v else q) =
      ((w i₀ j₀ * (μ * β) : ℝ) : ℂ) := by
  have hij₀ : i₀ ≠ j₀ := fun h => by
    have := congrArg Fin.val h
    omega
  have hφ : ∀ x, star (if x = i₀ then p else if x = j₀ then v else q) ⬝ᵥ
      (if x = i₀ then p else if x = j₀ then v else q) = 1 := by
    intro x
    split_ifs
    · exact hp
    · exact hv
    · exact hq
  rw [dotProduct_mulVec_hamiltonian_kronecker_productVector P B hφ w]
  rw [sum_sum_eq_of_eq_zero _ i₀ j₀]
  · rw [ite_eq_left hij₀, ite_eq_left rfl, ite_eq_right (Ne.symm hij₀), ite_eq_left rfl, hPp, hBv]
    push_cast
    ring
  · intro i j hne
    by_cases hieq : i = j
    · rw [ite_eq_right (not_not.2 hieq)]
    · have hij : i ≠ j := hieq
      rw [ite_eq_left hij]
      by_cases hpair : (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1
      · have hii : i ≠ i₀ := by
          rintro rfl
          apply hne
          refine ⟨rfl, Fin.ext ?_⟩
          omega
        have hij' : i ≠ j₀ := by
          rintro rfl
          omega
        simp only [ite_eq_right hii, ite_eq_right hij', hPq, zero_mul, mul_zero]
      · rw [hw i j hij hpair]
        simp

theorem pos_of_isSparsifier_disjointPairs {P B : Matrix (Fin 2) (Fin 2) ℂ}
    {p q v : Fin 2 → ℂ} {μ β ε : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hε1 : ε < 1)
    (hp : star p ⬝ᵥ p = 1) (hq : star q ⬝ᵥ q = 1)
    (hv : star v ⬝ᵥ v = 1) (hPp : star p ⬝ᵥ (P *ᵥ p) = μ) (hPq : star q ⬝ᵥ (P *ᵥ q) = 0)
    (hBv : star v ⬝ᵥ (B *ᵥ v) = β) {w' : Matrix (Fin n) (Fin n) ℝ}
    (hw' : IsSparsifier (P ⊗ₖ B) ε (disjointPairWeight n) w') {i₀ j₀ : Fin n}
    (hi₀ : (i₀ : ℕ) % 2 = 0) (hj₀ : (j₀ : ℕ) = i₀ + 1) : 0 < w' i₀ j₀ := by
  have hw : ∀ i j : Fin n, i ≠ j → ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1) →
      disjointPairWeight n i j = 0 := by
    intro i j _ h
    unfold disjointPairWeight
    rw [ite_eq_right h]
  have hw2 : ∀ i j : Fin n, i ≠ j → ¬ ((i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1) → w' i j = 0 :=
    fun i j hij h => hw'.2.1 i j hij (hw i j hij h)
  have h1 := dotProduct_mulVec_hamiltonian_kronecker_disjointPair hp hq hv hPp hPq hBv hi₀ hj₀ hw
  have h2 := dotProduct_mulVec_hamiltonian_kronecker_disjointPair hp hq hv hPp hPq hBv hi₀ hj₀
    hw2
  have h3 := (sparsifier_bounds hw' _ h1 h2).1
  have hv1 : disjointPairWeight n i₀ j₀ = 1 := by
    unfold disjointPairWeight
    rw [ite_eq_left ⟨hi₀, hj₀⟩]
  rw [hv1, one_mul] at h3
  have hμβ : 0 < μ * β := mul_pos hμ hβ
  by_contra h
  push Not at h
  nlinarith

theorem div_two_le_supportCount_of_isSparsifier_disjointPairs {P B : Matrix (Fin 2) (Fin 2) ℂ}
    {p q v : Fin 2 → ℂ} {μ β ε : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hε1 : ε < 1)
    (hp : star p ⬝ᵥ p = 1) (hq : star q ⬝ᵥ q = 1)
    (hv : star v ⬝ᵥ v = 1) (hPp : star p ⬝ᵥ (P *ᵥ p) = μ) (hPq : star q ⬝ᵥ (P *ᵥ q) = 0)
    (hBv : star v ⬝ᵥ (B *ᵥ v) = β) {w' : Matrix (Fin n) (Fin n) ℝ}
    (hw' : IsSparsifier (P ⊗ₖ B) ε (disjointPairWeight n) w') : n / 2 ≤ supportCount w' := by
  have h := card_le_card_of_injOn
    (s := (univ : Finset (Fin (n / 2))))
    (t := univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ w' e.1 e.2 ≠ 0)
    (fun t => ((⟨2 * t, by have := t.isLt; omega⟩ : Fin n),
      (⟨2 * t + 1, by have := t.isLt; omega⟩ : Fin n)))
    ?_ ?_
  · simpa [supportCount] using h
  · intro t _
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun h => ?_, ?_⟩)
    · have := Fin.mk.inj h
      omega
    · exact (pos_of_isSparsifier_disjointPairs hμ hβ hε1 hp hq hv hPp hPq hBv hw'
        (i₀ := ⟨2 * t, by have := t.isLt; omega⟩) (j₀ := ⟨2 * t + 1, by have := t.isLt; omega⟩)
        (by simp) rfl).ne'
  · intro t _ t' _ h
    have := congrArg (fun e : Fin n × Fin n => (e.1 : ℕ)) h
    simp only at this
    exact Fin.ext (by omega)

end

end B0173
