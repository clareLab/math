module

public import B0173.Qubit.PairOperator

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped Kronecker

noncomputable section

variable {n : ℕ}

def siteOperator (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun c c' => if ∀ k, k ≠ i → c k = c' k then A (c i) (c' i) else 0

theorem sum_agree_update (c : Fin n → Fin 2) (i : Fin n) (F : (Fin n → Fin 2) → ℂ) :
    ∑ c', (if ∀ k, k ≠ i → c k = c' k then F c' else 0) = ∑ a, F (update c i a) := by
  have h : ∀ c' : Fin n → Fin 2, (if ∀ k, k ≠ i → c k = c' k then F c' else 0) =
      ∑ a, if c' = update c i a then F c' else 0 := by
    intro c'
    by_cases hc : ∀ k, k ≠ i → c k = c' k
    · rw [ite_eq_left hc, Finset.sum_eq_single (c' i)]
      · rw [ite_eq_left]
        funext k
        by_cases hk : k = i
        · rw [hk, update_self]
        · rw [update_of_ne hk, hc k hk]
      · intro a _ ha
        rw [ite_eq_right]
        intro h
        apply ha
        rw [h, update_self]
      · simp
    · rw [ite_eq_right hc]
      symm
      refine Finset.sum_eq_zero fun a _ => ite_eq_right ?_
      rintro rfl
      exact hc fun k hk => (update_of_ne hk a c).symm
  rw [Finset.sum_congr rfl fun c' _ => h c', Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem mulVec_siteOperator_productVector (A : Matrix (Fin 2) (Fin 2) ℂ)
    (φ : Fin n → Fin 2 → ℂ) (i : Fin n) (c : Fin n → Fin 2) :
    (siteOperator A i *ᵥ productVector φ) c =
      (A *ᵥ φ i) (c i) * ∏ x ∈ univ.erase i, φ x (c x) := by
  have h : ∀ c', siteOperator A i c c' * productVector φ c' =
      if ∀ k, k ≠ i → c k = c' k then A (c i) (c' i) * productVector φ c' else 0 := by
    intro c'
    simp only [siteOperator]
    split_ifs <;> simp
  have h2 : ∀ a, ∏ x ∈ univ.erase i, φ x (update c i a x) = ∏ x ∈ univ.erase i, φ x (c x) :=
    fun a => Finset.prod_congr rfl fun x hx => by rw [update_of_ne (ne_of_mem_erase hx)]
  rw [mulVec, dotProduct, Finset.sum_congr rfl fun c' _ => h c',
    sum_agree_update c i (fun c' => A (c i) (c' i) * productVector φ c')]
  simp only [productVector]
  rw [mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), h2 a, update_self]
  ring

theorem mulVec_pairOperator_kronecker_diagonal (P : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ)
    {i j : Fin n} (hij : i ≠ j) (ψ : (Fin n → Fin 2) → ℂ) (c : Fin n → Fin 2) :
    (pairOperator (P ⊗ₖ diagonal d) i j *ᵥ ψ) c = d (c j) * (siteOperator P i *ᵥ ψ) c := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  simp only [pairOperator, siteOperator, kronecker_apply, diagonal_apply]
  by_cases h : ∀ k, k ≠ i → c k = c' k
  · have h1 : ∀ k, k ≠ i → k ≠ j → c k = c' k := fun k hk _ => h k hk
    rw [ite_eq_left h1, ite_eq_left h, ite_eq_left (h j hij.symm)]
    ring
  · by_cases h1 : ∀ k, k ≠ i → k ≠ j → c k = c' k
    · have h2 : c j ≠ c' j := by
        intro h2
        apply h
        intro k hk
        by_cases hkj : k = j
        · rw [hkj]
          exact h2
        · exact h1 k hk hkj
      rw [ite_eq_left h1, ite_eq_right h, ite_eq_right h2]
      ring
    · rw [ite_eq_right h1, ite_eq_right h]
      ring

theorem mulVec_pairOperator_kronecker_diagonal_eq_zero_iff (P : Matrix (Fin 2) (Fin 2) ℂ)
    {d : Fin 2 → ℂ} (hd : ∀ t, d t ≠ 0) {i j : Fin n} (hij : i ≠ j)
    (ψ : (Fin n → Fin 2) → ℂ) :
    pairOperator (P ⊗ₖ diagonal d) i j *ᵥ ψ = 0 ↔ siteOperator P i *ᵥ ψ = 0 := by
  constructor
  · intro h
    funext c
    have h1 := congrFun h c
    rw [mulVec_pairOperator_kronecker_diagonal P d hij, Pi.zero_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hd _)
  · intro h
    funext c
    rw [mulVec_pairOperator_kronecker_diagonal P d hij, h]
    simp

theorem mem_groundSpace_iff (M : TwoQubitMatrix) (E : Finset (Fin n × Fin n))
    (ψ : (Fin n → Fin 2) → ℂ) :
    ψ ∈ groundSpace M E ↔ ∀ e ∈ E, pairOperator M e.1 e.2 *ᵥ ψ = 0 := by
  simp only [groundSpace, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.toLin'_apply]

end

end B0173
