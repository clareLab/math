module

public import B0173.Qubit.ProductOperator
public import B0173.Comparison.BiasedEnergy

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped ComplexOrder Kronecker

noncomputable section

variable {n : ℕ}

def biasedVector (a b : ℝ) : Fin 2 × Fin 2 → ℂ :=
  fun x => if x = (1, 0) then (a : ℂ) else if x = (0, 1) then -(b : ℂ) else 0

def biasedPairOperator (s : Fin n → ℝ) (i j : Fin n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  pairOperator (vecMulVec (biasedVector (s i) (s j)) (star (biasedVector (s i) (s j)))) i j

theorem posSemidef_biasedPairOperator (s : Fin n → ℝ) (i j : Fin n) :
    (biasedPairOperator s i j).PosSemidef :=
  posSemidef_pairOperator (posSemidef_vecMulVec_self_star _) i j

theorem sum_eq_sum_pairUpdate {i j : Fin n} (hij : i ≠ j) (F : (Fin n → Fin 2) → ℂ) :
    ∑ c, F c = ∑ c, if c i = 1 ∧ c j = 0 then ∑ a, ∑ b, F (pairUpdate c i j a b) else 0 := by
  have h1 : ∀ c : Fin n → Fin 2, (if c i = 1 ∧ c j = 0 then ∑ a, ∑ b, F (pairUpdate c i j a b)
      else 0) = ∑ c', (if c i = 1 ∧ c j = 0 then
        (if ∀ k, k ≠ i → k ≠ j → c k = c' k then F c' else 0) else 0) := by
    intro c
    split_ifs
    · exact (sum_agree_pairUpdate hij c F).symm
    · simp
  have h2 : ∀ c' : Fin n → Fin 2, ∑ c : Fin n → Fin 2, (if c i = 1 ∧ c j = 0 then
      (if ∀ k, k ≠ i → k ≠ j → c k = c' k then F c' else 0) else 0) = F c' := by
    intro c'
    have h3 : ∀ c : Fin n → Fin 2, (if c i = 1 ∧ c j = 0 then
        (if ∀ k, k ≠ i → k ≠ j → c k = c' k then F c' else 0) else 0) =
        if ∀ k, k ≠ i → k ≠ j → c' k = c k then
          (if c i = 1 ∧ c j = 0 then F c' else 0) else 0 := by
      intro c
      by_cases ha : c i = 1 ∧ c j = 0
      · by_cases hb : ∀ k, k ≠ i → k ≠ j → c k = c' k
        · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left (agree_comm.1 hb), ite_eq_left ha]
        · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_right (fun h => hb (agree_comm.1 h))]
      · rw [ite_eq_right ha]
        split_ifs <;> rfl
    rw [sum_congr rfl fun c _ => h3 c,
      sum_agree_pairUpdate hij c' (fun c => if c i = 1 ∧ c j = 0 then F c' else 0)]
    simp only [pairUpdate_apply_left _ hij, pairUpdate_apply_right, Fin.sum_univ_two]
    simp
  rw [sum_congr rfl fun c _ => h1 c, sum_comm]
  exact (sum_congr rfl fun c' _ => h2 c').symm

theorem mulVec_pairOperator_apply (N : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j)
    (ψ : (Fin n → Fin 2) → ℂ) (c : Fin n → Fin 2) :
    (pairOperator N i j *ᵥ ψ) c = ∑ a, ∑ b, N (c i, c j) (a, b) * ψ (pairUpdate c i j a b) := by
  rw [mulVec, dotProduct]
  have h : ∀ c', pairOperator N i j c c' * ψ c' =
      if ∀ k, k ≠ i → k ≠ j → c k = c' k then N (c i, c j) (c' i, c' j) * ψ c' else 0 := by
    intro c'
    simp only [pairOperator]
    split_ifs <;> simp
  rw [sum_congr rfl fun c' _ => h c',
    sum_agree_pairUpdate hij c (fun c' => N (c i, c j) (c' i, c' j) * ψ c')]
  simp only [pairUpdate_apply_left _ hij, pairUpdate_apply_right]

theorem pairUpdate_pairUpdate (c : Fin n → Fin 2) (i j : Fin n) (a b a' b' : Fin 2) :
    pairUpdate (pairUpdate c i j a b) i j a' b' = pairUpdate c i j a' b' := by
  funext k
  simp only [pairUpdate]
  by_cases hkj : k = j
  · subst hkj
    simp only [update_self]
  · rw [update_of_ne hkj, update_of_ne hkj]
    by_cases hki : k = i
    · subst hki
      simp only [update_self]
    · rw [update_of_ne hki, update_of_ne hki, update_of_ne hkj, update_of_ne hki]

theorem dotProduct_mulVec_pairOperator_rankOne (χ : Fin 2 × Fin 2 → ℂ) {i j : Fin n}
    (hij : i ≠ j) (ψ : (Fin n → Fin 2) → ℂ) :
    star ψ ⬝ᵥ (pairOperator (vecMulVec χ (star χ)) i j *ᵥ ψ) =
      ∑ c, if c i = 1 ∧ c j = 0 then
        ((‖∑ a, ∑ b, star (χ (a, b)) * ψ (pairUpdate c i j a b)‖ ^ 2 : ℝ) : ℂ) else 0 := by
  set T : (Fin n → Fin 2) → ℂ := fun c => ∑ a, ∑ b, star (χ (a, b)) * ψ (pairUpdate c i j a b)
    with hT
  have hmul : ∀ c, (pairOperator (vecMulVec χ (star χ)) i j *ᵥ ψ) c = χ (c i, c j) * T c := by
    intro c
    rw [mulVec_pairOperator_apply _ hij, hT, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [vecMulVec_apply, Pi.star_apply]
    ring
  have hinv : ∀ c a b, T (pairUpdate c i j a b) = T c := by
    intro c a b
    simp only [hT, pairUpdate_pairUpdate]
  rw [dotProduct, sum_eq_sum_pairUpdate hij]
  refine sum_congr rfl fun c _ => ?_
  split_ifs
  · have h1 : ∑ a, ∑ b, star ψ (pairUpdate c i j a b) *
        (pairOperator (vecMulVec χ (star χ)) i j *ᵥ ψ) (pairUpdate c i j a b) =
        star (T c) * T c := by
      simp only [hmul, hinv, pairUpdate_apply_left _ hij, pairUpdate_apply_right]
      rw [hT]
      simp only [star_sum, star_mul', star_star, sum_mul]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [Pi.star_apply]
      ring
    rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rfl
  · rfl

theorem pairUpdate_one_zero {c : Fin n → Fin 2} {i j : Fin n} (h : c i = 1 ∧ c j = 0) :
    pairUpdate c i j 1 0 = c := by
  by_cases hij : i = j
  · subst hij
    rw [h.1] at h
    exact absurd h.2 (by decide)
  · exact ((eq_pairUpdate_iff hij 1 0).2 ⟨h, fun _ _ _ => rfl⟩).symm

theorem pairUpdate_zero_one {c : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j)
    (h : c i = 1 ∧ c j = 0) : pairUpdate c i j 0 1 = c ∘ Equiv.swap i j := by
  funext k
  by_cases hki : k = i
  · subst hki
    rw [pairUpdate_apply_left _ hij, Function.comp_apply, Equiv.swap_apply_left, h.2]
  · by_cases hkj : k = j
    · subst hkj
      rw [pairUpdate_apply_right, Function.comp_apply, Equiv.swap_apply_right, h.1]
    · rw [pairUpdate_apply_of_ne c hki hkj, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem dotProduct_mulVec_biasedPairOperator (s : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (ψ : (Fin n → Fin 2) → ℂ) :
    star ψ ⬝ᵥ (biasedPairOperator s i j *ᵥ ψ) = (biasedEnergy s ψ i j : ℂ) := by
  rw [biasedPairOperator, dotProduct_mulVec_pairOperator_rankOne _ hij, biasedEnergy,
    Complex.ofReal_sum]
  refine sum_congr rfl fun c _ => ?_
  split_ifs with h
  · congr 2
    simp only [Fin.sum_univ_two, biasedVector]
    simp only [Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false,
      false_and, ite_false, ite_true, star_zero, zero_mul, add_zero, zero_add, star_neg,
      Complex.star_def, Complex.conj_ofReal, neg_mul]
    rw [pairUpdate_one_zero h, pairUpdate_zero_one hij h]
    ring_nf
  · simp

def biasedHamiltonian (s : Fin n → ℝ) (w : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ∑ i, ∑ j, if i ≠ j then ((w i j : ℝ) : ℂ) • biasedPairOperator s i j else 0

theorem posSemidef_biasedHamiltonian (s : Fin n → ℝ) {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : ∀ i j, 0 ≤ w i j) : (biasedHamiltonian s w).PosSemidef := by
  unfold biasedHamiltonian
  refine posSemidef_sum _ fun i _ => posSemidef_sum _ fun j _ => ?_
  split_ifs
  · exact (posSemidef_biasedPairOperator s i j).smul (Complex.zero_le_real.2 (hw i j))
  · exact PosSemidef.zero

theorem dotProduct_mulVec_biasedHamiltonian (s : Fin n → ℝ) (w : Matrix (Fin n) (Fin n) ℝ)
    (ψ : (Fin n → Fin 2) → ℂ) :
    star ψ ⬝ᵥ (biasedHamiltonian s w *ᵥ ψ) =
      ((∑ i, ∑ j, w i j * biasedEnergy s ψ i j : ℝ) : ℂ) := by
  unfold biasedHamiltonian
  rw [sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_biasedPairOperator s h,
      Complex.ofReal_mul]
  · rw [zero_mulVec, dotProduct_zero, not_not.1 h, biasedEnergy_self, mul_zero,
      Complex.ofReal_zero]

end

end B0173
