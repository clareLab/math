module

public import B0156.Comparison.TranspositionEnergy

@[expose] public section

namespace B0156

open Matrix Equiv Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

noncomputable def exchangeEnergy (s : Fin n → ℝ) (ψ : Config n → ℂ) (i j : Fin n) : ℝ :=
  ∑ U : Config n, if i ∉ U ∧ j ∉ U then
    Complex.normSq ((s i : ℂ) * ψ (insert i U) - (s j : ℂ) * ψ (insert j U)) else 0

lemma exchangeEnergy_nonneg (s : Fin n → ℝ) (ψ : Config n → ℂ) (i j : Fin n) :
    0 ≤ exchangeEnergy s ψ i j :=
  sum_nonneg fun U _ => by
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_refl 0

lemma exchangeEnergy_comm (s : Fin n → ℝ) (ψ : Config n → ℂ) (i j : Fin n) :
    exchangeEnergy s ψ i j = exchangeEnergy s ψ j i := by
  unfold exchangeEnergy
  refine sum_congr rfl fun U _ => ?_
  have h : (i ∉ U ∧ j ∉ U) ↔ (j ∉ U ∧ i ∉ U) := and_comm
  simp only [h]
  rw [← Complex.normSq_neg, neg_sub]

lemma exchangeEnergy_self (s : Fin n → ℝ) (ψ : Config n → ℂ) (i : Fin n) :
    exchangeEnergy s ψ i i = 0 := by
  unfold exchangeEnergy
  simp

lemma kronecker_one_mulVec_apply (M : TwoQubitMatrix) {R : Type} [Fintype R] [DecidableEq R]
    (φ : (Fin 2 × Fin 2) × R → ℂ) (a : Fin 2 × Fin 2) (t : R) :
    ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ φ) (a, t) = ∑ b, M a b * φ (b, t) := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single t]
  · rw [kronecker_apply, Matrix.one_apply_eq, mul_one]
  · intro t' _ ht
    rw [kronecker_apply, Matrix.one_apply_ne (Ne.symm ht), mul_zero, zero_mul]
  · intro h
    exact absurd (mem_univ t) h

lemma expectation_localTerm_vecMulVec (y : Fin 2 × Fin 2 → ℂ) {i j : Fin n} (hij : i ≠ j)
    (ψ : Config n → ℂ) :
    expectation (localTerm (vecMulVec y (star y)) i j) ψ =
      ∑ t : Complement i j, Complex.normSq (∑ b, star (y b) * ψ (insertBits t.1 i j b)) := by
  unfold expectation
  rw [localTerm_eq_submatrix _ hij, submatrix_mulVec_equiv, dotProduct,
    ← (pairSplit i j hij).symm.sum_comp]
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.star_apply]
  rw [Fintype.sum_prod_type, sum_comm, Complex.re_sum]
  refine sum_congr rfl fun t _ => ?_
  have hz : star (∑ b, star (y b) * ψ ((pairSplit i j hij).symm (b, t))) =
      ∑ a, star (ψ ((pairSplit i j hij).symm (a, t))) * y a := by
    rw [star_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [star_mul', star_star, mul_comm]
  have e : ∑ a, star (ψ ((pairSplit i j hij).symm (a, t))) *
      ((vecMulVec y (star y) ⊗ₖ (1 : Matrix (Complement i j) (Complement i j) ℂ)) *ᵥ
        (ψ ∘ (pairSplit i j hij).symm)) (a, t) =
      star (∑ b, star (y b) * ψ ((pairSplit i j hij).symm (b, t))) *
        ∑ b, star (y b) * ψ ((pairSplit i j hij).symm (b, t)) := by
    rw [hz, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [kronecker_one_mulVec_apply, mul_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [vecMulVec_apply, Pi.star_apply, Function.comp_apply]
    ring
  rw [e, re_star_mul_self]
  rfl

lemma insertBits_one_zero (t : Config n) (i j : Fin n) : insertBits t i j (1, 0) = insert i t := by
  unfold insertBits
  rw [ite_eq_left rfl, ite_eq_right (by decide), empty_union, ← insert_eq]

lemma insertBits_zero_one (t : Config n) (i j : Fin n) : insertBits t i j (0, 1) = insert j t := by
  unfold insertBits
  rw [ite_eq_right (by decide), ite_eq_left rfl, empty_union, ← insert_eq]

lemma expectation_localTerm_exchange (s : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (ψ : Config n → ℂ) :
    expectation (localTerm (vecMulVec (exchangeVector s i j) (star (exchangeVector s i j))) i j)
      ψ = exchangeEnergy s ψ i j := by
  rw [expectation_localTerm_vecMulVec _ hij]
  have e : ∀ t : Complement i j, ∑ b, star (exchangeVector s i j b) * ψ (insertBits t.1 i j b) =
      (s i : ℂ) * ψ (insert i t.1) - (s j : ℂ) * ψ (insert j t.1) := by
    intro t
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      insertBits_one_zero, insertBits_zero_one]
    simp [exchangeVector, Complex.conj_ofReal]
    ring
  simp only [e]
  unfold exchangeEnergy
  rw [← sum_filter, ← sum_subtype_eq_sum_filter, Finset.subtype_univ]

lemma transpositionEnergy_eq_exchangeEnergy (ψ : Config n → ℂ) (i j : Fin n) :
    transpositionEnergy ψ i j = exchangeEnergy (fun _ => 1) ψ i j := by
  by_cases hij : i = j
  · rw [hij, transpositionEnergy_self, exchangeEnergy_self]
  rw [transpositionEnergy, ← localTerm_exchange_eq (s := fun _ => 1) (i := i) (j := j) rfl rfl,
    expectation_localTerm_exchange _ hij]

lemma sum_Ioi_eq_half {f : Fin n → Fin n → ℝ} (hf : ∀ i j, f i j = f j i) (hd : ∀ i, f i i = 0) :
    ∑ i, ∑ j ∈ Ioi i, f i j = (1 / 2) * ∑ i, ∑ j, f i j := by
  have e1 : ∀ i, ∑ j ∈ Ioi i, f i j = ∑ j, if i < j then f i j else 0 := fun i => by
    rw [← sum_filter]
    congr 1
    ext j
    simp
  have e2 : ∀ i, ∑ j, f i j = (∑ j, if i < j then f i j else 0) +
      ∑ j, if j < i then f i j else 0 := fun i => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), add_zero]
    · rw [h, hd, ite_eq_right (lt_irrefl j), add_zero]
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, zero_add]
  have e3 : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs
    · exact hf j i
    · rfl
  simp only [e1, e2, sum_add_distrib, e3]
  ring

lemma expectation_exchangeOperator (s : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (hu : IsWeight u)
    (ψ : Config n → ℂ) :
    expectation (exchangeOperator s u) ψ =
      (1 / 2) * ∑ i, ∑ j, u i j * exchangeEnergy s ψ i j := by
  unfold exchangeOperator
  rw [expectation_sum]
  have e : ∀ i, expectation (∑ j ∈ Ioi i, (u i j : ℂ) •
      localTerm (vecMulVec (exchangeVector s i j) (star (exchangeVector s i j))) i j) ψ =
      ∑ j ∈ Ioi i, u i j * exchangeEnergy s ψ i j := fun i => by
    rw [expectation_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [expectation_smul, expectation_localTerm_exchange s (ne_of_lt (mem_Ioi.mp hj))]
  simp only [e]
  exact sum_Ioi_eq_half (fun i j => by rw [hu.1 i j, exchangeEnergy_comm])
    (fun i => by rw [hu.2.2 i, zero_mul])

end B0156
