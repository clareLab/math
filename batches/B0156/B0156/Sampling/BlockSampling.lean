module

public import B0156.Reduction.BipartiteDecomposition
public import B0156.Sampling.SpectralSampling
public import B0156.Spectrum.BlockCount

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

section Eigen

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

lemma eigenvalues_eq_zero_or_le (hA : A.IsHermitian) {g : ℝ}
    (hgap : ∀ y, (∀ x, A *ᵥ x = 0 → star x ⬝ᵥ y = 0) →
      g * ∑ i, Complex.normSq (y i) ≤ (star y ⬝ᵥ (A *ᵥ y)).re) (i : ι) :
    hA.eigenvalues i = 0 ∨ g ≤ hA.eigenvalues i := by
  by_cases h : hA.eigenvalues i = 0
  · exact Or.inl h
  right
  have hc := mulVec_eigenvectorUnitary_column hA i
  have horth : ∀ x, A *ᵥ x = 0 →
      star x ⬝ᵥ (fun j => (hA.eigenvectorUnitary : Matrix ι ι ℂ) j i) = 0 := fun x hx => by
    have hswap : star x ⬝ᵥ (A *ᵥ fun j => (hA.eigenvectorUnitary : Matrix ι ι ℂ) j i) =
        star (A *ᵥ x) ⬝ᵥ (fun j => (hA.eigenvectorUnitary : Matrix ι ι ℂ) j i) := by
      rw [star_mulVec, hA.eq, dotProduct_mulVec]
    rw [hx, star_zero, zero_dotProduct, hc, dotProduct_smul, smul_eq_mul] at hswap
    rcases mul_eq_zero.mp hswap with h' | h'
    · exact absurd (Complex.ofReal_eq_zero.mp h') h
    · exact h'
  have key := hgap _ horth
  rw [sum_normSq_eigenvectorUnitary_column, re_star_dotProduct_mulVec_column, mul_one] at key
  exact key

lemma eigenvalues_le_of_form_le (hA : A.IsHermitian) {M : ℝ}
    (h : ∀ y, (star y ⬝ᵥ (A *ᵥ y)).re ≤ M * ∑ i, Complex.normSq (y i)) (i : ι) :
    hA.eigenvalues i ≤ M := by
  have key := h fun j => (hA.eigenvectorUnitary : Matrix ι ι ℂ) j i
  rwa [sum_normSq_eigenvectorUnitary_column, re_star_dotProduct_mulVec_column, mul_one] at key

lemma conjTranspose_mul_mul_eigenvectorUnitary (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * A * (hA.eigenvectorUnitary : Matrix ι ι ℂ) =
      diagonal fun i => (hA.eigenvalues i : ℂ) := by
  set U := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : star U * U = 1 := (star_mul_unitary hA)
  have hAe := (eq_conj_diagonal hA)
  calc Uᴴ * A * U = star U * (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U) * U := by
        rw [← hAe]
        rfl
    _ = (star U * U) * diagonal (fun i => (hA.eigenvalues i : ℂ)) * (star U * U) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]

end Eigen

variable {v : ℕ}

noncomputable def exchangeTerm (s : Fin v → ℝ) (T : Fin v × Fin v) : Operator v :=
  localTerm (vecMulVec (exchangeVector s T.1 T.2) (star (exchangeVector s T.1 T.2))) T.1 T.2

noncomputable def exchangeSum (s : Fin v → ℝ) (E : Finset (Fin v × Fin v))
    (w : Fin v × Fin v → ℝ) : Operator v :=
  ∑ T ∈ E, (w T : ℂ) • exchangeTerm s T

lemma isHermitian_exchangeTerm (s : Fin v → ℝ) (T : Fin v × Fin v) :
    (exchangeTerm s T).IsHermitian :=
  isHermitian_localTerm (isHermitian_vecMulVec_star _) T.1 T.2

lemma expectation_exchangeTerm (s : Fin v → ℝ) {T : Fin v × Fin v} (hT : T.1 ≠ T.2)
    (ψ : Config v → ℂ) : expectation (exchangeTerm s T) ψ = exchangeEnergy s ψ T.1 T.2 :=
  expectation_localTerm_exchange s hT ψ

lemma isHermitian_exchangeSum (s : Fin v → ℝ) (E : Finset (Fin v × Fin v))
    (w : Fin v × Fin v → ℝ) : (exchangeSum s E w).IsHermitian :=
  isHermitian_finset_sum _ _ fun T _ => isHermitian_ofReal_smul (isHermitian_exchangeTerm s T) _

lemma expectation_exchangeSum (s : Fin v → ℝ) {E : Finset (Fin v × Fin v)}
    (hE : ∀ T ∈ E, T.1 ≠ T.2) (w : Fin v × Fin v → ℝ) (ψ : Config v → ℂ) :
    expectation (exchangeSum s E w) ψ = exchangeForm s E w ψ := by
  unfold exchangeSum exchangeForm
  rw [expectation_sum]
  exact sum_congr rfl fun T hT => by rw [expectation_smul, expectation_exchangeTerm s (hE T hT)]

lemma posSemidef_exchangeSum (s : Fin v → ℝ) {E : Finset (Fin v × Fin v)}
    (hE : ∀ T ∈ E, T.1 ≠ T.2) {w : Fin v × Fin v → ℝ} (hw : ∀ T ∈ E, 0 ≤ w T) :
    (exchangeSum s E w).PosSemidef :=
  posSemidef_of_expectation_nonneg (isHermitian_exchangeSum s E w) fun ψ => by
    rw [expectation_exchangeSum s hE]
    exact sum_nonneg fun T hT => mul_nonneg (hw T hT) (exchangeEnergy_nonneg _ _ _ _)

def symmetricWeight (E : Finset (Fin v × Fin v)) (w : Fin v × Fin v → ℝ) :
    Fin v → Fin v → ℝ :=
  fun x y => (if (x, y) ∈ E then w (x, y) else 0) + (if (y, x) ∈ E then w (y, x) else 0)

lemma isWeight_symmetricWeight {E : Finset (Fin v × Fin v)} (hE : ∀ T ∈ E, T.1 ≠ T.2)
    {w : Fin v × Fin v → ℝ} (hw : ∀ T ∈ E, 0 ≤ w T) : IsWeight (symmetricWeight E w) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · unfold symmetricWeight
    exact add_comm _ _
  · unfold symmetricWeight
    have h1 : 0 ≤ (if (x, y) ∈ E then w (x, y) else 0) := by
      split_ifs with h
      exacts [hw _ h, le_refl 0]
    have h2 : 0 ≤ (if (y, x) ∈ E then w (y, x) else 0) := by
      split_ifs with h
      exacts [hw _ h, le_refl 0]
    exact add_nonneg h1 h2
  · unfold symmetricWeight
    have h : (x, x) ∉ E := fun h => hE _ h rfl
    simp [h]

lemma sum_sum_symmetricWeight_mul (E : Finset (Fin v × Fin v)) (w : Fin v × Fin v → ℝ)
    (g : Fin v → Fin v → ℝ) (hg : ∀ x y, g x y = g y x) :
    ∑ x, ∑ y, symmetricWeight E w x y * g x y = 2 * ∑ T ∈ E, w T * g T.1 T.2 := by
  have h1 : ∑ x, ∑ y, (if (x, y) ∈ E then w (x, y) else 0) * g x y =
      ∑ T ∈ E, w T * g T.1 T.2 := by
    rw [← Fintype.sum_prod_type' (f := fun x y => (if (x, y) ∈ E then w (x, y) else 0) * g x y)]
    simp only [Prod.mk.eta, ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter]
  have h2 : ∑ x, ∑ y, (if (y, x) ∈ E then w (y, x) else 0) * g x y =
      ∑ T ∈ E, w T * g T.1 T.2 := by
    rw [sum_comm]
    refine (sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_).trans h1
    rw [hg x y]
  unfold symmetricWeight
  simp only [add_mul, sum_add_distrib]
  rw [h1, h2]
  ring

lemma energy_symmetricWeight (E : Finset (Fin v × Fin v)) (w : Fin v × Fin v → ℝ)
    (f : Fin v → ℝ) :
    energy (symmetricWeight E w) f = 2 * ∑ T ∈ E, w T * (f T.1 - f T.2) ^ 2 :=
  sum_sum_symmetricWeight_mul E w (fun x y => (f x - f y) ^ 2) fun x y => by ring

lemma sum_sum_symmetricWeight_exchangeEnergy (s : Fin v → ℝ) (E : Finset (Fin v × Fin v))
    (w : Fin v × Fin v → ℝ) (ψ : Config v → ℂ) :
    ∑ x, ∑ y, symmetricWeight E w x y * exchangeEnergy s ψ x y = 2 * exchangeForm s E w ψ :=
  sum_sum_symmetricWeight_mul E w (fun x y => exchangeEnergy s ψ x y)
    fun x y => exchangeEnergy_comm s ψ x y

noncomputable def kernelVector (L : Finset (Fin v)) (α β : ℝ) (k : ℕ) : Config v → ℂ :=
  fun U => if U.card = k then ((1 / (α ^ leftCount L U * β ^ rightCount L U) : ℝ) : ℂ) else 0

lemma exchangeEnergy_kernelVector {L : Finset (Fin v)} {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (k : ℕ) {i j : Fin v} (hi : i ∈ L) (hj : j ∉ L) :
    exchangeEnergy (twoValued L α β) (kernelVector L α β k) i j = 0 := by
  unfold exchangeEnergy
  refine sum_eq_zero fun U _ => ?_
  split_ifs with h
  · obtain ⟨hiU, hjU⟩ := h
    have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα
    have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
    simp only [kernelVector, twoValued, hi, hj, ↓reduceIte, card_insert_of_notMem hiU,
      card_insert_of_notMem hjU, leftCount_insert_of_mem L hi hiU,
      rightCount_insert_of_mem L hi (U := U), leftCount_insert_of_notMem L hj (U := U),
      rightCount_insert_of_notMem L hj hjU]
    split_ifs
    · rw [Complex.normSq_eq_zero, sub_eq_zero]
      push_cast
      field_simp
      ring
    · simp
  · rfl

lemma star_kernelVector_dotProduct (L : Finset (Fin v)) (α β : ℝ) (k : ℕ) (y : Config v → ℂ) :
    star (kernelVector L α β k) ⬝ᵥ y = ∑ U : Config v, (if U.card = k then
      ((1 / (α ^ leftCount L U * β ^ rightCount L U) : ℝ) : ℂ) * y U else 0) := by
  simp only [dotProduct, Pi.star_apply, kernelVector]
  refine sum_congr rfl fun U _ => ?_
  split_ifs
  · rw [Complex.star_def, Complex.conj_ofReal]
  · rw [star_zero, zero_mul]

lemma normSq_sub_le_two_mul (z w : ℂ) :
    Complex.normSq (z - w) ≤ 2 * Complex.normSq z + 2 * Complex.normSq w := by
  have h1 := Complex.normSq_sub z w
  have h2 := Complex.normSq_add z w
  have h3 := Complex.normSq_nonneg (z + w)
  linarith

lemma sum_normSq_insert_le (ψ : Config v → ℂ) (i : Fin v) :
    ∑ U : Config v, (if i ∉ U then Complex.normSq (ψ (insert i U)) else 0) ≤
      ∑ U, Complex.normSq (ψ U) := by
  rw [← sum_filter, sum_insert_eq_sum_erase i (fun Y _ => Complex.normSq (ψ Y))]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Complex.normSq_nonneg _

lemma exchangeEnergy_le_mul_sum (s : Fin v → ℝ) {K : ℝ} (hs : ∀ i, s i ^ 2 ≤ K ^ 2)
    (ψ : Config v → ℂ) (i j : Fin v) :
    exchangeEnergy s ψ i j ≤ 4 * K ^ 2 * ∑ U, Complex.normSq (ψ U) := by
  unfold exchangeEnergy
  have hK0 : 0 ≤ K ^ 2 := sq_nonneg K
  have hpt : ∀ U : Config v, (if i ∉ U ∧ j ∉ U then
      Complex.normSq ((s i : ℂ) * ψ (insert i U) - (s j : ℂ) * ψ (insert j U)) else 0) ≤
      2 * K ^ 2 * ((if i ∉ U then Complex.normSq (ψ (insert i U)) else 0) +
        (if j ∉ U then Complex.normSq (ψ (insert j U)) else 0)) := fun U => by
    have n1 := Complex.normSq_nonneg (ψ (insert i U))
    have n2 := Complex.normSq_nonneg (ψ (insert j U))
    have hA : 0 ≤ (if i ∉ U then Complex.normSq (ψ (insert i U)) else 0) := by
      split_ifs <;> linarith
    have hB : 0 ≤ (if j ∉ U then Complex.normSq (ψ (insert j U)) else 0) := by
      split_ifs <;> linarith
    by_cases h : i ∉ U ∧ j ∉ U
    · rw [ite_eq_left h, ite_eq_left h.1, ite_eq_left h.2]
      refine (normSq_sub_le_two_mul _ _).trans ?_
      rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
      have e1 := hs i
      have e2 := hs j
      nlinarith [mul_le_mul_of_nonneg_right e1 n1, mul_le_mul_of_nonneg_right e2 n2]
    · rw [ite_eq_right h]
      exact mul_nonneg (by positivity) (add_nonneg hA hB)
  calc _ ≤ ∑ U : Config v, 2 * K ^ 2 * ((if i ∉ U then Complex.normSq (ψ (insert i U)) else 0) +
        (if j ∉ U then Complex.normSq (ψ (insert j U)) else 0)) := sum_le_sum fun U _ => hpt U
    _ = 2 * K ^ 2 * (∑ U : Config v, (if i ∉ U then Complex.normSq (ψ (insert i U)) else 0) +
        ∑ U : Config v, (if j ∉ U then Complex.normSq (ψ (insert j U)) else 0)) := by
        rw [← sum_add_distrib, mul_sum]
    _ ≤ 2 * K ^ 2 * (∑ U, Complex.normSq (ψ U) + ∑ U, Complex.normSq (ψ U)) :=
        mul_le_mul_of_nonneg_left (add_le_add (sum_normSq_insert_le ψ i)
          (sum_normSq_insert_le ψ j)) (by positivity)
    _ = _ := by ring

end B0156
