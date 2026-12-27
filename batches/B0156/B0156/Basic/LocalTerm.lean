module

public import B0156.Statements.Main

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

def insertBits (t : Config n) (i j : Fin n) (x : Fin 2 × Fin 2) : Config n :=
  (if x.1 = 1 then {i} else ∅) ∪ ((if x.2 = 1 then {j} else ∅) ∪ t)

abbrev Complement (i j : Fin n) : Type := {t : Config n // i ∉ t ∧ j ∉ t}

lemma bit_eq_one_iff (U : Config n) (k : Fin n) : bit U k = 1 ↔ k ∈ U := by
  unfold bit
  split_ifs with h <;> simp [h]

lemma mem_insertBits {t : Config n} {i j : Fin n} {x : Fin 2 × Fin 2} {k : Fin n} :
    k ∈ insertBits t i j x ↔ (k = i ∧ x.1 = 1) ∨ (k = j ∧ x.2 = 1) ∨ k ∈ t := by
  unfold insertBits
  split_ifs <;> simp_all
  tauto

lemma fin_two_ite (x : Fin 2) : (if x = 1 then (1 : Fin 2) else 0) = x := by
  fin_cases x <;> rfl

def pairSplit (i j : Fin n) (hij : i ≠ j) : Config n ≃ (Fin 2 × Fin 2) × Complement i j where
  toFun U := ((bit U i, bit U j), ⟨U \ {i, j}, by simp, by simp⟩)
  invFun p := insertBits p.2.1 i j p.1
  left_inv U := by
    ext k
    simp only [mem_insertBits, bit_eq_one_iff, mem_sdiff, mem_insert, mem_singleton]
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all
  right_inv := by
    rintro ⟨⟨x, y⟩, t, hi, hj⟩
    have hx : bit (insertBits t i j (x, y)) i = x := by
      have : i ∈ insertBits t i j (x, y) ↔ x = 1 := by
        simp only [mem_insertBits]
        constructor
        · rintro (h | h | h)
          · exact h.2
          · exact absurd h.1 hij
          · exact absurd h hi
        · intro h
          exact Or.inl ⟨by simp, h⟩
      unfold bit
      simp only [this]
      exact fin_two_ite x
    have hy : bit (insertBits t i j (x, y)) j = y := by
      have : j ∈ insertBits t i j (x, y) ↔ y = 1 := by
        simp only [mem_insertBits]
        constructor
        · rintro (h | h | h)
          · exact absurd h.1.symm hij
          · exact h.2
          · exact absurd h hj
        · intro h
          exact Or.inr (Or.inl ⟨by simp, h⟩)
      unfold bit
      simp only [this]
      exact fin_two_ite y
    refine Prod.ext (Prod.ext hx hy) (Subtype.ext ?_)
    ext k
    simp only [mem_sdiff, mem_insertBits, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, hk⟩
      push Not at hk
      simpa [hk.1, hk.2] using h
    · intro hk
      refine ⟨Or.inr (Or.inr hk), ?_⟩
      rintro (rfl | rfl)
      · exact hi hk
      · exact hj hk

lemma pairSplit_apply {i j : Fin n} (hij : i ≠ j) (U : Config n) :
    pairSplit i j hij U = ((bit U i, bit U j), ⟨U \ {i, j}, by simp, by simp⟩) := rfl

lemma localTerm_apply (M : TwoQubitMatrix) (i j : Fin n) (U V : Config n) :
    localTerm M i j U V =
      if U \ {i, j} = V \ {i, j} then M (bit U i, bit U j) (bit V i, bit V j) else 0 := rfl

lemma localTerm_eq_submatrix (M : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j) :
    localTerm M i j = (M ⊗ₖ (1 : Matrix (Complement i j) (Complement i j) ℂ)).submatrix
      (pairSplit i j hij) (pairSplit i j hij) := by
  ext U V
  rw [submatrix_apply, pairSplit_apply, pairSplit_apply, kronecker_apply, localTerm_apply,
    Matrix.one_apply]
  simp only [Subtype.mk.injEq, mul_ite, mul_one, mul_zero]

lemma localTerm_add (A B : TwoQubitMatrix) (i j : Fin n) :
    localTerm (A + B) i j = localTerm A i j + localTerm B i j := by
  ext U V
  rw [Matrix.add_apply, localTerm_apply, localTerm_apply, localTerm_apply]
  split_ifs <;> simp

lemma localTerm_sub (A B : TwoQubitMatrix) (i j : Fin n) :
    localTerm (A - B) i j = localTerm A i j - localTerm B i j := by
  ext U V
  rw [Matrix.sub_apply, localTerm_apply, localTerm_apply, localTerm_apply]
  split_ifs <;> simp

lemma localTerm_smul (c : ℂ) (A : TwoQubitMatrix) (i j : Fin n) :
    localTerm (c • A) i j = c • localTerm A i j := by
  ext U V
  rw [Matrix.smul_apply, localTerm_apply, localTerm_apply]
  split_ifs <;> simp

lemma localTerm_one {i j : Fin n} (hij : i ≠ j) : localTerm (1 : TwoQubitMatrix) i j = 1 := by
  rw [localTerm_eq_submatrix _ hij, one_kronecker_one, submatrix_one_equiv]

lemma posSemidef_localTerm {M : TwoQubitMatrix} (hM : M.PosSemidef) {i j : Fin n}
    (hij : i ≠ j) : (localTerm M i j).PosSemidef := by
  rw [localTerm_eq_submatrix M hij]
  exact (hM.kronecker PosSemidef.one).submatrix _

lemma localTerm_mono {A B : TwoQubitMatrix} (h : A ≤ B) {i j : Fin n} (hij : i ≠ j) :
    localTerm A i j ≤ localTerm B i j := by
  rw [Matrix.le_iff, ← localTerm_sub]
  exact posSemidef_localTerm (Matrix.le_iff.mp h) hij

noncomputable def expectation (A : Operator n) (ψ : Config n → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (A *ᵥ ψ)).re

lemma expectation_mono {A B : Operator n} (h : A ≤ B) (ψ : Config n → ℂ) :
    expectation A ψ ≤ expectation B ψ := by
  have h0 := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg ψ
  rw [sub_mulVec, dotProduct_sub] at h0
  have h1 := (Complex.le_def.mp h0).1
  simp only [Complex.zero_re, Complex.sub_re] at h1
  unfold expectation
  linarith

lemma expectation_nonneg {A : Operator n} (h : A.PosSemidef) (ψ : Config n → ℂ) :
    0 ≤ expectation A ψ := by
  have h1 := (Complex.le_def.mp (h.dotProduct_mulVec_nonneg ψ)).1
  simpa [expectation] using h1

lemma expectation_add (A B : Operator n) (ψ : Config n → ℂ) :
    expectation (A + B) ψ = expectation A ψ + expectation B ψ := by
  simp [expectation, add_mulVec, dotProduct_add]

lemma expectation_smul (c : ℝ) (A : Operator n) (ψ : Config n → ℂ) :
    expectation ((c : ℂ) • A) ψ = c * expectation A ψ := by
  simp [expectation, Matrix.smul_mulVec, dotProduct_smul]

lemma expectation_zero (ψ : Config n → ℂ) : expectation (0 : Operator n) ψ = 0 := by
  simp [expectation]

lemma expectation_sum {ι : Type*} (s : Finset ι) (A : ι → Operator n) (ψ : Config n → ℂ) :
    expectation (∑ k ∈ s, A k) ψ = ∑ k ∈ s, expectation (A k) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expectation_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, expectation_add, ih]

lemma expectation_hamiltonian (M : TwoQubitMatrix) (H : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℝ) (ψ : Config n → ℂ) :
    expectation (hamiltonian M H w) ψ = ∑ T ∈ H, w T * expectation (localTerm M T.1 T.2) ψ := by
  rw [hamiltonian, expectation_sum]
  exact sum_congr rfl fun T _ => expectation_smul _ _ _

lemma kronecker_one_mulVec (M : TwoQubitMatrix) {R : Type} [Fintype R] [DecidableEq R]
    (χ : Fin 2 × Fin 2 → ℂ) (g : R → ℂ) :
    (M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ (fun p => χ p.1 * g p.2) =
      fun p => (M *ᵥ χ) p.1 * g p.2 := by
  ext ⟨y, s⟩
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single s]
  · rw [kronecker_apply, Matrix.one_apply_eq]
    ring
  · intro t _ hts
    rw [kronecker_apply, Matrix.one_apply_ne (Ne.symm hts)]
    ring
  · intro h
    exact absurd (mem_univ s) h

def productVector {i j : Fin n} (χ : Fin 2 × Fin 2 → ℂ) (g : Config n → ℂ) :
    Config n → ℂ :=
  fun U => χ (bit U i, bit U j) * g (U \ {i, j})

lemma productVector_eq_comp {i j : Fin n} (hij : i ≠ j) (χ : Fin 2 × Fin 2 → ℂ)
    (g : Config n → ℂ) :
    productVector (i := i) (j := j) χ g =
      (fun p : (Fin 2 × Fin 2) × Complement i j => χ p.1 * g p.2.1) ∘ pairSplit i j hij :=
  rfl

lemma localTerm_mulVec_productVector (M : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j)
    (χ : Fin 2 × Fin 2 → ℂ) (g : Config n → ℂ) :
    localTerm M i j *ᵥ productVector (i := i) (j := j) χ g =
      productVector (i := i) (j := j) (M *ᵥ χ) g := by
  rw [localTerm_eq_submatrix M hij, submatrix_mulVec_equiv, productVector_eq_comp hij,
    productVector_eq_comp hij]
  have : ((fun p : (Fin 2 × Fin 2) × Complement i j => χ p.1 * g p.2.1) ∘
      pairSplit i j hij) ∘ (pairSplit i j hij).symm =
      fun p : (Fin 2 × Fin 2) × Complement i j => χ p.1 * g p.2.1 := by
    ext p
    simp
  rw [this, kronecker_one_mulVec M χ (fun t : Complement i j => g t.1)]

lemma dotProduct_productVector {i j : Fin n} (hij : i ≠ j) (χ χ' : Fin 2 × Fin 2 → ℂ)
    (g : Config n → ℂ) :
    star (productVector (i := i) (j := j) χ g) ⬝ᵥ productVector (i := i) (j := j) χ' g =
      (star χ ⬝ᵥ χ') * ∑ t : Complement i j, star (g t.1) * g t.1 := by
  rw [productVector_eq_comp hij, productVector_eq_comp hij]
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  rw [(pairSplit i j hij).sum_comp
    (fun p => star (χ p.1 * g p.2.1) * (χ' p.1 * g p.2.1)), Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => ?_
  rw [star_mul']
  ring

lemma expectation_productVector (M : TwoQubitMatrix) {i j : Fin n} (hij : i ≠ j)
    (χ : Fin 2 × Fin 2 → ℂ) (g : Config n → ℂ) :
    expectation (localTerm M i j) (productVector (i := i) (j := j) χ g) *
        (star χ ⬝ᵥ χ).re =
      (star χ ⬝ᵥ (M *ᵥ χ)).re *
        expectation 1 (productVector (i := i) (j := j) χ g) := by
  have hn : ∀ v : Fin 2 × Fin 2 → ℂ, (star v ⬝ᵥ v).im = 0 := by
    intro v
    rw [dotProduct, Complex.im_sum]
    refine sum_eq_zero fun x _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hs : (∑ t : Complement i j, star (g t.1) * g t.1).im = 0 := by
    rw [Complex.im_sum]
    refine sum_eq_zero fun t _ => ?_
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  unfold expectation
  rw [one_mulVec, localTerm_mulVec_productVector M hij, dotProduct_productVector hij,
    dotProduct_productVector hij]
  simp only [Complex.mul_re, hn χ, hs]
  ring

end B0156
