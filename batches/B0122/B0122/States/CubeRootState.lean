module

public import B0122.States.SchmidtForm
public import B0122.Analysis.CubeRootOverlap

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

section Enumeration

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def singleVector (v : Fin 2 → ℂ) (q : κ) : (κ → Fin 2) → ℂ := fun y => v (y q)

def pairVector (M : Matrix (Fin 2) (Fin 2) ℂ) (q₁ q₂ : κ) : (κ → Fin 2) → ℂ :=
  fun y => M (y q₁) (y q₂)

def tripleVector (T : Fin 2 → Fin 2 → Fin 2 → ℂ) (q₁ q₂ q₃ : κ) : (κ → Fin 2) → ℂ :=
  fun y => T (y q₁) (y q₂) (y q₃)

def singleEquiv {q : κ} (hκ : ∀ i, i = q) : (κ → Fin 2) ≃ Fin 2 where
  toFun c := c q
  invFun x _ := x
  left_inv c := funext fun i => (congrArg c (hκ i)).symm
  right_inv _ := rfl

def tripleEquiv {q₁ q₂ q₃ : κ} (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hκ : ∀ i, i = q₁ ∨ i = q₂ ∨ i = q₃) : (κ → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun c := (c q₁, c q₂, c q₃)
  invFun x i := if i = q₁ then x.1 else if i = q₂ then x.2.1 else x.2.2
  left_inv c := by
    funext i
    rcases hκ i with rfl | rfl | rfl
    · simp
    · simp [Ne.symm h12]
    · simp [Ne.symm h13, Ne.symm h23]
  right_inv x := by simp [Ne.symm h12, Ne.symm h13, Ne.symm h23]

theorem sum_single {β : Type*} [AddCommMonoid β] {q : κ} (hκ : ∀ i, i = q) (F : Fin 2 → β) :
    ∑ y : κ → Fin 2, F (y q) = ∑ x : Fin 2, F x := by
  rw [← (singleEquiv hκ).symm.sum_comp]
  rfl

theorem sum_pair {β : Type*} [AddCommMonoid β] {q₁ q₂ : κ} (hq : q₁ ≠ q₂)
    (hκ : ∀ i, i = q₁ ∨ i = q₂) (F : Fin 2 → Fin 2 → β) :
    ∑ y : κ → Fin 2, F (y q₁) (y q₂) = ∑ x₁ : Fin 2, ∑ x₂ : Fin 2, F x₁ x₂ := by
  rw [← (pairEquiv hq hκ).symm.sum_comp, Fintype.sum_prod_type]
  simp [pairEquiv, Ne.symm hq]

theorem sum_triple {β : Type*} [AddCommMonoid β] {q₁ q₂ q₃ : κ} (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃)
    (h23 : q₂ ≠ q₃) (hκ : ∀ i, i = q₁ ∨ i = q₂ ∨ i = q₃) (F : Fin 2 → Fin 2 → Fin 2 → β) :
    ∑ y : κ → Fin 2, F (y q₁) (y q₂) (y q₃) = ∑ x₁ : Fin 2, ∑ x₂ : Fin 2, ∑ x₃ : Fin 2,
      F x₁ x₂ x₃ := by
  rw [← (tripleEquiv h12 h13 h23 hκ).symm.sum_comp]
  simp [Fintype.sum_prod_type, tripleEquiv, Ne.symm h12, Ne.symm h13, Ne.symm h23]

theorem sum_singleVector_mul_star {q : κ} (hκ : ∀ i, i = q) (v w : Fin 2 → ℂ) :
    ∑ z, singleVector v q z * star (singleVector w q z) = ∑ x : Fin 2, v x * star (w x) :=
  sum_single hκ fun x => v x * star (w x)

theorem sum_star_pairVector_mul {q₁ q₂ : κ} (hq : q₁ ≠ q₂) (hκ : ∀ i, i = q₁ ∨ i = q₂)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ y, star (pairVector M q₁ q₂ y) * pairVector N q₁ q₂ y =
      ∑ x₁ : Fin 2, ∑ x₂ : Fin 2, star (M x₁ x₂) * N x₁ x₂ :=
  sum_pair hq hκ fun x₁ x₂ => star (M x₁ x₂) * N x₁ x₂

theorem sum_pairVector_mul_star {q₁ q₂ : κ} (hq : q₁ ≠ q₂) (hκ : ∀ i, i = q₁ ∨ i = q₂)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ z, pairVector M q₁ q₂ z * star (pairVector N q₁ q₂ z) =
      ∑ x₁ : Fin 2, ∑ x₂ : Fin 2, M x₁ x₂ * star (N x₁ x₂) :=
  sum_pair hq hκ fun x₁ x₂ => M x₁ x₂ * star (N x₁ x₂)

theorem sum_star_tripleVector_mul {q₁ q₂ q₃ : κ} (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃)
    (h23 : q₂ ≠ q₃) (hκ : ∀ i, i = q₁ ∨ i = q₂ ∨ i = q₃) (T U : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    ∑ y, star (tripleVector T q₁ q₂ q₃ y) * tripleVector U q₁ q₂ q₃ y =
      ∑ x₁ : Fin 2, ∑ x₂ : Fin 2, ∑ x₃ : Fin 2, star (T x₁ x₂ x₃) * U x₁ x₂ x₃ :=
  sum_triple h12 h13 h23 hκ fun x₁ x₂ x₃ => star (T x₁ x₂ x₃) * U x₁ x₂ x₃

end Enumeration

section FourQubits

def fourQubitConfiguration (x₀ x₁ x₂ x₃ : Fin 2) : Fin 4 → Fin 2 := ![x₀, x₁, x₂, x₃]

variable {x₀ x₁ x₂ x₃ : Fin 2}

@[simp] theorem fourQubitConfiguration_zero : fourQubitConfiguration x₀ x₁ x₂ x₃ 0 = x₀ := rfl

@[simp] theorem fourQubitConfiguration_one : fourQubitConfiguration x₀ x₁ x₂ x₃ 1 = x₁ := rfl

@[simp] theorem fourQubitConfiguration_two : fourQubitConfiguration x₀ x₁ x₂ x₃ 2 = x₂ := rfl

@[simp] theorem fourQubitConfiguration_three : fourQubitConfiguration x₀ x₁ x₂ x₃ 3 = x₃ := rfl

def fourQubitEquiv : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 where
  toFun c := (c 0, c 1, c 2, c 3)
  invFun x := fourQubitConfiguration x.1 x.2.1 x.2.2.1 x.2.2.2
  left_inv c := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

theorem sum_fourQubit {β : Type*} [AddCommMonoid β] (F : (Fin 4 → Fin 2) → β) :
    ∑ c, F c = ∑ x₀ : Fin 2, ∑ x₁ : Fin 2, ∑ x₂ : Fin 2, ∑ x₃ : Fin 2,
      F (fourQubitConfiguration x₀ x₁ x₂ x₃) := by
  rw [← fourQubitEquiv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

abbrev qubitsZeroOne : Finset (Fin 4) := {0, 1}

abbrev qubitsOneTwo : Finset (Fin 4) := {1, 2}

abbrev qubitsZeroOneThree : Finset (Fin 4) := {0, 1, 3}

theorem cover_qubitsZeroOne (i : {j // j ∈ qubitsZeroOne}) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
  obtain ⟨j, hj⟩ := i
  fin_cases j <;> revert hj <;> decide

theorem cover_not_qubitsZeroOne (i : {j // j ∉ qubitsZeroOne}) :
    i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  obtain ⟨j, hj⟩ := i
  fin_cases j <;> revert hj <;> decide

theorem cover_qubitsOneTwo (i : {j // j ∈ qubitsOneTwo}) :
    i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
  obtain ⟨j, hj⟩ := i
  fin_cases j <;> revert hj <;> decide

theorem cover_not_qubitsOneTwo (i : {j // j ∉ qubitsOneTwo}) :
    i = ⟨0, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  obtain ⟨j, hj⟩ := i
  fin_cases j <;> revert hj <;> decide

theorem cover_qubitsZeroOneThree (i : {j // j ∈ qubitsZeroOneThree}) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  obtain ⟨j, hj⟩ := i
  fin_cases j <;> revert hj <;> decide

theorem cover_not_qubitsZeroOneThree (i : {j // j ∉ qubitsZeroOneThree}) :
    i = ⟨2, by decide⟩ := by
  obtain ⟨j, hj⟩ := i
  fin_cases j <;> revert hj <;> decide

def schmidtLeftZeroOne : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 0], !![0, 0; 0, 1], !![0, 1; 1, 0], !![0, 1; -1, 0]]

noncomputable def schmidtRightZeroOne (ω s : ℂ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 0; 0, s], !![s, 0; 0, 0], !![0, -(s / 2); -(s / 2), 0],
    !![0, (ω - ω ^ 2) * s / 2; -((ω - ω ^ 2) * s / 2), 0]]

def schmidtLeftOneTwo : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, 1; -1, 0], !![1, 0; 0, 0], !![0, 0; 0, 1]]

noncomputable def schmidtRightOneTwo (ω s : ℂ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, -(ω ^ 2 * s / 2); -(ω ^ 2 * s / 2), 0],
    !![0, (1 - ω) * s / 2; -((1 - ω) * s / 2), 0], !![0, 0; 0, ω ^ 2 * s],
    !![ω ^ 2 * s, 0; 0, 0]]

def schmidtLeftZeroOneThree (ω s : ℂ) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
  ![![![![0, 0], ![0, ω * s]], ![![0, ω ^ 2 * s], ![s, 0]]],
    ![![![0, s], ![ω ^ 2 * s, 0]], ![![ω * s, 0], ![0, 0]]]]

noncomputable def schmidtRightZeroOneThree : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, 1]]

noncomputable def schmidtTermZeroOne (ω s : ℂ) (i : Fin 4) : (Fin 4 → Fin 2) → ℂ :=
  splitProduct qubitsZeroOne (pairVector (schmidtLeftZeroOne i) ⟨0, by decide⟩ ⟨1, by decide⟩)
    (pairVector (schmidtRightZeroOne ω s i) ⟨2, by decide⟩ ⟨3, by decide⟩)

noncomputable def schmidtTermOneTwo (ω s : ℂ) (i : Fin 4) : (Fin 4 → Fin 2) → ℂ :=
  splitProduct qubitsOneTwo (pairVector (schmidtLeftOneTwo i) ⟨1, by decide⟩ ⟨2, by decide⟩)
    (pairVector (schmidtRightOneTwo ω s i) ⟨0, by decide⟩ ⟨3, by decide⟩)

noncomputable def schmidtTermZeroOneThree (ω s : ℂ) (i : Fin 2) : (Fin 4 → Fin 2) → ℂ :=
  splitProduct qubitsZeroOneThree
    (tripleVector (schmidtLeftZeroOneThree ω s i) ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩)
    (singleVector (schmidtRightZeroOneThree i) ⟨2, by decide⟩)

theorem schmidtTermZeroOne_apply (ω s : ℂ) (i : Fin 4) (c : Fin 4 → Fin 2) :
    schmidtTermZeroOne ω s i c =
      schmidtLeftZeroOne i (c 0) (c 1) * schmidtRightZeroOne ω s i (c 2) (c 3) :=
  rfl

theorem schmidtTermOneTwo_apply (ω s : ℂ) (i : Fin 4) (c : Fin 4 → Fin 2) :
    schmidtTermOneTwo ω s i c =
      schmidtLeftOneTwo i (c 1) (c 2) * schmidtRightOneTwo ω s i (c 0) (c 3) :=
  rfl

theorem schmidtTermZeroOneThree_apply (ω s : ℂ) (i : Fin 2) (c : Fin 4 → Fin 2) :
    schmidtTermZeroOneThree ω s i c =
      schmidtLeftZeroOneThree ω s i (c 0) (c 1) (c 3) * schmidtRightZeroOneThree i (c 2) :=
  rfl

noncomputable def cubeRootVector (ω s : ℂ) : (Fin 4 → Fin 2) → ℂ := ∑ i, schmidtTermZeroOne ω s i

variable {ω s : ℂ}

theorem cube_root_powers (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 2 = -1 - ω ∧ ω ^ 3 = 1 ∧ ω ^ 4 = ω ∧ ω ^ 5 = -1 - ω ∧ ω ^ 6 = 1 ∧ ω ^ 7 = ω ∧
      ω ^ 8 = -1 - ω := by
  refine ⟨by linear_combination hω, by linear_combination (ω - 1) * hω,
    by linear_combination ω * (ω - 1) * hω, by linear_combination (ω ^ 2 * (ω - 1) + 1) * hω,
    by linear_combination (ω - 1) * (ω ^ 3 + 1) * hω,
    by linear_combination ω * (ω - 1) * (ω ^ 3 + 1) * hω,
    by linear_combination (ω ^ 2 * (ω - 1) * (ω ^ 3 + 1) + 1) * hω⟩

theorem cubeRootVector_eq_oneTwo (hω : ω ^ 2 + ω + 1 = 0) :
    cubeRootVector ω s = ∑ i, schmidtTermOneTwo ω s i := by
  obtain ⟨h2, -⟩ := cube_root_powers hω
  funext c
  simp only [cubeRootVector, Finset.sum_apply, schmidtTermZeroOne_apply,
    schmidtTermOneTwo_apply, Fin.sum_univ_four]
  generalize c 0 = y₀
  generalize c 1 = y₁
  generalize c 2 = y₂
  generalize c 3 = y₃
  fin_cases y₀ <;> fin_cases y₁ <;> fin_cases y₂ <;> fin_cases y₃ <;>
    simp [schmidtLeftZeroOne, schmidtRightZeroOne, schmidtLeftOneTwo, schmidtRightOneTwo,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  all_goals ring_nf
  all_goals simp only [h2]
  all_goals ring_nf

theorem cubeRootVector_eq_zeroOneThree (hω : ω ^ 2 + ω + 1 = 0) :
    cubeRootVector ω s = ∑ i, schmidtTermZeroOneThree ω s i := by
  obtain ⟨h2, -⟩ := cube_root_powers hω
  funext c
  simp only [cubeRootVector, Finset.sum_apply, schmidtTermZeroOne_apply,
    schmidtTermZeroOneThree_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  generalize c 0 = y₀
  generalize c 1 = y₁
  generalize c 2 = y₂
  generalize c 3 = y₃
  fin_cases y₀ <;> fin_cases y₁ <;> fin_cases y₂ <;> fin_cases y₃ <;>
    simp [schmidtLeftZeroOne, schmidtRightZeroOne, schmidtLeftZeroOneThree,
      schmidtRightZeroOneThree, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  all_goals ring_nf
  all_goals simp only [h2]
  all_goals ring_nf

theorem star_ofReal_eq (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r

theorem orthogonal_schmidtLeftZeroOne (i k : Fin 4) (hik : i ≠ k) :
    ∑ y, star (pairVector (schmidtLeftZeroOne i) (⟨0, by decide⟩ : {j // j ∈ qubitsZeroOne})
      ⟨1, by decide⟩ y) * pairVector (schmidtLeftZeroOne k) ⟨0, by decide⟩ ⟨1, by decide⟩ y =
      0 := by
  rw [sum_star_pairVector_mul (by decide) cover_qubitsZeroOne]
  fin_cases i <;> fin_cases k <;> simp_all [schmidtLeftZeroOne, Fin.sum_univ_two]

theorem orthogonal_schmidtRightZeroOne (i k : Fin 4) (hik : i ≠ k) :
    ∑ z, pairVector (schmidtRightZeroOne ω s i) (⟨2, by decide⟩ : {j // j ∉ qubitsZeroOne})
      ⟨3, by decide⟩ z * star (pairVector (schmidtRightZeroOne ω s k) ⟨2, by decide⟩
        ⟨3, by decide⟩ z) = 0 := by
  rw [sum_pairVector_mul_star (by decide) cover_not_qubitsZeroOne]
  fin_cases i <;> fin_cases k <;> simp_all [schmidtRightZeroOne, Fin.sum_univ_two]

theorem orthogonal_schmidtLeftOneTwo (i k : Fin 4) (hik : i ≠ k) :
    ∑ y, star (pairVector (schmidtLeftOneTwo i) (⟨1, by decide⟩ : {j // j ∈ qubitsOneTwo})
      ⟨2, by decide⟩ y) * pairVector (schmidtLeftOneTwo k) ⟨1, by decide⟩ ⟨2, by decide⟩ y =
      0 := by
  rw [sum_star_pairVector_mul (by decide) cover_qubitsOneTwo]
  fin_cases i <;> fin_cases k <;> simp_all [schmidtLeftOneTwo, Fin.sum_univ_two]

theorem orthogonal_schmidtRightOneTwo (i k : Fin 4) (hik : i ≠ k) :
    ∑ z, pairVector (schmidtRightOneTwo ω s i) (⟨0, by decide⟩ : {j // j ∉ qubitsOneTwo})
      ⟨3, by decide⟩ z * star (pairVector (schmidtRightOneTwo ω s k) ⟨0, by decide⟩
        ⟨3, by decide⟩ z) = 0 := by
  rw [sum_pairVector_mul_star (by decide) cover_not_qubitsOneTwo]
  fin_cases i <;> fin_cases k <;> simp_all [schmidtRightOneTwo, Fin.sum_univ_two]

theorem orthogonal_schmidtLeftZeroOneThree (i k : Fin 2) (hik : i ≠ k) :
    ∑ y, star (tripleVector (schmidtLeftZeroOneThree ω s i)
      (⟨0, by decide⟩ : {j // j ∈ qubitsZeroOneThree}) ⟨1, by decide⟩ ⟨3, by decide⟩ y) *
      tripleVector (schmidtLeftZeroOneThree ω s k) ⟨0, by decide⟩ ⟨1, by decide⟩
        ⟨3, by decide⟩ y = 0 := by
  rw [sum_star_tripleVector_mul (by decide) (by decide) (by decide) cover_qubitsZeroOneThree]
  fin_cases i <;> fin_cases k <;> simp_all [schmidtLeftZeroOneThree, Fin.sum_univ_two]

theorem orthogonal_schmidtRightZeroOneThree (i k : Fin 2) (hik : i ≠ k) :
    ∑ z, singleVector (schmidtRightZeroOneThree i)
      (⟨2, by decide⟩ : {j // j ∉ qubitsZeroOneThree}) z *
      star (singleVector (schmidtRightZeroOneThree k) ⟨2, by decide⟩ z) = 0 := by
  rw [sum_singleVector_mul_star cover_not_qubitsZeroOneThree]
  fin_cases i <;> fin_cases k <;> simp_all [schmidtRightZeroOneThree, Fin.sum_univ_two]

section Hypotheses

variable (hω : ω ^ 2 + ω + 1 = 0) (hω' : star ω = ω ^ 2) (hs : s ^ 2 = 1 / 6)
  (hs' : star s = s)

include hω hω' hs hs'

theorem eigenvalue_schmidtZeroOne (j : Fin 4) :
    (∑ z, ‖pairVector (schmidtRightZeroOne ω s j) (⟨2, by decide⟩ : {j // j ∉ qubitsZeroOne})
      ⟨3, by decide⟩ z‖ ^ 2) *
      ∑ y, ‖pairVector (schmidtLeftZeroOne j) (⟨0, by decide⟩ : {j // j ∈ qubitsZeroOne})
        ⟨1, by decide⟩ y‖ ^ 2 = ![1 / 6, 1 / 6, 1 / 6, 1 / 2] j := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := cube_root_powers hω
  have hω'' : (starRingEnd ℂ) ω = ω ^ 2 := hω'
  have hs'' : (starRingEnd ℂ) s = s := hs'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← sum_mul_star_self, ← sum_star_mul_self,
    sum_pairVector_mul_star (by decide) cover_not_qubitsZeroOne,
    sum_star_pairVector_mul (by decide) cover_qubitsZeroOne]
  fin_cases j <;>
    simp [schmidtLeftZeroOne, schmidtRightZeroOne, Fin.sum_univ_two, hω'', hs'',
      map_ofNat, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  all_goals ring_nf
  all_goals simp only [h3, h4, h5, h6, hs]
  ring_nf

theorem eigenvalue_schmidtOneTwo (j : Fin 4) :
    (∑ z, ‖pairVector (schmidtRightOneTwo ω s j) (⟨0, by decide⟩ : {j // j ∉ qubitsOneTwo})
      ⟨3, by decide⟩ z‖ ^ 2) *
      ∑ y, ‖pairVector (schmidtLeftOneTwo j) (⟨1, by decide⟩ : {j // j ∈ qubitsOneTwo})
        ⟨2, by decide⟩ y‖ ^ 2 = ![1 / 6, 1 / 2, 1 / 6, 1 / 6] j := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := cube_root_powers hω
  have hω'' : (starRingEnd ℂ) ω = ω ^ 2 := hω'
  have hs'' : (starRingEnd ℂ) s = s := hs'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← sum_mul_star_self, ← sum_star_mul_self,
    sum_pairVector_mul_star (by decide) cover_not_qubitsOneTwo,
    sum_star_pairVector_mul (by decide) cover_qubitsOneTwo]
  fin_cases j <;>
    simp [schmidtLeftOneTwo, schmidtRightOneTwo, Fin.sum_univ_two, hω'', hs'',
      map_ofNat, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  all_goals ring_nf
  all_goals simp only [h2, h3, h6, hs]
  all_goals ring_nf

theorem eigenvalue_schmidtZeroOneThree (j : Fin 2) :
    (∑ z, ‖singleVector (schmidtRightZeroOneThree j)
      (⟨2, by decide⟩ : {j // j ∉ qubitsZeroOneThree}) z‖ ^ 2) *
      ∑ y, ‖tripleVector (schmidtLeftZeroOneThree ω s j)
        (⟨0, by decide⟩ : {j // j ∈ qubitsZeroOneThree}) ⟨1, by decide⟩ ⟨3, by decide⟩ y‖ ^ 2 =
      1 / 2 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := cube_root_powers hω
  have hω'' : (starRingEnd ℂ) ω = ω ^ 2 := hω'
  have hs'' : (starRingEnd ℂ) s = s := hs'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← sum_mul_star_self, ← sum_star_mul_self,
    sum_singleVector_mul_star cover_not_qubitsZeroOneThree,
    sum_star_tripleVector_mul (by decide) (by decide) (by decide) cover_qubitsZeroOneThree]
  fin_cases j <;>
    simp [schmidtLeftZeroOneThree, schmidtRightZeroOneThree, Fin.sum_univ_two, hω'',
      hs'', -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  all_goals ring_nf
  all_goals simp only [h3, h6, hs]
  all_goals ring_nf

theorem matrixRpow_cubeRootVector_zeroOne (a : ℝ) :
    operatorExtension qubitsZeroOne
        (matrixRpow (qubitState (cubeRootVector ω s) qubitsZeroOne) a) *ᵥ cubeRootVector ω s =
      (((1 / 6 : ℝ) ^ a : ℝ) : ℂ) • cubeRootVector ω s +
        (((1 / 2 : ℝ) ^ a - (1 / 6 : ℝ) ^ a : ℝ) : ℂ) • schmidtTermZeroOne ω s 3 := by
  have heig : ∀ j, operatorExtension qubitsZeroOne
      (qubitState (cubeRootVector ω s) qubitsZeroOne) *ᵥ schmidtTermZeroOne ω s j =
        ((![1 / 6, 1 / 6, 1 / 6, 1 / 2] j : ℝ) : ℂ) • schmidtTermZeroOne ω s j := by
    intro j
    rw [← eigenvalue_schmidtZeroOne hω hω' hs hs' j]
    exact operatorExtension_qubitState_splitProduct qubitsZeroOne _ _
      orthogonal_schmidtLeftZeroOne orthogonal_schmidtRightZeroOne j
  have hpow : ∀ j, operatorExtension qubitsZeroOne
      (matrixRpow (qubitState (cubeRootVector ω s) qubitsZeroOne) a) *ᵥ
        schmidtTermZeroOne ω s j =
        (((![1 / 6, 1 / 6, 1 / 6, 1 / 2] j : ℝ) ^ a : ℝ) : ℂ) • schmidtTermZeroOne ω s j :=
    fun j => operatorExtension_matrixRpow_mulVec _ (isHermitian_qubitState _ _) (heig j) a
  conv_lhs => arg 2; rw [show cubeRootVector ω s = ∑ i, schmidtTermZeroOne ω s i from rfl]
  rw [mulVec_sum, Fin.sum_univ_four, hpow, hpow, hpow, hpow]
  have e0 : (![1 / 6, 1 / 6, 1 / 6, 1 / 2] : Fin 4 → ℝ) 0 = 1 / 6 := rfl
  have e1 : (![1 / 6, 1 / 6, 1 / 6, 1 / 2] : Fin 4 → ℝ) 1 = 1 / 6 := rfl
  have e2 : (![1 / 6, 1 / 6, 1 / 6, 1 / 2] : Fin 4 → ℝ) 2 = 1 / 6 := rfl
  have e3 : (![1 / 6, 1 / 6, 1 / 6, 1 / 2] : Fin 4 → ℝ) 3 = 1 / 2 := rfl
  rw [e0, e1, e2, e3]
  funext c
  simp only [cubeRootVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_four, Complex.ofReal_sub]
  ring

theorem matrixRpow_cubeRootVector_oneTwo (b : ℝ) :
    operatorExtension qubitsOneTwo
        (matrixRpow (qubitState (cubeRootVector ω s) qubitsOneTwo) b) *ᵥ cubeRootVector ω s =
      (((1 / 6 : ℝ) ^ b : ℝ) : ℂ) • cubeRootVector ω s +
        (((1 / 2 : ℝ) ^ b - (1 / 6 : ℝ) ^ b : ℝ) : ℂ) • schmidtTermOneTwo ω s 1 := by
  have hχ := cubeRootVector_eq_oneTwo (s := s) hω
  have heig : ∀ j, operatorExtension qubitsOneTwo
      (qubitState (cubeRootVector ω s) qubitsOneTwo) *ᵥ schmidtTermOneTwo ω s j =
        ((![1 / 6, 1 / 2, 1 / 6, 1 / 6] j : ℝ) : ℂ) • schmidtTermOneTwo ω s j := by
    intro j
    rw [← eigenvalue_schmidtOneTwo hω hω' hs hs' j, hχ]
    exact operatorExtension_qubitState_splitProduct qubitsOneTwo _ _
      orthogonal_schmidtLeftOneTwo orthogonal_schmidtRightOneTwo j
  have hpow : ∀ j, operatorExtension qubitsOneTwo
      (matrixRpow (qubitState (cubeRootVector ω s) qubitsOneTwo) b) *ᵥ
        schmidtTermOneTwo ω s j =
        (((![1 / 6, 1 / 2, 1 / 6, 1 / 6] j : ℝ) ^ b : ℝ) : ℂ) • schmidtTermOneTwo ω s j :=
    fun j => operatorExtension_matrixRpow_mulVec _ (isHermitian_qubitState _ _) (heig j) b
  conv_lhs => arg 2; rw [hχ]
  rw [mulVec_sum, Fin.sum_univ_four, hpow, hpow, hpow, hpow, hχ]
  have e0 : (![1 / 6, 1 / 2, 1 / 6, 1 / 6] : Fin 4 → ℝ) 0 = 1 / 6 := rfl
  have e1 : (![1 / 6, 1 / 2, 1 / 6, 1 / 6] : Fin 4 → ℝ) 1 = 1 / 2 := rfl
  have e2 : (![1 / 6, 1 / 2, 1 / 6, 1 / 6] : Fin 4 → ℝ) 2 = 1 / 6 := rfl
  have e3 : (![1 / 6, 1 / 2, 1 / 6, 1 / 6] : Fin 4 → ℝ) 3 = 1 / 6 := rfl
  rw [e0, e1, e2, e3]
  funext c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    Complex.ofReal_sub]
  ring

theorem matrixRpow_cubeRootVector_zeroOneThree (a : ℝ) :
    operatorExtension qubitsZeroOneThree
        (matrixRpow (qubitState (cubeRootVector ω s) qubitsZeroOneThree) a) *ᵥ
        cubeRootVector ω s =
      (((1 / 2 : ℝ) ^ a : ℝ) : ℂ) • cubeRootVector ω s := by
  have hχ := cubeRootVector_eq_zeroOneThree (s := s) hω
  have heig : ∀ j, operatorExtension qubitsZeroOneThree
      (qubitState (cubeRootVector ω s) qubitsZeroOneThree) *ᵥ schmidtTermZeroOneThree ω s j =
        ((1 / 2 : ℝ) : ℂ) • schmidtTermZeroOneThree ω s j := by
    intro j
    rw [← eigenvalue_schmidtZeroOneThree hω hω' hs hs' j, hχ]
    exact operatorExtension_qubitState_splitProduct qubitsZeroOneThree _ _
      orthogonal_schmidtLeftZeroOneThree orthogonal_schmidtRightZeroOneThree j
  have hpow : ∀ j, operatorExtension qubitsZeroOneThree
      (matrixRpow (qubitState (cubeRootVector ω s) qubitsZeroOneThree) a) *ᵥ
        schmidtTermZeroOneThree ω s j =
        (((1 / 2 : ℝ) ^ a : ℝ) : ℂ) • schmidtTermZeroOneThree ω s j :=
    fun j => operatorExtension_matrixRpow_mulVec _ (isHermitian_qubitState _ _) (heig j) a
  conv_lhs => arg 2; rw [hχ]
  rw [mulVec_sum, Fin.sum_univ_two, hpow, hpow, hχ, Fin.sum_univ_two, smul_add]

theorem star_cubeRootVector_dotProduct :
    star (cubeRootVector ω s) ⬝ᵥ cubeRootVector ω s = 1 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := cube_root_powers hω
  have hω'' : (starRingEnd ℂ) ω = ω ^ 2 := hω'
  have hs'' : (starRingEnd ℂ) s = s := hs'
  simp only [dotProduct, Pi.star_apply]
  rw [sum_fourQubit]
  simp [cubeRootVector, Finset.sum_apply, schmidtTermZeroOne_apply, Fin.sum_univ_four,
    Fin.sum_univ_two, schmidtLeftZeroOne, schmidtRightZeroOne, hω'', hs'',
    map_ofNat, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring_nf
  simp only [h3, h4, h5, h6, hs]
  ring_nf

theorem star_schmidtTermZeroOne_dotProduct_cubeRootVector :
    star (schmidtTermZeroOne ω s 3) ⬝ᵥ cubeRootVector ω s = 1 / 2 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := cube_root_powers hω
  have hω'' : (starRingEnd ℂ) ω = ω ^ 2 := hω'
  have hs'' : (starRingEnd ℂ) s = s := hs'
  simp only [dotProduct, Pi.star_apply]
  rw [sum_fourQubit]
  simp [cubeRootVector, Finset.sum_apply, schmidtTermZeroOne_apply, Fin.sum_univ_four,
    Fin.sum_univ_two, schmidtLeftZeroOne, schmidtRightZeroOne, hω'', hs'',
    map_ofNat, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring_nf
  simp only [h3, h4, h5, h6, hs]
  ring_nf

theorem star_cubeRootVector_dotProduct_schmidtTermOneTwo :
    star (cubeRootVector ω s) ⬝ᵥ schmidtTermOneTwo ω s 1 = 1 / 2 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := cube_root_powers hω
  have hω'' : (starRingEnd ℂ) ω = ω ^ 2 := hω'
  have hs'' : (starRingEnd ℂ) s = s := hs'
  simp only [dotProduct, Pi.star_apply]
  rw [sum_fourQubit]
  simp [cubeRootVector, Finset.sum_apply, schmidtTermZeroOne_apply, schmidtTermOneTwo_apply,
    Fin.sum_univ_four, Fin.sum_univ_two, schmidtLeftZeroOne, schmidtRightZeroOne,
    schmidtLeftOneTwo, schmidtRightOneTwo, hω'', hs'',
    map_ofNat, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring_nf
  simp only [h2, h3, h4, h5, hs]
  ring_nf

theorem star_schmidtTermZeroOne_dotProduct_schmidtTermOneTwo :
    star (schmidtTermZeroOne ω s 3) ⬝ᵥ schmidtTermOneTwo ω s 1 = (1 + ω) / 4 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := cube_root_powers hω
  have hω'' : (starRingEnd ℂ) ω = ω ^ 2 := hω'
  have hs'' : (starRingEnd ℂ) s = s := hs'
  simp only [dotProduct, Pi.star_apply]
  rw [sum_fourQubit]
  simp [schmidtTermZeroOne_apply, schmidtTermOneTwo_apply, Fin.sum_univ_two,
    schmidtLeftZeroOne, schmidtRightZeroOne, schmidtLeftOneTwo, schmidtRightOneTwo,
    hω'', hs'', map_ofNat, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring_nf
  simp only [h2, h3, h4, h5, hs]
  ring_nf

omit hω hω' hs hs' in
theorem one_div_rpow_eq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (1 / x) ^ a = x ^ (-a) := by
  rw [one_div, Real.inv_rpow hx, Real.rpow_neg hx]

theorem replicaOverlap_cubeRootVector (a b : ℝ) :
    replicaOverlap (cubeRootVector ω s) qubitsZeroOne qubitsOneTwo a b =
      ((identityCoeff a * identityCoeff b : ℝ) : ℂ) +
        ω * ((swapCoeff a * swapCoeff b : ℝ) : ℂ) := by
  rw [replicaOverlap_eq_dotProduct, matrixRpow_cubeRootVector_zeroOne hω hω' hs hs',
    matrixRpow_cubeRootVector_oneTwo hω hω' hs hs']
  simp only [star_add, star_smul, star_ofReal_eq, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [star_cubeRootVector_dotProduct hω hω' hs hs',
    star_schmidtTermZeroOne_dotProduct_cubeRootVector hω hω' hs hs',
    star_cubeRootVector_dotProduct_schmidtTermOneTwo hω hω' hs hs',
    star_schmidtTermZeroOne_dotProduct_schmidtTermOneTwo hω hω' hs hs',
    one_div_rpow_eq (by norm_num : (0 : ℝ) ≤ 6) a, one_div_rpow_eq (by norm_num : (0 : ℝ) ≤ 2) a,
    one_div_rpow_eq (by norm_num : (0 : ℝ) ≤ 6) b, one_div_rpow_eq (by norm_num : (0 : ℝ) ≤ 2) b]
  simp only [identityCoeff, swapCoeff, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

theorem replicaOverlap_cubeRootVector_zeroOneThree (a b : ℝ) :
    replicaOverlap (cubeRootVector ω s) qubitsZeroOneThree qubitsOneTwo a b =
      (((1 / 2 : ℝ) ^ a * (((1 / 2 : ℝ) ^ b + (1 / 6 : ℝ) ^ b) / 2) : ℝ) : ℂ) := by
  rw [replicaOverlap_eq_dotProduct, matrixRpow_cubeRootVector_zeroOneThree hω hω' hs hs',
    matrixRpow_cubeRootVector_oneTwo hω hω' hs hs']
  simp only [star_smul, star_ofReal_eq, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [star_cubeRootVector_dotProduct hω hω' hs hs',
    star_cubeRootVector_dotProduct_schmidtTermOneTwo hω hω' hs hs']
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

end Hypotheses

end FourQubits

end B0122
