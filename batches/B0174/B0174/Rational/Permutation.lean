module

public import B0174.Rational.Orthonormal
public import Mathlib.Algebra.Group.Action.Defs

@[expose] public section

namespace B0174

open Matrix Finset

noncomputable section

variable {G Ω : Type*} [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω]

def permMat (g : G) : Matrix Ω Ω ℂ := Matrix.of fun x y => if x = g • y then 1 else 0

theorem permMat_mul (g h : G) : permMat (Ω := Ω) (g * h) = permMat g * permMat h := by
  ext x y
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (h • y)]
  simp [mul_smul]

omit [Fintype Ω] in
theorem permMat_one : permMat (Ω := Ω) (1 : G) = 1 := by
  ext x y
  simp [permMat, Matrix.one_apply]

omit [Fintype Ω] in
theorem conjTranspose_permMat (g : G) : (permMat (Ω := Ω) g)ᴴ = permMat g⁻¹ := by
  ext x y
  simp only [permMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  have : (y = g • x) ↔ (x = g⁻¹ • y) := by
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  by_cases h : y = g • x
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (this.mpr h'))]
    simp

theorem permMat_mul_conjTranspose (g : G) : permMat (Ω := Ω) g * (permMat g)ᴴ = 1 := by
  rw [conjTranspose_permMat, ← permMat_mul, mul_inv_cancel, permMat_one]

theorem conjTranspose_mul_permMat (g : G) : (permMat (Ω := Ω) g)ᴴ * permMat g = 1 := by
  rw [conjTranspose_permMat, ← permMat_mul, inv_mul_cancel, permMat_one]

theorem allOnes_mul_permMat (g : G) : allOnes Ω * permMat g = allOnes Ω := by
  ext x y
  simp [allOnes, permMat, Matrix.mul_apply]

theorem permMat_mul_allOnes (g : G) : permMat g * allOnes Ω = allOnes Ω := by
  ext x y
  simp only [allOnes, permMat, Matrix.mul_apply, Matrix.of_apply, mul_one]
  rw [Finset.sum_eq_single (g⁻¹ • x)]
  · simp
  · intro z _ hz
    rw [ite_eq_right]
    rintro rfl
    exact hz (by simp)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem trace_permMat (g : G) :
    (permMat (Ω := Ω) g).trace = ((univ.filter fun x : Ω => g • x = x).card : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, permMat, Matrix.of_apply]
  rw [Finset.sum_boole]
  congr 2
  ext x
  simp [eq_comm]

theorem apply_smul_smul_of_commute (K : Matrix Ω Ω ℂ) (g : G)
    (hK : K * permMat g = permMat g * K) (x y : Ω) : K (g • x) (g • y) = K x y := by
  have h := congrFun (congrFun hK (g • x)) y
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul] at h
  rw [Finset.sum_ite_eq' Finset.univ (g • y), Finset.sum_eq_single x] at h
  · simpa using h
  · intro z _ hz
    rw [ite_eq_right]
    intro h'
    exact hz (smul_left_cancel g h').symm
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem eq_smul_one_add_smul_allOnes (K : Matrix Ω Ω ℂ) {x₀ y₀ : Ω} (hxy : x₀ ≠ y₀)
    (htrans : ∀ {x y x' y' : Ω}, x ≠ y → x' ≠ y' → ∃ g : G, g • x = x' ∧ g • y = y')
    (hK : ∀ g : G, K * permMat g = permMat g * K) :
    K = (K x₀ x₀ - K x₀ y₀) • 1 + K x₀ y₀ • allOnes Ω := by
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes, Matrix.of_apply,
    smul_eq_mul, mul_one, mul_ite, mul_zero]
  by_cases h : x = y
  · subst h
    rw [ite_eq_left rfl]
    have hy : ∃ y, y ≠ x := by
      by_cases hx : x = x₀
      · exact ⟨y₀, by rw [hx]; exact hxy.symm⟩
      · exact ⟨x₀, Ne.symm hx⟩
    obtain ⟨y, hy⟩ := hy
    obtain ⟨g, hg1, -⟩ := htrans hxy (Ne.symm hy)
    rw [← hg1, apply_smul_smul_of_commute K g (hK g)]
    ring
  · rw [ite_eq_right h]
    obtain ⟨g, hg1, hg2⟩ := htrans hxy h
    rw [← hg1, ← hg2, apply_smul_smul_of_commute K g (hK g)]
    ring

end

end B0174
