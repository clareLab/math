module

public import B0173.Statements.Main
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace B0173

open Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m]

theorem minEigenvalue_eq_sInf {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    minEigenvalue A = sInf (Set.range hA.eigenvalues) := by
  rw [minEigenvalue, hA.spectrum_real_eq_range_eigenvalues]

theorem maxEigenvalue_eq_sSup {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    maxEigenvalue A = sSup (Set.range hA.eigenvalues) := by
  rw [maxEigenvalue, hA.spectrum_real_eq_range_eigenvalues]

theorem minEigenvalue_le {A : Matrix m m ℂ} (hA : A.IsHermitian) (k : m) :
    minEigenvalue A ≤ hA.eigenvalues k := by
  rw [minEigenvalue_eq_sInf hA]
  exact csInf_le (Set.finite_range _).bddBelow ⟨k, rfl⟩

theorem le_maxEigenvalue {A : Matrix m m ℂ} (hA : A.IsHermitian) (k : m) :
    hA.eigenvalues k ≤ maxEigenvalue A := by
  rw [maxEigenvalue_eq_sSup hA]
  exact le_csSup (Set.finite_range _).bddAbove ⟨k, rfl⟩

theorem exists_eigenvalues_eq_minEigenvalue [Nonempty m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) : ∃ k, hA.eigenvalues k = minEigenvalue A := by
  rw [minEigenvalue_eq_sInf hA]
  exact (Set.range_nonempty _).csInf_mem (Set.finite_range _)

theorem exists_eigenvalues_eq_maxEigenvalue [Nonempty m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) : ∃ k, hA.eigenvalues k = maxEigenvalue A := by
  rw [maxEigenvalue_eq_sSup hA]
  exact (Set.range_nonempty _).csSup_mem (Set.finite_range _)

theorem minEigenvalue_le_maxEigenvalue [Nonempty m] {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    minEigenvalue A ≤ maxEigenvalue A := by
  obtain ⟨k, hk⟩ := exists_eigenvalues_eq_minEigenvalue hA
  rw [← hk]
  exact le_maxEigenvalue hA k

theorem minEigenvalue_pos [Nonempty m] {A : Matrix m m ℂ} (hA : A.PosDef) :
    0 < minEigenvalue A := by
  obtain ⟨k, hk⟩ := exists_eigenvalues_eq_minEigenvalue hA.1
  rw [← hk]
  exact hA.eigenvalues_pos k

theorem minEigenvalue_nonneg [Nonempty m] {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    0 ≤ minEigenvalue A := by
  obtain ⟨k, hk⟩ := exists_eigenvalues_eq_minEigenvalue hA.1
  rw [← hk]
  exact hA.eigenvalues_nonneg k

theorem minEigenvalue_eq_zero {A : Matrix m m ℂ} [Nonempty m] (hA : A.PosSemidef)
    (hA' : ¬ A.PosDef) : minEigenvalue A = 0 := by
  rw [hA.1.posDef_iff_eigenvalues_pos] at hA'
  push Not at hA'
  obtain ⟨k, hk⟩ := hA'
  exact le_antisymm ((minEigenvalue_le hA.1 k).trans hk) (minEigenvalue_nonneg hA)

theorem maxEigenvalue_pos [Nonempty m] {A : Matrix m m ℂ} (hA : A.PosSemidef) (h0 : A ≠ 0) :
    0 < maxEigenvalue A := by
  by_contra h
  push Not at h
  apply h0
  rw [← hA.1.eigenvalues_eq_zero_iff]
  funext k
  exact le_antisymm ((le_maxEigenvalue hA.1 k).trans h) (hA.eigenvalues_nonneg k)

theorem eq_diagonal_eigenvalues {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix m m ℂ) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix m m ℂ)ᴴ :=
  hA.spectral_theorem.trans rfl

theorem posSemidef_of_eigenvalues_shift {A : Matrix m m ℂ} (hA : A.IsHermitian) (r : ℝ)
    (f : ℝ → ℝ) (hf : ∀ k, 0 ≤ f (hA.eigenvalues k))
    (hfr : ∀ x, ((f x : ℝ) : ℂ) = (r : ℂ) * (x : ℂ) + (f 0 : ℂ)) :
    ((r : ℂ) • A + (f 0 : ℂ) • (1 : Matrix m m ℂ)).PosSemidef := by
  set U : Matrix m m ℂ := (hA.eigenvectorUnitary : Matrix m m ℂ)
  have hUU : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self _
  have hd : diagonal (fun k => ((f (hA.eigenvalues k) : ℝ) : ℂ)) =
      (r : ℂ) • diagonal (RCLike.ofReal ∘ hA.eigenvalues) + (f 0 : ℂ) • 1 := by
    ext a b
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, diagonal_apply, diagonal_apply,
      Matrix.one_apply]
    split_ifs with hab
    · rw [hfr, smul_eq_mul, smul_eq_mul, mul_one]
      rfl
    · simp
  have e : (r : ℂ) • A + (f 0 : ℂ) • (1 : Matrix m m ℂ) =
      U * diagonal (fun k => ((f (hA.eigenvalues k) : ℝ) : ℂ)) * Uᴴ := by
    rw [hd, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_one, hUU, ← eq_diagonal_eigenvalues hA]
  rw [e]
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [posSemidef_diagonal_iff]
  intro k
  exact Complex.zero_le_real.2 (hf k)

theorem posSemidef_sub_smul_one {A : Matrix m m ℂ} (hA : A.IsHermitian) {r : ℝ}
    (h : ∀ k, r ≤ hA.eigenvalues k) : (A - (r : ℂ) • (1 : Matrix m m ℂ)).PosSemidef := by
  have h1 := posSemidef_of_eigenvalues_shift hA 1 (fun x => x - r) (fun k => sub_nonneg.2 (h k))
    (fun x => by push_cast; ring)
  have e : ((1 : ℝ) : ℂ) • A + (((0 : ℝ) - r : ℝ) : ℂ) • (1 : Matrix m m ℂ) =
      A - (r : ℂ) • (1 : Matrix m m ℂ) := by
    rw [Complex.ofReal_one, one_smul, Complex.ofReal_sub, Complex.ofReal_zero, zero_sub, neg_smul,
      ← sub_eq_add_neg]
  rw [← e]
  exact h1

theorem posSemidef_smul_one_sub {A : Matrix m m ℂ} (hA : A.IsHermitian) {r : ℝ}
    (h : ∀ k, hA.eigenvalues k ≤ r) : ((r : ℂ) • (1 : Matrix m m ℂ) - A).PosSemidef := by
  have h1 := posSemidef_of_eigenvalues_shift hA (-1) (fun x => r - x)
    (fun k => sub_nonneg.2 (h k)) (fun x => by push_cast; ring)
  have e : ((-1 : ℝ) : ℂ) • A + ((r - (0 : ℝ) : ℝ) : ℂ) • (1 : Matrix m m ℂ) =
      (r : ℂ) • (1 : Matrix m m ℂ) - A := by
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_zero, neg_add_eq_sub]
  rw [← e]
  exact h1

theorem posSemidef_sub_minEigenvalue {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (A - (minEigenvalue A : ℂ) • (1 : Matrix m m ℂ)).PosSemidef :=
  posSemidef_sub_smul_one hA (minEigenvalue_le hA)

theorem posSemidef_maxEigenvalue_sub {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ((maxEigenvalue A : ℂ) • (1 : Matrix m m ℂ) - A).PosSemidef :=
  posSemidef_smul_one_sub hA (le_maxEigenvalue hA)

theorem eigenvectorBasis_dotProduct_self {A : Matrix m m ℂ} (hA : A.IsHermitian) (k : m) :
    star (⇑(hA.eigenvectorBasis k) : m → ℂ) ⬝ᵥ (⇑(hA.eigenvectorBasis k) : m → ℂ) = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    hA.eigenvectorBasis.orthonormal.1 k]
  simp

theorem dotProduct_mulVec_eigenvectorBasis {A : Matrix m m ℂ} (hA : A.IsHermitian) (k : m) :
    star (⇑(hA.eigenvectorBasis k) : m → ℂ) ⬝ᵥ (A *ᵥ (⇑(hA.eigenvectorBasis k) : m → ℂ)) =
      ((hA.eigenvalues k : ℝ) : ℂ) := by
  rw [hA.mulVec_eigenvectorBasis k, dotProduct_smul, eigenvectorBasis_dotProduct_self hA k]
  simp [Complex.real_smul]

theorem exists_unit_minEigenvalue [Nonempty m] {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ∃ v : m → ℂ, star v ⬝ᵥ v = 1 ∧ star v ⬝ᵥ (A *ᵥ v) = ((minEigenvalue A : ℝ) : ℂ) := by
  obtain ⟨k, hk⟩ := exists_eigenvalues_eq_minEigenvalue hA
  exact ⟨_, eigenvectorBasis_dotProduct_self hA k, hk ▸ dotProduct_mulVec_eigenvectorBasis hA k⟩

theorem exists_unit_maxEigenvalue [Nonempty m] {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ∃ v : m → ℂ, star v ⬝ᵥ v = 1 ∧ star v ⬝ᵥ (A *ᵥ v) = ((maxEigenvalue A : ℝ) : ℂ) := by
  obtain ⟨k, hk⟩ := exists_eigenvalues_eq_maxEigenvalue hA
  exact ⟨_, eigenvectorBasis_dotProduct_self hA k, hk ▸ dotProduct_mulVec_eigenvectorBasis hA k⟩

theorem threshold_le_iff {α β ε : ℝ} (hα : 0 < α) :
    threshold (β / α) ≤ ε ↔ (1 - ε) * β ^ 2 - (1 + ε) * α ^ 2 ≤ 0 := by
  have hα2 : 0 < α ^ 2 := by positivity
  have h1 : threshold (β / α) = (β ^ 2 - α ^ 2) / (β ^ 2 + α ^ 2) := by
    rw [threshold, div_pow]
    field_simp
  have h2 : 0 < β ^ 2 + α ^ 2 := by positivity
  rw [h1, div_le_iff₀ h2]
  constructor <;> intro h <;> nlinarith

theorem lt_threshold_iff {α β ε : ℝ} (hα : 0 < α) :
    ε < threshold (β / α) ↔ 0 < (1 - ε) * β ^ 2 - (1 + ε) * α ^ 2 := by
  rw [← not_le, threshold_le_iff hα, not_le]

end

end B0173
