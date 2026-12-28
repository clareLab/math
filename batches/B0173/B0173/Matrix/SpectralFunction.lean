module

public import B0173.Matrix.SpectralTrace

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m]

def spectralFunction {A : Matrix m m ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix m m ℂ :=
  (hA.eigenvectorUnitary : Matrix m m ℂ) *
    diagonal (fun k => ((f (hA.eigenvalues k) : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix m m ℂ)ᴴ

theorem spectralFunction_congr {A : Matrix m m ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (h : ∀ k, f (hA.eigenvalues k) = g (hA.eigenvalues k)) :
    spectralFunction hA f = spectralFunction hA g := by
  simp only [spectralFunction, h]

theorem spectralFunction_mul {A : Matrix m m ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    spectralFunction hA f * spectralFunction hA g =
      spectralFunction hA (fun x => f x * g x) := by
  simp only [spectralFunction]
  have hU := conjTranspose_mul_unitary hA.eigenvectorUnitary
  generalize (hA.eigenvectorUnitary : Matrix m m ℂ) = U at hU ⊢
  have e : diagonal (fun k => ((f (hA.eigenvalues k) * g (hA.eigenvalues k) : ℝ) : ℂ)) =
      diagonal (fun k => ((f (hA.eigenvalues k) : ℝ) : ℂ)) *
        diagonal (fun k => ((g (hA.eigenvalues k) : ℝ) : ℂ)) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext k
    rw [Complex.ofReal_mul]
  rw [e]
  simp only [mul_assoc]
  rw [← mul_assoc Uᴴ U, hU, one_mul]

theorem spectralFunction_id {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    spectralFunction hA (fun x => x) = A := by
  conv_rhs => rw [eq_diagonal_eigenvalues hA]
  rfl

theorem spectralFunction_const {A : Matrix m m ℂ} (hA : A.IsHermitian) (r : ℝ) :
    spectralFunction hA (fun _ => r) = (r : ℂ) • 1 := by
  simp only [spectralFunction]
  have hU := unitary_mul_conjTranspose hA.eigenvectorUnitary
  generalize (hA.eigenvectorUnitary : Matrix m m ℂ) = U at hU ⊢
  have e : diagonal (fun _ : m => ((r : ℝ) : ℂ)) = (r : ℂ) • (1 : Matrix m m ℂ) := by
    ext a b
    rw [diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [e, mul_smul_comm, mul_one, smul_mul_assoc, hU]

theorem spectralFunction_one {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    spectralFunction hA (fun _ => 1) = 1 := by
  rw [spectralFunction_const, Complex.ofReal_one, one_smul]

theorem spectralFunction_sub {A : Matrix m m ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    spectralFunction hA f - spectralFunction hA g =
      spectralFunction hA (fun x => f x - g x) := by
  simp only [spectralFunction]
  have e : diagonal (fun k => ((f (hA.eigenvalues k) - g (hA.eigenvalues k) : ℝ) : ℂ)) =
      diagonal (fun k => ((f (hA.eigenvalues k) : ℝ) : ℂ)) -
        diagonal (fun k => ((g (hA.eigenvalues k) : ℝ) : ℂ)) := by
    rw [diagonal_sub]
    congr 1
    funext k
    rw [Complex.ofReal_sub]
  rw [e, mul_sub, sub_mul]

theorem conjTranspose_spectralFunction {A : Matrix m m ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (spectralFunction hA f)ᴴ = spectralFunction hA f := by
  simp only [spectralFunction]
  have e : (star fun k => ((f (hA.eigenvalues k) : ℝ) : ℂ)) =
      fun k => ((f (hA.eigenvalues k) : ℝ) : ℂ) := by
    funext k
    simp
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    e, ← mul_assoc]

theorem posSemidef_spectralFunction {A : Matrix m m ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ k, 0 ≤ f (hA.eigenvalues k)) : (spectralFunction hA f).PosSemidef := by
  simp only [spectralFunction]
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [posSemidef_diagonal_iff]
  intro k
  exact Complex.zero_le_real.2 (hf k)

omit [DecidableEq m] in
theorem posSemidef_conj {X R : Matrix m m ℂ} (hX : X.PosSemidef) (hR : Rᴴ = R) :
    (R * X * R).PosSemidef := by
  have h := hX.mul_mul_conjTranspose_same R
  rwa [hR] at h

theorem le_eigenvalues_of_posSemidef_sub_smul_one {A : Matrix m m ℂ} (hA : A.IsHermitian)
    {r : ℝ} (h : (A - (r : ℂ) • (1 : Matrix m m ℂ)).PosSemidef) (k : m) :
    r ≤ hA.eigenvalues k := by
  have h1 := h.dotProduct_mulVec_nonneg (⇑(hA.eigenvectorBasis k) : m → ℂ)
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    eigenvectorBasis_dotProduct_self, dotProduct_mulVec_eigenvectorBasis, smul_eq_mul, mul_one,
    ← Complex.ofReal_sub, Complex.zero_le_real] at h1
  linarith

def inverseSquareRoot {A : Matrix m m ℂ} (hA : A.IsHermitian) : Matrix m m ℂ :=
  spectralFunction hA fun x => (Real.sqrt x)⁻¹

def squareRoot {A : Matrix m m ℂ} (hA : A.IsHermitian) : Matrix m m ℂ :=
  spectralFunction hA Real.sqrt

theorem conjTranspose_inverseSquareRoot {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (inverseSquareRoot hA)ᴴ = inverseSquareRoot hA :=
  conjTranspose_spectralFunction hA _

theorem conjTranspose_squareRoot {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    (squareRoot hA)ᴴ = squareRoot hA :=
  conjTranspose_spectralFunction hA _

variable {H : Matrix m m ℂ} (hH : H.IsHermitian) {c : ℝ} (hc : 0 < c)
  (hHc : (H - (c : ℂ) • (1 : Matrix m m ℂ)).PosSemidef)
include hc hHc

theorem eigenvalues_pos_of_posSemidef_sub_smul_one (k : m) : 0 < hH.eigenvalues k :=
  hc.trans_le (le_eigenvalues_of_posSemidef_sub_smul_one hH hHc k)

theorem inverseSquareRoot_mul_mul_self :
    inverseSquareRoot hH * H * inverseSquareRoot hH = 1 := by
  calc inverseSquareRoot hH * H * inverseSquareRoot hH =
        spectralFunction hH (fun x => (Real.sqrt x)⁻¹) * spectralFunction hH (fun x => x) *
          spectralFunction hH (fun x => (Real.sqrt x)⁻¹) := by
        rw [spectralFunction_id]
        rfl
    _ = 1 := by
      rw [spectralFunction_mul, spectralFunction_mul]
      refine (spectralFunction_congr hH fun k => ?_).trans (spectralFunction_one hH)
      have hk := eigenvalues_pos_of_posSemidef_sub_smul_one hH hc hHc k
      rw [mul_comm _ (hH.eigenvalues k), mul_assoc, ← mul_inv, Real.mul_self_sqrt hk.le,
        mul_inv_cancel₀ hk.ne']

theorem squareRoot_mul_inverseSquareRoot : squareRoot hH * inverseSquareRoot hH = 1 := by
  rw [squareRoot, inverseSquareRoot, spectralFunction_mul]
  refine (spectralFunction_congr hH fun k => ?_).trans (spectralFunction_one hH)
  have hk := eigenvalues_pos_of_posSemidef_sub_smul_one hH hc hHc k
  exact mul_inv_cancel₀ (Real.sqrt_pos.2 hk).ne'

theorem inverseSquareRoot_mul_squareRoot : inverseSquareRoot hH * squareRoot hH = 1 := by
  rw [squareRoot, inverseSquareRoot, spectralFunction_mul]
  refine (spectralFunction_congr hH fun k => ?_).trans (spectralFunction_one hH)
  have hk := eigenvalues_pos_of_posSemidef_sub_smul_one hH hc hHc k
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 hk).ne'

theorem squareRoot_mul_self : squareRoot hH * squareRoot hH = H := by
  rw [squareRoot, spectralFunction_mul]
  refine (spectralFunction_congr hH fun k => ?_).trans (spectralFunction_id hH)
  exact Real.mul_self_sqrt (eigenvalues_pos_of_posSemidef_sub_smul_one hH hc hHc k).le

theorem posSemidef_inv_smul_one_sub_inverseSquareRoot_sq :
    (((c⁻¹ : ℝ) : ℂ) • (1 : Matrix m m ℂ) -
      inverseSquareRoot hH * inverseSquareRoot hH).PosSemidef := by
  rw [inverseSquareRoot, spectralFunction_mul, ← spectralFunction_const hH, spectralFunction_sub]
  refine posSemidef_spectralFunction hH fun k => ?_
  have hk := le_eigenvalues_of_posSemidef_sub_smul_one hH hHc k
  have hk0 := hc.trans_le hk
  rw [← mul_inv, Real.mul_self_sqrt hk0.le, sub_nonneg]
  exact inv_anti₀ hc hk

end

end B0173
