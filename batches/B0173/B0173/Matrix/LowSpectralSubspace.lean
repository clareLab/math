module

public import B0173.Matrix.EigenvalueCount

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m]

def lowSpectralSubspace {B : Matrix m m ℂ} (hB : B.IsHermitian) (r : ℝ) :
    Submodule ℂ (m → ℂ) where
  carrier := {v | ∀ k, r < hB.eigenvalues k → eigenCoefficients hB v k = 0}
  add_mem' := by
    intro v w hv hw k hk
    simp only [eigenCoefficients, mulVec_add, Pi.add_apply] at hv hw ⊢
    rw [hv k hk, hw k hk, add_zero]
  zero_mem' := by
    intro k _
    simp [eigenCoefficients]
  smul_mem' := by
    intro c v hv k hk
    simp only [eigenCoefficients, mulVec_smul, Pi.smul_apply, smul_eq_mul] at hv ⊢
    rw [hv k hk, mul_zero]

theorem mem_lowSpectralSubspace {B : Matrix m m ℂ} (hB : B.IsHermitian) (r : ℝ) (v : m → ℂ) :
    v ∈ lowSpectralSubspace hB r ↔ ∀ k, r < hB.eigenvalues k → eigenCoefficients hB v k = 0 :=
  Iff.rfl

theorem dotProduct_mulVec_le_of_mem_low {B : Matrix m m ℂ} (hB : B.IsHermitian) {r : ℝ}
    {v : m → ℂ} (hv : v ∈ lowSpectralSubspace hB r) :
    (star v ⬝ᵥ (B *ᵥ v)).re ≤ r * (star v ⬝ᵥ v).re := by
  rw [dotProduct_mulVec_eq_sum hB, dotProduct_self_eq_sum hB, Complex.ofReal_re,
    Complex.ofReal_re, mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : r < hB.eigenvalues k
  · rw [hv k hk]
    simp
  · exact mul_le_mul_of_nonneg_right (not_lt.1 hk) (by positivity)

def lowExtension {B : Matrix m m ℂ} (hB : B.IsHermitian) (r : ℝ) :
    ({k // hB.eigenvalues k ≤ r} → ℂ) →ₗ[ℂ] (m → ℂ) where
  toFun c := fun k => if h : hB.eigenvalues k ≤ r then c ⟨k, h⟩ else 0
  map_add' c d := by
    funext k
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a c := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem eigenvalueCount_le_finrank {B : Matrix m m ℂ} (hB : B.IsHermitian) (r : ℝ) :
    eigenvalueCount hB r ≤ Module.finrank ℂ (lowSpectralSubspace hB r) := by
  classical
  set U := (hB.eigenvectorUnitary : Matrix m m ℂ)
  have hU1 : Uᴴ * U = 1 := conjTranspose_mul_unitary _
  set f : ({k // hB.eigenvalues k ≤ r} → ℂ) →ₗ[ℂ] (m → ℂ) :=
    (Matrix.toLin' U).comp (lowExtension hB r) with hf
  have hcoef : ∀ c, eigenCoefficients hB (f c) = lowExtension hB r c := by
    intro c
    simp only [hf, eigenCoefficients, LinearMap.comp_apply, Matrix.toLin'_apply, mulVec_mulVec]
    rw [hU1, one_mulVec]
  have hmem : ∀ c, f c ∈ lowSpectralSubspace hB r := by
    intro c k hk
    rw [hcoef]
    simp only [lowExtension, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dite_eq_right (not_le.2 hk)]
  have hinj : Function.Injective ((f.codRestrict (lowSpectralSubspace hB r) hmem)) := by
    intro c d hcd
    have h1 : f c = f d := congrArg Subtype.val hcd
    have h2 : lowExtension hB r c = lowExtension hB r d := by
      rw [← hcoef, ← hcoef, h1]
    funext k
    have := congrFun h2 k.1
    simp only [lowExtension, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left k.2] at this
    exact this
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at h
  exact h

theorem mulVec_mem_low_of_commute {B T : Matrix m m ℂ} (hB : B.IsHermitian) (hT : T * B = B * T)
    {r : ℝ} {v : m → ℂ} (hv : v ∈ lowSpectralSubspace hB r) :
    T *ᵥ v ∈ lowSpectralSubspace hB r := by
  set U := (hB.eigenvectorUnitary : Matrix m m ℂ)
  have hU1 : Uᴴ * U = 1 := conjTranspose_mul_unitary _
  have hU2 : U * Uᴴ = 1 := unitary_mul_conjTranspose _
  set D : Matrix m m ℂ := diagonal (RCLike.ofReal ∘ hB.eigenvalues) with hD
  have hspec : B = U * D * Uᴴ := eq_diagonal_eigenvalues hB
  set Tt := Uᴴ * T * U with hTt
  have hUD : U * D = B * U := by
    rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, hU1, Matrix.mul_one]
  have hDU : D * Uᴴ = Uᴴ * B := by
    rw [hspec]
    simp only [← Matrix.mul_assoc]
    rw [hU1, Matrix.one_mul]
  have hcomm : Tt * D = D * Tt := by
    calc Tt * D = Uᴴ * T * (U * D) := by rw [hTt]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (T * B) * U := by rw [hUD]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (B * T) * U := by rw [hT]
      _ = (D * Uᴴ) * T * U := by rw [hDU]; simp only [Matrix.mul_assoc]
      _ = D * Tt := by rw [hTt]; simp only [Matrix.mul_assoc]
  have hzero : ∀ k l, hB.eigenvalues k ≠ hB.eigenvalues l → Tt k l = 0 := by
    intro k l hkl
    have := congrFun (congrFun hcomm k) l
    rw [mul_diagonal, diagonal_mul] at this
    change Tt k l * ((hB.eigenvalues l : ℝ) : ℂ) = ((hB.eigenvalues k : ℝ) : ℂ) * Tt k l at this
    have h2 : Tt k l * ((hB.eigenvalues l : ℝ) : ℂ) - ((hB.eigenvalues k : ℝ) : ℂ) * Tt k l = 0 :=
      by linear_combination this
    have h3 : Tt k l * (((hB.eigenvalues l - hB.eigenvalues k : ℝ)) : ℂ) = 0 := by
      push_cast
      linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd (Complex.ofReal_eq_zero.1 h) (sub_ne_zero.2 (Ne.symm hkl))
  have hcoef : eigenCoefficients hB (T *ᵥ v) = Tt *ᵥ eigenCoefficients hB v := by
    simp only [eigenCoefficients, hTt, mulVec_mulVec]
    rw [show Uᴴ * T * U * Uᴴ = Uᴴ * T * (U * Uᴴ) by simp only [Matrix.mul_assoc], hU2,
      Matrix.mul_one]
  intro k hk
  rw [hcoef, mulVec, dotProduct]
  refine sum_eq_zero fun l _ => ?_
  by_cases hl : r < hB.eigenvalues l
  · rw [hv l hl, mul_zero]
  · rw [hzero k l (fun e => hl (e ▸ hk)), zero_mul]

end

end B0173
