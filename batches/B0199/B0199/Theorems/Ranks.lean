module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open TensorProduct

variable {M : Type} [AddCommGroup M]

theorem exists_nsmul_eq_zero_of_tmul (x : M) (h : (1 : ℚ) ⊗ₜ[ℤ] x = 0) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  have hloc : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).mpr
      (TensorProduct.isBaseChange ℤ M ℚ)
  obtain ⟨⟨r, hr⟩, hrx⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ M 1)).mp h
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  refine ⟨r.natAbs, Int.natAbs_pos.mpr hr0, ?_⟩
  have hrx' : r • x = 0 := hrx
  rcases Int.natAbs_eq r with h1 | h1
  · rw [h1] at hrx'
    exact_mod_cast hrx'
  · rw [h1, neg_smul, neg_eq_zero] at hrx'
    exact_mod_cast hrx'

theorem tmul_nsmul_eq (d e : ℕ) (hd : 0 < d) (he : 0 < e) (a : M) :
    (((d * e : ℕ) : ℚ)⁻¹) ⊗ₜ[ℤ] (e • a) = ((d : ℚ)⁻¹) ⊗ₜ[ℤ] a := by
  rw [← Nat.cast_smul_eq_nsmul ℤ, ← smul_tmul, zsmul_eq_mul]
  congr 1
  push_cast
  field_simp

theorem exists_tmul_eq (t : ℚ ⊗[ℤ] M) : ∃ d : ℕ, 0 < d ∧ ∃ a : M, t = ((d : ℚ)⁻¹) ⊗ₜ a := by
  induction t using TensorProduct.inductionOn with
  | tmul q a =>
    refine ⟨q.den, q.den_pos, q.num • a, ?_⟩
    rw [← smul_tmul]
    congr 1
    rw [zsmul_eq_mul, ← div_eq_mul_inv]
    exact (Rat.num_div_den q).symm
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨d₁, hd₁, a₁, rfl⟩ := h₁
    obtain ⟨d₂, hd₂, a₂, rfl⟩ := h₂
    refine ⟨d₁ * d₂, Nat.mul_pos hd₁ hd₂, d₂ • a₁ + d₁ • a₂, ?_⟩
    rw [tmul_add, tmul_nsmul_eq d₁ d₂ hd₁ hd₂ a₁, mul_comm d₁ d₂,
      tmul_nsmul_eq d₂ d₁ hd₂ hd₁ a₂]

theorem exists_nsmul_mem_of_finrank_le (P Q : AddSubgroup M) (hPQ : P ≤ Q) (hP : AddGroup.FG P)
    (hQ : AddGroup.FG Q)
    (hr : Module.finrank ℚ (ℚ ⊗[ℤ] Q) ≤ Module.finrank ℚ (ℚ ⊗[ℤ] P)) :
    ∀ x ∈ Q, ∃ n : ℕ, 0 < n ∧ n • x ∈ P := by
  intro x hx
  have : Module.Finite ℤ P := Module.Finite.iff_addGroup_fg.mpr hP
  have : Module.Finite ℤ Q := Module.Finite.iff_addGroup_fg.mpr hQ
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let ι : P →ₗ[ℤ] Q := (AddSubgroup.inclusion hPQ).toIntLinearMap
  have hι : Function.Injective ι := AddSubgroup.inclusion_injective hPQ
  let φ : ℚ ⊗[ℤ] P →ₗ[ℚ] ℚ ⊗[ℤ] Q := LinearMap.baseChange ℚ ι
  have hφ : Function.Injective φ := Module.Flat.lTensor_preserves_injective_linearMap ι hι
  have hle := LinearMap.finrank_le_finrank_of_injective hφ
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hle hr)).mp hφ
  obtain ⟨t, ht⟩ := hsurj ((1 : ℚ) ⊗ₜ ⟨x, hx⟩)
  obtain ⟨d, hd, a, rfl⟩ := exists_tmul_eq t
  have h1 : (1 : ℚ) ⊗ₜ[ℤ] (d • (⟨x, hx⟩ : Q) - ι a) = 0 := by
    have e : φ (((d : ℚ)⁻¹) ⊗ₜ a) = ((d : ℚ)⁻¹) ⊗ₜ ι a := rfl
    rw [e] at ht
    have e2 : (d : ℚ) • (((d : ℚ)⁻¹) ⊗ₜ[ℤ] ι a) = (d : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (⟨x, hx⟩ : Q)) := by
      rw [ht]
    rw [smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_inv_cancel₀ (by positivity),
      mul_one] at e2
    rw [tmul_sub, e2, ← Nat.cast_smul_eq_nsmul ℤ, ← smul_tmul, zsmul_eq_mul, mul_one,
      Int.cast_natCast, sub_self]
  obtain ⟨n, hn, hnx⟩ := exists_nsmul_eq_zero_of_tmul _ h1
  refine ⟨n * d, Nat.mul_pos hn hd, ?_⟩
  have h2 := congrArg Subtype.val hnx
  simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_sub, AddSubgroup.coe_zero, smul_sub] at h2
  have h3 : (n * d) • x = n • ((a : M)) := by
    rw [mul_nsmul']
    have e : ((ι a : Q) : M) = (a : M) := rfl
    rw [← e]
    exact sub_eq_zero.mp h2
  rw [h3]
  exact P.nsmul_mem a.2 n

end B0199.Cyclic
