module

public import B0105.Multilinear.Parts
public import B0057.Gowers.Average
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

@[expose] public section

namespace B0105

open B0057

open Finset Function
open scoped Classical BigOperators

noncomputable section

variable (K : Type*) [Field K] [Fintype K]

def addCharacter : AddChar K ℂ :=
  Classical.choose (AddChar.exists_apply_ne_zero.2 (one_ne_zero : (1 : K) ≠ 0))

theorem addCharacter_one_ne : addCharacter K 1 ≠ 1 :=
  Classical.choose_spec (AddChar.exists_apply_ne_zero.2 (one_ne_zero : (1 : K) ≠ 0))

variable {K}

theorem norm_addCharacter (a : K) : ‖addCharacter K a‖ = 1 :=
  (addCharacter K).norm_apply a

theorem expect_addCharacter_linearMap {U : Type*} [AddCommGroup U] [Module K U] [Fintype U]
    (φ : U →ₗ[K] K) : 𝔼 u, addCharacter K (φ u) = if φ = 0 then 1 else 0 := by
  let ψ : AddChar U ℂ := (addCharacter K).compAddMonoidHom φ.toAddMonoidHom
  have hψ : ∀ u, ψ u = addCharacter K (φ u) := fun u => rfl
  simp only [← hψ]
  split_ifs with h
  · have h1 : ∀ u, ψ u = 1 := fun u => by
      rw [hψ, h, LinearMap.zero_apply, AddChar.map_zero_eq_one]
    simp only [h1]
    exact Fintype.expect_const 1
  · obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (LinearMap.ext hc)
    have hne : ψ ≠ 0 := by
      intro h0
      have h1 : ψ ((φ u)⁻¹ • u) = 1 := by rw [h0]; rfl
      rw [hψ, map_smul, smul_eq_mul, inv_mul_cancel₀ hu] at h1
      exact addCharacter_one_ne K h1
    rw [Finset.expect_eq_sum_div_card, AddChar.sum_eq_zero_iff_ne_zero.2 hne, zero_div]

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Fintype V]

theorem expect_eq_expect_update {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (F : (ι → V) → M) (c : ι) : 𝔼 x, F x = 𝔼 x, 𝔼 t, F (update x c t) := by
  let e : (ι → V) × V ≃ (ι → V) × V :=
    { toFun := fun p => (update p.1 c p.2, p.1 c)
      invFun := fun p => (update p.1 c p.2, p.1 c)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← expect_prod_type (fun p : (ι → V) × V => F (update p.1 c p.2)),
    Fintype.expect_equiv e (fun p => F (update p.1 c p.2)) (fun p => F p.1) (fun p => rfl),
    expect_prod_type]
  exact Finset.expect_congr rfl fun x _ => (Fintype.expect_const (F x)).symm

variable [Module K V]

omit [Fintype ι] in
theorem expect_addCharacter_update {f : (ι → V) → K} {c : ι} {x : ι → V} {φ : V →ₗ[K] K}
    (hφ : ∀ t, f (update x c t) = f (update x c 0) + φ t) :
    𝔼 t, addCharacter K (f (update x c t)) = addCharacter K (f (update x c 0)) *
      (if ∀ t, f (update x c t) = f (update x c 0) then 1 else 0) := by
  have h1 : (∀ t, f (update x c t) = f (update x c 0)) ↔ φ = 0 := by
    refine ⟨fun h => LinearMap.ext fun t => ?_, fun h t => ?_⟩
    · have h2 := hφ t
      rw [h t] at h2
      simpa using h2.symm
    · rw [hφ t, h, LinearMap.zero_apply, add_zero]
  have h2 : ∀ t, addCharacter K (f (update x c t)) =
      addCharacter K (f (update x c 0)) * addCharacter K (φ t) := fun t => by
    rw [hφ t, AddChar.map_add_eq_mul]
  rw [expect_congr rfl fun t _ => h2 t, ← Finset.mul_expect, expect_addCharacter_linearMap]
  congr 1
  exact if_congr h1.symm rfl rfl

theorem expect_addCharacter_of_isMultilinear {S : Finset ι} {f : (ι → V) → K}
    (hf : IsMultilinear K S f) {c : ι} (hc : c ∈ S) :
    𝔼 x, addCharacter K (f x) =
      ((𝔼 x, if ∀ t, f (update x c t) = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) := by
  rw [expect_eq_expect_update _ c, Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  obtain ⟨φ, hφ⟩ := hf.isMultiaffine.2 c hc x
  rw [expect_addCharacter_update hφ]
  simp only [hf.update_zero hc x, AddChar.map_zero_eq_one, one_mul]
  split_ifs <;> simp

end

end B0105
