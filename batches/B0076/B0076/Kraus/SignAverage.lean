module

public import B0076.Kraus.LocalOperation

@[expose] public section

namespace B0076

open Matrix Statements Finset
open scoped Kronecker ComplexOrder
open B0059

def boolSign (x : Bool) : ℝ := if x then 1 else -1

theorem boolSign_mul_self (x : Bool) : boolSign x * boolSign x = 1 := by
  cases x <;> simp [boolSign]

theorem abs_boolSign (x : Bool) : |boolSign x| = 1 := by
  cases x <;> simp [boolSign]

theorem sum_boolSign_mul {Γ : Type} [Fintype Γ] [DecidableEq Γ] (π ρ : Γ) :
    ∑ σ : Γ → Bool, boolSign (σ π) * boolSign (σ ρ) =
      if π = ρ then (2 : ℝ) ^ Fintype.card Γ else 0 := by
  split_ifs with h
  · subst h
    simp [boolSign_mul_self]
  · have he : Function.Involutive fun σ : Γ → Bool => Function.update σ π (!σ π) := by
      intro σ
      funext k
      by_cases hk : k = π
      · subst hk
        simp
      · simp [hk]
    have hsum := Equiv.sum_comp he.toPerm fun σ => boolSign (σ π) * boolSign (σ ρ)
    have hneg : ∀ σ : Γ → Bool, boolSign (Function.update σ π (!σ π) π) *
        boolSign (Function.update σ π (!σ π) ρ) = -(boolSign (σ π) * boolSign (σ ρ)) := by
      intro σ
      rw [Function.update_self, Function.update_of_ne (Ne.symm h)]
      cases σ π <;> cases σ ρ <;> norm_num [boolSign]
    simp only [Function.Involutive.coe_toPerm, hneg, Finset.sum_neg_distrib] at hsum
    linarith

variable {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] [Nonempty A'] [Nonempty B']

theorem hasDecomposition_of_gram_le {Γ : Type} [Fintype Γ] [DecidableEq Γ] (C : Γ → Matrix A' A ℂ)
    (D : Γ → Matrix B' B ℂ) (w : Γ → ℝ) (hw : ∀ π, |w π| ≤ 1) {l u : ℝ} (hl : 0 < l)
    (hu : 0 < u) (hC : ((l : ℂ) • (1 : Matrix A A ℂ) - ∑ π, (C π)ᴴ * C π).PosSemidef)
    (hD : ((u : ℂ) • (1 : Matrix B B ℂ) - ∑ π, (D π)ᴴ * D π).PosSemidef) :
    HasDecomposition IsSignedLO (fun X => ∑ π, (w π : ℂ) • Ad (C π ⊗ₖ D π) X)
      (l * u) := by
  have hl' : 0 ≤ l⁻¹ := inv_nonneg.mpr hl.le
  have hu' : 0 ≤ u⁻¹ := inv_nonneg.mpr hu.le
  have hdiff : ∀ σ : Γ → Bool, IsSignedLO fun X => ∑ π, ∑ ρ,
      ((boolSign (σ π) * w π * boolSign (σ ρ) : ℝ) : ℂ) •
        Ad ((((Real.sqrt l⁻¹ : ℝ) : ℂ) • C π) ⊗ₖ (((Real.sqrt u⁻¹ : ℝ) : ℂ) • D ρ)) X := by
    intro σ
    refine isSignedLO_of_weights _ (fun π => boolSign (σ π) * w π) _
      (fun ρ => boolSign (σ ρ))
      ?_ ?_
    · simp only [gram_sqrt_smul hl', abs_mul, abs_boolSign, one_mul, smul_smul,
        ← Complex.ofReal_mul]
      have e : (1 : Matrix A A ℂ) - ∑ π, ((|w π| * l⁻¹ : ℝ) : ℂ) • ((C π)ᴴ * C π) =
          ((l⁻¹ : ℝ) : ℂ) • ((l : ℂ) • (1 : Matrix A A ℂ) - ∑ π, (C π)ᴴ * C π) +
            ∑ π, (((1 - |w π|) * l⁻¹ : ℝ) : ℂ) • ((C π)ᴴ * C π) := by
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hl.ne', Complex.ofReal_one,
          one_smul, Finset.smul_sum]
        simp only [sub_mul, one_mul, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
        abel
      rw [e]
      refine (hC.smul (Complex.zero_le_real.mpr hl')).add
        (posSemidef_sum _ fun π _ => (posSemidef_conjTranspose_mul_self _).smul
          (Complex.zero_le_real.mpr (mul_nonneg (sub_nonneg.mpr (hw π)) hl')))
    · have e : (1 : Matrix B B ℂ) - ∑ ρ, ((|boolSign (σ ρ)| : ℝ) : ℂ) •
          ((((Real.sqrt u⁻¹ : ℝ) : ℂ) • D ρ)ᴴ * (((Real.sqrt u⁻¹ : ℝ) : ℂ) • D ρ)) =
          ((u⁻¹ : ℝ) : ℂ) • ((u : ℂ) • (1 : Matrix B B ℂ) - ∑ π, (D π)ᴴ * D π) := by
        simp only [gram_sqrt_smul hu', abs_boolSign, Complex.ofReal_one, one_smul]
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hu.ne', Complex.ofReal_one,
          one_smul, Finset.smul_sum]
      convert hD.smul (Complex.zero_le_real.mpr hu') using 1
  have hdec := HasDecomposition.sum (univ : Finset (Γ → Bool)) fun σ _ =>
    (hasDecomposition_of_mem (hdiff σ)).smul (l * u / 2 ^ Fintype.card Γ)
  refine (hdec.congr fun X => ?_).mono (le_of_eq ?_)
  · simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun π _ => ?_).symm
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have hfac : ∀ ρ, ∑ σ : Γ → Bool, (((l * u / 2 ^ Fintype.card Γ : ℝ) : ℂ) *
        ((boolSign (σ π) * w π * boolSign (σ ρ) : ℝ) : ℂ)) =
        (((l * u / 2 ^ Fintype.card Γ) * w π * ∑ σ : Γ → Bool,
          boolSign (σ π) * boolSign (σ ρ) : ℝ) : ℂ) := fun ρ => by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    rw [Finset.sum_eq_single π]
    · rw [ad_kronecker_sqrt_smul hl' hu', smul_smul]
      congr 1
      have hsum : ∑ σ : Γ → Bool, boolSign (σ π) * boolSign (σ π) =
          (2 : ℝ) ^ Fintype.card Γ := by simpa using sum_boolSign_mul π π
      rw [hfac π, hsum]
      push_cast
      field_simp
    · intro ρ _ hρ
      have hsum : ∑ σ : Γ → Bool, boolSign (σ π) * boolSign (σ ρ) = 0 := by
        simpa [Ne.symm hρ] using sum_boolSign_mul π ρ
      rw [hfac ρ, hsum, mul_zero, Complex.ofReal_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ π) h
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      abs_of_pos (by positivity), mul_one]
    push_cast
    field_simp

end B0076
