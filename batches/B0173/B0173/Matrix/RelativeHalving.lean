module

public import B0173.Matrix.SignedHalving
public import B0173.Matrix.SpectralFunction

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {m : Type} [Fintype m] [DecidableEq m] {F : Type} [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem mul_signedSum_mul (A : F → Matrix m m ℂ) (σ : F → Bool) (S T : Matrix m m ℂ) :
    S * signedSum A σ * T = signedSum (fun e => S * A e * T) σ := by
  unfold signedSum
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]

theorem exists_signedSum_le_smul {X : F → Matrix m m ℂ} (hX : ∀ e, (X e).PosSemidef)
    {H : Matrix m m ℂ} (hH : H.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hHc : (H - (c : ℂ) • (1 : Matrix m m ℂ)).PosSemidef) (hsum : (H - ∑ e, X e).PosSemidef)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 < η) (hXξ : ∀ e, ((ξ : ℂ) • H - X e).PosSemidef) (q : ℕ)
    (hq : Fintype.card m * ((2 * q + 1) * ξ) ^ (q + 1) < η ^ (2 * q + 2)) :
    ∃ σ : F → Bool, (signedSum X σ + (η : ℂ) • H).PosSemidef ∧
      ((η : ℂ) • H - signedSum X σ).PosSemidef := by
  have hR := conjTranspose_inverseSquareRoot hH
  have hS := conjTranspose_squareRoot hH
  have hRHR := inverseSquareRoot_mul_mul_self hH hc hHc
  have hSR := squareRoot_mul_inverseSquareRoot hH hc hHc
  have hRS := inverseSquareRoot_mul_squareRoot hH hc hHc
  have hSS := squareRoot_mul_self hH hc hHc
  generalize inverseSquareRoot hH = R at hR hRHR hSR hRS
  generalize squareRoot hH = S at hS hSR hRS hSS
  have hA0 : ∀ e, (R * X e * R).PosSemidef := fun e => posSemidef_conj (hX e) hR
  have hAξ : ∀ e, ((ξ : ℂ) • (1 : Matrix m m ℂ) - R * X e * R).PosSemidef := by
    intro e
    have h := posSemidef_conj (hXξ e) hR
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hRHR] at h
  have hAsum : ((1 : Matrix m m ℂ) - ∑ e, R * X e * R).PosSemidef := by
    have h := posSemidef_conj hsum hR
    rwa [mul_sub, sub_mul, hRHR, mul_sum, sum_mul] at h
  obtain ⟨σ, h1, h2⟩ :=
    exists_signedSum_bounded (A := fun e => R * X e * R) hA0 hξ hη hAξ hAsum q hq
  have hback : S * signedSum (fun e => R * X e * R) σ * S = signedSum X σ := by
    rw [mul_signedSum_mul]
    unfold signedSum
    refine sum_congr rfl fun e _ => ?_
    congr 1
    simp only [← mul_assoc]
    rw [hSR, one_mul, mul_assoc, hRS, mul_one]
  refine ⟨σ, ?_, ?_⟩
  · have h := posSemidef_conj h1 hS
    rwa [mul_add, add_mul, hback, mul_smul_comm, smul_mul_assoc, mul_one, hSS] at h
  · have h := posSemidef_conj h2 hS
    rwa [mul_sub, sub_mul, hback, mul_smul_comm, smul_mul_assoc, mul_one, hSS] at h

theorem exists_signedSum_le_smul_of_card {X : F → Matrix m m ℂ} (hX : ∀ e, (X e).PosSemidef)
    {H : Matrix m m ℂ} (hH : H.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hHc : (H - (c : ℂ) • (1 : Matrix m m ℂ)).PosSemidef) (hsum : (H - ∑ e, X e).PosSemidef)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 < η) (hXξ : ∀ e, ((ξ : ℂ) • H - X e).PosSemidef) (q : ℕ)
    (hq : Fintype.card m * ((2 * q + 1) * ξ) ^ (q + 1) < η ^ (2 * q + 2)) :
    ∃ σ : F → Bool, (signedSum X σ + (η : ℂ) • H).PosSemidef ∧
      ((η : ℂ) • H - signedSum X σ).PosSemidef ∧
        2 * (univ.filter fun e => σ e = true).card ≤ Fintype.card F := by
  obtain ⟨σ, h1, h2⟩ := exists_signedSum_le_smul hX hH hc hHc hsum hξ hη hXξ q hq
  by_cases h : 2 * (univ.filter fun e => σ e = true).card ≤ Fintype.card F
  · exact ⟨σ, h1, h2, h⟩
  · refine ⟨fun e => !σ e, ?_, ?_, ?_⟩
    · rw [signedSum_flip_all, neg_add_eq_sub]
      exact h2
    · rw [signedSum_flip_all, sub_neg_eq_add, add_comm]
      exact h1
    · have hc := card_filter_add_card_filter_not (s := (univ : Finset F))
        (fun e => σ e = true)
      have he : (univ.filter fun e => (!σ e) = true) = univ.filter fun e => ¬ σ e = true := by
        refine filter_congr fun e _ => ?_
        cases σ e <;> simp
      rw [he]
      rw [card_univ] at hc
      omega

end

end B0173
