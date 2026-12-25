module

public import B0042.Commutator
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0110

open Matrix Complex B0042 B0042.Statements
open scoped ComplexOrder

noncomputable section

section CrossEntropy

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem cross_entropy_ge (X Y : Finset κ) {ψ : Idx d → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K L : ℝ}
    (hK : LogRatioLE (eig (idxEquiv X) ψ) K) (hL0 : 0 ≤ L)
    (hLabs : ∀ j, |Real.log (eig (idxEquiv Y) ψ j)| ≤ L) (t : ℝ) (ht : K * |t| ≤ 1) :
    entropy Y ψ + t * (modularCommutator X Y ψ).re -
        K ^ 2 * t ^ 2 * (L * Fintype.card (IdxIn d X)) ≤
      ∑ j, -Real.log (eig (idxEquiv Y) ψ j) *
        bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ)
          (complexModularFlow (idxEquiv X) ψ (t * I)) j := by
  set G : IdxIn d X → IdxIn d X → ℂ := fun k l => star (schmidt (idxEquiv X) ψ k) ⬝ᵥ
    (tensorOne Y (logReduced Y ψ) *ᵥ schmidt (idxEquiv X) ψ l) with hG
  set ω : IdxIn d X → IdxIn d X → ℝ :=
    fun k l => centeredLogEig (idxEquiv X) ψ l - centeredLogEig (idxEquiv X) ψ k with hω
  have hF : ∀ φ : Idx d → ℂ, ∑ j, -Real.log (eig (idxEquiv Y) ψ j) *
      bornProb (idxEquiv Y) (eigv (idxEquiv Y) ψ) φ j =
      -(star φ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ φ)).re := by
    intro φ
    rw [dotProduct_logReduced_self, Complex.ofReal_re, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [bornProb]; ring
  have hE : ∀ k l, star (cexp (↑t * I * ↑(centeredLogEig (idxEquiv X) ψ k))) *
      cexp (↑t * I * ↑(centeredLogEig (idxEquiv X) ψ l)) = cexp (↑(t * ω k l) * I) := by
    intro k l
    have h1 : star (cexp (↑t * I * ↑(centeredLogEig (idxEquiv X) ψ k))) =
        cexp (-(↑t * I * ↑(centeredLogEig (idxEquiv X) ψ k))) := by
      rw [show star (cexp (↑t * I * ↑(centeredLogEig (idxEquiv X) ψ k))) =
          cexp ((starRingEnd ℂ) (↑t * I * ↑(centeredLogEig (idxEquiv X) ψ k))) from
        (Complex.exp_conj _).symm]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [h1, ← Complex.exp_add, hω]
    congr 1
    push_cast
    ring
  have hexp : star (complexModularFlow (idxEquiv X) ψ (t * I)) ⬝ᵥ
      (tensorOne Y (logReduced Y ψ) *ᵥ complexModularFlow (idxEquiv X) ψ (t * I)) =
      ∑ k, ∑ l, cexp (↑(t * ω k l) * I) * G k l := by
    rw [complexModularFlow_eq_sum, dotProduct_sum_mulVec_sum, hG]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hE k l]
  have h0 : star ψ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ ψ) = ∑ k, ∑ l, G k l := by
    have h := dotProduct_sum_mulVec_sum (tensorOne Y (logReduced Y ψ)) (schmidt (idxEquiv X) ψ)
      (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))
    simp only [one_smul, star_one, one_mul, sum_schmidt] at h
    rw [h, hG]
  have hY : -(star ψ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ ψ)).re = entropy Y ψ := by
    rw [← hF ψ, entropy_eq, vnEntropy]
    exact Finset.sum_congr rfl fun j _ => by rw [bornProb, ← eig_eq_sqNorm, Real.negMulLog]; ring
  have hJ : ∑ k, ∑ l, (ω k l : ℂ) * G k l = I * modularCommutator X Y ψ := by
    rw [modularCommutator_eq_sum, hω, hG, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hR : ∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I) =
      (∑ k, ∑ l, cexp (↑(t * ω k l) * I) * G k l) - (∑ k, ∑ l, G k l) -
        ↑t * I * ∑ k, ∑ l, (ω k l : ℂ) * G k l := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    ring
  have hsum : ∑ k, ∑ l, cexp (↑(t * ω k l) * I) * G k l =
      (∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)) +
        star ψ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ ψ) - ↑t * modularCommutator X Y ψ := by
    linear_combination (-1 : ℂ) * hR - h0 + (↑t * I) * hJ +
      (↑t * modularCommutator X Y ψ) * Complex.I_mul_I
  have hGb : ∀ k l, ‖G k l‖ ≤ L * (Real.sqrt (eig (idxEquiv X) ψ k) *
      Real.sqrt (eig (idxEquiv X) ψ l)) := by
    intro k l
    have h := norm_dotProduct_logReduced_le Y ψ hL0 hLabs (schmidt (idxEquiv X) ψ k)
      (schmidt (idxEquiv X) ψ l)
    rw [sqNorm_schmidt, sqNorm_schmidt] at h
    rw [hG]
    exact h
  have hterm : ∀ k l, ‖G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)‖ ≤
      K ^ 2 * t ^ 2 * (L * (Real.sqrt (eig (idxEquiv X) ψ k) *
        Real.sqrt (eig (idxEquiv X) ψ l))) := by
    intro k l
    by_cases hk : eig (idxEquiv X) ψ k = 0
    · rw [hG]
      simp only [schmidt_eq_zero (idxEquiv X) ψ hk, star_zero, zero_dotProduct, zero_mul,
        norm_zero]
      positivity
    by_cases hl : eig (idxEquiv X) ψ l = 0
    · rw [hG]
      simp only [schmidt_eq_zero (idxEquiv X) ψ hl, Matrix.mulVec_zero, dotProduct_zero,
        zero_mul, norm_zero]
      positivity
    have hωb : |ω k l| ≤ K := by
      have he : ω k l = Real.log (eig (idxEquiv X) ψ l) - Real.log (eig (idxEquiv X) ψ k) := by
        rw [hω]
        simp only [centeredLogEig]
        ring
      rw [he]
      exact abs_sub_le_iff.mpr ⟨hK l k hl hk, hK k l hk hl⟩
    have hx : ‖(↑(t * ω k l) : ℂ) * I‖ = |t * ω k l| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hx1 : ‖(↑(t * ω k l) : ℂ) * I‖ ≤ 1 := by
      rw [hx, abs_mul]
      calc |t| * |ω k l| ≤ |t| * K := mul_le_mul_of_nonneg_left hωb (abs_nonneg t)
        _ ≤ 1 := by linarith
    have h3 := Complex.norm_exp_sub_one_sub_id_le hx1
    rw [hx] at h3
    have h4 : |t * ω k l| ^ 2 ≤ K ^ 2 * t ^ 2 := by
      rw [sq_abs, mul_pow]
      have h5 := mul_le_mul_of_nonneg_left
        (sq_le_sq' (neg_le_of_abs_le hωb) (le_of_abs_le hωb)) (sq_nonneg t)
      linarith
    rw [norm_mul]
    calc ‖G k l‖ * ‖cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I‖
        ≤ L * (Real.sqrt (eig (idxEquiv X) ψ k) * Real.sqrt (eig (idxEquiv X) ψ l)) *
            (K ^ 2 * t ^ 2) := mul_le_mul (hGb k l) (h3.trans h4) (norm_nonneg _) (by positivity)
      _ = K ^ 2 * t ^ 2 * (L * (Real.sqrt (eig (idxEquiv X) ψ k) *
            Real.sqrt (eig (idxEquiv X) ψ l))) := by ring
  have hsq : ∑ k, ∑ l, Real.sqrt (eig (idxEquiv X) ψ k) * Real.sqrt (eig (idxEquiv X) ψ l) ≤
      Fintype.card (IdxIn d X) := by
    rw [← Finset.sum_mul_sum]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
      (fun k => Real.sqrt (eig (idxEquiv X) ψ k))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (eig_nonneg (idxEquiv X) ψ _), sum_eig (idxEquiv X) hψ] at h
    nlinarith [h]
  have hRn : ‖∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)‖ ≤
      K ^ 2 * t ^ 2 * (L * Fintype.card (IdxIn d X)) := by
    calc ‖∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)‖
        ≤ ∑ k, ‖∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k, ∑ l, ‖G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)‖ :=
          Finset.sum_le_sum fun k _ => norm_sum_le _ _
      _ ≤ ∑ k, ∑ l, K ^ 2 * t ^ 2 * (L * (Real.sqrt (eig (idxEquiv X) ψ k) *
            Real.sqrt (eig (idxEquiv X) ψ l))) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
      _ = K ^ 2 * t ^ 2 * L * ∑ k, ∑ l, Real.sqrt (eig (idxEquiv X) ψ k) *
            Real.sqrt (eig (idxEquiv X) ψ l) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
      _ ≤ K ^ 2 * t ^ 2 * L * Fintype.card (IdxIn d X) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = K ^ 2 * t ^ 2 * (L * Fintype.card (IdxIn d X)) := by ring
  rw [hF, hexp, hsum]
  have hre : ((∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)) +
      star ψ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ ψ) - ↑t * modularCommutator X Y ψ).re =
      (∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)).re +
        (star ψ ⬝ᵥ (tensorOne Y (logReduced Y ψ) *ᵥ ψ)).re - t * (modularCommutator X Y ψ).re := by
    rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
  rw [hre]
  have h6 := Complex.abs_re_le_norm
    (∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I))
  have h7 := le_abs_self
    (∑ k, ∑ l, G k l * (cexp (↑(t * ω k l) * I) - 1 - ↑(t * ω k l) * I)).re
  linarith

end CrossEntropy

end

end B0110
