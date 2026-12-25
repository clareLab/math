module

public import B0110.HolderBounds

@[expose] public section

namespace B0110

open Matrix Complex B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Lines

variable {V T₁ T₂ : Type} [Fintype V] [Fintype T₁] [DecidableEq T₁] [Fintype T₂]
  [DecidableEq T₂]

omit [DecidableEq T₂] in
theorem sum_eig_exp_le_abs (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K : ℝ}
    (hK : LogRatioLE (eig e ψ) K) (x : ℝ) :
    ∑ k, eig e ψ k * Real.exp (2 * x * centeredLogEig e ψ k) ≤ Real.exp (2 * (K * |x|)) := by
  calc ∑ k, eig e ψ k * Real.exp (2 * x * centeredLogEig e ψ k)
      ≤ ∑ k, eig e ψ k * Real.exp (2 * (K * |x|)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : eig e ψ k = 0
        · rw [hk, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (eig_nonneg e ψ k)
          have h1 := abs_centeredLogEig_le e hψ hK hk
          have h2 : x * centeredLogEig e ψ k ≤ |x| * K :=
            calc x * centeredLogEig e ψ k ≤ |x * centeredLogEig e ψ k| := le_abs_self _
              _ = |x| * |centeredLogEig e ψ k| := abs_mul _ _
              _ ≤ |x| * K := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
          linarith
    _ = Real.exp (2 * (K * |x|)) := by rw [← Finset.sum_mul, sum_eig e hψ, one_mul]

omit [DecidableEq T₂] in
theorem norm_overlap_le_abs (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {K : ℝ}
    (hK : LogRatioLE (eig e ψ) K) {n : ℕ} {σ : Matrix (Fin n → V) (Fin n → V) ℂ}
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) (z : ℂ) :
    ‖overlap e ψ σ z‖ ≤ Real.sqrt (overlap e ψ σ 0).re * Real.exp (n * (K * |z.re|)) :=
  norm_overlap_le e ψ hσ htr (sum_eig_exp_le_abs e hψ hK z.re)

omit [Fintype V] in
theorem complexModularFlow_expansion (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (v₀ : T₂) (z : ℂ)
    (u : T₁) (v : T₂) :
    complexModularFlow e ψ z (e (u, v)) =
      ∑ k, (cexp (z * centeredLogEig e ψ k) * (Real.sqrt (eig e ψ k) : ℂ)) * eigv e ψ k u *
        normalized v₀ (coef e (eigv e ψ) ψ k) v := by
  rw [complexModularFlow_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := congrFun (smul_normalized v₀ (coef e (eigv e ψ) ψ k)) v
  rw [Pi.smul_apply, smul_eq_mul, ← eig_eq_sqNorm] at h
  rw [← h]
  ring

omit [Fintype V] [DecidableEq T₂] in
theorem norm_coeff_rpow (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) {x : ℝ} (hx : 0 < 1 + 2 * x) (y : ℝ)
    (k : T₁) :
    ‖cexp (((x : ℂ) + y * I) * centeredLogEig e ψ k) * (Real.sqrt (eig e ψ k) : ℂ)‖ ^
        (2 / (1 + 2 * x)) =
      eig e ψ k * Real.exp (2 * x * vnEntropy e ψ / (1 + 2 * x)) := by
  have hre : (((x : ℂ) + y * I) * (centeredLogEig e ψ k : ℂ)).re = x * centeredLogEig e ψ k := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [norm_mul, Complex.norm_exp, hre, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  rcases (eig_nonneg e ψ k).eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, mul_zero, Real.zero_rpow (div_pos two_pos hx).ne', zero_mul]
  · have hs : Real.sqrt (eig e ψ k) = Real.exp (Real.log (eig e ψ k) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
      congr 1
      ring
    rw [hs, ← Real.exp_add, ← Real.exp_mul, centeredLogEig]
    have hx0 : 1 + 2 * x ≠ 0 := hx.ne'
    have hinv : (1 + 2 * x) * (1 + 2 * x)⁻¹ = 1 := mul_inv_cancel₀ hx0
    rw [show (x * (Real.log (eig e ψ k) + vnEntropy e ψ) + Real.log (eig e ψ k) / 2) *
        (2 / (1 + 2 * x)) = Real.log (eig e ψ k) + 2 * x * vnEntropy e ψ / (1 + 2 * x) by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      linear_combination Real.log (eig e ψ k) * hinv]
    rw [Real.exp_add, Real.exp_log hpos]

omit [DecidableEq T₂] in
theorem sum_norm_coeff_rpow (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {x : ℝ}
    (hx : 0 < 1 + 2 * x) (y : ℝ) (n : ℕ) :
    (∑ J : Fin n → T₁, ‖∏ k, (cexp (((x : ℂ) + y * I) * centeredLogEig e ψ (J k)) *
      (Real.sqrt (eig e ψ (J k)) : ℂ))‖ ^ (2 / (1 + 2 * x))) ^ ((1 + 2 * x) / 2) =
      Real.exp (n * x * vnEntropy e ψ) := by
  rw [sum_norm_prod_rpow (2 / (1 + 2 * x))
    (fun k => cexp (((x : ℂ) + y * I) * centeredLogEig e ψ k) * (Real.sqrt (eig e ψ k) : ℂ)) n]
  simp only [norm_coeff_rpow e ψ hx y]
  rw [← Finset.sum_mul, sum_eig e hψ, one_mul, ← Real.exp_nat_mul, ← Real.exp_mul]
  congr 1
  field_simp

omit [Fintype V] in
theorem normalized_coef_orth (e : T₁ × T₂ ≃ V) (ψ : V → ℂ) (v₀ : T₂) {k l : T₁}
    (hk : eig e ψ k ≠ 0) (hl : eig e ψ l ≠ 0) :
    star (normalized v₀ (coef e (eigv e ψ) ψ k)) ⬝ᵥ normalized v₀ (coef e (eigv e ψ) ψ l) =
      if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl
    rw [ite_eq_left rfl]
    exact normalized_unit _ _
  · rw [ite_eq_right hkl]
    have hck : coef e (eigv e ψ) ψ k ≠ 0 := fun h => hk (by rw [eig_eq_sqNorm, h]; simp [sqNorm])
    have hcl : coef e (eigv e ψ) ψ l ≠ 0 := fun h => hl (by rw [eig_eq_sqNorm, h]; simp [sqNorm])
    unfold normalized
    rw [ite_eq_right hck, ite_eq_right hcl, star_smul, smul_dotProduct, dotProduct_smul,
      coef_eigv_orth e ψ k l, ite_eq_right hkl, smul_zero, smul_zero]

theorem norm_overlap_line_upper (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {n : ℕ}
    {σ : Matrix (Fin n → V) (Fin n → V) ℂ} (hσ : σ.PosSemidef) {a δ : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1 / 4)
    (hX : ∑ i, eigenvalues (B0031.margOf (piProdEquiv e n) σ) i ^ (1 / (1 - 2 * a)) ≤
      Real.exp (-((1 / (1 - 2 * a) - 1) * (n * (vnEntropy e ψ - δ))))) (y : ℝ) :
    ‖overlap e ψ σ ((a : ℂ) + y * I)‖ ≤
      Real.sqrt (overlap e ψ σ 0).re * Real.exp (n * a * δ) := by
  obtain ⟨x₀⟩ := nonempty_of_unit hψ
  have hbo := isONB_eigv e ψ
  have h12 : 0 < 1 - 2 * a := by linarith
  have h12' : 0 < 1 + 2 * a := by linarith
  have hpq : Real.HolderConjugate (2 / (1 - 2 * a)) (2 / (1 + 2 * a)) :=
    ⟨by rw [inv_div, inv_div, inv_one]; ring, div_pos two_pos h12, div_pos two_pos h12'⟩
  have hp2 : 2 ≤ 2 / (1 - 2 * a) := by
    rw [le_div_iff₀ h12]
    linarith
  have hdec := complexModularFlow_expansion e ψ (e.symm x₀).2 ((a : ℂ) + y * I)
  have hkey := holder_cut_majorized (ι := Fin n → T₁) (piProdEquiv e n) hσ
    (fun J u => ∏ k, eigv e ψ (J k) (u k)) (fun J J' => prod_orthonormal _ hbo.orth J J')
    (fun J v => ∏ k, normalized (e.symm x₀).2 (coef e (eigv e ψ) ψ (J k)) (v k))
    (fun J => prod_unit (fun k => normalized (e.symm x₀).2 (coef e (eigv e ψ) ψ k))
      (fun k => normalized_unit _ _) J)
    (fun J => ∏ k, (cexp (((a : ℂ) + y * I) * centeredLogEig e ψ (J k)) *
      (Real.sqrt (eig e ψ (J k)) : ℂ)))
    (tpow (complexModularFlow e ψ ((a : ℂ) + y * I)) n)
    (tpow_decomp e (complexModularFlow e ψ ((a : ℂ) + y * I))
      (fun k => cexp (((a : ℂ) + y * I) * centeredLogEig e ψ k) * (Real.sqrt (eig e ψ k) : ℂ))
      (eigv e ψ) (fun k => normalized (e.symm x₀).2 (coef e (eigv e ψ) ψ k)) hdec n)
    (tpow ψ n) hpq hp2
  have hM := B0031.margOf_posSemidef (piProdEquiv e n) hσ
  have hS0 : 0 ≤ ∑ i, eigenvalues (B0031.margOf (piProdEquiv e n) σ) i ^ (1 / (1 - 2 * a)) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (eigenvalues_nonneg_of_posSemidef hM i) _
  have hA : (∑ i, eigenvalues (B0031.margOf (piProdEquiv e n) σ) i ^ (2 / (1 - 2 * a) / 2)) ^
      (1 / (2 / (1 - 2 * a))) ≤ Real.exp (-(n * a * (vnEntropy e ψ - δ))) := by
    rw [show 2 / (1 - 2 * a) / 2 = 1 / (1 - 2 * a) by field_simp,
      show (1 : ℝ) / (2 / (1 - 2 * a)) = (1 - 2 * a) / 2 by rw [one_div_div]]
    refine (Real.rpow_le_rpow hS0 hX (by linarith)).trans (le_of_eq ?_)
    rw [← Real.exp_mul]
    congr 1
    field_simp
    ring
  have hB : (∑ J : Fin n → T₁, ‖∏ k, (cexp (((a : ℂ) + y * I) * centeredLogEig e ψ (J k)) *
      (Real.sqrt (eig e ψ (J k)) : ℂ))‖ ^ (2 / (1 + 2 * a))) ^ (1 / (2 / (1 + 2 * a))) =
      Real.exp (n * a * vnEntropy e ψ) := by
    rw [show (1 : ℝ) / (2 / (1 + 2 * a)) = (1 + 2 * a) / 2 by rw [one_div_div]]
    exact sum_norm_coeff_rpow e hψ h12' y n
  calc ‖overlap e ψ σ ((a : ℂ) + y * I)‖ ≤ _ := hkey
    _ ≤ Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re *
          Real.exp (-(n * a * (vnEntropy e ψ - δ))) * Real.exp (n * a * vnEntropy e ψ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _)) hB.le
          (Real.rpow_nonneg (Finset.sum_nonneg fun J _ => Real.rpow_nonneg (norm_nonneg _) _) _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    _ = Real.sqrt (overlap e ψ σ 0).re * Real.exp (n * a * δ) := by
        rw [overlap_zero, mul_assoc, ← Real.exp_add]
        congr 2
        ring

theorem norm_overlap_line_lower (e : T₁ × T₂ ≃ V) {ψ : V → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {n : ℕ}
    {σ : Matrix (Fin n → V) (Fin n → V) ℂ} (hσ : σ.PosSemidef) {a δ : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1 / 4)
    (hX : ∑ i, eigenvalues (B0031.margOf (piProdEquiv e n) σ) i ^ (1 / (1 + 2 * a)) ≤
      Real.exp ((1 - 1 / (1 + 2 * a)) * (n * (vnEntropy e ψ + δ)))) (y : ℝ) :
    ‖overlap e ψ σ (((-a : ℝ) : ℂ) + y * I)‖ ≤
      Real.sqrt (overlap e ψ σ 0).re * Real.exp (n * a * δ) := by
  obtain ⟨x₀⟩ := nonempty_of_unit hψ
  have hbo := isONB_eigv e ψ
  have h12 : 0 < 1 - 2 * a := by linarith
  have h12' : 0 < 1 + 2 * a := by linarith
  have h12'' : 0 < 1 + 2 * -a := by linarith
  have hpq : Real.HolderConjugate (2 / (1 + 2 * a)) (2 / (1 - 2 * a)) :=
    ⟨by rw [inv_div, inv_div, inv_one]; ring, div_pos two_pos h12', div_pos two_pos h12⟩
  have hq2 : 2 ≤ 2 / (1 - 2 * a) := by
    rw [le_div_iff₀ h12]
    linarith
  have hŵ : ∀ K L : Fin n → T₁,
      (∏ k, (cexp ((((-a : ℝ) : ℂ) + y * I) * centeredLogEig e ψ (K k)) *
        (Real.sqrt (eig e ψ (K k)) : ℂ))) ≠ 0 →
      (∏ k, (cexp ((((-a : ℝ) : ℂ) + y * I) * centeredLogEig e ψ (L k)) *
        (Real.sqrt (eig e ψ (L k)) : ℂ))) ≠ 0 →
      star (fun v : Fin n → T₂ => ∏ k,
          normalized (e.symm x₀).2 (coef e (eigv e ψ) ψ (K k)) (v k)) ⬝ᵥ
        (fun v => ∏ k, normalized (e.symm x₀).2 (coef e (eigv e ψ) ψ (L k)) (v k)) =
        if K = L then 1 else 0 := by
    intro K L hK hL
    have hne : ∀ (M : Fin n → T₁), (∏ k, (cexp ((((-a : ℝ) : ℂ) + y * I) *
        centeredLogEig e ψ (M k)) * (Real.sqrt (eig e ψ (M k)) : ℂ))) ≠ 0 →
        ∀ k, eig e ψ (M k) ≠ 0 := by
      intro M hM k h0
      apply hM
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [h0, Real.sqrt_zero, Complex.ofReal_zero, mul_zero]
    rw [star_prod_dotProduct]
    by_cases hKL : K = L
    · subst hKL
      rw [ite_eq_left rfl]
      exact Finset.prod_eq_one fun k _ => normalized_unit _ _
    · rw [ite_eq_right hKL]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hKL
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [normalized_coef_orth e ψ _ (hne K hK k) (hne L hL k), ite_eq_right hk]
  have hdec := complexModularFlow_expansion e ψ (e.symm x₀).2 (((-a : ℝ) : ℂ) + y * I)
  have hkey := holder_cut_eigenbasis (ι := Fin n → T₁) (piProdEquiv e n) hσ
    (fun _ => (e.symm x₀).2)
    (fun K u => ∏ k, eigv e ψ (K k) (u k)) (fun J J' => prod_orthonormal _ hbo.orth J J')
    (fun K => ∏ k, (cexp ((((-a : ℝ) : ℂ) + y * I) * centeredLogEig e ψ (K k)) *
      (Real.sqrt (eig e ψ (K k)) : ℂ)))
    (fun K v => ∏ k, normalized (e.symm x₀).2 (coef e (eigv e ψ) ψ (K k)) (v k)) hŵ
    (tpow (complexModularFlow e ψ (((-a : ℝ) : ℂ) + y * I)) n)
    (tpow_decomp e (complexModularFlow e ψ (((-a : ℝ) : ℂ) + y * I))
      (fun k => cexp ((((-a : ℝ) : ℂ) + y * I) * centeredLogEig e ψ k) *
        (Real.sqrt (eig e ψ k) : ℂ))
      (eigv e ψ) (fun k => normalized (e.symm x₀).2 (coef e (eigv e ψ) ψ k)) hdec n)
    (tpow ψ n) hpq (div_pos two_pos h12') hq2
  have hM := B0031.margOf_posSemidef (piProdEquiv e n) hσ
  have hS0 : 0 ≤ ∑ i, eigenvalues (B0031.margOf (piProdEquiv e n) σ) i ^ (1 / (1 + 2 * a)) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (eigenvalues_nonneg_of_posSemidef hM i) _
  have hA : (∑ i, eigenvalues (B0031.margOf (piProdEquiv e n) σ) i ^ (2 / (1 + 2 * a) / 2)) ^
      (1 / (2 / (1 + 2 * a))) ≤ Real.exp (n * a * (vnEntropy e ψ + δ)) := by
    rw [show 2 / (1 + 2 * a) / 2 = 1 / (1 + 2 * a) by field_simp,
      show (1 : ℝ) / (2 / (1 + 2 * a)) = (1 + 2 * a) / 2 by rw [one_div_div]]
    refine (Real.rpow_le_rpow hS0 hX (by linarith)).trans (le_of_eq ?_)
    rw [← Real.exp_mul]
    congr 1
    field_simp
    ring
  have hB : (∑ K : Fin n → T₁, ‖∏ k, (cexp ((((-a : ℝ) : ℂ) + y * I) *
      centeredLogEig e ψ (K k)) * (Real.sqrt (eig e ψ (K k)) : ℂ))‖ ^ (2 / (1 - 2 * a))) ^
      (1 / (2 / (1 - 2 * a))) = Real.exp (n * -a * vnEntropy e ψ) := by
    have hcoef := sum_norm_coeff_rpow e hψ h12'' y n
    rw [show (1 : ℝ) + 2 * -a = 1 - 2 * a by ring] at hcoef
    rw [show (1 : ℝ) / (2 / (1 - 2 * a)) = (1 - 2 * a) / 2 by rw [one_div_div]]
    exact hcoef
  calc ‖overlap e ψ σ (((-a : ℝ) : ℂ) + y * I)‖ ≤ _ := hkey
    _ ≤ Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re *
          Real.exp (n * a * (vnEntropy e ψ + δ)) * Real.exp (n * -a * vnEntropy e ψ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _)) hB.le
          (Real.rpow_nonneg (Finset.sum_nonneg fun J _ => Real.rpow_nonneg (norm_nonneg _) _) _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    _ = Real.sqrt (overlap e ψ σ 0).re * Real.exp (n * a * δ) := by
        rw [overlap_zero, mul_assoc, ← Real.exp_add]
        congr 2
        ring

end Lines

end

end B0110
