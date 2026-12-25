module

public import B0110.Lines
public import B0042.Renyi

@[expose] public section

namespace B0110

open Matrix Complex B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section WindowUpper

variable {V T₁ T₂ T₃ T₄ : Type} [Fintype V] [Fintype T₁] [DecidableEq T₁] [Fintype T₂]
  [DecidableEq T₂] [Fintype T₃] [DecidableEq T₃] [Fintype T₄] [DecidableEq T₄]

omit [DecidableEq T₂] in
theorem norm_overlap_window_upper (e : T₁ × T₂ ≃ V) (eY : T₃ × T₄ ≃ V) {ψ : V → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {K t₀ Δ h δ : ℝ} (hKpos : 0 < K) (hK : LogRatioLE (eig e ψ) K)
    {b : T₃ → T₃ → ℂ} (hb : IsONB b) (hΔ : 0 < Δ)
    (hdrop : shannon (bornProb eY b (modularFlow e ψ t₀)) ≤ h - Δ) {n : ℕ}
    {σ : Matrix (Fin n → V) (Fin n → V) ℂ} (hσ : σ.PosSemidef)
    (hY : ∑ i, eigenvalues (B0031.margOf (piProdEquiv eY n) σ) i ^
        (1 / (1 - 2 * sExp Δ (Fintype.card T₃))) ≤
      Real.exp (-((1 / (1 - 2 * sExp Δ (Fintype.card T₃)) - 1) * (n * (h - δ)))))
    (hδ : δ ≤ Δ / 4) (t : ℝ) (ht : |t - t₀| ≤ tau K t₀ Δ (Fintype.card T₃)) :
    ‖overlap e ψ σ (t * I)‖ ≤ Real.sqrt (overlap e ψ σ 0).re *
      Real.exp (-(n * (sExp Δ (Fintype.card T₃) * Δ / 4))) := by
  obtain ⟨x₀⟩ := nonempty_of_unit hψ
  have hDpos : 0 < Fintype.card T₃ := card_pos_of_unit eY hψ
  have hs₀ := sExp_pos hΔ hDpos
  have hs₁ := sExp_le Δ (Fintype.card T₃)
  set s := sExp Δ (Fintype.card T₃) with hs_def
  have h12 : 0 < 1 - 2 * s := by linarith
  have h12' : 0 < 1 + 2 * s := by linarith
  have hpq : Real.HolderConjugate (2 / (1 - 2 * s)) (2 / (1 + 2 * s)) :=
    ⟨by rw [inv_div, inv_div, inv_one]; ring, div_pos two_pos h12, div_pos two_pos h12'⟩
  have hp2 : 2 ≤ 2 / (1 - 2 * s) := by
    rw [le_div_iff₀ h12]
    linarith
  have hdec : ∀ u v, complexModularFlow e ψ (t * I) (eY (u, v)) =
      ∑ j, (Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) : ℂ) * b j u *
        normalized (eY.symm x₀).2 (coef eY b (complexModularFlow e ψ (t * I)) j) v :=
    fun u v => eq_sum_coef_normalized hb eY (complexModularFlow e ψ (t * I)) (eY.symm x₀).2 u v
  have hkey := holder_cut_majorized (ι := Fin n → T₃) (piProdEquiv eY n) hσ
    (fun J u => ∏ k, b (J k) (u k)) (fun J J' => prod_orthonormal b hb.orth J J')
    (fun J v => ∏ k,
      normalized (eY.symm x₀).2 (coef eY b (complexModularFlow e ψ (t * I)) (J k)) (v k))
    (fun J => prod_unit
      (fun j => normalized (eY.symm x₀).2 (coef eY b (complexModularFlow e ψ (t * I)) j))
      (fun j => normalized_unit _ _) J)
    (fun J => ∏ k, (Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) (J k)) : ℂ))
    (tpow (complexModularFlow e ψ (t * I)) n)
    (fun a c => tpow_decomp eY _ _ _ _ hdec n a c) (tpow ψ n) hpq hp2
  rw [show 2 / (1 - 2 * s) / 2 = 1 / (1 - 2 * s) by field_simp,
    show (1 : ℝ) / (2 / (1 - 2 * s)) = (1 - 2 * s) / 2 by rw [one_div_div],
    show (1 : ℝ) / (2 / (1 + 2 * s)) = (1 + 2 * s) / 2 by rw [one_div_div]] at hkey
  have hlog := log_lpNorm_interval e eY hψ hKpos hK hb h hΔ hdrop t ht
  have hnorm : ∀ j, ‖(Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) : ℂ)‖ =
      Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) :=
    fun j => Complex.norm_of_nonneg (Real.sqrt_nonneg _)
  have hsum0 :
      0 ≤ ∑ j, Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) ^ (2 / (1 + 2 * s)) :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hS : (∑ J : Fin n → T₃,
      ‖∏ k, (Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) (J k)) : ℂ)‖ ^
        (2 / (1 + 2 * s))) ^ ((1 + 2 * s) / 2) =
      (lpNorm s fun j => Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j)) ^ n := by
    rw [sum_norm_prod_rpow (2 / (1 + 2 * s))
      (fun j => (Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j) : ℂ)) n]
    simp only [hnorm, lpNorm]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsum0, ← Real.rpow_natCast,
      ← Real.rpow_mul hsum0, mul_comm (n : ℝ)]
  rw [hS] at hkey
  set Nb := lpNorm s fun j => Real.sqrt (bornProb eY b (complexModularFlow e ψ (t * I)) j)
    with hNb
  have hNb1 : 1 ≤ Nb := by
    rw [hNb]
    exact one_le_lpNorm_complexModularFlow e eY hψ hb hs₀ t
  have hNbe : Nb ≤ Real.exp (s * (h - Δ / 2)) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < Nb)]
    exact Real.exp_le_exp.2 hlog
  have hNbn : Nb ^ n ≤ Real.exp (s * (h - Δ / 2)) ^ n :=
    pow_le_pow_left₀ (by linarith) hNbe n
  have hM := B0031.margOf_posSemidef (piProdEquiv eY n) hσ
  have hS0 : 0 ≤ ∑ i, eigenvalues (B0031.margOf (piProdEquiv eY n) σ) i ^ (1 / (1 - 2 * s)) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (eigenvalues_nonneg_of_posSemidef hM i) _
  have hF1 : (∑ i, eigenvalues (B0031.margOf (piProdEquiv eY n) σ) i ^ (1 / (1 - 2 * s))) ^
      ((1 - 2 * s) / 2) ≤ Real.exp (-(n * (h - δ)) * s) := by
    refine (Real.rpow_le_rpow hS0 hY (by linarith)).trans (le_of_eq ?_)
    rw [← Real.exp_mul]
    congr 1
    field_simp
    ring
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ‖overlap e ψ σ (t * I)‖
      ≤ Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re *
          (∑ i, eigenvalues (B0031.margOf (piProdEquiv eY n) σ) i ^ (1 / (1 - 2 * s))) ^
            ((1 - 2 * s) / 2) * Nb ^ n := hkey
    _ ≤ Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re * Real.exp (-(n * (h - δ)) * s) *
          Real.exp (s * (h - Δ / 2)) ^ n :=
        mul_le_mul (mul_le_mul_of_nonneg_left hF1 (Real.sqrt_nonneg _)) hNbn
          (pow_nonneg (by linarith) n)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    _ ≤ Real.sqrt (overlap e ψ σ 0).re * Real.exp (-(n * (s * Δ / 4))) := by
        rw [overlap_zero, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.sqrt_nonneg _)
        have h1 : s * (Δ / 4) ≤ s * (Δ / 2 - δ) := mul_le_mul_of_nonneg_left (by linarith) hs₀.le
        have h2 := mul_le_mul_of_nonneg_left h1 hn
        nlinarith

end WindowUpper

end

end B0110
