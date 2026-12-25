module

public import B0042.Analytic
public import B0042.Bounds

@[expose] public section

namespace B0042

open Matrix Complex Statements
open scoped ComplexOrder

noncomputable section

section

variable {V T₁ T₂ T₃ T₄ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁] [Fintype T₂]
  [DecidableEq T₂] [Fintype T₃] [DecidableEq T₃] [Fintype T₄] [DecidableEq T₄]

private theorem scaled_norm_le {c b : ℝ} (hc : 0 < c) {w : ℂ} (h : ‖w‖ ≤ c * b) :
    ‖(c : ℂ)⁻¹ * w‖ ≤ b := by
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg hc.le]
  calc c⁻¹ * ‖w‖ ≤ c⁻¹ * (c * b) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)
    _ = b := inv_mul_cancel_left₀ hc.ne' b

private theorem scaled_norm_at_zero {O : ℝ} (hO : 0 < O) {w : ℂ} (hw : w = (O : ℂ)) :
    ‖(Real.sqrt O : ℂ)⁻¹ * w‖ = Real.sqrt O := by
  rw [hw, norm_mul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg O),
    Complex.norm_of_nonneg hO.le]
  calc (Real.sqrt O)⁻¹ * O = (Real.sqrt O)⁻¹ * (Real.sqrt O * Real.sqrt O) := by
        rw [Real.mul_self_sqrt hO.le]
    _ = Real.sqrt O := inv_mul_cancel_left₀ (Real.sqrt_pos.2 hO).ne' _

theorem overlap_decay (e : T₁ × T₂ ≃ V) (eY : T₃ × T₄ ≃ V) {ψ : V → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {K t₀ Δ h : ℝ} (hKpos : 0 < K) (hK : LogRatioLE (eig e ψ) K)
    {b : T₃ → T₃ → ℂ} (hb : IsONB b) (hΔ : 0 < Δ) (ht₀ : t₀ ≠ 0)
    (hdrop : shannon (bornProb eY b (modularFlow e ψ t₀)) ≤ h - Δ) (n : ℕ)
    (σ : Matrix (Fin n → V) (Fin n → V) ℂ) (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1)
    (hX : (B0031.margOf (piProdEquiv e n) σ * B0031.margOf (piProdEquiv e n) σ).trace.re ≤
      Real.exp (-(n * (vnEntropy e ψ - gap K t₀ Δ (Fintype.card T₃)))))
    (hY : (B0031.margOf (piProdEquiv eY n) σ * B0031.margOf (piProdEquiv eY n) σ).trace.re ≤
      Real.exp (-(n * (h - gap K t₀ Δ (Fintype.card T₃))))) :
    (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).im = 0 ∧
      0 ≤ (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re ∧
      (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re ≤
        Real.exp (-(decayRate K t₀ Δ (Fintype.card T₃) * n)) := by
  obtain ⟨him, hre⟩ := B0031.quad_real hσ (tpow ψ n)
  refine ⟨him, hre, ?_⟩
  have hDpos : 0 < Fintype.card T₃ := card_pos_of_unit eY hψ
  have hs₀ := sExp_pos hΔ hDpos
  have hτ := tau_pos hKpos ht₀ hΔ hDpos
  have hr := radius_pos hKpos ht₀ hΔ hDpos
  have hδ4 := gap_le_quarter hKpos ht₀ hΔ hDpos
  rcases hre.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact (Real.exp_pos _).le
  have hs : 0 < Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re := Real.sqrt_pos.2 hpos
  have hov : overlap e ψ σ 0 = ((star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re : ℂ) := by
    rw [overlap_zero]
    exact Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im, him])
  have hO : (overlap e ψ σ 0).re = (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re := by
    rw [overlap_zero]
  have hg : 0 < sExp Δ (Fintype.card T₃) * Δ / 4 := by positivity
  have hlin : ∀ z : ℂ, 0 ≤ z.re → ‖overlap e ψ σ z‖ ≤
      Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re * Real.exp (n * K * z.re) :=
    fun z hz => by
      rw [← hO, mul_assoc]
      exact norm_overlap_le e ψ hσ htr (sum_eig_exp_le_lin e hψ hK hz)
  have hquad : ∀ z : ℂ, 2 * |z.re| * K ≤ 1 → ‖overlap e ψ σ z‖ ≤
      Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re * Real.exp (n * K ^ 2 * z.re ^ 2) :=
    fun z hz => by
      rw [← hO, mul_assoc]
      exact norm_overlap_le e ψ hσ htr (sum_eig_exp_le_quad e hψ hK hz)
  have hright : ∀ y : ℝ, ‖overlap e ψ σ (1 / 4 + y * I)‖ ≤
      Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re *
        Real.exp (n * gap K t₀ Δ (Fintype.card T₃) / 4) :=
    fun y => by
      rw [← hO]
      exact norm_overlap_quarter e hψ hσ htr hX y
  have hint : ∀ t : ℝ, |t - t₀| ≤ tau K t₀ Δ (Fintype.card T₃) → ‖overlap e ψ σ (t * I)‖ ≤
      Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re *
        Real.exp (-(n * (sExp Δ (Fintype.card T₃) * Δ / 4))) :=
    fun t ht => by
      rw [← hO]
      exact norm_overlap_axis e eY hψ hKpos hK hb hΔ hdrop hσ htr hY hδ4 t ht
  have hpl := phragmen_lindelof_bound n K (sExp Δ (Fintype.card T₃) * Δ / 4)
    (gap K t₀ Δ (Fintype.card T₃)) t₀ (tau K t₀ Δ (Fintype.card T₃))
    (radius K t₀ Δ (Fintype.card T₃)) (gamma K t₀ Δ (Fintype.card T₃)) hKpos hg ht₀ hτ
    ((min_le_left _ _).trans (min_le_left _ _)) (tau_le_pi K t₀ Δ _) (gamma_eq K t₀ Δ _)
    (half_pos (gamma_pos hKpos ht₀ hΔ hDpos)).le le_rfl hr
    ((min_le_left _ _).trans (min_le_left _ _)) (radius_mul_sq hKpos) (radius_mul_le hKpos)
    (fun z => (Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re : ℂ)⁻¹ * overlap e ψ σ z)
    ((overlap_differentiable e ψ σ).const_mul _)
    (fun z hz => scaled_norm_le hs (hlin z hz))
    (fun z _ hz2 => scaled_norm_le hs (hquad z hz2))
    (fun y => scaled_norm_le hs (hright y))
    (fun t ht => scaled_norm_le hs (hint t ht))
  calc (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re
      = Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re *
          Real.sqrt (star (tpow ψ n) ⬝ᵥ (σ *ᵥ tpow ψ n)).re := (Real.mul_self_sqrt hre).symm
    _ ≤ Real.exp (-(n * (gamma K t₀ Δ (Fintype.card T₃) *
            radius K t₀ Δ (Fintype.card T₃) / 32))) *
          Real.exp (-(n * (gamma K t₀ Δ (Fintype.card T₃) *
            radius K t₀ Δ (Fintype.card T₃) / 32))) :=
        mul_self_le_mul_self (Real.sqrt_nonneg _) ((scaled_norm_at_zero hpos hov).symm.le.trans hpl)
    _ = Real.exp (-(decayRate K t₀ Δ (Fintype.card T₃) * n)) := by
        rw [← Real.exp_add]
        unfold decayRate
        congr 1
        ring

end

theorem purity_le_of_bound {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (S : Finset κ)
    {n : ℕ} {σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ} (hσ : σ.PosSemidef)
    (htr : σ.trace.re ≤ 1) {R : ℝ} (h : MarginalBound S σ R) :
    (marginal S σ * marginal S σ).trace.re ≤ Real.exp (-(n * R)) := by
  rcases h with h | h
  · exact h
  rw [marginal_eq] at h ⊢
  calc _ ≤ Real.exp (-(n * R)) * (B0031.margOf (piProdEquiv (idxEquiv S) n) σ).trace.re :=
        B0031.purity_le (B0031.margOf_posSemidef _ hσ) _ h
    _ ≤ Real.exp (-(n * R)) := by
        rw [B0031.trace_margOf]
        exact mul_le_of_le_one_right (Real.exp_pos _).le htr

theorem shannon_bornProb_eigv {V T₁ T₂ : Type*} [Fintype V] [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] (e : T₁ × T₂ ≃ V) (φ : V → ℂ) :
    shannon (bornProb e (eigv e φ) φ) = vnEntropy e φ := by
  unfold shannon vnEntropy bornProb
  exact Finset.sum_congr rfl fun j _ => by rw [← eig_eq_sqNorm]

theorem overlap_le_of_entropy_drop : Statements.EntropyDropDefeatsSmoothing := by
  intro κ _ _ d ψ X Y K t₀ Δ hψ hKpos hK hΔ hdrop D n σ hσ htr hPX hPY
  have ht₀ : t₀ ≠ 0 := by
    rintro rfl
    rw [flow_eq, modularFlow_zero] at hdrop
    linarith
  have hdrop' : shannon (bornProb (idxEquiv Y) (eigv (idxEquiv Y) (modularFlow (idxEquiv X) ψ t₀))
      (modularFlow (idxEquiv X) ψ t₀)) ≤ entropy Y ψ - Δ := by
    rw [shannon_bornProb_eigv]
    exact hdrop
  exact overlap_decay (idxEquiv X) (idxEquiv Y) hψ hKpos hK (isONB_eigv (idxEquiv Y) _) hΔ
    ht₀ hdrop' n σ hσ htr (purity_le_of_bound X hσ htr hPX) (purity_le_of_bound Y hσ htr hPY)

end

end B0042
