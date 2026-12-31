module

public import B0197.Profile.Atoms
public import B0197.Product.LayerBounds

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ}

theorem pushforward_pushforward (τ₁ τ₂ : Heis k ≃ₜ Heis k) (Λ : StrongDual ℝ (HorizontalFields k)) :
    pushforward τ₂ (pushforward τ₁ Λ) = pushforward (τ₁.trans τ₂) Λ :=
  ContinuousLinearMap.ext fun _ => congrArg Λ (ZeroAtInftyContinuousMap.ext fun _ => rfl)

theorem pushforward_congr {τ τ' : Heis k ≃ₜ Heis k} (h : ∀ x, τ x = τ' x)
    (Λ : StrongDual ℝ (HorizontalFields k)) : pushforward τ Λ = pushforward τ' Λ :=
  ContinuousLinearMap.ext fun G => congrArg Λ (ZeroAtInftyContinuousMap.ext fun x => by
    show G (τ x) = G (τ' x)
    rw [h])

def relativeShift (x x' : Heis k) (m : ℤ) : Heis k := dilation ((2 : ℝ) ^ (-m)) (x'⁻¹ * x)

theorem coordinateMap_eq_affine (x x' : Heis k) (m m' : ℤ) (y : Heis k) :
    coordinateMap x' m' y = affineHomeomorph (relativeShift x x' m)
      (zpow_ne_zero (m - m') (two_ne_zero : (2 : ℝ) ≠ 0)) (coordinateMap x m y) := by
  rw [affineHomeomorph_apply, coordinateMap_apply, coordinateMap_apply, relativeShift,
    ← dilation_mul, dilation_dilation, ← zpow_add₀ two_ne_zero,
    show m - m' + -m = -m' by ring, mul_assoc, mul_inv_cancel_left]

theorem pushforward_coordinateMap_eq (x x' : Heis k) (m m' : ℤ)
    (Λ : StrongDual ℝ (HorizontalFields k)) :
    pushforward (coordinateMap x' m') Λ = pushforward (affineHomeomorph (relativeShift x x' m)
      (zpow_ne_zero (m - m') (two_ne_zero : (2 : ℝ) ≠ 0))) (pushforward (coordinateMap x m) Λ) := by
  rw [pushforward_pushforward]
  exact pushforward_congr (fun y => coordinateMap_eq_affine x x' m m' y) Λ

def invHomeomorph (k : ℕ) : Heis k ≃ₜ Heis k where
  toFun g := g⁻¹
  invFun g := g⁻¹
  left_inv g := inv_inv g
  right_inv g := inv_inv g
  continuous_toFun := continuous_inv_heis
  continuous_invFun := continuous_inv_heis

theorem tendsto_pullback_affine [Fact (0 < k)] {c : ℝ} (hc : c ≠ 0) {g : ℕ → Heis k}
    {g₀ : Heis k} (hg : Tendsto g atTop (𝓝 g₀)) (H : HorizontalFields k) :
    Tendsto (fun n => pullback (affineHomeomorph (g n) hc) H) atTop
      (𝓝 (pullback (affineHomeomorph g₀ hc) H)) := by
  set H' : HorizontalFields k := pullback (invHomeomorph k) (pullback (affineHomeomorph 1 hc) H)
  have hH' : ∀ g y : Heis k, pullback (affineHomeomorph g hc) H y = H' (y⁻¹ * g⁻¹) := by
    intro g y
    show H (dilation c (g * y)) = H (dilation c (1 * (y⁻¹ * g⁻¹)⁻¹))
    rw [one_mul, mul_inv_rev, inv_inv, inv_inv]
  have hinv : Tendsto (fun n => (g n)⁻¹) atTop (𝓝 g₀⁻¹) :=
    (continuous_inv_heis.tendsto g₀).comp hg
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hH⟩ := Metric.uniformContinuous_iff.1
    (ZeroAtInftyContinuousMap.uniformContinuous H') (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hinv δ hδ
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (norm_zeroAtInfty_le (half_pos hε).le fun y => ?_) (half_lt_self hε)
  rw [sub_apply, hH', hH', ← dist_eq_norm]
  refine (hH ?_).le
  rw [dist_eq_heisDist, heisDist_mul_left, ← dist_eq_heisDist]
  exact hN n hn

theorem tendsto_pushforward_of_comparable [Fact (0 < k)]
    {Λ : ℕ → StrongDual ℝ (HorizontalFields k)} {M : ℝ} (hM : ∀ n, ‖Λ n‖ ≤ M)
    {L : StrongDual ℝ (HorizontalFields k)} {c : ℝ} (hc : c ≠ 0) {g : ℕ → Heis k}
    {g₀ : Heis k} (hg : Tendsto g atTop (𝓝 g₀))
    (hL : ∀ G, Tendsto (fun n => Λ n G) atTop (𝓝 (L G))) (G : HorizontalFields k) :
    Tendsto (fun n => pushforward (affineHomeomorph (g n) hc) (Λ n) G) atTop
      (𝓝 (pushforward (affineHomeomorph g₀ hc) L G)) := by
  rw [show pushforward (affineHomeomorph g₀ hc) L G = L (pullback (affineHomeomorph g₀ hc) G) from
    rfl]
  have h1 := hL (pullback (affineHomeomorph g₀ hc) G)
  have h2 := tendsto_pullback_affine hc hg G
  rw [tendsto_iff_norm_sub_tendsto_zero] at h2
  have hM0 : 0 ≤ M := (norm_nonneg (Λ 0)).trans (hM 0)
  have h3 : Tendsto (fun n => Λ n (pullback (affineHomeomorph (g n) hc) G -
      pullback (affineHomeomorph g₀ hc) G)) atTop (𝓝 0) := by
    have h4 := h2.const_mul M
    rw [mul_zero] at h4
    refine squeeze_zero_norm (fun n => ?_) h4
    exact ((Λ n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))
  have h5 := h1.add h3
  rw [add_zero] at h5
  refine h5.congr fun n => ?_
  rw [map_sub, add_sub_cancel]
  rfl

end

end B0197
