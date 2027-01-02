module

public import B0189.ApproximateRank.Cut
public import B0189.Petz.LimitRadius

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open Module
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem norm_starProjection_le_of_inner (U : Submodule ℂ E) (x : E) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ y ∈ U, ‖⟪x, y⟫_ℂ‖ ≤ b * ‖y‖) : ‖U.starProjection x‖ ≤ b := by
  have he := Submodule.starProjection_inner_eq_zero x _ (U.starProjection_apply_mem x)
  rw [inner_sub_left, sub_eq_zero] at he
  have h1 := h _ (U.starProjection_apply_mem x)
  rw [he, inner_self_eq_norm_sq_to_K] at h1
  simp at h1
  nlinarith [norm_nonneg (U.starProjection x)]

theorem exists_projections_of_inner {G : Graph} (U : Fin G.n → Submodule ℂ E)
    {r : ℕ} (hr : ∀ v, r ≤ finrank ℂ (U v)) {ε : ℝ} (hε : 0 ≤ ε)
    (ho : ∀ v w, ¬ G.rel v w → ∀ x ∈ U v, ∀ y ∈ U w, ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖) :
    ∃ P : Fin G.n → Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ,
      (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) ∧
        ∀ v w, ¬ G.rel v w → ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ≤ ε := by
  let e := (stdOrthonormalBasis ℂ E).repr
  choose L hL hdim using fun v => exists_le_finrank_eq (U v) (hr v)
  let V := fun v => (L v).map e.toLinearEquiv.toLinearMap
  have hV : ∀ v, finrank ℂ (V v) = r := fun v =>
    (LinearEquiv.finrank_map_eq e.toLinearEquiv (L v)).trans (hdim v)
  refine ⟨fun v => (toEuclideanCLM (𝕜 := ℂ) (n := Fin (finrank ℂ E))).symm
    (V v).starProjection, fun v => ⟨isStarProjection_starProjection.map _,
    by rw [rank_starProjection, hV]⟩, fun v w hvw => ?_⟩
  rw [map_mul, StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x => ?_
  rw [mul_apply_eq_comp]
  refine norm_starProjection_le_of_inner _ _ (by positivity) ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, he⟩ := (V w).starProjection_apply_mem x
  have hle := (V w).norm_starProjection_apply_le x
  rw [← he] at hle ⊢
  change ‖e z‖ ≤ ‖x‖ at hle
  change ‖⟪e z, e y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖e y‖
  rw [e.inner_map_map, e.norm_map, norm_inner_symm]
  rw [e.norm_map] at hle
  exact (ho v w hvw y (hL v hy) z (hL w hz)).trans (by
    rw [mul_right_comm]; gcongr)

theorem norm_sub_starProjection_le {U W : Submodule ℂ E} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z ∈ Wᗮ, ‖U.starProjection z‖ ≤ b * ‖z‖)
    {x : E} (hx : x ∈ U) : ‖x - W.starProjection x‖ ≤ b * ‖x‖ := by
  let z := x - W.starProjection x
  have hz : z ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have he : ⟪z, x⟫_ℂ = ⟪z, z⟫_ℂ := by
    conv_rhs =>
      arg 2
      unfold z
    rw [inner_sub_right, Submodule.starProjection_inner_eq_zero x _ (W.starProjection_apply_mem x),
      sub_zero]
  have he' := Submodule.starProjection_inner_eq_zero z _ hx
  rw [inner_sub_left, sub_eq_zero, he] at he'
  have h1 := (norm_inner_le_norm (𝕜 := ℂ) (U.starProjection z) x).trans
    (mul_le_mul_of_nonneg_right (h z hz) (norm_nonneg x))
  rw [← he', inner_self_eq_norm_sq_to_K, mul_right_comm b] at h1
  simp at h1
  change ‖z‖ ≤ b * ‖x‖
  nlinarith [norm_nonneg z, mul_nonneg hb (norm_nonneg x)]

theorem finrank_map_starProjection {U W : Submodule ℂ E} {b : ℝ} (hb : b < 1)
    (h : ∀ x ∈ U, ‖x - W.starProjection x‖ ≤ b * ‖x‖) :
    finrank ℂ (U.map W.starProjection.toLinearMap) = finrank ℂ U := by
  have he : LinearMap.range (W.starProjection.toLinearMap.comp U.subtype) =
      U.map W.starProjection.toLinearMap := by rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← he]
  apply LinearMap.finrank_range_of_inj
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  change W.starProjection (x : E) = 0 at hx
  have h1 := h x x.2
  rw [hx, sub_zero] at h1
  exact Subtype.ext (norm_eq_zero.mp (by nlinarith [norm_nonneg (x : E)]))

theorem inner_map_starProjection_le {U V W : Submodule ℂ E} (ho : U ⟂ V)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 2)
    (h : ∀ y ∈ V, ‖y - W.starProjection y‖ ≤ b * ‖y‖)
    (h' : ∀ x ∈ U, ‖x - W.starProjection x‖ ≤ b * ‖x‖) :
    ∀ x ∈ U.map W.starProjection.toLinearMap, ∀ y ∈ V.map W.starProjection.toLinearMap,
      ‖⟪x, y⟫_ℂ‖ ≤ 4 * b * ‖x‖ * ‖y‖ := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change ‖⟪W.starProjection x, W.starProjection y⟫_ℂ‖ ≤
    4 * b * ‖W.starProjection x‖ * ‖W.starProjection y‖
  have hx' : ‖x‖ ≤ 2 * ‖W.starProjection x‖ := by
    nlinarith [norm_sub_norm_le x (W.starProjection x), h' x hx, norm_nonneg x]
  have hy' : ‖y‖ ≤ 2 * ‖W.starProjection y‖ := by
    nlinarith [norm_sub_norm_le y (W.starProjection y), h y hy, norm_nonneg y]
  have he := Submodule.starProjection_inner_eq_zero x _ (W.starProjection_apply_mem y)
  rw [inner_sub_left, sub_eq_zero] at he
  have h1 := norm_inner_le_norm (𝕜 := ℂ) x (y - W.starProjection y)
  rw [inner_sub_right, ho.inner_eq hx hy, zero_sub, norm_neg, he] at h1
  refine h1.trans ?_
  calc _ ≤ (2 * ‖W.starProjection x‖) * (b * (2 * ‖W.starProjection y‖)) :=
        mul_le_mul hx' ((h y hy).trans (by gcongr)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end B0189

end
