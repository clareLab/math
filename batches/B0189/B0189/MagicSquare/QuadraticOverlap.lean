module

public import B0189.Petz.ApproximationLower
public import B0189.MagicSquare.Threshold

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open Module
open scoped InnerProductSpace

section

variable {K d : ℕ}

set_option maxHeartbeats 300000 in
theorem exists_projections_of_layers_sq {G : Graph}
    (U : Fin G.n → Fin K → Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (W : Fin K → Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    {r : ℕ} (hr : ∀ v, r ≤ ∑ t, finrank ℂ (U v t)) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 2)
    (h : ∀ v t, ∀ z ∈ (W t)ᗮ, ‖(U v t).starProjection z‖ ≤ b * ‖z‖)
    (ho : ∀ v w, ¬ G.rel v w → ∀ t, U v t ⟂ U w t) :
    ∃ (m : ℕ) (P : Fin G.n → Matrix (Fin m) (Fin m) ℂ), m = ∑ t, finrank ℂ (W t) ∧
      (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) ∧
        ∀ v w, ¬ G.rel v w → ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ≤ 4 * b ^ 2 := by
  let V := fun v t => (U v t).map (W t).starProjection.toLinearMap
  have hc : ∀ v t, ∀ x ∈ U v t, ‖x - (W t).starProjection x‖ ≤ b * ‖x‖ :=
    fun v t _ hx => norm_sub_starProjection_le hb (h v t) hx
  have hv : ∀ v t, finrank ℂ (V v t) = finrank ℂ (U v t) :=
    fun v t => finrank_map_starProjection (by linarith : b < 1) (hc v t)
  let A := LinearMap.range (tensorFamily coordinateVector W)
  let B := fun v => LinearMap.range (tensorFamily coordinateVector (V v))
  have hBA : ∀ v, B v ≤ A := by
    rintro v _ ⟨x, rfl⟩
    have hV : ∀ t, V v t ≤ W t := by
      rintro t _ ⟨y, _, rfl⟩
      exact (W t).starProjection_apply_mem y
    exact ⟨fun t => ⟨x t, hV t (x t).2⟩, by rw [tensorFamily_apply, tensorFamily_apply]⟩
  have hdim : ∀ D : Fin K → Submodule ℂ (EuclideanSpace ℂ (Fin d)),
      finrank ℂ (LinearMap.range (tensorFamily coordinateVector D)) =
        ∑ t, finrank ℂ (D t) := fun D => by
    have hli : LinearIndependent ℂ (coordinateVector (K := K)) :=
      EuclideanSpace.orthonormal_single.linearIndependent
    rw [LinearMap.finrank_range_of_inj (tensorFamily_injective hli D), Module.finrank_pi_fintype]
  have hC : ∀ v, r ≤ finrank ℂ (B v) := by
    intro v
    unfold B
    rw [hdim]
    simpa only [hv] using hr v
  have hinner : ∀ v w, ¬ G.rel v w → ∀ x ∈ B v, ∀ y ∈ B w,
      ‖⟪x, y⟫_ℂ‖ ≤ 4 * b ^ 2 * ‖x‖ * ‖y‖ := by
    rintro v w hvw _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact inner_tensorFamily_le (V v) (V w) (by positivity) (fun t =>
      inner_map_starProjection_le_sq (ho v w hvw t) hb hb' (hc w t) (hc v t)) x y
  obtain ⟨P, hP, hPo⟩ := exists_projections_of_le A B hBA hC (by positivity) hinner
  exact ⟨_, P, hdim W, hP, hPo⟩

end

theorem exists_projections_of_powerTraceValues_sq {G : Graph} (hG : 0 < G.n)
    {q b c C : ℝ} (hq : 0 < q) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hc : c ∈ powerTraceValues q G.rel) (hC : c < C * (b ^ 2) ^ q) :
    ∃ (m r : ℕ) (P : Fin G.n → Matrix (Fin m) (Fin m) ℂ), 0 < r ∧
      (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) ∧ (m : ℝ) / r ≤ C ∧
        ∀ v w, ¬ G.rel v w → ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ≤ 4 * b ^ 2 := by
  have : Nonempty (Fin G.n) := ⟨⟨0, hG⟩⟩
  have hc0 := pos_of_mem_powerTraceValues hc
  obtain ⟨-, d, T, B, hd, hT, hB, ho, hcB⟩ := hc
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let β := (b ^ 2) ^ q
  have hβ : 0 < β := by unfold β; positivity
  have hC0 : 0 < C := pos_of_mul_pos_left (hc0.trans hC) hβ.le
  let M := (cfc (fun x : ℝ => x ^ q) T).trace.re
  have hM : 0 < M := re_trace_rpow_pos hT q
  let m := M / (C * β)
  have hm : 0 < m := by unfold m; positivity
  have hm' : m < M / c := div_lt_div_of_pos_left hM hc0 hC
  let h := (M / c - m) / d
  have hh : 0 < h := div_pos (sub_pos.2 hm') (by positivity)
  have he : m / h = M / c / h - d := by
    have hh' : h * d = M / c - m := div_mul_cancel₀ _ (by positivity)
    field_simp at hh' ⊢
    linarith
  let r := ⌈m / h⌉₊
  have hr : 0 < r := Nat.ceil_pos.2 (by positivity)
  let f := fun v => (cfc (fun x : ℝ => x ^ q) (B v)).trace.re
  obtain ⟨v₀, hv₀⟩ := Finite.exists_max f
  let K := ⌈f v₀ / h⌉₊
  have hK : ∀ v, f v ≤ K * h := fun v =>
    (hv₀ v).trans ((div_le_iff₀ hh).1 (Nat.le_ceil _))
  let s := fun t : Fin K => ((t : ℕ) + 1 : ℝ) * h
  have hs : ∀ t, 0 < s t := fun t => by unfold s; positivity
  let U := fun v t => spectralSubspace (hB v).1.1 q (s t)
  let W := fun t => spectralSubspace hT.1 q (β * s t)
  have hdim : ∀ v, r ≤ ∑ t, finrank ℂ (U v t) := by
    intro v
    refine Nat.ceil_le.2 ?_
    rw [he]
    have h1 : M / c ≤ f v := (div_le_iff₀ hc0).2 (by rw [mul_comm]; exact hcB v)
    refine le_trans ?_ (le_sum_finrank_spectralSubspace (hB v).1 K hh (q := q) (hK v))
    change M / c / h - d ≤ f v / h - d
    gcongr
  have hW : (↑(∑ t, finrank ℂ (W t)) : ℝ) ≤ M / (β * h) := by
    have he' : ∀ t : Fin K, β * s t = ((t : ℕ) + 1 : ℝ) * (β * h) :=
      fun t => by unfold s; ring
    have heW : W = fun t : Fin K => spectralSubspace hT.1 q
        (((t : ℕ) + 1 : ℝ) * (β * h)) := by
      funext t
      unfold W
      rw [he']
    rw [heW]
    exact sum_finrank_spectralSubspace_le hT.posSemidef K (mul_pos hβ hh) q
  have horth : ∀ v w, ¬ G.rel v w → ∀ t, U v t ⟂ U w t := by
    intro v w hvw t
    have hz : (B v)ᴴ * B w = 0 := by rw [(hB v).1.1.eq, ho v w hvw]
    exact (isOrtho_range hz).mono (spectralSubspace_le_range (hB v).1 hq (hs t))
      (spectralSubspace_le_range (hB w).1 hq (hs t))
  obtain ⟨N, P, hN, hP, hPo⟩ := exists_projections_of_layers_sq U W hdim hb.le hb'
    (fun v t => norm_starProjection_spectralSubspace (hB v).1 hT.posSemidef (hB v).2
      hq (hs t) hb.le) horth
  refine ⟨N, r, P, hr, hP, ?_, hPo⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < r), hN]
  calc _ ≤ M / (β * h) := hW
    _ = C * (m / h) := by unfold m; field_simp
    _ ≤ C * r := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hC0.le

end B0189

end
