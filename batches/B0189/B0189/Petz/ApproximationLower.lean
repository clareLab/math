module

public import B0189.Petz.SpectralCounting
public import B0189.Petz.OrthogonalSum
public import B0189.Petz.ApproximationUpper

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open Module
open scoped InnerProductSpace

theorem exists_projections_of_powerTraceValues {G : Graph} (hG : 0 < G.n)
    {q b c C : ℝ} (hq : 0 < q) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hc : c ∈ powerTraceValues q G.rel) (hC : c < C * (b ^ 2) ^ q) :
    ∃ (m r : ℕ) (P : Fin G.n → Matrix (Fin m) (Fin m) ℂ), 0 < r ∧
      (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) ∧ (m : ℝ) / r ≤ C ∧
        ∀ v w, ¬ G.rel v w → ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ≤ 4 * b := by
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
  obtain ⟨N, P, hN, hP, hPo⟩ := exists_projections_of_layers U W hdim hb.le hb'
    (fun v t => norm_starProjection_spectralSubspace (hB v).1 hT.posSemidef (hB v).2
      hq (hs t) hb.le) horth
  refine ⟨N, r, P, hr, hP, ?_, hPo⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < r), hN]
  calc _ ≤ M / (β * h) := hW
    _ = C * (m / h) := by unfold m; field_simp
    _ ≤ C * r := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hC0.le

end B0189

end
