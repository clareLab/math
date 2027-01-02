module

public import B0189.Petz.ApproximationLower

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

theorem mem_approximateValues_of_radius_le {G : Graph} {c : ℝ}
    (h : ∀ a : ℝ, 2 ≤ a → petzRenyiRadius a G ≤ c) : c ∈ approximateValues G := by
  have hc : 0 ≤ c := le_trans (le_csInf (radiusValues_nonempty 2 G) fun _ hx => hx.1) (h 2 le_rfl)
  refine ⟨hc, fun ε hε => ?_⟩
  rcases Nat.eq_zero_or_pos G.n with hG | hG
  · have := isEmpty_fin_of_eq_zero hG
    exact ⟨0, 1, fun v => isEmptyElim v, one_pos, fun v => isEmptyElim v,
      by simp; linarith, fun v => isEmptyElim v⟩
  let b := min (ε / 4) (1 / 2)
  have hb : 0 < b := lt_min (by positivity) (by norm_num)
  have hb' : b ≤ 1 / 2 := min_le_right _ _
  have hbε : 4 * b ≤ ε := by linarith [show b ≤ ε / 4 from min_le_left _ _]
  have hsub : Tendsto (fun a : ℝ => a - 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun u => ⟨u + 1, fun a ha => by linarith⟩
  have ht : Tendsto (fun a : ℝ => (c + ε) * (b ^ 2) ^ (a - 1)⁻¹) atTop (𝓝 (c + ε)) := by
    have ht' := (Real.continuousAt_const_rpow (pow_pos hb 2).ne').tendsto.comp
      (tendsto_inv_atTop_zero.comp hsub)
    rw [Real.rpow_zero] at ht'
    simpa only [Function.comp_apply, mul_one] using ht'.const_mul (c + ε)
  obtain ⟨a, ha, ha'⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (ht.eventually (lt_mem_nhds (show c < c + ε by linarith)))).exists
  have hlt : sInf (powerTraceValues (a - 1)⁻¹ G.rel) < (c + ε) * (b ^ 2) ^ (a - 1)⁻¹ := by
    rw [← petzRenyiRadius_eq_sInf_powerTraceValues (by linarith : 1 < a)]
    exact (h a ha).trans_lt ha'
  have hq : 0 < (a - 1)⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨u, hu, hu'⟩ := exists_lt_of_csInf_lt (powerTraceValues_nonempty hq G.refl) hlt
  obtain ⟨m, r, P, hr, hP, hcost, hPo⟩ :=
    exists_projections_of_powerTraceValues hG hq hb hb' hu hu'
  exact ⟨m, r, P, hr, hP, hcost, fun v w hvw => (hPo v w hvw).trans hbε⟩

theorem tendsto_petzRenyiRadius (G : Graph) :
    Tendsto (fun a : ℝ => petzRenyiRadius a G) atTop
      (𝓝 (complementApproximateProjectiveRank G)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have he : ∃ a : ℝ, 2 ≤ a ∧ c < petzRenyiRadius a G := by
      by_contra! h
      exact hc.not_ge (csInf_le (approximateValues_bddBelow G)
        (mem_approximateValues_of_radius_le h))
    obtain ⟨a, ha, ha'⟩ := he
    filter_upwards [eventually_ge_atTop a] with t ht
    exact ha'.trans_le (petzRenyiRadius_mono (by linarith) ht G)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with a ha
    exact (petzRenyiRadius_le_complementApproximateProjectiveRank ha G).trans_lt hc

theorem mem_asymptoticSpectrum_of_tendsto {R : Graph → Graph → Prop}
    {φ : ℝ → Graph → ℝ} {ψ : Graph → ℝ}
    (h : ∀ᶠ a in atTop, φ a ∈ asymptoticSpectrum R)
    (ht : ∀ G, Tendsto (fun a => φ a G) atTop (𝓝 (ψ G))) :
    ψ ∈ asymptoticSpectrum R := by
  refine ⟨?_, fun G H => ?_, fun G H => ?_, fun G H hGH => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (ht _) tendsto_const_nhds
      (h.mono fun _ ha => ha.1)
  · exact tendsto_nhds_unique_of_eventuallyEq (ht _) ((ht G).add (ht H))
      (h.mono fun _ ha => ha.2.1 G H)
  · exact tendsto_nhds_unique_of_eventuallyEq (ht _) ((ht G).mul (ht H))
      (h.mono fun _ ha => ha.2.2.1 G H)
  · exact le_of_tendsto_of_tendsto (ht G) (ht H) (h.mono fun _ ha => ha.2.2.2 G H hGH)

theorem approximateProjectiveRankLimit : ApproximateProjectiveRankLimit :=
  ⟨fun _ _ ha hab => petzRenyiRadius_mono ha hab, tendsto_petzRenyiRadius,
    mem_asymptoticSpectrum_of_tendsto
      ((eventually_ge_atTop (2 : ℝ)).mono fun _ ha => petzRenyiRadius_mem_asymptoticSpectrum ha)
      tendsto_petzRenyiRadius⟩

end B0189

end
