module

public import B0191.Hyperlinear.CovarianceObjective

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

theorem exists_maximum_level {E : Type*} [TopologicalSpace E] {K : Set E}
    (hk : IsCompact K) {b r : ℝ} (hb : 0 < b) (f : ℝ × E → ℝ)
    (hf : ∀ t ∈ Set.Icc 0 b, ∀ x ∈ K, ContinuousAt f (t, x))
    (h₀ : ∃ x ∈ K, r < f (0, x)) (h₁ : ∀ x ∈ K, f (b, x) < r) :
    ∃ c ∈ Set.Ioo 0 b, ∃ x ∈ K, f (c, x) = r ∧ ∀ y ∈ K, f (c, y) ≤ r := by
  let T := Set.Icc 0 b ×ˢ K
  have ht : IsCompact T := isCompact_Icc.prod hk
  let : CompactSpace T := isCompact_iff_compactSpace.mp ht
  have hc : Continuous (fun p : T => f p.val) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hp : ContinuousAt f p.val := hf _ p.property.1 _ p.property.2
    exact hp.comp continuous_subtype_val.continuousAt
  obtain ⟨y, hy, hl⟩ := h₀
  let F : Set T := {p | r ≤ f p.val}
  have hF : IsCompact F := (isClosed_le continuous_const hc).isCompact
  have hne : F.Nonempty := ⟨⟨(0, y), ⟨le_rfl, hb.le⟩, hy⟩, hl.le⟩
  obtain ⟨p, hp, hm⟩ := hF.exists_isMaxOn hne
    (show ContinuousOn (fun p : T => p.val.1) F from
      (continuous_fst.comp continuous_subtype_val).continuousOn)
  let c := p.val.1
  let x := p.val.2
  have hx : x ∈ K := p.property.2
  have hc₀ : 0 ≤ c := p.property.1.1
  have hc₁ : c < b := by
    refine lt_of_le_of_ne p.property.1.2 ?_
    intro he
    have hu : r ≤ f (c, x) := hp
    rw [he] at hu
    exact (h₁ _ hx).not_ge hu
  have hu (z) (hz : z ∈ K) : f (c, z) ≤ r := by
    by_contra! h
    let g (t : ℝ) := (t, z)
    have hg : ContinuousAt g c := continuousAt_id.prodMk continuousAt_const
    have hfg : ContinuousAt f (g c) := hf c ⟨hc₀, hc₁.le⟩ z hz
    have he : ContinuousAt (fun t => f (t, z)) c := hfg.comp hg
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] c, c < t := self_mem_nhdsWithin
    have hs : ∀ᶠ t : ℝ in 𝓝[>] c, t < b :=
      (eventually_lt_nhds hc₁).filter_mono nhdsWithin_le_nhds
    have hr : ∀ᶠ t : ℝ in 𝓝[>] c, r < f (t, z) :=
      (he.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, hct, htb, hrt⟩ := (hpos.and (hs.and hr)).exists
    let q : T := ⟨(t, z), ⟨hc₀.trans hct.le, htb.le⟩, hz⟩
    exact hct.not_ge (hm (show q ∈ F from hrt.le))
  have hc' : 0 < c := by
    refine lt_of_le_of_ne hc₀ ?_
    intro he
    exact hl.not_ge (he.symm ▸ hu y hy)
  exact ⟨c, ⟨hc', hc₁⟩, x, hx, le_antisymm (hu x hx) hp, hu⟩

theorem exists_covariance_maximum {d : ℕ} (hd : 0 < d) {G : Type} (S : Finset G)
    (U : G → UnitaryMatrix d) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ c ∈ Set.Ioo (0 : ℝ) (4 * d), ∃ D, covarianceBounds S U ε D ∧
      covarianceObjective c D = 3 * d / 2 ∧
      ∀ B, covarianceBounds S U ε B → covarianceObjective c B ≤ 3 * d / 2 := by
  have h : 0 < (d : ℝ) := by exact_mod_cast hd
  refine exists_maximum_level (isCompact_covarianceBounds hd S U hε)
    (by positivity : 0 < 4 * (d : ℝ))
    (fun p => covarianceObjective p.1 p.2)
    (fun _ hc _ hD => continuousAt_covarianceObjective hc.1 hD.1) ?_ ?_
  · refine ⟨_, identity_covarianceBounds S U hε, ?_⟩
    dsimp only
    rw [covarianceObjective_zero, identity_covariance_trace hd]
    linarith
  · intro B hB
    change covarianceBounds S U ε B at hB
    have ht := covarianceBounds_trace_le hd hε hB
    have hh := covarianceObjective_upper (show 0 ≤ 4 * (d : ℝ) by positivity) hB.1
    rw [Nat.cast_mul] at hh
    dsimp only
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4 * (d : ℝ) by positivity)
    nlinarith only [hh, mul_le_mul_of_nonneg_left ht h.le, sq_pos_of_pos h]

end

end B0191
