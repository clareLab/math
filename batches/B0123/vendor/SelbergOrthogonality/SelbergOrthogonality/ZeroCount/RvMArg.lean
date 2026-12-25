module

public import PrimeNumberTheoremAnd.ResidueCalcOnRectangles
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section

noncomputable section

open Complex Filter Topology Set

namespace Selberg.ZeroCount

theorem logDeriv_local {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f s)
    (hn : analyticOrderAt f s ≠ ⊤) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv f z = (analyticOrderNatAt f s : ℂ) / (z - s) + h z := by
  set n := analyticOrderNatAt f s with hndef
  have hn' : analyticOrderAt f s = n := (Nat.cast_analyticOrderNatAt hn).symm
  obtain ⟨g, hg, hgs, hfg⟩ := (hf.analyticOrderAt_eq_natCast).mp hn'
  refine ⟨logDeriv g, ?_, ?_⟩
  · exact hg.deriv.div hg hgs
  · have hgnz : ∀ᶠ z in 𝓝 s, g z ≠ 0 := hg.continuousAt.eventually_ne hgs
    have hev : ∀ᶠ z in 𝓝 s, ∀ᶠ y in 𝓝 z, f y = (y - s) ^ n • g y := hfg.eventually_nhds
    have hgd : ∀ᶠ z in 𝓝 s, AnalyticAt ℂ g z := hg.eventually_analyticAt
    filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hgnz, nhdsWithin_le_nhds hgd,
      self_mem_nhdsWithin] with z h1 h2 h3 h4
    have hz : z - s ≠ 0 := sub_ne_zero.mpr h4
    have e1 : f =ᶠ[𝓝 z] fun y => (y - s) ^ n * g y := by
      filter_upwards [h1] with y hy
      rw [hy, smul_eq_mul]
    have hd : HasDerivAt (fun y => (y - s) ^ n * g y)
        ((n : ℂ) * (z - s) ^ (n - 1) * 1 * g z + (z - s) ^ n * deriv g z) z :=
      (((hasDerivAt_id z).sub_const s).pow n).mul h3.differentiableAt.hasDerivAt
    rw [logDeriv_apply, e1.deriv_eq, e1.eq_of_nhds, hd.deriv, logDeriv_apply]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]
      simp
    · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hk]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
      field_simp
      ring

theorem logDeriv_order {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f s)
    (hn : analyticOrderAt f s ≠ ⊤) :
    MeromorphicAt (logDeriv f) s ∧ (-1 : ℤ) ≤ meromorphicOrderAt (logDeriv f) s ∧
      (meromorphicOrderAt (logDeriv f) s < 0 ↔ f s = 0) ∧
      residue (logDeriv f) s = analyticOrderNatAt f s := by
  have hmero : MeromorphicAt (logDeriv f) s := by
    have : logDeriv f = deriv f / f := rfl
    rw [this]
    exact hf.deriv.meromorphicAt.div hf.meromorphicAt
  obtain ⟨h, hh, hev⟩ := logDeriv_local hf hn
  set n := analyticOrderNatAt f s with hndef
  have hzero : f s = 0 ↔ n ≠ 0 := by
    have h1 := hf.analyticOrderAt_eq_zero (f := f)
    have h2 : analyticOrderAt f s = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt hn).symm
    rw [h2] at h1
    constructor
    · intro h0 hn0
      rw [hn0] at h1
      exact (h1.mp rfl) h0
    · intro hn0
      by_contra h0
      exact hn0 (by exact_mod_cast h1.mpr h0)
  set G : ℂ → ℂ := fun z => (n : ℂ) + (z - s) * h z with hG
  have hGa : AnalyticAt ℂ G s := analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hh)
  have hGs : G s = n := by simp [hG]
  have hres : residue (logDeriv f) s = n := by
    apply residue_eq_of_tendsto
    have ht : Tendsto G (𝓝[≠] s) (𝓝 (n : ℂ)) := by
      rw [← hGs]
      exact hGa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzs
    have hz0 : z - s ≠ 0 := sub_ne_zero.mpr hzs
    rw [hz, hG]
    field_simp
  refine ⟨hmero, ?_, ?_, hres⟩
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have hcongr : logDeriv f =ᶠ[𝓝[≠] s] h := by
        filter_upwards [hev] with z hz
        rw [hz, h0]
        simp
      rw [meromorphicOrderAt_congr hcongr]
      exact le_trans (by exact_mod_cast (show (-1 : ℤ) ≤ 0 by norm_num)) hh.meromorphicOrderAt_nonneg
    · have : meromorphicOrderAt (logDeriv f) s = ((-1 : ℤ) : WithTop ℤ) := by
        rw [meromorphicOrderAt_eq_int_iff hmero]
        refine ⟨G, hGa, by rw [hGs]; exact_mod_cast hpos.ne', ?_⟩
        filter_upwards [hev, self_mem_nhdsWithin] with z hz hzs
        have hz0 : z - s ≠ 0 := sub_ne_zero.mpr hzs
        rw [hz, hG, smul_eq_mul, zpow_neg_one]
        field_simp
      rw [this]
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have hcongr : logDeriv f =ᶠ[𝓝[≠] s] h := by
        filter_upwards [hev] with z hz
        rw [hz, h0]
        simp
      rw [meromorphicOrderAt_congr hcongr]
      constructor
      · intro hlt
        exact absurd hh.meromorphicOrderAt_nonneg (not_le.mpr hlt)
      · intro h0'
        exact absurd h0 (hzero.mp h0')
    · have : meromorphicOrderAt (logDeriv f) s = ((-1 : ℤ) : WithTop ℤ) := by
        rw [meromorphicOrderAt_eq_int_iff hmero]
        refine ⟨G, hGa, by rw [hGs]; exact_mod_cast hpos.ne', ?_⟩
        filter_upwards [hev, self_mem_nhdsWithin] with z hz hzs
        have hz0 : z - s ≠ 0 := sub_ne_zero.mpr hzs
        rw [hz, hG, smul_eq_mul, zpow_neg_one]
        field_simp
      rw [this]
      constructor
      · intro _
        exact hzero.mpr hpos.ne'
      · intro _
        exact_mod_cast (show (-1 : ℤ) < 0 by norm_num)

theorem rect_arg {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hf : ∀ s ∈ Rectangle z w, AnalyticAt ℂ f s)
    (hn : ∀ s ∈ Rectangle z w, analyticOrderAt f s ≠ ⊤)
    (hb : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (hfin : (Rectangle z w ∩ {s | f s = 0}).Finite) :
    RectangleIntegral' (logDeriv f) z w = ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt f ρ : ℂ) := by
  have hP : Rectangle z w ∩ {s | meromorphicOrderAt (logDeriv f) s < 0} =
      Rectangle z w ∩ {s | f s = 0} := by
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hs, h⟩
      exact ⟨hs, (logDeriv_order (hf s hs) (hn s hs)).2.2.1.mp h⟩
    · rintro ⟨hs, h⟩
      exact ⟨hs, (logDeriv_order (hf s hs) (hn s hs)).2.2.1.mpr h⟩
  have hmero : MeromorphicOn (logDeriv f) (Rectangle z w) := fun s hs =>
    (logDeriv_order (hf s hs) (hn s hs)).1
  have hsimple : HasSimplePolesOn (logDeriv f) (Rectangle z w) := fun s hs =>
    (logDeriv_order (hf s hs) (hn s hs)).2.1
  have hdisj : Disjoint (RectangleBorder z w) {s | meromorphicOrderAt (logDeriv f) s < 0} := by
    rw [Set.disjoint_left]
    intro s hs hlt
    have hR := rectangleBorder_subset_rectangle z w hs
    exact hb s hs ((logDeriv_order (hf s hR) (hn s hR)).2.2.1.mp hlt)
  rw [RectangleIntegral'_eq_sumResiduesIn hre him hmero hdisj (hP ▸ hfin) hsimple, hP,
    sumResiduesIn]
  have hT := Finset.tsum_subtype' hfin.toFinset (fun ρ => residue (logDeriv f) ρ)
  rw [hfin.coe_toFinset] at hT
  rw [hT]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hρ' := hfin.mem_toFinset.mp hρ
  exact (logDeriv_order (hf ρ hρ'.1) (hn ρ hρ'.1)).2.2.2

end Selberg.ZeroCount
