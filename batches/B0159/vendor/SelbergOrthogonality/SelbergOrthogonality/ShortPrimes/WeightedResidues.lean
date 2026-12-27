module

public import PrimeNumberTheoremAnd.StrongPNT
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import SelbergOrthogonality.ZeroCount.RvMArg

@[expose] public section

noncomputable section
open Complex Set Metric Filter Topology
open scoped Classical BigOperators

namespace Selberg.ShortPrimes

theorem re_eq_half_of_riemannZeta_eq_zero (hRH : _root_.RiemannHypothesis) {s : ℂ}
    (hpos : 0 < s.re) (hs1 : s ≠ 1) (hs : riemannZeta s = 0) : s.re = 1 / 2 := by
  apply hRH s hs _ hs1
  rintro ⟨n, hn⟩
  have hh := congrArg Complex.re hn
  simp at hh
  linarith

private theorem neg_weighted_logDeriv {f g : ℂ → ℂ} {s : ℂ}
    (hf : AnalyticAt ℂ f s) (hn : analyticOrderAt f s ≠ ⊤) (hg : AnalyticAt ℂ g s) :
    MeromorphicAt (fun z => -logDeriv f z * g z) s ∧
      (-1 : ℤ) ≤ meromorphicOrderAt (fun z => -logDeriv f z * g z) s ∧
      (meromorphicOrderAt (fun z => -logDeriv f z * g z) s < 0 → f s = 0) ∧
      residue (fun z => -logDeriv f z * g z) s = -((analyticOrderNatAt f s : ℂ) * g s) := by
  obtain ⟨hm, hsimple, hpole, _⟩ := ZeroCount.logDeriv_order hf hn
  have horder : meromorphicOrderAt (fun z => -logDeriv f z * g z) s =
      meromorphicOrderAt (logDeriv f) s + meromorphicOrderAt g s := by
    change meromorphicOrderAt (-logDeriv f * g) s = _
    rw [meromorphicOrderAt_mul hm.neg hg.meromorphicAt, ← meromorphicOrderAt_neg]
  refine ⟨hm.neg.mul hg.meromorphicAt, ?_, ?_, ?_⟩
  · rw [horder]
    exact hsimple.trans (le_add_of_nonneg_right hg.meromorphicOrderAt_nonneg)
  · intro h
    apply hpole.mp
    rw [horder] at h
    exact lt_of_le_of_lt (le_add_of_nonneg_right hg.meromorphicOrderAt_nonneg) h
  · obtain ⟨a, ha, hev⟩ := ZeroCount.logDeriv_local hf hn
    apply residue_eq_of_tendsto
    have hc : ContinuousAt (fun z : ℂ => -((analyticOrderNatAt f s : ℂ) + (z - s) * a z) * g z) s :=
      (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul ha.continuousAt)).neg.mul
        hg.continuousAt
    have ht : Tendsto (fun z : ℂ => -((analyticOrderNatAt f s : ℂ) + (z - s) * a z) * g z)
        (𝓝[≠] s) (𝓝 (-((analyticOrderNatAt f s : ℂ) * g s))) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [hev, self_mem_nhdsWithin] with z hz hzs
    have hz0 : z - s ≠ 0 := sub_ne_zero.mpr hzs
    rw [hz]
    field_simp

private theorem residue_nonpole {f : ℂ → ℂ} {s : ℂ}
    (hf : MeromorphicAt f s) (hord : 0 ≤ meromorphicOrderAt f s) : residue f s = 0 := by
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf hord
  have hs : Tendsto (fun z : ℂ => z - s) (𝓝[≠] s) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  apply residue_eq_of_tendsto
  simpa using hs.mul hc

theorem exists_W_uniform (hRH : _root_.RiemannHypothesis)
    {F : ℝ → ℝ} (diffF : ContDiff ℝ 1 F) (suppF : F.support ⊆ Icc (1 / 2) 2)
    (Fnonneg : ∀ x > 0, 0 ≤ F x) (mass_one : ∫ x in Ioi 0, F x / x = 1) {T : ℝ} (hT : 0 < T)
    (hT0 : ∀ s : ℂ, s.re = 1 / 2 → |s.im| = T → riemannZeta s ≠ 0) :
    ∃ W : Multiset ℂ, (∀ ρ ∈ W, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T) ∧
      (∀ ρ, (W.count ρ : ℕ∞) ≤ analyticOrderAt riemannZeta ρ) ∧
      ∀ ε X : ℝ, 0 < ε → ε < 1 → 0 < X →
      HIntegral (SmoothedChebyshevIntegrand F ε X) (1 / 4) (3 / 4) (-T) -
        HIntegral (SmoothedChebyshevIntegrand F ε X) (1 / 4) (3 / 4) T +
        VIntegral (SmoothedChebyshevIntegrand F ε X) (3 / 4) (-T) T -
        VIntegral (SmoothedChebyshevIntegrand F ε X) (1 / 4) (-T) T =
      -(2 * Real.pi * I *
        (W.map fun ρ ↦ mellin (fun x ↦ (Smooth1 F ε x : ℂ)) ρ * (X : ℂ) ^ ρ).sum) := by
  let z : ℂ := (1 / 4 : ℝ) - T * I
  let w : ℂ := (3 / 4 : ℝ) + T * I
  have hzre : z.re = 1 / 4 := by simp [z]
  have hzim : z.im = -T := by simp [z]
  have hwre : w.re = 3 / 4 := by simp [w]
  have hwim : w.im = T := by simp [w]
  have hre : z.re ≤ w.re := by rw [hzre, hwre]; norm_num
  have him : z.im ≤ w.im := by rw [hzim, hwim]; linarith
  have hmem (s : ℂ) : s ∈ Rectangle z w ↔
      (1 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 3 / 4 ∧ -T ≤ s.im ∧ s.im ≤ T := by
    rw [mem_Rect hre him, hzre, hwre, hzim, hwim]
  have hpos (s : ℂ) (hs : s ∈ Rectangle z w) : 0 < s.re := by
    linarith [(hmem s).1 hs |>.1]
  have hs1 (s : ℂ) (hs : s ∈ Rectangle z w) : s ≠ 1 := by
    intro h
    have hh := (hmem s).1 hs |>.2.1
    rw [h] at hh
    norm_num at hh
  let U : Set ℂ := {1}ᶜ
  have han : AnalyticOnNhd ℂ riemannZeta U := fun s hs => analyticAt_riemannZeta hs
  have hU : IsPreconnected U := (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have h2ne : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hord (s : ℂ) (hs : s ∈ Rectangle z w) : analyticOrderAt riemannZeta s ≠ ⊤ := by
    apply han.analyticOrderAt_ne_top_of_isPreconnected hU h2 (hs1 s hs)
    rw [(han 2 h2).analyticOrderAt_eq_zero.mpr h2ne]
    exact ENat.zero_ne_top
  have hfin : (Rectangle z w ∩ {s | riemannZeta s = 0}).Finite := by
    by_contra hnf
    obtain ⟨s, hs, hacc⟩ := (show (Rectangle z w ∩ {s | riemannZeta s = 0}).Infinite from hnf).exists_accPt_of_subset_isCompact
      (IsCompact.reProdIm isCompact_uIcc isCompact_uIcc) inter_subset_left
    have heq : EqOn riemannZeta 0 U := by
      apply han.eqOn_zero_of_preconnected_of_mem_closure hU (hs1 s hs)
      simp only [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]
      exact hacc.mono (principal_mono.mpr fun _ h => h.2)
    exact h2ne (heq h2)
  have hcritical (s : ℂ) (hs : s ∈ Rectangle z w) (hzero : riemannZeta s = 0) : s.re = 1 / 2 :=
    re_eq_half_of_riemannZeta_eq_zero hRH (hpos s hs) (hs1 s hs) hzero
  have hb (s : ℂ) (hs : s ∈ RectangleBorder z w) : riemannZeta s ≠ 0 := by
    intro hzero
    have hR := rectangleBorder_subset_rectangle z w hs
    have hc := hcritical s hR hzero
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, hzre, hzim, hwre, hwim] at hs
    rcases hs with ((⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h⟩) | ⟨h, _⟩
    · exact hT0 s hc (by rw [h, abs_neg, abs_of_pos hT]) hzero
    · linarith
    · exact hT0 s hc (by rw [h, abs_of_pos hT]) hzero
    · linarith
  let Z := hfin.toFinset
  let m (s : ℂ) := analyticOrderNatAt riemannZeta s
  let W : Multiset ℂ := ∑ s ∈ Z, Multiset.replicate (m s) s
  have hZ (s : ℂ) : s ∈ Z ↔ s ∈ Rectangle z w ∧ riemannZeta s = 0 := hfin.mem_toFinset
  refine ⟨W, ?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨s, hs, hmemρ⟩ := Multiset.mem_sum.mp hρ
    have he := (Multiset.mem_replicate.mp hmemρ).2
    subst ρ
    have hR := (hZ s).1 hs
    exact ⟨hcritical s hR.1 hR.2, abs_le.mpr ⟨((hmem s).1 hR.1).2.2.1, ((hmem s).1 hR.1).2.2.2⟩⟩
  · intro ρ
    have he : W.count ρ = if ρ ∈ Z then m ρ else 0 := by
      simp only [W, Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq']
    rw [he]
    split_ifs with h
    · change (analyticOrderNatAt riemannZeta ρ : ℕ∞) ≤ analyticOrderAt riemannZeta ρ
      rw [Nat.cast_analyticOrderNatAt (hord ρ ((hZ ρ).1 h).1)]
    · simp
  · intro ε X hε hε1 hX
    let g : ℂ → ℂ := fun s => mellin (fun x => (Smooth1 F ε x : ℂ)) s * (X : ℂ) ^ s
    let J : ℂ → ℂ := fun s => -logDeriv riemannZeta s * g s
    have hJ : J = SmoothedChebyshevIntegrand F ε X := by
      ext s
      simp only [J, g, SmoothedChebyshevIntegrand, logDeriv_apply, neg_div]
      ring
    have hgd : DifferentiableOn ℂ g {s | 0 < s.re} := fun s hs =>
      ((Smooth1MellinDifferentiable diffF suppF ⟨hε, hε1⟩ Fnonneg mass_one hs).mul
        (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hX.ne')))).differentiableWithinAt
    have hg (s : ℂ) (hs : s ∈ Rectangle z w) : AnalyticAt ℂ g s :=
      hgd.analyticOnNhd (isOpen_lt continuous_const continuous_re) s (hpos s hs)
    have Ho (s : ℂ) (hs : s ∈ Rectangle z w) :=
      neg_weighted_logDeriv (han s (hs1 s hs)) (hord s hs) (hg s hs)
    let P := {s | meromorphicOrderAt J s < 0}
    have hsubset : Rectangle z w ∩ P ⊆ Rectangle z w ∩ {s | riemannZeta s = 0} :=
      fun s hs => ⟨hs.1, (Ho s hs.1).2.2.1 hs.2⟩
    have hpol : (Rectangle z w ∩ P).Finite := hfin.subset hsubset
    have hdisj : Disjoint (RectangleBorder z w) P := by
      rw [Set.disjoint_left]
      intro s hs hp
      exact hb s hs ((Ho s (rectangleBorder_subset_rectangle z w hs)).2.2.1 hp)
    have hj := RectangleIntegral'_eq_sumResiduesIn hre him
      (fun s hs => (Ho s hs).1) hdisj hpol (fun s hs => (Ho s hs).2.1)
    have hr : sumResiduesIn J (Rectangle z w ∩ P) = ∑ ρ ∈ Z, residue J ρ := by
      unfold sumResiduesIn
      have hsum := Finset.tsum_subtype' hpol.toFinset (fun s => residue J s)
      rw [hpol.coe_toFinset] at hsum
      rw [hsum]
      apply Finset.sum_subset
      · intro s hs
        exact hfin.mem_toFinset.mpr (hsubset (hpol.mem_toFinset.mp hs))
      · intro s hs hn
        have hR := (hZ s).1 hs |>.1
        apply residue_nonpole (Ho s hR).1
        apply not_lt.mp
        intro hp
        exact hn (hpol.mem_toFinset.mpr ⟨hR, hp⟩)
    have hsum : (W.map g).sum = ∑ ρ ∈ Z, (m ρ : ℂ) * g ρ := by
      change Multiset.sumAddMonoidHom ((Multiset.mapAddMonoidHom g) (∑ ρ ∈ Z, Multiset.replicate (m ρ) ρ)) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl ?_
      intro ρ hρ
      simp only [Multiset.coe_mapAddMonoidHom, Multiset.coe_sumAddMonoidHom, Multiset.map_replicate,
        Multiset.sum_replicate, nsmul_eq_mul]
    have hres : ∑ ρ ∈ Z, residue J ρ = -(W.map g).sum := by
      rw [hsum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro ρ hρ
      exact (Ho ρ ((hZ ρ).1 hρ).1).2.2.2
    change RectangleIntegral' J z w = sumResiduesIn J (Rectangle z w ∩ P) at hj
    rw [hr, hres, hJ] at hj
    have hc : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hrect : RectangleIntegral (SmoothedChebyshevIntegrand F ε X) z w =
        -(2 * Real.pi * I * (W.map g).sum) := by
      change 1 / (2 * Real.pi * I) * RectangleIntegral (SmoothedChebyshevIntegrand F ε X) z w = _ at hj
      field_simp [hc] at hj
      linear_combination hj
    simpa only [RectangleIntegral, hzre, hwre, hzim, hwim, g] using hrect

end Selberg.ShortPrimes
