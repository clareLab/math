module

public import B0095.MellinKernel
public import B0095.Zeros
public import PrimeNumberTheoremAnd.ResidueCalcOnRectangles

@[expose] public section

noncomputable section

namespace B0095

open Complex Set Filter Topology MeasureTheory B0072

theorem simple_pole {f g k : ℂ → ℂ} {s : ℂ} (hg : AnalyticAt ℂ g s) (hk : AnalyticAt ℂ k s)
    (hf : ∀ᶠ z in 𝓝[≠] s, f z = g z / (z - s) + k z) :
    MeromorphicAt f s ∧ (-1 : ℤ) ≤ meromorphicOrderAt f s ∧ residue f s = g s := by
  have hlin : AnalyticAt ℂ (fun z : ℂ => z - s) s := analyticAt_id.sub analyticAt_const
  set G : ℂ → ℂ := fun z => g z + (z - s) * k z with hGdef
  have hG : AnalyticAt ℂ G s := hg.add (hlin.mul hk)
  have hfG : ∀ᶠ z in 𝓝[≠] s, f z = (z - s) ^ (-1 : ℤ) • G z := by
    filter_upwards [hf, self_mem_nhdsWithin] with z hz hzs
    have h0 : z - s ≠ 0 := sub_ne_zero.mpr hzs
    rw [hz, zpow_neg_one, smul_eq_mul, hGdef]
    field_simp
  have hmero : MeromorphicAt f s := by
    have h1 : MeromorphicAt (fun z => (z - s) ^ (-1 : ℤ) • G z) s :=
      (hlin.meromorphicAt.zpow (-1)).smul hG.meromorphicAt
    exact h1.congr (hfG.mono fun z hz => hz.symm)
  refine ⟨hmero, ?_, ?_⟩
  · by_cases hGt : analyticOrderAt G s = ⊤
    · have hG0 : ∀ᶠ z in 𝓝 s, G z = 0 := analyticOrderAt_eq_top.mp hGt
      have htop : meromorphicOrderAt f s = ⊤ := by
        rw [meromorphicOrderAt_eq_top_iff]
        filter_upwards [hfG, nhdsWithin_le_nhds hG0] with z h1 h2
        rw [h1, h2, smul_zero]
      rw [htop]
      exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hGt
      obtain ⟨g₀, hg₀, hg₀s, hGg⟩ := hG.analyticOrderAt_eq_natCast.mp hn.symm
      have hord : meromorphicOrderAt f s = (((n : ℤ) - 1 : ℤ) : WithTop ℤ) := by
        rw [meromorphicOrderAt_eq_int_iff hmero]
        refine ⟨g₀, hg₀, hg₀s, ?_⟩
        filter_upwards [hfG, nhdsWithin_le_nhds hGg, self_mem_nhdsWithin] with z h1 h2 h3
        have h0 : z - s ≠ 0 := sub_ne_zero.mpr h3
        rw [h1, h2, smul_smul, ← zpow_natCast, ← zpow_add₀ h0]
        congr 2
      rw [hord]
      exact_mod_cast (by omega : (-1 : ℤ) ≤ (n : ℤ) - 1)
  · apply residue_eq_of_tendsto
    have hc : Tendsto G (𝓝[≠] s) (𝓝 (G s)) :=
      hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hGs : G s = g s := by simp [hGdef]
    rw [← hGs]
    refine hc.congr' ?_
    filter_upwards [hf, self_mem_nhdsWithin] with z hz hzs
    have h0 : z - s ≠ 0 := sub_ne_zero.mpr hzs
    rw [hz, hGdef]
    field_simp

theorem residue_of_nonneg_order {f : ℂ → ℂ} {s : ℂ} (hf : MeromorphicAt f s)
    (hord : 0 ≤ meromorphicOrderAt f s) : residue f s = 0 := by
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf hord
  have hs : Tendsto (fun z : ℂ => z - s) (𝓝[≠] s) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  apply residue_eq_of_tendsto
  simpa using hs.mul hc

theorem analyticOrderAt_riemannZeta_ne_top {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := fun s hs => analyticOn_riemannZeta s hs
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have h2ne : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  apply han.analyticOrderAt_ne_top_of_isPreconnected hU h2 hs
  rw [(han 2 h2).analyticOrderAt_eq_zero.mpr h2ne]
  exact ENat.zero_ne_top

theorem analyticAt_logDeriv_riemannZeta {s : ℂ} (hs1 : s ≠ 1) (hs0 : riemannZeta s ≠ 0) :
    AnalyticAt ℂ (logDeriv riemannZeta) s := by
  have h := analyticOn_riemannZeta s (Set.mem_compl_singleton_iff.mpr hs1)
  exact h.deriv.div h hs0

def leftPole (t : ℝ) : ℂ := (-(1 / 2) : ℂ) + t * I

def explicitFactor (x t : ℝ) (z : ℂ) : ℂ := (x : ℂ) ^ (z - t * I) * mellinKernel (z - t * I)

def explicitIntegrand (x t : ℝ) (z : ℂ) : ℂ := -logDeriv riemannZeta z * explicitFactor x t z

theorem analyticAt_cpow_sub {x t : ℝ} (hx : 0 < x) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => (x : ℂ) ^ (z - t * I)) s :=
  analyticAt_const.cpow (analyticAt_id.sub analyticAt_const)
    (Complex.ofReal_mem_slitPlane.mpr hx)

theorem mellinKernel_sub_eq (t : ℝ) (z : ℂ) :
    mellinKernel (z - t * I) = (1 / (3 / 2 - (z - t * I))) / (z - leftPole t) := by
  rw [mellinKernel, leftPole, div_div]
  congr 1
  ring

theorem analyticAt_explicitFactor {x t : ℝ} (hx : 0 < x) {s : ℂ} (h1 : s ≠ leftPole t)
    (h2 : s.re < 3 / 2) : AnalyticAt ℂ (explicitFactor x t) s := by
  have hd1 : s - t * I + 1 / 2 ≠ 0 := by
    intro h
    apply h1
    rw [leftPole]
    linear_combination h
  have hd2 : 3 / 2 - (s - t * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hpoly : AnalyticAt ℂ (fun z : ℂ => (z - t * I + 1 / 2) * (3 / 2 - (z - t * I))) s :=
    ((analyticAt_id.sub analyticAt_const).add analyticAt_const).mul
      (analyticAt_const.sub (analyticAt_id.sub analyticAt_const))
  exact (analyticAt_cpow_sub hx s).mul (analyticAt_const.div hpoly (mul_ne_zero hd1 hd2))

theorem zetaMulSubOne_one_ne_zero : zetaMulSubOne 1 ≠ 0 := by
  unfold zetaMulSubOne
  have hG : Complex.Gamma (1 / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hp : (Real.pi : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  simp only [sub_self, zero_mul, zero_add, one_mul]
  exact div_ne_zero (mul_ne_zero hp (inv_ne_zero hG)) two_ne_zero

theorem logDeriv_riemannZeta_eq_near_one {z : ℂ} (hz : z ≠ 1) (hE : zetaMulSubOne z ≠ 0) :
    logDeriv riemannZeta z = logDeriv zetaMulSubOne z - 1 / (z - 1) := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hev : riemannZeta =ᶠ[𝓝 z] fun w => zetaMulSubOne w / (w - 1) := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    rw [zetaMulSubOne_eq hw]
    field_simp [sub_ne_zero.mpr hw]
  have hd : HasDerivAt (fun w : ℂ => w - 1) 1 z := (hasDerivAt_id z).sub_const 1
  rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds,
    ← logDeriv_apply (fun w => zetaMulSubOne w / (w - 1))]
  show logDeriv (zetaMulSubOne / fun w : ℂ => w - 1) z = _
  rw [logDeriv_div z hE hz1 (differentiable_zetaMulSubOne z) hd.differentiableAt,
    logDeriv_apply (fun w : ℂ => w - 1), hd.deriv]

theorem residue_explicitIntegrand_one {x t : ℝ} (hx : 0 < x) :
    MeromorphicAt (explicitIntegrand x t) 1 ∧
      (-1 : ℤ) ≤ meromorphicOrderAt (explicitIntegrand x t) 1 ∧
      residue (explicitIntegrand x t) 1 = explicitFactor x t 1 := by
  have h1 : (1 : ℂ) ≠ leftPole t := fun h => by
    have := congrArg Complex.re h
    simp [leftPole] at this
    norm_num at this
  have hφ : AnalyticAt ℂ (explicitFactor x t) 1 :=
    analyticAt_explicitFactor hx h1 (by norm_num)
  have hEa : AnalyticAt ℂ zetaMulSubOne 1 := differentiable_zetaMulSubOne.analyticAt 1
  have hk : AnalyticAt ℂ (fun z => -logDeriv zetaMulSubOne z * explicitFactor x t z) 1 :=
    (hEa.deriv.div hEa zetaMulSubOne_one_ne_zero).neg.mul hφ
  refine simple_pole hφ hk ?_
  have hEne : ∀ᶠ z in 𝓝 (1 : ℂ), zetaMulSubOne z ≠ 0 :=
    hEa.continuousAt.eventually_ne zetaMulSubOne_one_ne_zero
  filter_upwards [nhdsWithin_le_nhds hEne, self_mem_nhdsWithin] with z hE hz
  rw [explicitIntegrand, logDeriv_riemannZeta_eq_near_one hz hE]
  ring

theorem residue_explicitIntegrand_leftPole {x t : ℝ} (hx : 0 < x) :
    MeromorphicAt (explicitIntegrand x t) (leftPole t) ∧
      (-1 : ℤ) ≤ meromorphicOrderAt (explicitIntegrand x t) (leftPole t) ∧
      residue (explicitIntegrand x t) (leftPole t) =
        -logDeriv riemannZeta (leftPole t) * (x : ℂ) ^ (-(1 / 2) : ℂ) / 2 := by
  have hre : (leftPole t).re = -(1 / 2) := by simp [leftPole]
  have hp1 : leftPole t ≠ 1 := fun h => by rw [h, one_re] at hre; norm_num at hre
  have hp0 : riemannZeta (leftPole t) ≠ 0 :=
    riemannZeta_ne_zero_of_re_nonpos (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  have hden : 3 / 2 - (leftPole t - t * I) ≠ 0 := by
    rw [leftPole]
    ring_nf
    norm_num
  have hg : AnalyticAt ℂ (fun z => -logDeriv riemannZeta z * ((x : ℂ) ^ (z - t * I) *
      (1 / (3 / 2 - (z - t * I))))) (leftPole t) :=
    (analyticAt_logDeriv_riemannZeta hp1 hp0).neg.mul ((analyticAt_cpow_sub hx _).mul
      (analyticAt_const.div (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)) hden))
  have h := simple_pole (f := explicitIntegrand x t) hg (analyticAt_const (v := (0 : ℂ))) ?_
  · refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2]
    have e1 : leftPole t - t * I = -(1 / 2) := by rw [leftPole]; ring
    rw [e1]
    norm_num
    ring
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [explicitIntegrand, explicitFactor, mellinKernel_sub_eq]
    ring

theorem residue_explicitIntegrand_zero {x t : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ1 : ρ ≠ 1)
    (hρ2 : ρ ≠ leftPole t) (hρ3 : ρ.re < 3 / 2) :
    MeromorphicAt (explicitIntegrand x t) ρ ∧
      (-1 : ℤ) ≤ meromorphicOrderAt (explicitIntegrand x t) ρ ∧
      residue (explicitIntegrand x t) ρ =
        -((analyticOrderNatAt riemannZeta ρ : ℂ) * explicitFactor x t ρ) := by
  have hza : AnalyticAt ℂ riemannZeta ρ :=
    analyticOn_riemannZeta ρ (Set.mem_compl_singleton_iff.mpr hρ1)
  obtain ⟨a, ha, hev⟩ := Selberg.ZeroCount.logDeriv_local hza
    (analyticOrderAt_riemannZeta_ne_top hρ1)
  have hφ := analyticAt_explicitFactor hx hρ2 hρ3
  have h := simple_pole (f := explicitIntegrand x t)
    (g := fun z => -((analyticOrderNatAt riemannZeta ρ : ℂ) * explicitFactor x t z))
    (k := fun z => -a z * explicitFactor x t z) (analyticAt_const.mul hφ).neg (ha.neg.mul hφ) ?_
  · exact h
  · filter_upwards [hev] with z hz
    rw [explicitIntegrand, hz]
    ring

theorem analyticAt_explicitIntegrand {x t : ℝ} (hx : 0 < x) {s : ℂ} (h1 : s ≠ 1)
    (h0 : riemannZeta s ≠ 0) (h2 : s ≠ leftPole t) (h3 : s.re < 3 / 2) :
    AnalyticAt ℂ (explicitIntegrand x t) s :=
  (analyticAt_logDeriv_riemannZeta h1 h0).neg.mul (analyticAt_explicitFactor hx h2 h3)

theorem explicitFactor_zero {x t : ℝ} (hx : 0 < x) {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    explicitFactor x t ρ = (x : ℂ) ^ ((1 / 2 : ℂ) - t * I) * (x : ℂ) ^ ((ρ.im : ℂ) * I) *
      (pairKernel (t - ρ.im) : ℂ) := by
  have hρ : ρ = (1 / 2 : ℂ) + ρ.im * I := by
    apply Complex.ext <;> simp [hre]
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hpow : (x : ℂ) ^ (ρ - t * I) = (x : ℂ) ^ ((1 / 2 : ℂ) - t * I) *
      (x : ℂ) ^ ((ρ.im : ℂ) * I) := by
    rw [← cpow_add _ _ hx0]
    congr 1
    conv_lhs => rw [hρ]
    ring
  have hden : (ρ - t * I + 1 / 2) * (3 / 2 - (ρ - t * I)) = ((1 + (t - ρ.im) ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hρ]
    push_cast
    linear_combination (-((ρ.im : ℂ) - t) ^ 2) * I_sq
  rw [explicitFactor, hpow, mellinKernel, hden, pairKernel]
  push_cast
  ring

end B0095
