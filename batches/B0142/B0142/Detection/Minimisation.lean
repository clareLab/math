module

public import B0142.Detection.Envelope
public import B0142.Detection.Stationary

@[expose] public section

namespace B0142

open Real Set Filter Topology

theorem eq_neg_of_normalPDF_eq {r c : ℝ} (hr : r < 0) (hc : 0 < c)
    (h : normalPDF r = normalPDF c) : r = -c := by
  have h2 : r ^ 2 = c ^ 2 := by
    rcases lt_trichotomy (r ^ 2) (c ^ 2) with hlt | heq | hgt
    · exact absurd h (normalPDF_lt_normalPDF hlt).ne'
    · exact heq
    · exact absurd h (normalPDF_lt_normalPDF hgt).ne
  have h3 : (r + c) * (r - c) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · linarith

theorem endpoints_not_isLocalMin {e c p : ℝ} (he : 0 ≤ e) (hp : normalCDF p + e < 1)
    (hpc : p < c) (hcU : c < upperEndpoint e p) (hc : 0 < c)
    (hmin : IsLocalMin (fun q : ℝ × ℝ ↦
      cdfDifference ((upperEndpoint e q.2 - q.2) / 2) (q.1 - (q.2 + upperEndpoint e q.2) / 2) q.1 -
        cdfDifference ((upperEndpoint e q.2 - q.2) / 2) (q.1 - (q.2 + upperEndpoint e q.2) / 2)
          (negativeRoot ((upperEndpoint e q.2 - q.2) / 2)
            (q.1 - (q.2 + upperEndpoint e q.2) / 2))) (c, p)) : False := by
  have hΦ := continuous_normalCDF
  set U := upperEndpoint e p with hU
  have hb : 0 < (U - p) / 2 := by linarith
  have hh : |c - (p + U) / 2| < (U - p) / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨hr0, hr1⟩ := negativeRoot_spec hb hh
  set r := negativeRoot ((U - p) / 2) (c - (p + U) / 2) with hr
  have hρ := normalPDF_mul_mixtureDensity_endpoints (b := (U - p) / 2) (h := c - (p + U) / 2)
    (c := c) (p := p) (U := U) rfl rfl r
  have hm1 : IsLocalMin (fun q : ℝ × ℝ ↦
      cdfDifference ((upperEndpoint e q.2 - q.2) / 2) (q.1 - (q.2 + upperEndpoint e q.2) / 2) q.1 -
        cdfDifference ((upperEndpoint e q.2 - q.2) / 2) (q.1 - (q.2 + upperEndpoint e q.2) / 2)
          (negativeRoot ((upperEndpoint e q.2 - q.2) / 2)
            (q.1 - (q.2 + upperEndpoint e q.2) / 2))) (c + 0, p) := by
    rw [add_zero]
    exact hmin
  have hm2 : IsLocalMin (fun q : ℝ × ℝ ↦
      cdfDifference ((upperEndpoint e q.2 - q.2) / 2) (q.1 - (q.2 + upperEndpoint e q.2) / 2) q.1 -
        cdfDifference ((upperEndpoint e q.2 - q.2) / 2) (q.1 - (q.2 + upperEndpoint e q.2) / 2)
          (negativeRoot ((upperEndpoint e q.2 - q.2) / 2)
            (q.1 - (q.2 + upperEndpoint e q.2) / 2))) (c, p + 0) := by
    rw [add_zero]
    exact hmin
  have h1 := endpoint_stationary (C := fun τ ↦ c + τ) (P := fun _ ↦ p) (Q := fun _ ↦ U)
    (C' := fun _ ↦ 1) (P' := fun _ ↦ 0) (Q' := fun _ ↦ 0)
    (hm1.comp_continuous (g := fun τ : ℝ ↦ (c + τ, p)) (b := 0) (by fun_prop))
    (Eventually.of_forall fun τ ↦ ⟨(hasDerivAt_id' τ).const_add c, hasDerivAt_const τ p,
      hasDerivAt_const τ U⟩) (by fun_prop) continuousAt_const continuousAt_const
    continuousAt_const continuousAt_const continuousAt_const (by show p < c + 0; linarith)
    (by show c + 0 < U; linarith)
  simp only [add_zero] at h1
  rw [← hr] at h1
  have hφ : normalPDF r = normalPDF c := by linear_combination hρ - h1 - normalPDF r * hr1
  have hrc : r = -c := eq_neg_of_normalPDF_eq hr0 hc hφ
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), normalCDF (p + τ) + e < 1 :=
    ContinuousAt.eventually_lt (f := fun τ ↦ normalCDF (p + τ) + e) (g := fun _ ↦ 1)
      (by fun_prop) continuousAt_const (by simp only [add_zero]; exact hp)
  have hQ : ContinuousAt (fun τ ↦ upperEndpoint e (p + τ)) 0 :=
    ContinuousAt.comp_of_eq (f := fun τ ↦ p + τ) (continuousAt_upperEndpoint he hp)
      (by fun_prop) (add_zero p)
  have hQ' : ContinuousAt (fun τ ↦ normalPDF (p + τ) / normalPDF (upperEndpoint e (p + τ))) 0 :=
    (continuous_normalPDF.continuousAt.comp (f := fun τ ↦ p + τ) (by fun_prop)).div
      (continuous_normalPDF.continuousAt.comp hQ) (normalPDF_pos _).ne'
  have h2 := endpoint_stationary (C := fun _ ↦ c) (P := fun τ ↦ p + τ)
    (Q := fun τ ↦ upperEndpoint e (p + τ)) (C' := fun _ ↦ 0) (P' := fun _ ↦ 1)
    (Q' := fun τ ↦ normalPDF (p + τ) / normalPDF (upperEndpoint e (p + τ)))
    (hm2.comp_continuous (g := fun τ : ℝ ↦ (c, p + τ)) (b := 0) (by fun_prop))
    (hev.mono fun τ hτ ↦ ⟨hasDerivAt_const τ c, (hasDerivAt_id' τ).const_add p,
      ((hasDerivAt_upperEndpoint he hτ).comp τ ((hasDerivAt_id' τ).const_add p)).congr_deriv
        (mul_one _)⟩) continuousAt_const (by fun_prop) hQ continuousAt_const continuousAt_const
    hQ' (by simp only [add_zero]; linarith) (by simp only [add_zero]; exact hcU)
  simp only [add_zero] at h2
  rw [← hU, ← hr] at h2
  rw [hrc] at h1 h2
  have e1 : normalPDF (-c - c + p) = normalPDF (c + (c - p)) := by
    rw [show -c - c + p = -(c + (c - p)) by ring, normalPDF_neg]
  have e2 : normalPDF (-c - c + U) = normalPDF (c - (U - c)) := by
    rw [show -c - c + U = -(c - (U - c)) by ring, normalPDF_neg]
  rw [e1, e2] at h1 h2
  refine false_of_stationary_endpoints (c := c) (u := c - p) (v := U - c) (by linarith)
    (by linarith) ?_ ?_
  · linear_combination -h1
  · rw [show c - (c - p) = p by ring, show c + (U - c) = U by ring]
    have hk : normalPDF U * (normalPDF p / normalPDF U) = normalPDF p := by
      have := (normalPDF_pos U).ne'
      field_simp
    linear_combination (-2 * normalPDF U) * h2 + (normalPDF (c - (U - c)) - normalPDF U) * hk

theorem two_point_of_gt_positiveRoot {a b h c D : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : |h| < b)
    (he : 2 * normalCDF a - 1 ≤ normalCDF (c - h + b) - normalCDF (c - h - b))
    (hc : positiveRoot b h < c)
    (hW : cdfDifference b h c - cdfDifference b h (negativeRoot b h) ≤ D) :
    minimalMixtureDistance a ≤ D := by
  by_contra hD
  push Not at hD
  have hΦ := continuous_normalCDF
  set e := normalCDF (c - h + b) - normalCDF (c - h - b) with he_def
  have ha2 : 1 / 2 < normalCDF a := normalCDF_zero ▸ strictMono_normalCDF ha
  have he0 : 0 < e := by linarith
  have hDe : minimalMixtureDistance a ≤ e / 2 := by
    have := minimalMixtureDistance_le_normalCDF ha
    linarith
  have hδ : 0 < e / 2 - D := by linarith
  obtain ⟨cm, hcm⟩ : ∃ cm, 1 - normalCDF cm < e / 2 - D := by
    obtain ⟨x, hx⟩ := (tendsto_normalCDF_atTop.eventually
      (lt_mem_nhds (show 1 - (e / 2 - D) < 1 by linarith))).exists
    exact ⟨x, by linarith⟩
  obtain ⟨x, hx⟩ : ∃ x, 3 / 2 * (1 - normalCDF x) < e / 2 - D := by
    obtain ⟨x, hx⟩ := (tendsto_normalCDF_atTop.eventually
      (lt_mem_nhds (show 1 - 2 / 3 * (e / 2 - D) < 1 by linarith))).exists
    exact ⟨x, by linarith⟩
  obtain ⟨M, hM_def⟩ : ∃ M, M = normalCDF (cm + 2 * x) := ⟨_, rfl⟩
  have hM : M < 1 := hM_def ▸ normalCDF_lt_one _
  obtain ⟨L, hL_def⟩ : ∃ L, L = log (2 - exp (-(e / 2 - D) ^ 2 / 2)) := ⟨_, rfl⟩
  have hL : 0 < L := by
    have : exp (-(e / 2 - D) ^ 2 / 2) < 1 := exp_lt_one_iff.2 (by nlinarith)
    rw [hL_def]
    exact log_pos (by linarith)
  set U := upperEndpoint e with hU_def
  set W : ℝ × ℝ → ℝ := fun q ↦
    cdfDifference ((U q.2 - q.2) / 2) (q.1 - (q.2 + U q.2) / 2) q.1 -
      cdfDifference ((U q.2 - q.2) / 2) (q.1 - (q.2 + U q.2) / 2)
        (negativeRoot ((U q.2 - q.2) / 2) (q.1 - (q.2 + U q.2) / 2)) with hW_def
  set ρ : ℝ × ℝ → ℝ := fun q ↦
    mixtureDensity ((U q.2 - q.2) / 2) (q.1 - (q.2 + U q.2) / 2) q.1 with hρ_def
  have key : ∀ q : ℝ × ℝ, q.2 < q.1 → q.1 < U q.2 → 0 ≤ q.1 → normalCDF q.2 + e < 1 →
      1 ≤ ρ q → W q ≤ D →
      0 < q.1 ∧ q.1 < cm ∧ -cm < q.2 ∧ q.2 < cm ∧ normalCDF q.2 + e < M ∧
        L / 2 < (q.1 - q.2) * q.1 ∧ e / 2 - D < U q.2 - q.1 ∧ 1 < ρ q := by
    intro q h1 h2 h3 h4 h5 h6
    have hUq : normalCDF (U q.2) = normalCDF q.2 + e := normalCDF_upperEndpoint he0.le h4
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := endpoint_bounds (b := (U q.2 - q.2) / 2)
      (h := q.1 - (q.2 + U q.2) / 2) (c := q.1) (p := q.2) (U := U q.2) ha he hD rfl rfl hUq h1
      h2 h3 h5 h6
    rw [← hL_def] at k5
    have hq1 : 0 < q.1 := by nlinarith
    have hcq : q.1 < cm := strictMono_normalCDF.lt_iff_lt.1 (by linarith)
    have hvq : (U q.2 - q.1) / 2 < x := strictMono_normalCDF.lt_iff_lt.1 (by linarith)
    refine ⟨hq1, hcq, by linarith, by linarith, ?_, by linarith, by linarith, k6⟩
    rw [← hUq, hM_def]
    exact strictMono_normalCDF (by linarith)
  obtain ⟨S₁, hS₁_def⟩ : ∃ S : Set (ℝ × ℝ),
      S = (Icc 0 cm ×ˢ Icc (-cm) cm) ∩ {q | normalCDF q.2 + e ≤ M} := ⟨_, rfl⟩
  have hS₁ : IsClosed S₁ := hS₁_def ▸
    (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le (by fun_prop) continuous_const)
  have hUc : ∀ q : ℝ × ℝ, normalCDF q.2 + e < 1 → ContinuousAt (fun q : ℝ × ℝ ↦ U q.2) q :=
    fun q hq ↦ ContinuousAt.comp (g := U) (f := Prod.snd)
      (continuousAt_upperEndpoint he0.le hq) continuousAt_snd
  have hcont : ∀ q : ℝ × ℝ, normalCDF q.2 + e < 1 → q.2 < q.1 → q.1 < U q.2 →
      ContinuousAt W q ∧ ContinuousAt ρ q := by
    intro q h1 h2 h3
    have hU := hUc q h1
    have hbh : ContinuousAt (fun q : ℝ × ℝ ↦ ((U q.2 - q.2) / 2, q.1 - (q.2 + U q.2) / 2)) q :=
      ((hU.sub continuousAt_snd).div_const 2).prodMk
        (continuousAt_fst.sub ((continuousAt_snd.add hU).div_const 2))
    have hb : 0 < (U q.2 - q.2) / 2 := by linarith
    have hh : |q.1 - (q.2 + U q.2) / 2| < (U q.2 - q.2) / 2 := by
      rw [abs_lt]
      constructor <;> linarith
    have hr : ContinuousAt
        (fun q : ℝ × ℝ ↦ negativeRoot ((U q.2 - q.2) / 2) (q.1 - (q.2 + U q.2) / 2)) q :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ ↦ ((U q.2 - q.2) / 2, q.1 - (q.2 + U q.2) / 2))
        (continuousAt_negativeRoot hb hh) hbh
    have hF : ∀ f : ℝ × ℝ → ℝ, ContinuousAt f q → ContinuousAt (fun q : ℝ × ℝ ↦
        cdfDifference ((U q.2 - q.2) / 2) (q.1 - (q.2 + U q.2) / 2) (f q)) q := fun f hf ↦
      ContinuousAt.comp (g := fun r : ℝ × ℝ × ℝ ↦ cdfDifference r.1 r.2.1 r.2.2)
        (f := fun q : ℝ × ℝ ↦ ((U q.2 - q.2) / 2, q.1 - (q.2 + U q.2) / 2, f q))
        continuous_cdfDifference_triple.continuousAt
        (((hU.sub continuousAt_snd).div_const 2).prodMk
          ((continuousAt_fst.sub ((continuousAt_snd.add hU).div_const 2)).prodMk hf))
    refine ⟨(hF _ continuousAt_fst).sub (hF _ hr), ?_⟩
    exact ContinuousAt.comp (g := fun r : ℝ × ℝ × ℝ ↦ mixtureDensity r.1 r.2.1 r.2.2)
      (f := fun q : ℝ × ℝ ↦ ((U q.2 - q.2) / 2, q.1 - (q.2 + U q.2) / 2, q.1))
      continuous_mixtureDensity_triple.continuousAt
      (((hU.sub continuousAt_snd).div_const 2).prodMk
        ((continuousAt_fst.sub ((continuousAt_snd.add hU).div_const 2)).prodMk continuousAt_fst))
  have hS₁1 : ∀ q ∈ S₁, normalCDF q.2 + e < 1 := fun q hq ↦ by
    rw [hS₁_def] at hq
    exact lt_of_le_of_lt hq.2 hM
  obtain ⟨S₂, hS₂_def⟩ : ∃ S : Set (ℝ × ℝ), S = {q ∈ S₁ | L / 2 ≤ (q.1 - q.2) * q.1} :=
    ⟨_, rfl⟩
  have hS₂ : IsClosed S₂ := hS₂_def ▸ IsClosed.isClosed_le (f := fun _ ↦ L / 2)
    (g := fun q : ℝ × ℝ ↦ (q.1 - q.2) * q.1) hS₁ continuousOn_const (by fun_prop)
  obtain ⟨S₃, hS₃_def⟩ : ∃ S : Set (ℝ × ℝ), S = {q ∈ S₂ | e / 2 - D ≤ U q.2 - q.1} :=
    ⟨_, rfl⟩
  have hS₃ : IsClosed S₃ := by
    rw [hS₃_def]
    refine IsClosed.isClosed_le (f := fun _ ↦ e / 2 - D) (g := fun q : ℝ × ℝ ↦ U q.2 - q.1) hS₂
      continuousOn_const fun q hq ↦ ?_
    rw [hS₂_def] at hq
    exact ((hUc q (hS₁1 q hq.1)).sub continuousAt_fst).continuousWithinAt
  have hS₃m : ∀ q ∈ S₃, normalCDF q.2 + e < 1 ∧ q.2 < q.1 ∧ q.1 < U q.2 ∧ 0 ≤ q.1 := by
    intro q hq
    rw [hS₃_def, hS₂_def] at hq
    obtain ⟨⟨hq1, hLq⟩, hUq⟩ := hq
    have hq1' := hq1
    rw [hS₁_def] at hq1'
    obtain ⟨⟨⟨hc1, -⟩, -⟩, -⟩ := hq1'
    refine ⟨hS₁1 q hq1, by nlinarith, by linarith, hc1⟩
  obtain ⟨S₄, hS₄_def⟩ : ∃ S : Set (ℝ × ℝ), S = {q ∈ S₃ | 1 ≤ ρ q} := ⟨_, rfl⟩
  have hS₄ : IsClosed S₄ := by
    rw [hS₄_def]
    refine IsClosed.isClosed_le (f := fun _ ↦ 1) (g := ρ) hS₃ continuousOn_const fun q hq ↦ ?_
    obtain ⟨m1, m2, m3, -⟩ := hS₃m q hq
    exact (hcont q m1 m2 m3).2.continuousWithinAt
  obtain ⟨K, hK_def⟩ : ∃ S : Set (ℝ × ℝ), S = {q ∈ S₄ | W q ≤ D} := ⟨_, rfl⟩
  have hWK : ContinuousOn W S₄ := fun q hq ↦ by
    rw [hS₄_def] at hq
    obtain ⟨m1, m2, m3, -⟩ := hS₃m q hq.1
    exact (hcont q m1 m2 m3).1.continuousWithinAt
  have hKc : IsClosed K := hK_def ▸ IsClosed.isClosed_le (g := fun _ ↦ D) hS₄ hWK
    continuousOn_const
  have hKs : K ⊆ Icc 0 cm ×ˢ Icc (-cm) cm := fun q hq ↦ by
    rw [hK_def, hS₄_def, hS₃_def, hS₂_def, hS₁_def] at hq
    exact hq.1.1.1.1.1
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hKc hKs
  have hmem : ∀ q : ℝ × ℝ, 0 < q.1 → q.1 < cm → -cm < q.2 → q.2 < cm →
      normalCDF q.2 + e < M → L / 2 < (q.1 - q.2) * q.1 → e / 2 - D < U q.2 - q.1 →
      1 ≤ ρ q → q ∈ S₄ := by
    intro q h1 h2 h3 h4 h5 h6 h7 h8
    rw [hS₄_def, hS₃_def, hS₂_def, hS₁_def]
    exact ⟨⟨⟨⟨⟨⟨h1.le, h2.le⟩, h3.le, h4.le⟩, h5.le⟩, h6.le⟩, h7.le⟩, h8⟩
  obtain ⟨hhb, hbh⟩ := abs_lt.1 hh
  have hU0 : U (c - h - b) = c - h + b := upperEndpoint_sub _ _
  have hc0 : 0 < c := (positiveRoot_spec hb hh).1.trans hc
  have hb0 : (c - h + b - (c - h - b)) / 2 = b := by ring
  have hh0 : c - (c - h - b + (c - h + b)) / 2 = h := by ring
  have hW0 : W (c, c - h - b) ≤ D := by
    show cdfDifference ((U (c - h - b) - (c - h - b)) / 2) (c - (c - h - b + U (c - h - b)) / 2) c -
      cdfDifference ((U (c - h - b) - (c - h - b)) / 2) (c - (c - h - b + U (c - h - b)) / 2)
        (negativeRoot ((U (c - h - b) - (c - h - b)) / 2)
          (c - (c - h - b + U (c - h - b)) / 2)) ≤ D
    rw [hU0, hb0, hh0]
    exact hW
  have hρ0 : 1 ≤ ρ (c, c - h - b) := by
    show 1 ≤ mixtureDensity ((U (c - h - b) - (c - h - b)) / 2)
      (c - (c - h - b + U (c - h - b)) / 2) c
    rw [hU0, hb0, hh0]
    exact (one_lt_mixtureDensity_of_positiveRoot_lt hb hh hc).le
  have hΦ0 : normalCDF (c - h - b) + e < 1 := by
    rw [he_def]
    linarith [normalCDF_lt_one (c - h + b)]
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, -⟩ := key (c, c - h - b) (by show c - h - b < c; linarith)
    (by show c < U (c - h - b); rw [hU0]; linarith) hc0.le hΦ0 hρ0 hW0
  have hP0 : (c, c - h - b) ∈ K := by
    rw [hK_def]
    exact ⟨hmem _ n1 n2 n3 n4 n5 n6 n7 hρ0, hW0⟩
  obtain ⟨⟨c₁, p₁⟩, hPK, hPmin⟩ := hK.exists_isMinOn ⟨_, hP0⟩ (hWK.mono fun q hq ↦ by
    rw [hK_def] at hq
    exact hq.1)
  have hPK' := hPK
  rw [hK_def, hS₄_def] at hPK'
  obtain ⟨⟨hP3, hPρ⟩, hPW⟩ := hPK'
  obtain ⟨m1, m2, m3, m4⟩ := hS₃m _ hP3
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := key _ m2 m3 m4 m1 hPρ hPW
  obtain ⟨hWc, hρc⟩ := hcont _ m1 m2 m3
  have hUc₁ := hUc _ m1
  have hev : ∀ᶠ q in 𝓝 (c₁, p₁), q ∈ S₄ := by
    filter_upwards [ContinuousAt.eventually_lt (f := fun _ ↦ 0) (g := fun q : ℝ × ℝ ↦ q.1)
        continuousAt_const continuousAt_fst s1,
      ContinuousAt.eventually_lt (f := fun q : ℝ × ℝ ↦ q.1) (g := fun _ ↦ cm) continuousAt_fst
        continuousAt_const s2,
      ContinuousAt.eventually_lt (f := fun _ ↦ -cm) (g := fun q : ℝ × ℝ ↦ q.2)
        continuousAt_const continuousAt_snd s3,
      ContinuousAt.eventually_lt (f := fun q : ℝ × ℝ ↦ q.2) (g := fun _ ↦ cm) continuousAt_snd
        continuousAt_const s4,
      ContinuousAt.eventually_lt (f := fun q : ℝ × ℝ ↦ normalCDF q.2 + e) (g := fun _ ↦ M)
        (by fun_prop) continuousAt_const s5,
      ContinuousAt.eventually_lt (f := fun _ ↦ L / 2) (g := fun q : ℝ × ℝ ↦ (q.1 - q.2) * q.1)
        continuousAt_const (by fun_prop) s6,
      ContinuousAt.eventually_lt (f := fun _ ↦ e / 2 - D) (g := fun q : ℝ × ℝ ↦ U q.2 - q.1)
        continuousAt_const (hUc₁.sub continuousAt_fst) s7,
      ContinuousAt.eventually_lt (f := fun _ ↦ 1) (g := ρ) continuousAt_const hρc s8]
      with q h1 h2 h3 h4 h5 h6 h7 h8
    exact hmem q h1 h2 h3 h4 h5 h6 h7 h8.le
  have hloc : ∀ᶠ q in 𝓝 (c₁, p₁), W (c₁, p₁) ≤ W q := by
    filter_upwards [hev] with q hq
    by_cases hqD : W q ≤ D
    · exact isMinOn_iff.1 hPmin q (by rw [hK_def]; exact ⟨hq, hqD⟩)
    · push Not at hqD
      linarith
  exact endpoints_not_isLocalMin he0.le m1 m2 m3 s1 hloc

end B0142
