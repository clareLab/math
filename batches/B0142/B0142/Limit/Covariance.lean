module

public import B0142.Limit.Estimates
public import B0142.Stein.Frobenius

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

theorem exists_limit_covariance {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {d : ℕ → ℕ} {M : ∀ k, EuclideanSpace ℝ (Fin (d k)) → Fin n → ℝ} {p : ℕ → Fin n → ℝ}
    {ψ : ℝ → ℝ} {τ : ℕ → ℝ} (hpos : ∀ k x i, 0 < M k x i)
    (hcont : ∀ k i, Continuous fun x ↦ M k x i)
    (hlog : ∀ k (A : Finset (Fin n)), A.Nonempty →
      ConvexOn ℝ univ fun x ↦ log (∑ i ∈ A, M k x i))
    (hint : ∀ k i, Integrable (fun x ↦ M k x i) (stdGaussian (EuclideanSpace ℝ (Fin (d k)))))
    (hp : ∀ k i, ∫ x, M k x i ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) = p k i)
    (hsum : ∀ k, ∑ i, p k i = 1) (hprior : ∀ i, Tendsto (fun k ↦ p k i) atTop (𝓝 (m i)))
    (hψm : Measurable ψ) (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψ3 : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3)
    (hψi : ∀ k, Integrable (fun x ↦ ψ (∑ i, M k x i))
      (stdGaussian (EuclideanSpace ℝ (Fin (d k)))))
    (hτ : ∀ k, 0 < τ k) (hτ8 : ∀ k, τ k ^ 2 ≤ 1 / 8)
    (hJ : ∀ k, ∫ x, ψ (∑ i, M k x i) ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) = τ k ^ 4)
    (hτlim : Tendsto τ atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C : Fin n → Fin n → ℝ, ∑ i, ∑ j, C i j ^ 2 ≤ 4 ∧
      (∀ i, ∑ j, C i j * √(m j) = 0) ∧
      (∀ i j, Tendsto (fun k ↦ (∫ x, (M (φ k) x i - p (φ k) i * ∑ l, M (φ k) x l) *
        (M (φ k) x j - p (φ k) j * ∑ l, M (φ k) x l) / (∑ l, M (φ k) x l)
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) / τ (φ k) ^ 2) atTop
          (𝓝 (C i j * √(m i * m j)))) ∧
      Tendsto (fun k ↦ (∫ x, ∑ i, (M (φ k) x i - p (φ k) i * ∑ j, M (φ k) x j) ^ 2 /
        (∑ j, M (φ k) x j) * min (∑ j, |M (φ k) x j / (∑ l, M (φ k) x l) - p (φ k) j|) 1
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) / τ (φ k) ^ 2) atTop (𝓝 0) := by
  have hSpos : ∀ k x, 0 < ∑ i, M k x i := fun k x ↦
    Finset.sum_pos (fun i _ ↦ hpos k x i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hb := fun k ↦ deviation_bounds hn (hpos k) (hcont k) (hlog k) (hint k) (hp k) (hsum k)
    hψm hψ1 hψ2 (hψi k) (hτ k) (hτ8 k) (hJ k)
  set K₂ : ℝ := ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2) 0 ∂gaussianReal 0 1 + 8 with hK₂
  have hK₂0 : 0 ≤ K₂ := by
    have : 0 ≤ ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2) 0 ∂gaussianReal 0 1 :=
      integral_nonneg fun z ↦ le_max_right _ _
    linarith
  set F : ∀ k, EuclideanSpace ℝ (Fin (d k)) → ℝ × (Fin n → ℝ) := fun k x ↦
    ((min (∑ i, M k x i) 2 - 1) / τ k ^ 2, fun i ↦ (min (M k x i) 2 - p k i) / τ k) with hF
  have hFc : ∀ k, Continuous (F k) := fun k ↦ continuous_deviation (hcont k)
  set ν : ℕ → ProbabilityMeasure (ℝ × (Fin n → ℝ)) := fun k ↦
    ⟨(stdGaussian (EuclideanSpace ℝ (Fin (d k)))).map (F k), inferInstance⟩ with hν
  have hlaw : ∀ k {g : ℝ × (Fin n → ℝ) → ℝ}, Continuous g →
      ∫ ω, g ω ∂(ν k : Measure (ℝ × (Fin n → ℝ))) =
        ∫ x, g (F k x) ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) := fun k g hg ↦
    integral_map (hFc k).aemeasurable hg.aestronglyMeasurable
  have hnorm : ∀ (ω : ℝ × (Fin n → ℝ)) (r : ℝ), 0 ≤ r → r < ‖ω‖ →
      r ^ 2 ≤ ω.1 ^ 2 + ∑ i, ω.2 i ^ 2 := by
    intro ω r hr h
    by_contra hc
    push Not at hc
    have hs : ∀ i, ω.2 i ^ 2 ≤ ∑ j, ω.2 j ^ 2 := fun i ↦
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (ω.2 j)) (Finset.mem_univ i)
    have h0 : 0 ≤ ∑ j, ω.2 j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have h1 : ‖ω.1‖ ≤ r := by
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs ω.1, abs_nonneg ω.1]
    have h2 : ‖ω.2‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).2 fun i ↦ by
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (ω.2 i), abs_nonneg (ω.2 i), hs i, sq_nonneg ω.1]
    rw [Prod.norm_def] at h
    exact absurd (max_le h1 h2) (not_le.2 h)
  have hmom : ∀ k, Integrable (fun x ↦ (F k x).1 ^ 2 + ∑ i, (F k x).2 i ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) ∧
      ∫ x, ((F k x).1 ^ 2 + ∑ i, (F k x).2 i ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) ≤ 4 + n * K₂ := by
    intro k
    obtain ⟨⟨hU2i, hU2⟩, -, hZ2i, hZ2⟩ := hb k
    have hsi : Integrable (fun x ↦ ∑ i, (F k x).2 i ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := integrable_finsetSum _ fun i _ ↦ hZ2i i
    refine ⟨hU2i.add hsi, ?_⟩
    rw [integral_add hU2i hsi, integral_finsetSum _ fun i _ ↦ hZ2i i]
    have : ∑ i, ∫ x, (F k x).2 i ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) ≤
        ∑ _i : Fin n, K₂ := Finset.sum_le_sum fun i _ ↦ hZ2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hball : ∀ k (r : ℝ), 0 < r → (ν k : Measure (ℝ × (Fin n → ℝ))) {ω | r < ‖ω‖} ≤
      ENNReal.ofReal ((4 + n * K₂) / r ^ 2) := by
    intro k r hr
    have hmeas : MeasurableSet {ω : ℝ × (Fin n → ℝ) | r < ‖ω‖} :=
      measurableSet_lt measurable_const continuous_norm.measurable
    show ((stdGaussian (EuclideanSpace ℝ (Fin (d k)))).map (F k)) {ω | r < ‖ω‖} ≤ _
    rw [Measure.map_apply (hFc k).measurable hmeas]
    have hsub : F k ⁻¹' {ω | r < ‖ω‖} ⊆
        {x | r ^ 2 ≤ (F k x).1 ^ 2 + ∑ i, (F k x).2 i ^ 2} := fun x hx ↦ hnorm _ r hr.le hx
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussian (EuclideanSpace ℝ (Fin (d k))))
      (f := fun x ↦ (F k x).1 ^ 2 + ∑ i, (F k x).2 i ^ 2)
      (ae_of_all _ fun x ↦ add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
      (hmom k).1 (r ^ 2)
    rw [le_div_iff₀ (by positivity)]
    linarith [(hmom k).2]
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (ℝ × (Fin n → ℝ))) : Measure (ℝ × (Fin n → ℝ))) | μ ∈ range ν} := by
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have hlim0 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((4 + n * K₂) / r ^ 2)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Eventually.of_forall fun r ↦ bot_le) ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨μ', ⟨k, rfl⟩, rfl⟩ := hμ
    exact hball k r hr
  obtain ⟨μ, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (fun k ↦ subset_closure (mem_range_self k))

  have hτφ : Tendsto (fun k ↦ τ (φ k)) atTop (𝓝 0) := hτlim.comp hφ.tendsto_atTop
  have hτ2φ : Tendsto (fun k ↦ τ (φ k) ^ 2) atTop (𝓝 0) := by simpa using hτφ.pow 2
  have hcut : ∀ K : ℕ, ∫ ω, ω.1 ^ 2 * max 0 (min 1 ((K : ℝ) + 1 - |ω.1|))
      ∂(μ : Measure (ℝ × (Fin n → ℝ))) ≤ 2 := by
    intro K
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hgc : Continuous fun ω : ℝ × (Fin n → ℝ) ↦
        ω.1 ^ 2 * max 0 (min 1 ((K : ℝ) + 1 - |ω.1|)) := by fun_prop
    have ht := tendsto_integral_of_bounded hlim hgc (fun ω ↦ abs_sq_mul_cutoff_le hK0 ω.1)
    have hr : Tendsto (fun k ↦ 1 / (1 / 2 - 4 * (((K : ℝ) + 1) * τ (φ k) ^ 2))) atTop
        (𝓝 2) := by
      have h1 : Tendsto (fun k ↦ 1 / 2 - 4 * (((K : ℝ) + 1) * τ (φ k) ^ 2)) atTop
          (𝓝 (1 / 2)) := by
        have := (tendsto_const_nhds (x := (1 : ℝ) / 2)).sub
          ((hτ2φ.const_mul ((K : ℝ) + 1)).const_mul 4)
        simpa using this
      have := (tendsto_const_nhds (x := (1 : ℝ))).div h1 (by norm_num)
      convert this using 2
      norm_num
    refine le_of_tendsto_of_tendsto ht hr ?_
    have hev : ∀ᶠ k in atTop, ((K : ℝ) + 1) * τ (φ k) ^ 2 ≤ 1 / 16 := by
      have h0 := hτ2φ.const_mul ((K : ℝ) + 1)
      rw [mul_zero] at h0
      exact h0.eventually (ge_mem_nhds (by norm_num))
    filter_upwards [hev] with k hk
    rw [Function.comp_apply, hlaw _ hgc]
    have h := integral_cutoff_le (μ := stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))))
      (hSpos (φ k)) (continuous_finsetSum _ fun i _ ↦ hcont (φ k) i).measurable hψ1 hψ2 hψ3
      (hψi _) (hτ _) (hJ _) hK0 (by linarith)
    rw [le_div_iff₀ (by linarith)]
    have e : ∫ x, (F (φ k) x).1 ^ 2 * max 0 (min 1 ((K : ℝ) + 1 - |(F (φ k) x).1|))
        ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))) =
        ∫ x, ((min (∑ i, M (φ k) x i) 2 - 1) / τ (φ k) ^ 2) ^ 2 * max 0 (min 1 ((K : ℝ) + 1 -
          |(min (∑ i, M (φ k) x i) 2 - 1) / τ (φ k) ^ 2|))
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))) := rfl
    rw [e]
    linarith
  have hUμ : Integrable (fun ω : ℝ × (Fin n → ℝ) ↦ ω.1 ^ 2) (μ : Measure (ℝ × (Fin n → ℝ))) ∧
      ∫ ω, ω.1 ^ 2 ∂(μ : Measure (ℝ × (Fin n → ℝ))) ≤ 2 := by
    refine integral_le_of_monotone (ν := (μ : Measure (ℝ × (Fin n → ℝ))))
      (gs := fun (K : ℕ) (ω : ℝ × (Fin n → ℝ)) ↦ ω.1 ^ 2 * max 0 (min 1 ((K : ℝ) + 1 - |ω.1|)))
      (fun K ↦ by fun_prop) (fun K ω ↦ mul_nonneg (sq_nonneg _) (le_max_left _ _))
      (fun ω a b hab ↦ ?_) (fun ω ↦ ?_) (by fun_prop) (fun K ↦ ?_) hcut
    · have : (a : ℝ) ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl (by linarith)))
        (sq_nonneg _)
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈|ω.1|⌉₊) fun K hK ↦ ?_
      have : |ω.1| ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast hK)
      show ω.1 ^ 2 * max 0 (min 1 ((K : ℝ) + 1 - |ω.1|)) = ω.1 ^ 2
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    · exact Integrable.of_bound (by fun_prop) (((K : ℝ) + 1) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_sq_mul_cutoff_le (Nat.cast_nonneg K) ω.1)
  have hsumμ : ∀ᵐ ω ∂(μ : Measure (ℝ × (Fin n → ℝ))), ∑ i, ω.2 i = 0 := by
    have hgc : Continuous fun ω : ℝ × (Fin n → ℝ) ↦ min |∑ i, ω.2 i| 1 := by fun_prop
    have hgb : ∀ ω : ℝ × (Fin n → ℝ), |min |∑ i, ω.2 i| 1| ≤ 1 := fun ω ↦ by
      rw [abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
      exact min_le_right _ _
    have ht := tendsto_integral_of_bounded hlim hgc hgb
    have hup : Tendsto (fun k ↦ 5 * τ (φ k) + 4 * τ (φ k) ^ 4) atTop (𝓝 0) := by
      simpa using (hτφ.const_mul 5).add ((hτφ.pow 4).const_mul 4)
    have hle : ∫ ω, min |∑ i, ω.2 i| 1 ∂(μ : Measure (ℝ × (Fin n → ℝ))) ≤ 0 := by
      refine le_of_tendsto_of_tendsto ht hup (Eventually.of_forall fun k ↦ ?_)
      exact (hlaw (φ k) hgc).le.trans (integral_min_abs_sum_le (hpos (φ k))
        (fun i ↦ (hcont _ i).measurable) (hsum _) hψ1 hψ2 (hψi _) (hτ _) (hJ _))
    have hnn : ∀ ω : ℝ × (Fin n → ℝ), 0 ≤ min |∑ i, ω.2 i| 1 := fun ω ↦
      le_min (abs_nonneg _) zero_le_one
    have hz := (integral_eq_zero_iff_of_nonneg hnn (Integrable.of_bound hgc.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hgb ω))).1
      (le_antisymm hle (integral_nonneg hnn))
    filter_upwards [hz] with ω hω
    simp only [Pi.zero_apply] at hω
    rcases min_eq_iff.1 hω with h | h
    · exact abs_eq_zero.1 h.1
    · norm_num at h

  have hT0 := tendsto_integral_tail_bound
  have hUI : ∀ G : ℝ × (Fin n → ℝ) → ℝ, Continuous G → (∀ ω, 0 ≤ G ω) → ∀ A W : ℝ, 0 ≤ A →
      1 ≤ W → (∀ ω, G ω ≤ A + W * ∑ i, ω.2 i ^ 2) →
      Integrable G (μ : Measure (ℝ × (Fin n → ℝ))) ∧
        Tendsto (fun k ↦ ∫ ω, G ω ∂(ν (φ k) : Measure (ℝ × (Fin n → ℝ)))) atTop
          (𝓝 (∫ ω, G ω ∂(μ : Measure (ℝ × (Fin n → ℝ))))) := by
    intro G hGc hG0 A W hA hW hGle
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hGi : ∀ k, Integrable G (ν k : Measure (ℝ × (Fin n → ℝ))) := by
      intro k
      obtain ⟨-, -, hZ2i, -⟩ := hb k
      refine (integrable_map_measure (g := G) (f := F k) hGc.aestronglyMeasurable
        (hFc k).aemeasurable).2 ?_
      have hsZ : Integrable (fun x ↦ ∑ i, (F k x).2 i ^ 2)
          (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := integrable_finsetSum _ fun i _ ↦ hZ2i i
      refine ((integrable_const A).add (hsZ.const_mul W)).mono'
        (hGc.comp (hFc k)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      show ‖G (F k x)‖ ≤ A + W * ∑ i, (F k x).2 i ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _)]
      exact hGle (F k x)
    refine tendsto_integral_of_tail hlim hGc hG0 (fun k ↦ hGi (φ k)) fun ε hε ↦ ?_
    have hc : 0 < ε / (2 * W * n) := by positivity
    obtain ⟨R', hR'0, hR'⟩ : ∃ R', 0 ≤ R' ∧
        ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R') 0 ∂gaussianReal 0 1 ≤ ε / (2 * W * n) := by
      obtain ⟨R', hR'⟩ := eventually_atTop.1 (hT0.eventually (ge_mem_nhds hc))
      exact ⟨max R' 0, le_max_right _ _, hR' _ (le_max_left _ _)⟩
    refine ⟨A + n * W * R', ?_⟩
    have hev : ∀ᶠ k in atTop, 64 * τ (φ k) ^ 2 ≤ ε / (2 * W * n) := by
      have h0 := hτ2φ.const_mul 64
      rw [mul_zero] at h0
      exact h0.eventually (ge_mem_nhds hc)
    filter_upwards [hev] with k hk
    have hgc : Continuous fun ω ↦ max (G ω - (A + n * W * R')) 0 := by fun_prop
    refine (le_of_eq (hlaw (φ k) hgc)).trans ?_
    obtain ⟨-, -, hZ2i, -⟩ := hb (φ k)
    have hmx : ∀ i, Integrable (fun x ↦ max ((F (φ k) x).2 i ^ 2 - R') 0)
        (stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) := fun i ↦
      ((hZ2i i).sub (integrable_const R')).pos_part
    have hsi : Integrable (fun x ↦ W * ∑ i, max ((F (φ k) x).2 i ^ 2 - R') 0)
        (stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) :=
      (integrable_finsetSum _ fun i _ ↦ hmx i).const_mul W
    have hpt : ∀ x, max (G (F (φ k) x) - (A + n * W * R')) 0 ≤
        W * ∑ i, max ((F (φ k) x).2 i ^ 2 - R') 0 := by
      intro x
      have h1 : ∑ i, ((F (φ k) x).2 i ^ 2 - R') ≤ ∑ i, max ((F (φ k) x).2 i ^ 2 - R') 0 :=
        Finset.sum_le_sum fun i _ ↦ le_max_left _ _
      have h2 : 0 ≤ ∑ i, max ((F (φ k) x).2 i ^ 2 - R') 0 :=
        Finset.sum_nonneg fun i _ ↦ le_max_right _ _
      have e : ∑ i, ((F (φ k) x).2 i ^ 2 - R') = ∑ i, (F (φ k) x).2 i ^ 2 - n * R' := by
        rw [Finset.sum_sub_distrib]
        simp
      have h3 := hGle (F (φ k) x)
      refine max_le ?_ (by positivity)
      nlinarith
    refine (integral_mono (((hGi (φ k)).comp_measurable (hFc _).measurable |>.sub
      (integrable_const _)).pos_part) hsi hpt).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hmx i]
    have hs : ∑ i, ∫ x, max ((F (φ k) x).2 i ^ 2 - R') 0
        ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))) ≤ ∑ _i : Fin n,
        (ε / (2 * W * n) + ε / (2 * W * n)) := Finset.sum_le_sum fun i _ ↦ by
      have := integral_tail_coordinate_le hn (hpos (φ k)) (hcont _) (hlog _) (hint _) (hp _)
        (hsum _) hψm hψ1 hψ2 (hψi _) (hτ _) (hτ8 _) (hJ _) i R'
      linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have e : W * (n * (ε / (2 * W * n) + ε / (2 * W * n))) = ε := by
      field_simp
      ring
    calc W * ∑ i, ∫ x, max ((F (φ k) x).2 i ^ 2 - R') 0
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))) ≤
          W * (n * (ε / (2 * W * n) + ε / (2 * W * n))) :=
          mul_le_mul_of_nonneg_left hs (by linarith)
      _ = ε := e

  have hWle : ∀ (w : Fin n → ℝ) (ω : ℝ × (Fin n → ℝ)),
      (∑ i, w i * ω.2 i) ^ 2 ≤ (1 + ∑ i, w i ^ 2) * ∑ i, ω.2 i ^ 2 := by
    intro w ω
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w ω.2
    have h2 : 0 ≤ ∑ i, ω.2 i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith
  have hW1 : ∀ w : Fin n → ℝ, 1 ≤ 1 + ∑ i, w i ^ 2 := fun w ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hsq : ∀ w : Fin n → ℝ,
      Integrable (fun ω : ℝ × (Fin n → ℝ) ↦ (∑ i, w i * ω.2 i) ^ 2)
        (μ : Measure (ℝ × (Fin n → ℝ))) ∧
      Tendsto (fun k ↦ ∫ ω, (∑ i, w i * ω.2 i) ^ 2 ∂(ν (φ k) : Measure (ℝ × (Fin n → ℝ))))
        atTop (𝓝 (∫ ω, (∑ i, w i * ω.2 i) ^ 2 ∂(μ : Measure (ℝ × (Fin n → ℝ))))) := fun w ↦
    hUI _ (by fun_prop) (fun ω ↦ sq_nonneg _) 0 _ le_rfl (hW1 w) fun ω ↦ by
      rw [zero_add]
      exact hWle w ω
  have hmax : ∀ x : ℝ, max x 0 ≤ 1 + x ^ 2 := fun x ↦
    max_le (by nlinarith [sq_nonneg (x - 1 / 2)]) (by positivity)
  have hmean : ∀ w : Fin n → ℝ, ∫ ω, ∑ i, w i * ω.2 i ∂(μ : Measure (ℝ × (Fin n → ℝ))) = 0 := by
    intro w
    have Ip := hUI (fun ω ↦ max (∑ i, w i * ω.2 i) 0) (by fun_prop) (fun ω ↦ le_max_right _ _)
      1 _ zero_le_one (hW1 w) fun ω ↦ (hmax _).trans (by linarith [hWle w ω])
    have In := hUI (fun ω ↦ max (-∑ i, w i * ω.2 i) 0) (by fun_prop) (fun ω ↦ le_max_right _ _)
      1 _ zero_le_one (hW1 w) fun ω ↦ by
        have h1 := hWle w ω
        have h2 := neg_sq (∑ i, w i * ω.2 i)
        exact (hmax _).trans (by linarith)
    have hsplit : ∀ x : ℝ, x = max x 0 - max (-x) 0 := fun x ↦ by
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
    have hμsplit : ∫ ω, ∑ i, w i * ω.2 i ∂(μ : Measure (ℝ × (Fin n → ℝ))) =
        ∫ ω, max (∑ i, w i * ω.2 i) 0 ∂(μ : Measure (ℝ × (Fin n → ℝ))) -
          ∫ ω, max (-∑ i, w i * ω.2 i) 0 ∂(μ : Measure (ℝ × (Fin n → ℝ))) := by
      rw [← integral_sub Ip.1 In.1]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ hsplit _)
    have hlim1 := Ip.2.sub In.2
    rw [← hμsplit] at hlim1
    have hseq : ∀ k, ∫ ω, max (∑ i, w i * ω.2 i) 0 ∂(ν (φ k) : Measure (ℝ × (Fin n → ℝ))) -
        ∫ ω, max (-∑ i, w i * ω.2 i) 0 ∂(ν (φ k) : Measure (ℝ × (Fin n → ℝ))) =
        ∑ i, w i * ∫ x, (F (φ k) x).2 i ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))) := by
      intro k
      obtain ⟨-, hZb, -, -⟩ := hb (φ k)
      have hZi : ∀ i, Integrable (fun x ↦ (F (φ k) x).2 i)
          (stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) := fun i ↦
        Integrable.of_bound
          ((continuous_apply i).comp (continuous_snd.comp (hFc _))).aestronglyMeasurable
          (2 / τ (φ k)) (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hZb x i)
      have hℓ : Integrable (fun x ↦ ∑ i, w i * (F (φ k) x).2 i)
          (stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) :=
        integrable_finsetSum _ fun i _ ↦ (hZi i).const_mul (w i)
      have h1 : Integrable (fun x ↦ max (∑ i, w i * (F (φ k) x).2 i) 0)
          (stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) := hℓ.pos_part
      have h2 : Integrable (fun x ↦ max (-∑ i, w i * (F (φ k) x).2 i) 0)
          (stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) := hℓ.neg.pos_part
      rw [hlaw _ (by fun_prop), hlaw _ (by fun_prop), ← integral_sub h1 h2]
      calc ∫ x, (max (∑ i, w i * (F (φ k) x).2 i) 0 - max (-∑ i, w i * (F (φ k) x).2 i) 0)
            ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))) =
            ∫ x, ∑ i, w i * (F (φ k) x).2 i ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))) :=
            integral_congr_ae (ae_of_all _ fun x ↦ (hsplit _).symm)
        _ = ∑ i, ∫ x, w i * (F (φ k) x).2 i ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))) :=
            integral_finsetSum _ fun i _ ↦ (hZi i).const_mul (w i)
        _ = _ := Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    simp_rw [hseq] at hlim1
    have hz : Tendsto (fun k ↦ ∑ i, w i * ∫ x, (F (φ k) x).2 i
        ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ i : Fin n, w i * 0 by simp]
      refine tendsto_finsetSum _ fun i _ ↦ (tendsto_const_nhds (x := w i)).mul ?_
      have hb3 : Tendsto (fun k ↦ 8 * τ (φ k) ^ 3) atTop (𝓝 0) := by
        simpa using (hτφ.pow 3).const_mul 8
      refine squeeze_zero_norm (fun k ↦ ?_) hb3
      rw [Real.norm_eq_abs]
      exact abs_integral_deviation_le (hpos _) (fun i ↦ (hcont _ i).measurable) (hint _) (hp _)
        hψ1 hψ2 (hψi _) (hτ _) (hJ _) i
    exact tendsto_nhds_unique hlim1 hz

  have hℓc : ∀ w : Fin n → ℝ, Continuous fun ω : ℝ × (Fin n → ℝ) ↦ ∑ i, w i * ω.2 i :=
    fun w ↦ by fun_prop
  have hconv : ∀ k i, ConvexOn ℝ univ fun x ↦ M k x i := fun k i ↦
    convexOn_of_convexOn_log (hpos k · i) (by simpa using hlog k {i} (Finset.singleton_nonempty i))
  have hcqℓ : ∀ w : Fin n → ℝ, ConvexOn ℝ univ (fun z ↦ quantile
      ((μ : Measure (ℝ × (Fin n → ℝ))).map fun ω ↦ ∑ i, w i * ω.2 i) (normalCDF z)) := by
    intro w
    set c : ℝ := 1 + ∑ i, |w i| with hc
    have hc0 : ∀ i, 0 ≤ c + w i := fun i ↦ by
      have h1 : |w i| ≤ ∑ j, |w j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ i)
      have h2 := neg_abs_le (w i)
      linarith
    have hX : ∀ k, Continuous fun x ↦ ∑ i, (c + w i) * ((M (φ k) x i - p (φ k) i) / τ (φ k)) :=
      fun k ↦ continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (((hcont _ i).sub continuous_const).div_const _)
    refine convexOn_quantile_normalCDF_of_close
      (Ω := fun k ↦ EuclideanSpace ℝ (Fin (d (φ k))))
      (P := fun k ↦ stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))))
      (X := fun k x ↦ ∑ i, (c + w i) * ((M (φ k) x i - p (φ k) i) / τ (φ k)))
      (Y := fun k x ↦ ∑ i, w i * (F (φ k) x).2 i) (fun k ↦ (hX k).measurable)
      (fun k ↦ ((hℓc w).comp (hFc _)).measurable)
      (ν := μ.map fun ω ↦ ∑ i, w i * ω.2 i)
      (νs := fun k ↦ (ν (φ k)).map fun ω ↦ ∑ i, w i * ω.2 i)
      (fun k ↦ Measure.map_map (hℓc w).measurable (hFc _).measurable)
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim (hℓc w))
      (Eventually.of_forall fun k ↦ ?_) fun ε hε ↦ ?_
    · set β : ℝ := -(1 / τ (φ k)) * ∑ i, (c + w i) * p (φ k) i
      have e : (fun x ↦ ∑ i, (c + w i) * ((M (φ k) x i - p (φ k) i) / τ (φ k))) =
          fun x ↦ 1 / τ (φ k) * ∑ i, (c + w i) * M (φ k) x i + β := by
        funext x
        simp only [β, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp
        ring
      show ConvexOn ℝ univ fun z ↦ quantile ((stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))).map
        fun x ↦ ∑ i, (c + w i) * ((M (φ k) x i - p (φ k) i) / τ (φ k))) (normalCDF z)
      rw [e]
      exact convexOn_quantile_normalCDF_stdGaussian_affine
        (convexOn_sum_mul Finset.univ hc0 fun i ↦ hconv (φ k) i)
        (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hcont _ i))
        (by have := hτ (φ k); positivity) β
    · have hup : Tendsto (fun k ↦ 4 * τ (φ k) ^ 4 + 4 * (c * τ (φ k)) ^ 2 / ε ^ 2) atTop
          (𝓝 0) := by
        have h1 := (hτφ.pow 4).const_mul 4
        have h2 := (((hτφ.const_mul c).pow 2).const_mul 4).div_const (ε ^ 2)
        simpa using h1.add h2
      refine squeeze_zero (fun k ↦ measureReal_nonneg) (fun k ↦ ?_) hup
      exact measureReal_close_linear_le (hpos _) (fun i ↦ (hcont _ i).measurable) (hsum _) hψ1
        hψ2 (hψi _) (hτ _) (hJ _) c w hε
  have hgℓ : ∀ w : Fin n → ℝ, ∃ σ : ℝ, (μ : Measure (ℝ × (Fin n → ℝ))).map
      (fun ω ↦ ∑ i, w i * ω.2 i) = (gaussianReal 0 1).map fun z ↦ σ * z := by
    intro w
    have h₂ : ConvexOn ℝ univ (fun z ↦ quantile (((μ : Measure (ℝ × (Fin n → ℝ))).map
        fun ω ↦ ∑ i, w i * ω.2 i).map fun x ↦ -x) (normalCDF z)) := by
      have e : ((μ : Measure (ℝ × (Fin n → ℝ))).map fun ω ↦ ∑ i, w i * ω.2 i).map
          (fun x ↦ -x) = (μ : Measure (ℝ × (Fin n → ℝ))).map
            fun ω ↦ ∑ i, (-w) i * ω.2 i := by
        rw [Measure.map_map (by fun_prop) (hℓc w).measurable]
        congr 1
        funext ω
        simp [Finset.sum_neg_distrib]
      rw [e]
      exact hcqℓ (-w)
    obtain ⟨α, β, -, hαβ⟩ := eq_map_affine_of_convexOn_quantile (hcqℓ w) h₂
    have hβ : β = 0 := by
      have h1 := hmean w
      have h2 : ∫ x, x ∂((μ : Measure (ℝ × (Fin n → ℝ))).map fun ω ↦ ∑ i, w i * ω.2 i) =
          ∫ ω, ∑ i, w i * ω.2 i ∂(μ : Measure (ℝ × (Fin n → ℝ))) :=
        integral_map (hℓc w).measurable.aemeasurable aestronglyMeasurable_id
      have h3 : ∫ x, x ∂((gaussianReal 0 1).map fun z ↦ α * z + β) =
          ∫ z, (α * z + β) ∂gaussianReal 0 1 :=
        integral_map (by fun_prop) aestronglyMeasurable_id
      rw [← h2, hαβ, h3] at h1
      have hi : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 1).integrable le_rfl
      rw [integral_add (hi.const_mul α) (integrable_const β), integral_const_mul,
        integral_id_gaussianReal] at h1
      simpa using h1
    refine ⟨α, ?_⟩
    rw [hαβ, hβ]
    simp only [add_zero]

  have hpφ : ∀ i, Tendsto (fun k ↦ p (φ k) i) atTop (𝓝 (m i)) := fun i ↦
    (hprior i).comp hφ.tendsto_atTop
  have hphalf : ∀ᶠ k in atTop, ∀ i, m i / 2 < p (φ k) i :=
    eventually_all.2 fun i ↦ (hpφ i).eventually (lt_mem_nhds (by linarith [hm i]))
  have hcqH : ∀ w : Fin n → ℝ, ConvexOn ℝ univ (fun z ↦ quantile
      ((μ : Measure (ℝ × (Fin n → ℝ))).map fun ω ↦ ω.1 - (∑ i, (ω.2 i / √(m i)) ^ 2) / 2 +
        ∑ i, w i * (ω.2 i / √(m i))) (normalCDF z)) := by
    intro w
    set v : Fin n → ℝ := fun i ↦ w i / √(m i) with hv
    set H : ℝ × (Fin n → ℝ) → ℝ := fun ω ↦ ω.1 - (∑ i, (ω.2 i / √(m i)) ^ 2) / 2 +
      ∑ i, w i * (ω.2 i / √(m i)) with hH
    have hHc : Continuous H := by fun_prop
    have hHeq : ∀ ω : ℝ × (Fin n → ℝ),
        H ω = ω.1 - ∑ i, ω.2 i ^ 2 / (2 * m i) + ∑ i, v i * ω.2 i := by
      intro ω
      simp only [hH, hv]
      congr 1
      · congr 1
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_pow, sq_sqrt (hm i).le]
        field_simp
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    have hlogc : ∀ k i, Continuous fun x ↦ log (M k x i) := fun k i ↦
      (hcont k i).log fun x ↦ (hpos k x i).ne'
    have hlogcv : ∀ k i, ConvexOn ℝ univ fun x ↦ log (M k x i) := fun k i ↦ by
      simpa using hlog k {i} (Finset.singleton_nonempty i)
    have hp_pos : ∀ k i, 0 < p k i := fun k i ↦ by
      rw [← hp k i, integral_pos_iff_support_of_nonneg (fun x ↦ (hpos k x i).le) (hint k i)]
      have : Function.support (fun x ↦ M k x i) = univ :=
        eq_univ_of_forall fun x ↦ (hpos k x i).ne'
      rw [this, measure_univ]
      exact one_pos
    have hXc : ∀ k, Continuous fun x ↦
        ∑ i, p (φ k) i * (1 + τ (φ k) * v i) * log (M (φ k) x i / p (φ k) i) / τ (φ k) ^ 2 :=
      fun k ↦ continuous_finsetSum _ fun i _ ↦ (continuous_const.mul
        (((hcont _ i).div_const _).log fun x ↦
          (div_pos (hpos _ x i) (hp_pos _ i)).ne')).div_const _
    have hτv : ∀ᶠ k in atTop, ∀ i, τ (φ k) * |v i| ≤ 1 := by
      refine eventually_all.2 fun i ↦ ?_
      have h0 := hτφ.mul_const |v i|
      rw [zero_mul] at h0
      exact h0.eventually (ge_mem_nhds one_pos)
    refine convexOn_quantile_normalCDF_of_close
      (Ω := fun k ↦ EuclideanSpace ℝ (Fin (d (φ k))))
      (P := fun k ↦ stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))))
      (X := fun k x ↦
        ∑ i, p (φ k) i * (1 + τ (φ k) * v i) * log (M (φ k) x i / p (φ k) i) / τ (φ k) ^ 2)
      (Y := fun k x ↦ H (F (φ k) x)) (fun k ↦ (hXc k).measurable)
      (fun k ↦ (hHc.comp (hFc _)).measurable)
      (ν := μ.map H) (νs := fun k ↦ (ν (φ k)).map H)
      (fun k ↦ Measure.map_map hHc.measurable (hFc _).measurable)
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hHc) ?_ fun ε hε ↦ ?_
    · filter_upwards [hτv] with k hk
      have hc0 : ∀ i, 0 ≤ p (φ k) i * (1 + τ (φ k) * v i) := fun i ↦ by
        have := neg_abs_le (v i)
        have := hk i
        have : 0 ≤ 1 + τ (φ k) * v i := by nlinarith [hτ (φ k)]
        exact mul_nonneg (hp_pos _ i).le this
      set β : ℝ := -(1 / τ (φ k) ^ 2) *
        ∑ i, p (φ k) i * (1 + τ (φ k) * v i) * log (p (φ k) i) with hβ
      have e : (fun x ↦
          ∑ i, p (φ k) i * (1 + τ (φ k) * v i) * log (M (φ k) x i / p (φ k) i) / τ (φ k) ^ 2) =
          fun x ↦ 1 / τ (φ k) ^ 2 *
            ∑ i, p (φ k) i * (1 + τ (φ k) * v i) * log (M (φ k) x i) + β := by
        funext x
        simp only [hβ, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [log_div (hpos _ x i).ne' (hp_pos _ i).ne']
        field_simp
        ring
      show ConvexOn ℝ univ fun z ↦ quantile ((stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))).map
        fun x ↦ ∑ i, p (φ k) i * (1 + τ (φ k) * v i) * log (M (φ k) x i / p (φ k) i) /
          τ (φ k) ^ 2) (normalCDF z)
      rw [e]
      exact convexOn_quantile_normalCDF_stdGaussian_affine
        (convexOn_sum_mul Finset.univ hc0 fun i ↦ hlogcv (φ k) i)
        (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hlogc _ i))
        (by have := hτ (φ k); positivity) β
    · refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun k ↦
        lt_of_lt_of_le hb measureReal_nonneg, fun a ha ↦ ?_⟩
      set R : ℝ := √(2 * n * K₂ / a) + 1 with hR
      have hR0 : 0 < R := by positivity
      have hRK : n * (K₂ / R ^ 2) ≤ a / 2 := by
        have h1 : 2 * n * K₂ / a ≤ R ^ 2 := by
          have := sq_sqrt (show 0 ≤ 2 * n * K₂ / a by positivity)
          nlinarith [sqrt_nonneg (2 * n * K₂ / a)]
        rw [div_le_iff₀ ha] at h1
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have hδ : Tendsto (fun k ↦ ∑ i, (R ^ 2 * |1 / (2 * m i) - 1 / (2 * p (φ k) i)| +
          τ (φ k) * R ^ 2 * |v i| / (2 * p (φ k) i) + 4 * τ (φ k) * R ^ 3 / p (φ k) i ^ 2))
          atTop (𝓝 0) := by
        have h : ∀ i, Tendsto (fun k ↦ R ^ 2 * |1 / (2 * m i) - 1 / (2 * p (φ k) i)| +
            τ (φ k) * R ^ 2 * |v i| / (2 * p (φ k) i) + 4 * τ (φ k) * R ^ 3 / p (φ k) i ^ 2)
            atTop (𝓝 (R ^ 2 * |1 / (2 * m i) - 1 / (2 * m i)| +
              0 * R ^ 2 * |v i| / (2 * m i) + 4 * 0 * R ^ 3 / m i ^ 2)) := by
          intro i
          have hm0 : m i ≠ 0 := (hm i).ne'
          refine ((tendsto_const_nhds.mul ((tendsto_const_nhds.sub
            (tendsto_const_nhds.div ((hpφ i).const_mul 2) (by positivity))).abs)).add
            (((hτφ.mul_const _).mul_const _).div ((hpφ i).const_mul 2) (by positivity))).add
            (((hτφ.const_mul 4).mul_const _).div ((hpφ i).pow 2) (by positivity))
        have := tendsto_finsetSum Finset.univ fun i _ ↦ h i
        simpa using this
      have hmin : 0 < Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m :=
        (Finset.lt_inf'_iff _).2 fun i _ ↦ hm i
      have hev := (hδ.eventually (gt_mem_nhds hε)).and
        ((((hτφ.pow 4).const_mul 4).eventually (gt_mem_nhds (by linarith : 4 * 0 ^ 4 < a / 2))).and
          (hphalf.and (hτv.and ((hτφ.mul_const R).eventually (gt_mem_nhds
            (show 0 * R < (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m) / 4 by
              rw [zero_mul]
              positivity))))))
      filter_upwards [hev] with k ⟨hk1, hk2, hk3, hk4, hk5⟩
      have hτR : ∀ i, τ (φ k) * R ≤ p (φ k) i / 2 := fun i ↦ by
        have h1 : Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m ≤ m i :=
          Finset.inf'_le m (Finset.mem_univ i)
        have h2 := hk3 i
        linarith
      have hmain := measureReal_close_log_le
        (μ := stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) (hpos _)
        (fun i ↦ (hcont _ i).measurable) (hsum _) (hp_pos _) hψ1 hψ2 (hψi _) (hτ _) (hJ _) hm
        (R := R) hτR hk4 hk1
      have hset : {x | ε ≤ |∑ i, p (φ k) i * (1 + τ (φ k) * v i) *
          log (M (φ k) x i / p (φ k) i) / τ (φ k) ^ 2 - H (F (φ k) x)|} =
          {x | ε ≤ |∑ i, p (φ k) i * (1 + τ (φ k) * v i) * log (M (φ k) x i / p (φ k) i) /
            τ (φ k) ^ 2 - ((min (∑ i, M (φ k) x i) 2 - 1) / τ (φ k) ^ 2 -
              ∑ i, ((min (M (φ k) x i) 2 - p (φ k) i) / τ (φ k)) ^ 2 / (2 * m i) +
                ∑ i, v i * ((min (M (φ k) x i) 2 - p (φ k) i) / τ (φ k)))|} := by
        ext x
        simp only [mem_ofPred_eq]
        rw [hHeq]
      have hmk : ∀ i, (stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))).real
          {x | R < |(min (M (φ k) x i) 2 - p (φ k) i) / τ (φ k)|} ≤ K₂ / R ^ 2 := by
        intro i
        obtain ⟨-, -, hZ2i, hZ2⟩ := hb (φ k)
        have hM := mul_meas_ge_le_integral_of_nonneg
          (μ := stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))))
          (f := fun x ↦ ((min (M (φ k) x i) 2 - p (φ k) i) / τ (φ k)) ^ 2)
          (ae_of_all _ fun x ↦ sq_nonneg _) (hZ2i i) (R ^ 2)
        have hsub : {x | R < |(min (M (φ k) x i) 2 - p (φ k) i) / τ (φ k)|} ⊆
            {x | R ^ 2 ≤ ((min (M (φ k) x i) 2 - p (φ k) i) / τ (φ k)) ^ 2} := by
          intro x hx
          simp only [mem_ofPred_eq] at hx ⊢
          exact (pow_le_pow_left₀ hR0.le hx.le 2).trans_eq (sq_abs _)
        rw [le_div_iff₀ (by positivity)]
        have := measureReal_mono (μ := stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) hsub
        nlinarith [hZ2 i, sq_nonneg R]
      have hsumk : ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))).real
          {x | R < |(min (M (φ k) x i) 2 - p (φ k) i) / τ (φ k)|} ≤ n * (K₂ / R ^ 2) := by
        calc _ ≤ ∑ _i : Fin n, K₂ / R ^ 2 := Finset.sum_le_sum fun i _ ↦ hmk i
          _ = n * (K₂ / R ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      show (stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))).real {x | ε ≤ |∑ i, p (φ k) i *
        (1 + τ (φ k) * v i) * log (M (φ k) x i / p (φ k) i) / τ (φ k) ^ 2 - H (F (φ k) x)|} < a
      rw [hset]
      linarith

  set ζ : ℝ × (Fin n → ℝ) → Fin n → ℝ := fun ω i ↦ ω.2 i / √(m i) with hζ
  have hζc : Continuous ζ := continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_snd).div_const _
  have hgauss : ∀ w : Fin n → ℝ, ∃ σ : ℝ, (μ : Measure (ℝ × (Fin n → ℝ))).map
      (fun ω ↦ ∑ i, w i * ζ ω i) = (gaussianReal 0 1).map fun z ↦ σ * z := by
    intro w
    obtain ⟨σ, hσ⟩ := hgℓ fun i ↦ w i / √(m i)
    refine ⟨σ, ?_⟩
    have e : (fun ω : ℝ × (Fin n → ℝ) ↦ ∑ i, w i * ζ ω i) =
        fun ω ↦ ∑ i, w i / √(m i) * ω.2 i := by
      funext ω
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hζ]
      ring
    rw [e, hσ]
  have hG := sum_sq_integral_mul_le_four (P := (μ : Measure (ℝ × (Fin n → ℝ)))) (ζ := ζ)
    (U := fun ω ↦ ω.1) measurable_fst hζc.measurable hUμ.1 hUμ.2 hgauss hcqH
  have hsqle : ∀ (ω : ℝ × (Fin n → ℝ)) i, ω.2 i ^ 2 ≤ ∑ l, ω.2 l ^ 2 := fun ω i ↦
    Finset.single_le_sum (fun l _ ↦ sq_nonneg (ω.2 l)) (Finset.mem_univ i)
  have hpm : ∀ (ω : ℝ × (Fin n → ℝ)) i j, (ω.2 i + ω.2 j) ^ 2 ≤ 0 + 4 * ∑ l, ω.2 l ^ 2 ∧
      (ω.2 i - ω.2 j) ^ 2 ≤ 0 + 4 * ∑ l, ω.2 l ^ 2 := fun ω i j ↦ by
    have h1 := hsqle ω i
    have h2 := hsqle ω j
    constructor <;> nlinarith [sq_nonneg (ω.2 i - ω.2 j), sq_nonneg (ω.2 i + ω.2 j)]
  have hP := fun i j ↦ hUI (fun ω ↦ (ω.2 i + ω.2 j) ^ 2) (by fun_prop) (fun ω ↦ sq_nonneg _)
    0 4 le_rfl (by norm_num) fun ω ↦ (hpm ω i j).1
  have hM := fun i j ↦ hUI (fun ω ↦ (ω.2 i - ω.2 j) ^ 2) (by fun_prop) (fun ω ↦ sq_nonneg _)
    0 4 le_rfl (by norm_num) fun ω ↦ (hpm ω i j).2
  have hpol : ∀ x y : ℝ, x * y = ((x + y) ^ 2 - (x - y) ^ 2) / 4 := fun x y ↦ by ring
  have hzz : ∀ i j, Integrable (fun ω : ℝ × (Fin n → ℝ) ↦ ω.2 i * ω.2 j)
      (μ : Measure (ℝ × (Fin n → ℝ))) := fun i j ↦
    (((hP i j).1.sub (hM i j).1).div_const 4).congr (ae_of_all _ fun ω ↦ (hpol _ _).symm)
  have hμzz : ∀ i j, ∫ ω, ω.2 i * ω.2 j ∂(μ : Measure (ℝ × (Fin n → ℝ))) =
      ((∫ ω, (ω.2 i + ω.2 j) ^ 2 ∂(μ : Measure (ℝ × (Fin n → ℝ)))) -
        ∫ ω, (ω.2 i - ω.2 j) ^ 2 ∂(μ : Measure (ℝ × (Fin n → ℝ)))) / 4 := fun i j ↦ by
    rw [← integral_sub (hP i j).1 (hM i j).1, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ hpol _ _)
  have hlimzz : ∀ i j, Tendsto (fun k ↦ ∫ x, (F (φ k) x).2 i * (F (φ k) x).2 j
      ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) atTop
      (𝓝 (∫ ω, ω.2 i * ω.2 j ∂(μ : Measure (ℝ × (Fin n → ℝ))))) := by
    intro i j
    rw [hμzz]
    refine (((hP i j).2.sub (hM i j).2).div_const 4).congr fun k ↦ ?_
    obtain ⟨-, hZb, hZ2i, -⟩ := hb (φ k)
    rw [hlaw _ (by fun_prop), hlaw _ (by fun_prop), ← integral_sub, ← integral_div]
    · exact integral_congr_ae (ae_of_all _ fun x ↦ (hpol _ _).symm)
    · exact ((hZ2i i).add (hZ2i j)).const_mul 2 |>.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg ((F (φ k) x).2 i - (F (φ k) x).2 j)])
    · exact ((hZ2i i).add (hZ2i j)).const_mul 2 |>.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg ((F (φ k) x).2 i + (F (φ k) x).2 j)])
  have hp0 : ∀ k i, 0 ≤ p k i := fun k i ↦ by
    rw [← hp k i]
    exact integral_nonneg fun x ↦ (hpos k x i).le
  have hτ1 : ∀ k, τ k ≤ 1 := fun k ↦ by nlinarith [hτ8 k, hτ k]
  refine ⟨φ, hφ, fun i j ↦ ∫ ω, ζ ω i * ζ ω j ∂(μ : Measure (ℝ × (Fin n → ℝ))), hG, ?_, ?_, ?_⟩
  · intro i
    have e1 : ∀ j, (∫ ω, ζ ω i * ζ ω j ∂(μ : Measure (ℝ × (Fin n → ℝ)))) * √(m j) =
        ∫ ω, ω.2 i * ω.2 j / √(m i) ∂(μ : Measure (ℝ × (Fin n → ℝ))) := fun j ↦ by
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have := (sqrt_pos.2 (hm j)).ne'
      simp only [hζ]
      field_simp
    simp_rw [e1]
    have hsi : ∫ ω, ∑ j, ω.2 i * ω.2 j / √(m i) ∂(μ : Measure (ℝ × (Fin n → ℝ))) =
        ∑ j, ∫ ω, ω.2 i * ω.2 j / √(m i) ∂(μ : Measure (ℝ × (Fin n → ℝ))) :=
      integral_finsetSum _ fun j _ ↦ (hzz i j).div_const _
    rw [← hsi]
    have : ∀ᵐ ω ∂(μ : Measure (ℝ × (Fin n → ℝ))), ∑ j, ω.2 i * ω.2 j / √(m i) = 0 := by
      filter_upwards [hsumμ] with ω hω
      rw [← Finset.sum_div, ← Finset.mul_sum, hω, mul_zero, zero_div]
    rw [integral_congr_ae this, integral_zero]
  · intro i j
    have htr : Tendsto (fun k ↦ τ (φ k) * (2 * 4 + K₂ + K₂) + 4 * τ (φ k) ^ 2 * 4 +
        24 * τ (φ k) ^ 2) atTop (𝓝 0) := by
      simpa using ((hτφ.mul_const _).add ((hτ2φ.const_mul 4).mul_const 4)).add
        (hτ2φ.const_mul 24)
    have hdist : Tendsto (fun k ↦ dist (∫ x, (F (φ k) x).2 i * (F (φ k) x).2 j
        ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))))
        ((∫ x, (M (φ k) x i - p (φ k) i * ∑ l, M (φ k) x l) *
          (M (φ k) x j - p (φ k) j * ∑ l, M (φ k) x l) / (∑ l, M (φ k) x l)
            ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) / τ (φ k) ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_) htr
      obtain ⟨⟨hU2i, hU2⟩, -, hZ2i, hZ2⟩ := hb (φ k)
      rw [dist_comm, Real.dist_eq]
      refine (abs_integral_covariance_sub_le (hpos _) (fun i ↦ (hcont _ i).measurable) (hint _)
        (hp0 _) (hsum _) hψ1 hψ2 (hψi _) (hτ _) (hJ _) i j hU2i hZ2i).trans ?_
      have h1 := hZ2 i
      have h2 := hZ2 j
      have hτk := hτ (φ k)
      have h3 : τ (φ k) * (2 * ∫ x, ((min (∑ l, M (φ k) x l) 2 - 1) / τ (φ k) ^ 2) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))) +
          ∫ x, ((min (M (φ k) x i) 2 - p (φ k) i) / τ (φ k)) ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))) +
          ∫ x, ((min (M (φ k) x j) 2 - p (φ k) j) / τ (φ k)) ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) ≤
          τ (φ k) * (2 * 4 + K₂ + K₂) := mul_le_mul_of_nonneg_left (by linarith) hτk.le
      have h4 : 4 * τ (φ k) ^ 2 * ∫ x, ((min (∑ l, M (φ k) x l) 2 - 1) / τ (φ k) ^ 2) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k)))) ≤ 4 * τ (φ k) ^ 2 * 4 :=
        mul_le_mul_of_nonneg_left hU2 (by positivity)
      linarith
    have hval : (∫ ω, ζ ω i * ζ ω j ∂(μ : Measure (ℝ × (Fin n → ℝ)))) * √(m i * m j) =
        ∫ ω, ω.2 i * ω.2 j ∂(μ : Measure (ℝ × (Fin n → ℝ))) := by
      rw [← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hi := (sqrt_pos.2 (hm i)).ne'
      have hj := (sqrt_pos.2 (hm j)).ne'
      simp only [hζ]
      rw [sqrt_mul (hm i).le]
      field_simp
    rw [hval]
    exact (hlimzz i j).congr_dist hdist
  · have hnn : ∀ k, 0 ≤ (∫ x, ∑ i, (M (φ k) x i - p (φ k) i * ∑ j, M (φ k) x j) ^ 2 /
        (∑ j, M (φ k) x j) * min (∑ j, |M (φ k) x j / (∑ l, M (φ k) x l) - p (φ k) j|) 1
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) / τ (φ k) ^ 2 := fun k ↦
      div_nonneg (integral_nonneg fun x ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg
        (div_nonneg (sq_nonneg _) (hSpos _ x).le)
        (le_min (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) zero_le_one)) (sq_nonneg _)
    refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun k ↦ lt_of_lt_of_le hb (hnn k),
      fun a ha ↦ ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    obtain ⟨R, hR0, hR⟩ : ∃ R, 0 ≤ R ∧
        ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0 ∂gaussianReal 0 1 ≤ a / (16 * n) := by
      obtain ⟨R', hR'⟩ := eventually_atTop.1 (hT0.eventually (ge_mem_nhds
        (show (0 : ℝ) < a / (16 * n) by positivity)))
      exact ⟨max R' 0, le_max_right _ _, hR' _ (le_max_left _ _)⟩
    have hrest : Tendsto (fun k ↦ n * (4 * (64 * τ (φ k) ^ 2) +
        4 * R * τ (φ k) * (n * (1 + K₂) + n * 5) + 24 * τ (φ k) ^ 2)) atTop (𝓝 0) := by
      simpa using ((((hτ2φ.const_mul 64).const_mul 4).add
        ((hτφ.const_mul (4 * R)).mul_const _)).add (hτ2φ.const_mul 24)).const_mul (n : ℝ)
    filter_upwards [hrest.eventually (gt_mem_nhds (half_pos ha))] with k hk
    obtain ⟨⟨hU2i, hU2⟩, -, hZ2i, hZ2⟩ := hb (φ k)
    have hc := integral_cubic_le (μ := stdGaussian (EuclideanSpace ℝ (Fin (d (φ k))))) (hpos _)
      (fun i ↦ (hcont _ i).measurable) (hint _) (hp0 _) (hsum _) hψ1 hψ2 (hψi _) (hτ _) (hτ1 _)
      (hJ _) hU2i hU2 hZ2i hZ2 hR0 (T := ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0
        ∂gaussianReal 0 1 + 64 * τ (φ k) ^ 2) fun l ↦ integral_tail_coordinate_le hn (hpos _)
          (hcont _) (hlog _) (hint _) (hp _) (hsum _) hψm hψ1 hψ2 (hψi _) (hτ _) (hτ8 _) (hJ _)
          l R
    have h4 : (n : ℝ) * (4 * ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0 ∂gaussianReal 0 1)
        ≤ a / 4 := by
      have h5 : (n : ℝ) * (a / (16 * n)) = a / 16 := by
        field_simp
      have h6 := mul_le_mul_of_nonneg_left hR hn0.le
      have h7 : (n : ℝ) * (4 * ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0 ∂gaussianReal 0 1)
          = 4 * (n * ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0 ∂gaussianReal 0 1) := by
        ring
      linarith
    have h8 : (n : ℝ) * (4 * ((∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0
        ∂gaussianReal 0 1) + 64 * τ (φ k) ^ 2) + 4 * R * τ (φ k) * (n * (1 + K₂) + n * 5) +
        24 * τ (φ k) ^ 2) = n * (4 * ∫ z, max (2 * 300000 ^ 2 * (1 + |z|) ^ 2 - R) 0
          ∂gaussianReal 0 1) + n * (4 * (64 * τ (φ k) ^ 2) +
            4 * R * τ (φ k) * (n * (1 + K₂) + n * 5) + 24 * τ (φ k) ^ 2) := by
      ring
    linarith

end B0142
