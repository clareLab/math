module

public import B0142.Information.Bound
public import B0142.Limit.Covariance

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal

theorem false_of_information {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hm1 : ∑ i, m i = 1) {η m₀ : ℝ} (hη : 0 < η) (hm₀ : 0 < m₀)
    {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψ3 : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3)
    {d : ℕ → ℕ} {M : ∀ k, EuclideanSpace ℝ (Fin (d k)) → Fin n → ℝ} {J : ℕ → ℝ}
    (hpos : ∀ k x i, 0 < M k x i) (hMc : ∀ k i, Continuous fun x ↦ M k x i)
    (hlog : ∀ k (A : Finset (Fin n)), A.Nonempty →
      ConvexOn ℝ univ fun x ↦ log (∑ i ∈ A, M k x i))
    (hMi : ∀ k i, Integrable (fun x ↦ M k x i) (stdGaussian (EuclideanSpace ℝ (Fin (d k)))))
    (hp : ∀ k i, ∫ x, M k x i ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) = m i)
    (hψi : ∀ k, Integrable (fun x ↦ ψ (∑ i, M k x i))
      (stdGaussian (EuclideanSpace ℝ (Fin (d k)))))
    (hJ : ∀ k, ∫ x, ψ (∑ i, M k x i) ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) = J k)
    (hJk : ∀ k, J k ≤ 1 / ((k : ℝ) + 64))
    (hAi : ∀ k i, ∫ x, (M k x i - m i * ∑ l, M k x l) * (M k x i - m i * ∑ l, M k x l) /
      (∑ l, M k x l) ∂stdGaussian (EuclideanSpace ℝ (Fin (d k))) ≤ 2 ^ 41 * (m i * √(J k) + J k))
    (hviol : ∀ k, (1 + η) * √((n : ℝ) - 1) * √(J k) <
      ∑ i, (∫ x, (M k x i - m i * ∑ l, M k x l) * (M k x i - m i * ∑ l, M k x l) /
        (∑ l, M k x l) ∂stdGaussian (EuclideanSpace ℝ (Fin (d k)))) / (2 * m i) +
      8 / m₀ ^ 2 * ∫ x, ∑ i, (M k x i - m i * ∑ j, M k x j) ^ 2 / (∑ j, M k x j) *
        min (∑ j, |M k x j / (∑ l, M k x l) - m j|) 1
          ∂stdGaussian (EuclideanSpace ℝ (Fin (d k)))) : False := by
  set A : ℕ → Fin n → ℝ := fun k i ↦ ∫ x, (M k x i - m i * ∑ l, M k x l) *
    (M k x i - m i * ∑ l, M k x l) / (∑ l, M k x l) ∂stdGaussian (EuclideanSpace ℝ (Fin (d k)))
    with hA
  set Bc : ℕ → ℝ := fun k ↦ ∫ x, ∑ i, (M k x i - m i * ∑ j, M k x j) ^ 2 / (∑ j, M k x j) *
    min (∑ j, |M k x j / (∑ l, M k x l) - m j|) 1 ∂stdGaussian (EuclideanSpace ℝ (Fin (d k)))
    with hBc
  have hn0 : 0 < n := by omega
  have hSpos : ∀ k x, 0 < ∑ i, M k x i := fun k x ↦
    Finset.sum_pos (fun i _ ↦ hpos k x i) ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  have hm1' : ∀ i, m i ≤ 1 := fun i ↦ by
    have := Finset.single_le_sum (fun j _ ↦ (hm j).le) (Finset.mem_univ i)
    rwa [hm1] at this
  have hD : ∀ k x i, |M k x i - m i * ∑ l, M k x l| ≤ ∑ l, M k x l := fun k x i ↦
    abs_sub_mul_sum_le (fun x i ↦ (hpos k x i).le) (fun i ↦ (hm i).le) hm1' x i
  have hSc : ∀ k, Continuous fun x ↦ ∑ l, M k x l := fun k ↦
    continuous_finsetSum _ fun l _ ↦ hMc k l
  have hDc : ∀ k i, Continuous fun x ↦ M k x i - m i * ∑ l, M k x l := fun k i ↦
    (hMc k i).sub (continuous_const.mul (hSc k))
  have hAint : ∀ k i, Integrable (fun x ↦ (M k x i - m i * ∑ l, M k x l) *
      (M k x i - m i * ∑ l, M k x l) / (∑ l, M k x l))
        (stdGaussian (EuclideanSpace ℝ (Fin (d k)))) := fun k i ↦
    integrable_mul_div_sum (hMc k) (hMi k) (hSpos k) _ _ (hDc k i) (hDc k i)
      (fun x ↦ hD k x i) (fun x ↦ hD k x i)
  have hA0 : ∀ k i, 0 ≤ A k i := fun k i ↦
    integral_nonneg fun x ↦ div_nonneg (mul_self_nonneg _) (hSpos k x).le
  have hBcA : ∀ k, Bc k ≤ ∑ i, A k i := fun k ↦ by
    simp only [hBc, hA]
    rw [← integral_finsetSum _ fun i _ ↦ hAint k i]
    refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (sq_nonneg _) (hSpos k x).le)
        (le_min (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) zero_le_one))
      (integrable_finsetSum _ fun i _ ↦ hAint k i) (ae_of_all _ fun x ↦ ?_)
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]
    exact mul_le_of_le_one_right (div_nonneg (mul_self_nonneg _) (hSpos k x).le)
      (min_le_right _ _)
  have hJ0 : ∀ k, 0 ≤ J k := fun k ↦ by
    rw [← hJ]; exact integral_nonneg fun x ↦ nonneg_of_divergence_bounds hψ1 hψ2 (hSpos k x)
  have hJpos : ∀ k, 0 < J k := by
    intro k
    rcases (hJ0 k).eq_or_lt with h | h
    · exfalso
      have hii : ∀ i, A k i = 0 := fun i ↦ le_antisymm (by
        have := hAi k i
        rw [← h, Real.sqrt_zero] at this
        simpa using this) (hA0 k i)
      have hB0 : Bc k ≤ 0 := (hBcA k).trans (by simp [hii])
      have := hviol k
      have e : ∑ i, A k i / (2 * m i) = 0 := by simp [hii]
      rw [← h, Real.sqrt_zero, mul_zero] at this
      have h8 : 0 ≤ 8 / m₀ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hB0 h8
      linarith
    · exact h
  have hJlim : Tendsto J atTop (𝓝 0) := by
    refine squeeze_zero hJ0 hJk ?_
    have : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 64)) atTop atTop :=
      tendsto_atTop_add_const_right _ 64 tendsto_natCast_atTop_atTop
    refine this.inv_tendsto_atTop.congr fun k ↦ ?_
    simp only [Pi.inv_apply, one_div]
  have hJ64 : ∀ k, J k ≤ 1 / 64 := fun k ↦
    (hJk k).trans (one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)]))
  set τ : ℕ → ℝ := fun k ↦ √(√(J k)) with hτdef
  have hτ : ∀ k, 0 < τ k := fun k ↦ Real.sqrt_pos.2 (Real.sqrt_pos.2 (hJpos k))
  have hτ2 : ∀ k, τ k ^ 2 = √(J k) := fun k ↦ Real.sq_sqrt (Real.sqrt_nonneg _)
  have hτ4 : ∀ k, τ k ^ 4 = J k := fun k ↦ by
    rw [show τ k ^ 4 = (τ k ^ 2) ^ 2 by ring, hτ2, Real.sq_sqrt (hJ0 k)]
  have hτ8 : ∀ k, τ k ^ 2 ≤ 1 / 8 := fun k ↦ by
    rw [hτ2, show (1 : ℝ) / 8 = √(1 / 64) by
      rw [show (1 : ℝ) / 64 = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (hJ64 k)
  have hτlim : Tendsto τ atTop (𝓝 0) := by
    rw [hτdef]
    simpa using hJlim.sqrt.sqrt
  obtain ⟨φ, hφ, C, hC4, hCm, hconv, hcub⟩ := exists_limit_covariance hn hm (d := d) (M := M)
    (p := fun _ ↦ m) (ψ := ψ) (τ := τ) hpos hMc hlog hMi hp (fun _ ↦ hm1)
    (fun i ↦ tendsto_const_nhds) hψm hψ1 hψ2 hψ3 hψi hτ hτ8 (fun k ↦ by rw [hJ, hτ4]) hτlim
  set L : ℝ := ∑ i, C i i * √(m i * m i) / (2 * m i) + 8 / m₀ ^ 2 * 0 with hL
  have hlim : Tendsto (fun k ↦ (∑ i, A (φ k) i / (2 * m i) + 8 / m₀ ^ 2 * Bc (φ k)) /
      τ (φ k) ^ 2) atTop (𝓝 L) := by
    have h1 : Tendsto (fun k ↦ ∑ i, A (φ k) i / τ (φ k) ^ 2 / (2 * m i) +
        8 / m₀ ^ 2 * (Bc (φ k) / τ (φ k) ^ 2)) atTop (𝓝 L) :=
      (tendsto_finsetSum _ fun i _ ↦ (hconv i i).div_const _).add (hcub.const_mul _)
    refine h1.congr fun k ↦ ?_
    have hτ0 : τ (φ k) ^ 2 ≠ 0 := (pow_pos (hτ _) 2).ne'
    rw [add_div, Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [div_div, div_div, mul_comm (τ (φ k) ^ 2)]
    · rw [mul_div_assoc]
  have hge : (1 + η) * √((n : ℝ) - 1) ≤ L := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have h := hviol (φ k)
    rw [le_div_iff₀ (pow_pos (hτ _) 2), hτ2]
    exact h.le
  have hLe : L = (∑ i, C i i) / 2 := by
    rw [hL, mul_zero, add_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.sqrt_mul_self (hm i).le]
    field_simp [(hm i).ne']
  have htr := trace_le_sqrt_mul (fun i ↦ (hm i).le) hm1 hCm
  have hC2 : √(∑ i, ∑ j, C i j ^ 2) ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hC4
  have hn1 : 0 < √((n : ℝ) - 1) := Real.sqrt_pos.2 (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have h3 : √((n : ℝ) - 1) * √(∑ i, ∑ j, C i j ^ 2) ≤ √((n : ℝ) - 1) * 2 :=
    mul_le_mul_of_nonneg_left hC2 hn1.le
  rw [hLe] at hge
  nlinarith

theorem information_upper {n : ℕ} (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hm1 : ∑ i, m i = 1) {η : ℝ} (hη : 0 < η) {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψ3 : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → Fin n)
      (X G : Ω → EuclideanSpace ℝ (Fin d)), Measurable B → Measurable X → Measurable G →
      (∀ i, P (B ⁻¹' {i}) = ENNReal.ofReal (m i)) →
      P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) → IndepFun G (fun ω ↦ (B ω, X ω)) P →
      Integrable (fun y ↦ ψ (marginalDensity P X y)) (stdGaussian (EuclideanSpace ℝ (Fin d))) →
      ∫ y, ψ (marginalDensity P X y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ ε →
      mutualInformation P B (X + G) ≤ ENNReal.ofReal ((1 + η) * √(((n : ℝ) - 1) * ε)) := by
  obtain ⟨m₀, hm₀, hm₀m⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ i, m₀ ≤ m i := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨Finset.univ.inf' hne m, (Finset.lt_inf'_iff hne).2 fun i _ ↦ hm i,
      fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)⟩
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_contra! hcon
  have key : ∀ k : ℕ, ∃ (d : ℕ) (M : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (J : ℝ),
      (∀ x i, 0 < M x i) ∧ (∀ i, Continuous fun x ↦ M x i) ∧
      (∀ A : Finset (Fin n), A.Nonempty → ConvexOn ℝ univ fun x ↦ log (∑ i ∈ A, M x i)) ∧
      (∀ i, Integrable (fun x ↦ M x i) (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ i, ∫ x, M x i ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = m i) ∧
      Integrable (fun x ↦ ψ (∑ i, M x i)) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      ∫ x, ψ (∑ i, M x i) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = J ∧
      J ≤ 1 / ((k : ℝ) + 64) ∧
      (∀ i, ∫ x, (M x i - m i * ∑ l, M x l) * (M x i - m i * ∑ l, M x l) / (∑ l, M x l)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ 2 ^ 41 * (m i * √J + J)) ∧
      (1 + η) * √((n : ℝ) - 1) * √J < ∑ i, (∫ x, (M x i - m i * ∑ l, M x l) *
        (M x i - m i * ∑ l, M x l) / (∑ l, M x l) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) /
          (2 * m i) + 8 / m₀ ^ 2 * ∫ x, ∑ i, (M x i - m i * ∑ j, M x j) ^ 2 / (∑ j, M x j) *
            min (∑ j, |M x j / (∑ l, M x l) - m j|) 1
              ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    intro k
    obtain ⟨ε, hε, hεδ, d, Ω, _, P, _, B, X, G, hB, hX, hG, hBm, hGlaw, hind, hψi, hJε, hlt⟩ :=
      hcon (1 / ((k : ℝ) + 64)) (by positivity)
    set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
    set ind : Fin n → Ω → ℝ := fun i ↦ (B ⁻¹' {i}).indicator fun _ ↦ (1 : ℝ) with hinddef
    set M : EuclideanSpace ℝ (Fin d) → Fin n → ℝ := fun x i ↦ likelihood P X (ind i) x
      with hMdef
    set J := ∫ y, ψ (marginalDensity P X y) ∂γ with hJdef
    have hpr : ∀ i, P.real (B ⁻¹' {i}) = m i := fun i ↦ by
      rw [measureReal_def, hBm i, ENNReal.toReal_ofReal (hm i).le]
    have hpos' : ∀ i, 0 < P.real (B ⁻¹' {i}) := fun i ↦ by rw [hpr]; exact hm i
    have hprop := label_likelihood_pos_logConvex hX hB hpos'
    have hindm : ∀ i, Measurable (ind i) := fun i ↦
      measurable_const.indicator (hB (measurableSet_singleton i))
    have hindb : ∀ i ω, |ind i ω| ≤ 1 := fun i ω ↦ by
      by_cases h : ω ∈ B ⁻¹' {i} <;> simp [hinddef, h]
    have hind0 : ∀ i ω, 0 ≤ ind i ω := fun i ω ↦ by
      by_cases h : ω ∈ B ⁻¹' {i} <;> simp [hinddef, h]
    have hind1 : ∀ i ω, ind i ω ≤ 1 := fun i ω ↦ by
      by_cases h : ω ∈ B ⁻¹' {i} <;> simp [hinddef, h]
    have hindI : ∀ i, ∫ ω, ind i ω ∂P = m i := fun i ↦ by
      rw [hinddef, integral_indicator_const _ (hB (measurableSet_singleton i)), smul_eq_mul,
        mul_one, hpr]
    have hSsum : ∀ x, ∑ i, M x i = marginalDensity P X x := fun x ↦
      sum_likelihood_label_univ hX hB x
    have hJ64 : J ≤ 1 / 64 := hJε.trans (hεδ.trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith [k.cast_nonneg (α := ℝ)])))
    have hbound := mutualInformation_label_le hB hX hG hGlaw hind (M := M) (p := m)
      (fun x i ↦ rfl) (fun i ↦ (hpr i).symm) hm hm₀ hm₀m
    refine ⟨d, M, J, fun x i ↦ hprop.1 x i, fun i ↦ hprop.2.1 i, fun A hA ↦ hprop.2.2.1 A hA,
      fun i ↦ hprop.2.2.2.1 i, fun i ↦ (hprop.2.2.2.2 i).trans (hpr i), ?_, ?_,
      hJε.trans hεδ, ?_, ?_⟩
    · simp_rw [hSsum]
      exact hψi
    · rw [hJdef]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [hSsum])
    · intro i
      have hlin : ∀ x, M x i - m i * marginalDensity P X x =
          likelihood P X (fun ω ↦ ind i ω - m i) x := fun x ↦
        likelihood_sub_mul_eq hX (hindm i) (hindb i) (m i) x
      have h := integral_sq_likelihood_sub_le hX (hindm i) (hind0 i) (hind1 i) hψm hψ1 hψ2 hψi
        hJ64
      rw [hindI] at h
      simp_rw [hSsum, hlin]
      simp_rw [← sq]
      exact h
    · have hlt' := hlt.trans_le hbound
      rw [ENNReal.ofReal_lt_ofReal_iff'] at hlt'
      have h1 : √((n : ℝ) - 1) * √J ≤ √(((n : ℝ) - 1) * ε) := by
        rw [Real.sqrt_mul hn1]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJε) (Real.sqrt_nonneg _)
      calc (1 + η) * √((n : ℝ) - 1) * √J = (1 + η) * (√((n : ℝ) - 1) * √J) := by ring
        _ ≤ (1 + η) * √(((n : ℝ) - 1) * ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ < _ := hlt'.1
  choose d M J hpos hMc hlog hMi hp hψi hJ hJk hAi hviol using key
  exact false_of_information hn hm hm1 hη hm₀ hψm hψ1 hψ2 hψ3 hpos hMc hlog hMi hp hψi hJ hJk
    hAi hviol

end B0142
