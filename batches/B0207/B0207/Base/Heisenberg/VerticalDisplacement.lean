module

public import B0207.Base.Heisenberg.CommutingEstimate
public import B0207.Base.Heisenberg.HeisenbergBox
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

namespace B0207

open MeasureTheory Set ComplexConjugate ContinuousLinearMap
open scoped ContDiff ComplexOrder InnerProductSpace

theorem exists_commutator_word {ε : ℝ} (hε : 0 < ε) (a : Fin 2 → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    ∃ v w : ℝ × ℝ, commutatorPoint v w = (0, 0, 1) ∧ |v.1| ≤ ε ∧ |v.2| ≤ ε ∧
      |w.1| ≤ ε⁻¹ ∧ |w.2| ≤ ε⁻¹ ∧ |v.1 * a 0 + v.2 * a 1| ≤ 2 * ε ∧
      w.1 * a 0 + w.2 * a 1 = 0 := by
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε
  by_cases h0 : a 0 = 0 ∧ a 1 = 0
  · refine ⟨(ε, 0), (0, ε⁻¹), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      show ε * ε⁻¹ - 0 * 0 = 1
      rw [mul_inv_cancel₀ hε.ne', mul_zero, sub_zero]
    · show |ε| ≤ ε
      rw [abs_of_pos hε]
    · show |(0 : ℝ)| ≤ ε
      rw [abs_zero]
      exact hε.le
    · show |(0 : ℝ)| ≤ ε⁻¹
      rw [abs_zero]
      exact hεi.le
    · show |ε⁻¹| ≤ ε⁻¹
      rw [abs_of_pos hεi]
    · show |ε * a 0 + 0 * a 1| ≤ 2 * ε
      rw [h0.1, mul_zero, zero_mul, add_zero, abs_zero]
      positivity
    · show 0 * a 0 + ε⁻¹ * a 1 = 0
      rw [h0.2, mul_zero, zero_mul, add_zero]
  · obtain ⟨n, hn⟩ : ∃ n, n = max |a 0| |a 1| := ⟨_, rfl⟩
    have hn0 : |a 0| ≤ n := by rw [hn]; exact le_max_left _ _
    have hn1 : |a 1| ≤ n := by rw [hn]; exact le_max_right _ _
    have hnpos : 0 < n := by
      rcases not_and_or.1 h0 with h | h
      · exact (abs_pos.2 h).trans_le hn0
      · exact (abs_pos.2 h).trans_le hn1
    obtain ⟨p0, hp0⟩ : ∃ p, p = a 0 / n := ⟨_, rfl⟩
    obtain ⟨p1, hp1⟩ : ∃ p, p = a 1 / n := ⟨_, rfl⟩
    have hp0b : |p0| ≤ 1 := by
      rw [hp0, abs_div, abs_of_pos hnpos, div_le_one hnpos]
      exact hn0
    have hp1b : |p1| ≤ 1 := by
      rw [hp1, abs_div, abs_of_pos hnpos, div_le_one hnpos]
      exact hn1
    obtain ⟨q, hq⟩ : ∃ q, q = p0 ^ 2 + p1 ^ 2 := ⟨_, rfl⟩
    have hq1 : 1 ≤ q := by
      rcases max_choice |a 0| |a 1| with h | h
      · have hpos : 0 < |a 0| := by rw [← h, ← hn]; exact hnpos
        have habs : |p0| = 1 := by
          rw [hp0, abs_div, abs_of_pos hnpos, hn, h, div_self hpos.ne']
        have : p0 ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
        nlinarith [sq_nonneg p1]
      · have hpos : 0 < |a 1| := by rw [← h, ← hn]; exact hnpos
        have habs : |p1| = 1 := by
          rw [hp1, abs_div, abs_of_pos hnpos, hn, h, div_self hpos.ne']
        have : p1 ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
        nlinarith [sq_nonneg p0]
    have hq0 : 0 < q := by linarith
    have hεq : 0 < ε * q := mul_pos hε hq0
    refine ⟨(ε * p0, ε * p1), (-(p1 / (ε * q)), p0 / (ε * q)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      show ε * p0 * (p0 / (ε * q)) - ε * p1 * -(p1 / (ε * q)) = 1
      have e : ε * p0 * (p0 / (ε * q)) - ε * p1 * -(p1 / (ε * q)) = (p0 ^ 2 + p1 ^ 2) / q := by
        field_simp
        ring
      rw [e, ← hq, div_self hq0.ne']
    · show |ε * p0| ≤ ε
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le hp0b
    · show |ε * p1| ≤ ε
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le hp1b
    · show |-(p1 / (ε * q))| ≤ ε⁻¹
      rw [abs_neg, abs_div, abs_of_pos hεq, div_le_iff₀ hεq,
        show ε⁻¹ * (ε * q) = q by field_simp]
      linarith
    · show |p0 / (ε * q)| ≤ ε⁻¹
      rw [abs_div, abs_of_pos hεq, div_le_iff₀ hεq, show ε⁻¹ * (ε * q) = q by field_simp]
      linarith
    · show |ε * p0 * a 0 + ε * p1 * a 1| ≤ 2 * ε
      have e1 : |p0 * a 0| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg p0, abs_nonneg (a 0), ha 0]
      have e2 : |p1 * a 1| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg p1, abs_nonneg (a 1), ha 1]
      have e : ε * p0 * a 0 + ε * p1 * a 1 = ε * (p0 * a 0 + p1 * a 1) := by ring
      rw [e, abs_mul, abs_of_pos hε]
      have := (abs_add_le (p0 * a 0) (p1 * a 1)).trans (add_le_add e1 e2)
      nlinarith
    · show -(p1 / (ε * q)) * a 0 + p0 / (ε * q) * a 1 = 0
      rw [hp0, hp1]
      ring

theorem pairingBound_neg (a : Fin 2 → ℝ) (γ : ℝ) (v : ℝ × ℝ) :
    pairingBound a γ (-v) = pairingBound a γ v := by
  simp only [pairingBound, Prod.fst_neg, Prod.snd_neg, abs_neg, neg_mul]
  rw [← neg_add, abs_neg]

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {F : ℝ × ℝ × ℝ → StrongDual ℂ B} {u : Fin 2 → B} {κ : ℝ}

theorem false_of_columnNormAttained (hA : ColumnNormAttained F u κ) (hF : Continuous F)
    (hsa : ∀ x b, F x (star b) = conj (F x b)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlow : ∀ x, ℓ ≤ ‖F (realHeisenbergMul x (0, 0, 1)) - F x‖) : False := by
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min 1 (ℓ / (400 * (|κ| + 1))) := ⟨_, rfl⟩
  have hκ1 : 0 < |κ| + 1 := by positivity
  have hε : 0 < ε := by rw [hεdef]; exact lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact min_le_left _ _
  have hεℓ : ε * (400 * (|κ| + 1)) ≤ ℓ := by
    have h1 : ε ≤ ℓ / (400 * (|κ| + 1)) := by rw [hεdef]; exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = ε ^ 2 := ⟨_, rfl⟩
  have hγ : 0 < γ := by rw [hγdef]; positivity
  obtain ⟨n, E, a, hE0, hEs, ha, hEb, hEc⟩ := exists_commuting_partition hA hF hsa hγ
  have hpiece : ∀ k, IsPartitionPiece hA hF hsa (E k) (a k) γ := fun k => ⟨hE0 k, hEb k, hEc k⟩
  choose v w hvw hv1 hv2 hw1 hw2 hva hwa using fun k => exists_commutator_word hε (a k) (ha k)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = ε⁻¹ := ⟨_, rfl⟩
  have hεs1 : ε * s = 1 := by rw [hsdef, mul_inv_cancel₀ hε.ne']
  have hs0 : 0 < s := by rw [hsdef]; exact inv_pos.2 hε
  have hs1 : 1 ≤ s := by nlinarith
  have hεs : ε ≤ s := hε1.trans hs1
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 4 * s := ⟨_, rfl⟩
  have hR : 4 ≤ R := by linarith
  obtain ⟨r, hr, hFr⟩ := exists_forall_norm_sub_lt hF
    (isCompact_heisenbergBox (2 * R) (4 * R ^ 2)) (δ := ℓ / 4) (by positivity)
  let β : ContDiffBump (0 : ℝ × ℝ × ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hη : ContDiff ℝ ∞ (β.normed volume) := β.contDiff_normed
  have hηc : HasCompactSupport (β.normed volume) := β.hasCompactSupport_normed
  have hη0 : ∀ y, 0 ≤ β.normed volume y := fun y => β.nonneg_normed y
  have hη1 : ∫ y, β.normed volume y = 1 := β.integral_normed
  have happrox : ∀ x ∈ heisenbergBox (2 * R) (4 * R ^ 2),
      ‖heisenbergConvolution (β.normed volume) F x - F x‖ ≤ ℓ / 4 := fun x hx =>
    norm_heisenbergConvolution_sub_le hη.continuous hηc hη0 hη1 hF x fun y hy => by
      rw [β.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at hy
      exact (hFr x hx y (by
        show ‖y‖ < r
        have : ‖y‖ ≤ r / 2 := hy
        linarith)).le
  have hz : ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ heisenbergBox R (2 * R ^ 2) := by
    rw [mem_heisenbergBox]
    show |(0 : ℝ)| ≤ R ∧ |(0 : ℝ)| ≤ R ∧ |(1 : ℝ)| ≤ 2 * R ^ 2
    rw [abs_zero, abs_one]
    exact ⟨by linarith, by linarith, by nlinarith⟩
  have hlower : ∀ x ∈ heisenbergBox R (R ^ 2), ℓ / 2 ≤
      ‖heisenbergConvolution (β.normed volume) F (realHeisenbergMul x (0, 0, 1)) -
        heisenbergConvolution (β.normed volume) F x‖ := by
    intro x hx
    have hx2 : x ∈ heisenbergBox (2 * R) (4 * R ^ 2) :=
      heisenbergBox_mono (by linarith) (by nlinarith) hx
    have h1 := happrox _ (realHeisenbergMul_mem_heisenbergBox_double hx hz)
    have h2 := happrox x hx2
    have h3 := hlow x
    set C₁ := heisenbergConvolution (β.normed volume) F (realHeisenbergMul x (0, 0, 1))
    set C₀ := heisenbergConvolution (β.normed volume) F x
    have e : F (realHeisenbergMul x (0, 0, 1)) - F x =
        (C₁ - C₀) - (C₁ - F (realHeisenbergMul x (0, 0, 1))) + (C₀ - F x) := by abel
    rw [e] at h3
    have h5 := norm_add_le ((C₁ - C₀) - (C₁ - F (realHeisenbergMul x (0, 0, 1)))) (C₀ - F x)
    have h6 := norm_sub_le (C₁ - C₀) (C₁ - F (realHeisenbergMul x (0, 0, 1)))
    linarith
  set m : Fin n → ℝ × ℝ × ℝ → ℝ := fun k => vectorState hA (β.normed volume) (E k) with hmdef
  have hm : ∀ k, Continuous (m k) := fun k => continuous_vectorState hA hF hη hηc (E k)
  have hm0 : ∀ k y, 0 ≤ m k y := fun k y => vectorState_nonneg hA hF hsa hη hηc (hpiece k) hη0 y
  have hmsum : ∀ y, ∑ k, m k y ≤ κ := fun y => by
    have := sum_vectorState_le hA hF hsa hη hηc hEs hη0 y
    rwa [hη1, mul_one] at this
  have hsv : ∀ k, |(v k).1| ≤ s ∧ |(v k).2| ≤ s := fun k => ⟨(hv1 k).trans hεs, (hv2 k).trans hεs⟩
  have hsw : ∀ k, |(w k).1| ≤ s ∧ |(w k).2| ≤ s := fun k => by
    rw [hsdef]
    exact ⟨hw1 k, hw2 k⟩
  have hsv' : ∀ k, |(-v k).1| ≤ s ∧ |(-v k).2| ≤ s := fun k => by
    simp only [Prod.fst_neg, Prod.snd_neg, abs_neg]
    exact hsv k
  have hsw' : ∀ k, |(-w k).1| ≤ s ∧ |(-w k).2| ≤ s := fun k => by
    simp only [Prod.fst_neg, Prod.snd_neg, abs_neg]
    exact hsw k
  have hbox : ∀ {a' b' : ℝ} {g : ℝ × ℝ × ℝ}, a' ≤ 4 * s → b' ≤ 32 * s ^ 2 →
      g ∈ heisenbergBox a' b' → g ∈ heisenbergBox R (2 * R ^ 2) := fun ha' hb' hg =>
    heisenbergBox_mono (by rw [hRdef]; exact ha') (by rw [hRdef]; nlinarith) hg
  have hτ : ∀ τ ∈ Icc (0 : ℝ) 1, |τ| ≤ 1 := fun τ hτ => by
    rw [abs_of_nonneg hτ.1]
    exact hτ.2
  set p1 : Fin n → ℝ → ℝ × ℝ × ℝ := fun k τ => horizontalPoint (τ • v k) with hp1
  set p2 : Fin n → ℝ → ℝ × ℝ × ℝ := fun k τ =>
    realHeisenbergMul (horizontalPoint (v k)) (horizontalPoint (τ • w k)) with hp2
  set p3 : Fin n → ℝ → ℝ × ℝ × ℝ := fun k τ => realHeisenbergMul (horizontalPoint (v k))
    (realHeisenbergMul (horizontalPoint (w k)) (horizontalPoint (τ • -v k))) with hp3
  set p4 : Fin n → ℝ → ℝ × ℝ × ℝ := fun k τ => realHeisenbergMul (horizontalPoint (v k))
    (realHeisenbergMul (horizontalPoint (w k)) (realHeisenbergMul (horizontalPoint (-v k))
      (horizontalPoint (τ • -w k)))) with hp4
  have hp1c : ∀ k, Continuous (p1 k) := fun k => by
    simp only [hp1, horizontalPoint]
    fun_prop
  have hp2c : ∀ k, Continuous (p2 k) := fun k => by
    simp only [hp2, realHeisenbergMul, horizontalPoint]
    fun_prop
  have hp3c : ∀ k, Continuous (p3 k) := fun k => by
    simp only [hp3, realHeisenbergMul, horizontalPoint]
    fun_prop
  have hp4c : ∀ k, Continuous (p4 k) := fun k => by
    simp only [hp4, realHeisenbergMul, horizontalPoint]
    fun_prop
  have hp1b : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, p1 k τ ∈ heisenbergBox R (2 * R ^ 2) := fun k τ hτ' =>
    hbox (by linarith) (by positivity)
      (horizontalPoint_smul_mem_heisenbergBox (hτ τ hτ') (hsv k).1 (hsv k).2)
  have hp2b : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, p2 k τ ∈ heisenbergBox R (2 * R ^ 2) := fun k τ hτ' =>
    hbox (by linarith) (by nlinarith) (realHeisenbergMul_mem_heisenbergBox
      (horizontalPoint_mem_heisenbergBox (hsv k).1 (hsv k).2)
      (horizontalPoint_smul_mem_heisenbergBox (hτ τ hτ') (hsw k).1 (hsw k).2))
  have hp3b : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, p3 k τ ∈ heisenbergBox R (2 * R ^ 2) := fun k τ hτ' =>
    hbox (by linarith) (by nlinarith) (realHeisenbergMul_mem_heisenbergBox
      (horizontalPoint_mem_heisenbergBox (hsv k).1 (hsv k).2)
      (realHeisenbergMul_mem_heisenbergBox
        (horizontalPoint_mem_heisenbergBox (hsw k).1 (hsw k).2)
        (horizontalPoint_smul_mem_heisenbergBox (hτ τ hτ') (hsv' k).1 (hsv' k).2)))
  have hp4b : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, p4 k τ ∈ heisenbergBox R (2 * R ^ 2) := fun k τ hτ' =>
    hbox (by linarith) (by nlinarith) (realHeisenbergMul_mem_heisenbergBox
      (horizontalPoint_mem_heisenbergBox (hsv k).1 (hsv k).2)
      (realHeisenbergMul_mem_heisenbergBox
        (horizontalPoint_mem_heisenbergBox (hsw k).1 (hsw k).2)
        (realHeisenbergMul_mem_heisenbergBox
          (horizontalPoint_mem_heisenbergBox (hsv' k).1 (hsv' k).2)
          (horizontalPoint_smul_mem_heisenbergBox (hτ τ hτ') (hsw' k).1 (hsw' k).2))))
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = 2 * ε + 2 * ε * γ := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c = 2 * γ * s := ⟨_, rfl⟩
  have hpbv : ∀ k, pairingBound (a k) γ (v k) ≤ c₁ := fun k => by
    rw [pairingBound, hc₁]
    nlinarith [hva k, hv1 k, hv2 k, abs_nonneg (v k).1, abs_nonneg (v k).2, hγ.le]
  have hpbw : ∀ k, pairingBound (a k) γ (w k) ≤ c₂ := fun k => by
    rw [pairingBound, hwa k, abs_zero, zero_add, hc₂]
    nlinarith [(hsw k).1, (hsw k).2, abs_nonneg (w k).1, abs_nonneg (w k).2, hγ.le]
  set U : ℝ × ℝ × ℝ → ℝ := fun x => ∑ k, (c₁ *
      ((∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p1 k τ))) +
        ∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p3 k τ))) + c₂ *
      ((∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p2 k τ))) +
        ∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p4 k τ)))) with hU
  have hI0 : ∀ k (p : ℝ → ℝ × ℝ × ℝ) x,
      0 ≤ ∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p τ)) := fun k p x =>
    intervalIntegral.integral_nonneg zero_le_one fun τ _ => hm0 k _
  have hupper : ∀ x, ‖heisenbergConvolution (β.normed volume) F (realHeisenbergMul x (0, 0, 1)) -
      heisenbergConvolution (β.normed volume) F x‖ ≤ U x := fun x => by
    refine (norm_heisenbergConvolution_sub_le_sum hA hF hsa hη hηc hEs hvw x).trans
      (Finset.sum_le_sum fun k _ => ?_)
    have h := norm_vectorFunctional_mul_commutatorPathIntegral_le hA hF hsa hη hηc (hpiece k)
      hη0 x (v k) (w k)
    simp only [realHeisenbergMul_assoc, pairingBound_neg] at h
    refine h.trans ?_
    have k1 := mul_le_mul_of_nonneg_right (hpbv k) (hI0 k (p1 k) x)
    have k2 := mul_le_mul_of_nonneg_right (hpbw k) (hI0 k (p2 k) x)
    have k3 := mul_le_mul_of_nonneg_right (hpbv k) (hI0 k (p3 k) x)
    have k4 := mul_le_mul_of_nonneg_right (hpbw k) (hI0 k (p4 k) x)
    simp only [hp1, hp2, hp3, hp4, hmdef] at k1 k2 k3 k4 ⊢
    linarith
  have hBx := measurableSet_heisenbergBox R (R ^ 2)
  have hintp : ∀ k (p : ℝ → ℝ × ℝ × ℝ), Continuous p →
      Integrable (fun x => ∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p τ)))
        (volume.restrict (heisenbergBox R (R ^ 2))) := fun k p hp =>
    (continuous_intervalIntegral_comp (hm k) hp).continuousOn.integrableOn_compact
      (isCompact_heisenbergBox _ _)
  have hsummand : ∀ k, Integrable (fun x => c₁ *
      ((∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p1 k τ))) +
        ∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p3 k τ))) + c₂ *
      ((∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p2 k τ))) +
        ∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p4 k τ))))
        (volume.restrict (heisenbergBox R (R ^ 2))) := fun k =>
    (((hintp k _ (hp1c k)).add (hintp k _ (hp3c k))).const_mul c₁).add
      (((hintp k _ (hp2c k)).add (hintp k _ (hp4c k))).const_mul c₂)
  have hUint : Integrable U (volume.restrict (heisenbergBox R (R ^ 2))) :=
    integrable_finsetSum _ fun k _ => hsummand k
  have hM : ∀ k (p : ℝ → ℝ × ℝ × ℝ), Continuous p →
      (∀ τ ∈ Icc (0 : ℝ) 1, p τ ∈ heisenbergBox R (2 * R ^ 2)) →
      ∫ x in heisenbergBox R (R ^ 2), (∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p τ))) ≤
        ∫ y in heisenbergBox (2 * R) (4 * R ^ 2), m k y := fun k p hp hpR =>
    setIntegral_intervalIntegral_le (hm k) (hm0 k) hp hpR
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  have hstep1 : ℓ / 2 * volume.real (heisenbergBox R (R ^ 2)) ≤
      ∫ x in heisenbergBox R (R ^ 2), U x :=
    calc ℓ / 2 * volume.real (heisenbergBox R (R ^ 2)) =
          ∫ _ in heisenbergBox R (R ^ 2), ℓ / 2 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in heisenbergBox R (R ^ 2), U x :=
          setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact
            (isCompact_heisenbergBox _ _)) hUint hBx fun x hx => (hlower x hx).trans (hupper x)
  have hstep2 : ∫ x in heisenbergBox R (R ^ 2), U x ≤
      (2 * c₁ + 2 * c₂) * ∑ k, ∫ y in heisenbergBox (2 * R) (4 * R ^ 2), m k y := by
    simp only [hU]
    rw [integral_finsetSum _ fun k _ => hsummand k, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have i13 : Integrable (fun x => c₁ *
        ((∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p1 k τ))) +
          ∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p3 k τ))))
        (volume.restrict (heisenbergBox R (R ^ 2))) :=
      ((hintp k _ (hp1c k)).add (hintp k _ (hp3c k))).const_mul c₁
    have i24 : Integrable (fun x => c₂ *
        ((∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p2 k τ))) +
          ∫ τ in (0 : ℝ)..1, m k (realHeisenbergMul x (p4 k τ))))
        (volume.restrict (heisenbergBox R (R ^ 2))) :=
      ((hintp k _ (hp2c k)).add (hintp k _ (hp4c k))).const_mul c₂
    rw [integral_add i13 i24, integral_const_mul,
      integral_const_mul, integral_add (hintp k _ (hp1c k)) (hintp k _ (hp3c k)),
      integral_add (hintp k _ (hp2c k)) (hintp k _ (hp4c k))]
    have q1 := mul_le_mul_of_nonneg_left (hM k _ (hp1c k) (hp1b k)) hc₁0
    have q2 := mul_le_mul_of_nonneg_left (hM k _ (hp2c k) (hp2b k)) hc₂0
    have q3 := mul_le_mul_of_nonneg_left (hM k _ (hp3c k) (hp3b k)) hc₁0
    have q4 := mul_le_mul_of_nonneg_left (hM k _ (hp4c k) (hp4b k)) hc₂0
    linarith
  have hmint : ∀ k, Integrable (m k) (volume.restrict (heisenbergBox (2 * R) (4 * R ^ 2))) :=
    fun k => (hm k).continuousOn.integrableOn_compact (isCompact_heisenbergBox _ _)
  have hstep3 : ∑ k, ∫ y in heisenbergBox (2 * R) (4 * R ^ 2), m k y ≤
      κ * volume.real (heisenbergBox (2 * R) (4 * R ^ 2)) :=
    calc ∑ k, ∫ y in heisenbergBox (2 * R) (4 * R ^ 2), m k y =
          ∫ y in heisenbergBox (2 * R) (4 * R ^ 2), ∑ k, m k y :=
          (integral_finsetSum _ fun k _ => hmint k).symm
      _ ≤ ∫ _ in heisenbergBox (2 * R) (4 * R ^ 2), κ :=
          setIntegral_mono_on (integrable_finsetSum _ fun k _ => hmint k)
            (continuous_const.continuousOn.integrableOn_compact (isCompact_heisenbergBox _ _))
            (measurableSet_heisenbergBox _ _) fun y _ => hmsum y
      _ = κ * volume.real (heisenbergBox (2 * R) (4 * R ^ 2)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hR0 : 0 ≤ R := by linarith
  rw [volume_real_heisenbergBox hR0 (by positivity)] at hstep1
  rw [volume_real_heisenbergBox (by positivity) (by positivity)] at hstep3
  have hcost : 2 * c₁ + 2 * c₂ ≤ 12 * ε := by
    rw [hc₁, hc₂, hγdef]
    have : ε ^ 2 * s = ε := by rw [sq, mul_assoc, hεs1, mul_one]
    nlinarith [sq_nonneg ε, mul_le_mul_of_nonneg_left hε1 hε.le]
  have hsum0 : 0 ≤ ∑ k, ∫ y in heisenbergBox (2 * R) (4 * R ^ 2), m k y :=
    Finset.sum_nonneg fun k _ => setIntegral_nonneg (measurableSet_heisenbergBox _ _)
      fun y _ => hm0 k y
  have hR4 : 0 < R ^ 4 := by positivity
  have key : ℓ / 2 * (8 * R ^ 2 * R ^ 2) ≤ 12 * ε * (|κ| * (8 * (2 * R) ^ 2 * (4 * R ^ 2))) := by
    calc ℓ / 2 * (8 * R ^ 2 * R ^ 2) ≤ (2 * c₁ + 2 * c₂) *
          ∑ k, ∫ y in heisenbergBox (2 * R) (4 * R ^ 2), m k y := hstep1.trans hstep2
      _ ≤ 12 * ε * ∑ k, ∫ y in heisenbergBox (2 * R) (4 * R ^ 2), m k y :=
          mul_le_mul_of_nonneg_right hcost hsum0
      _ ≤ 12 * ε * (|κ| * (8 * (2 * R) ^ 2 * (4 * R ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (hstep3.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)
  have e1 : ℓ / 2 * (8 * R ^ 2 * R ^ 2) = (4 * ℓ) * R ^ 4 := by ring
  have e2 : 12 * ε * (|κ| * (8 * (2 * R) ^ 2 * (4 * R ^ 2))) = (1536 * ε * |κ|) * R ^ 4 := by
    ring
  rw [e1, e2] at key
  have key' := le_of_mul_le_mul_right key hR4
  have e3 : ε * (400 * (|κ| + 1)) = 400 * (ε * |κ|) + 400 * ε := by ring
  have e4 : 1536 * ε * |κ| = 1536 * (ε * |κ|) := by ring
  rw [e3] at hεℓ
  rw [e4] at key'
  linarith [mul_nonneg hε.le (abs_nonneg κ)]

end B0207
