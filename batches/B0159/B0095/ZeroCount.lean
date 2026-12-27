module

public import B0072.ZetaZeros

@[expose] public section

noncomputable section

namespace B0095

open Complex Filter Finset B0072

theorem zerosIn_le_filter {T t₀ U : ℝ} (ht₀ : 0 < t₀) (hU : t₀ + U ≤ T) :
    Selberg.zerosIn zetaMulSubOne t₀ U ≤
      ∑ ρ ∈ (zetaZeros_finite T).toFinset with (t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U),
        (analyticOrderNatAt riemannZeta ρ : ℝ) := by
  set A : Set ℂ := {ρ | zetaMulSubOne ρ = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U} with hAdef
  have hA : A ⊆ ↑((zetaZeros_finite T).toFinset.filter fun ρ => t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U) := by
    rintro ρ ⟨h0, h1, h2⟩
    have him : 0 < ρ.im := by linarith
    have hρ : ρ ≠ 1 := fun e => by rw [e, one_im] at him; exact lt_irrefl _ him
    have hz := (zetaMulSubOne_eq_zero_iff hρ).mp h0
    rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨hz, him, by linarith⟩, h1, h2⟩
  have hfin : A.Finite := (Finset.finite_toSet _).subset hA
  change ∑ᶠ ρ ∈ A, (analyticOrderNatAt zetaMulSubOne ρ : ℝ) ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt zetaMulSubOne ρ : ℝ)
      = ∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
        refine sum_congr rfl fun ρ hρ => ?_
        have h := (Set.Finite.mem_toFinset hfin).mp hρ
        have hne : ρ ≠ 1 := fun e => by
          have := h.2.1
          rw [e, one_im] at this
          linarith
        rw [analyticOrderNatAt_zetaMulSubOne hne]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun ρ hρ => hA ((Set.Finite.mem_toFinset hfin).mp hρ)) fun _ _ _ => Nat.cast_nonneg _

theorem sum_geom_half (T : ℝ) (K : ℕ) :
    ∑ k ∈ range K, T / 2 ^ (k + 1) = T * (1 - 1 / 2 ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    field_simp
    ring

theorem sum_mul_geom_half_le (T : ℝ) (hT : 0 ≤ T) (K : ℕ) :
    ∑ k ∈ range K, T / 2 ^ (k + 1) * (k + 1) ≤ 2 * T := by
  have h : ∀ K : ℕ, ∑ k ∈ range K, T / 2 ^ (k + 1) * (k + 1) = T * (2 - (K + 2) / 2 ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [h]
  have : 0 ≤ ((K : ℝ) + 2) / 2 ^ K := by positivity
  nlinarith

def zeroCount (T : ℝ) : ℝ :=
  ∑ ρ ∈ (zetaZeros_finite T).toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)

theorem eventually_zeroCount_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (1 - ε) * (T / (2 * Real.pi)) * Real.log T ≤ zeroCount T := by
  obtain ⟨C, T₀, h⟩ :=
    zeta_continuation.rvm zeta_one ((selbergClass_iff _).mp selbergClass_zeta).2.2.1
  rw [zetaGammaFactor_degree] at h
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have hπ := Real.pi_pos
  set c : ℝ := (2 * Real.log 2 + K) / (2 * Real.pi) + |C| * (1 + K) with hc
  have hc0 : 0 ≤ c := by positivity
  rw [eventually_atTop]
  refine ⟨max (2 ^ (K + 1) * (max T₀ 2)) (Real.exp (4 * Real.pi * c / ε)), fun T hT => ?_⟩
  have hT1 : 2 ^ (K + 1) * (max T₀ 2) ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : Real.exp (4 * Real.pi * c / ε) ≤ T := le_trans (le_max_right _ _) hT
  have hpowpos : (0 : ℝ) < 2 ^ (K + 1) := by positivity
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT1
  have hlogT : 4 * Real.pi * c / ε ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT2
  have hT1' : 1 ≤ T := by
    have : (1 : ℝ) ≤ 2 ^ (K + 1) * max T₀ 2 := by
      have h1 : (1 : ℝ) ≤ 2 ^ (K + 1) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ max T₀ 2 := le_trans (by norm_num) (le_max_right _ _)
      nlinarith
    linarith
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1'
  set t : ℕ → ℝ := fun k => T / 2 ^ (k + 1) with htdef
  have htk : ∀ k ∈ range K, max T₀ 2 ≤ t k := by
    intro k hk
    have hk' : k + 1 ≤ K + 1 := by have := mem_range.mp hk; omega
    have hp : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (K + 1) := pow_le_pow_right₀ (by norm_num) hk'
    rw [htdef]
    simp only
    rw [le_div_iff₀ (by positivity)]
    nlinarith [le_max_right T₀ 2]
  have hbound : ∀ k ∈ range K, 1 / (2 * Real.pi) * (t k - 1) * Real.log (t k) -
      C * ((t k - 1) + Real.log (t k)) ≤ Selberg.zerosIn zetaMulSubOne (t k) (t k - 1) := by
    intro k hk
    have h2 := htk k hk
    have hb := h (t k) (t k - 1) (le_trans (le_max_left _ _) h2)
      (by linarith [le_max_right T₀ 2]) (by linarith)
    have := (abs_le.mp hb).1
    linarith
  have hdisj : (range K : Set ℕ).PairwiseDisjoint fun k =>
      (zetaZeros_finite T).toFinset.filter fun ρ => t k ≤ ρ.im ∧ ρ.im ≤ t k + (t k - 1) := by
    intro k _ k' _ hkk'
    rw [Function.onFun, Finset.disjoint_filter]
    intro ρ _ hρ hρ'
    have key : ∀ k k' : ℕ, k < k' → t k ≤ ρ.im → ρ.im ≤ t k' + (t k' - 1) → False := by
      intro k k' hlt h1 h2
      have hp : t k' ≤ t (k + 1) := by
        simp only [htdef]
        exact div_le_div_of_nonneg_left hT0.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have he : t (k + 1) + t (k + 1) = t k := by
        simp only [htdef]
        rw [pow_succ]
        field_simp
        ring
      linarith
    rcases lt_or_gt_of_ne hkk' with hlt | hlt
    · exact key k k' hlt hρ.1 hρ'.2
    · exact key k' k hlt hρ'.1 hρ.2
  have hsum : ∑ k ∈ range K, Selberg.zerosIn zetaMulSubOne (t k) (t k - 1) ≤ zeroCount T := by
    calc ∑ k ∈ range K, Selberg.zerosIn zetaMulSubOne (t k) (t k - 1)
        ≤ ∑ k ∈ range K, ∑ ρ ∈ (zetaZeros_finite T).toFinset with
            (t k ≤ ρ.im ∧ ρ.im ≤ t k + (t k - 1)), (analyticOrderNatAt riemannZeta ρ : ℝ) := by
          refine sum_le_sum fun k hk => zerosIn_le_filter ?_ ?_
          · linarith [htk k hk, le_max_right T₀ 2]
          · have h1 : t k ≤ T / 2 := by
              simp only [htdef]
              exact div_le_div_of_nonneg_left hT0.le (by norm_num)
                (le_self_pow₀ (by norm_num) (by omega))
            linarith
      _ = ∑ ρ ∈ (range K).biUnion (fun k => (zetaZeros_finite T).toFinset.filter
            fun ρ => t k ≤ ρ.im ∧ ρ.im ≤ t k + (t k - 1)),
            (analyticOrderNatAt riemannZeta ρ : ℝ) := (sum_biUnion hdisj).symm
      _ ≤ zeroCount T := sum_le_sum_of_subset_of_nonneg
          (biUnion_subset.mpr fun k _ => filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have hlogt : ∀ k ∈ range K, Real.log (t k) = Real.log T - (k + 1) * Real.log 2 := by
    intro k _
    simp only [htdef]
    rw [Real.log_div hT0.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hlogle : ∀ k ∈ range K, Real.log (t k) ≤ Real.log T := by
    intro k hk
    rw [hlogt k hk]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hlogt0 : ∀ k ∈ range K, 0 ≤ Real.log (t k) := fun k hk =>
    Real.log_nonneg (by linarith [htk k hk, le_max_right T₀ 2])
  have hmain : ∑ k ∈ range K, (1 / (2 * Real.pi) * (t k - 1) * Real.log (t k) -
      C * ((t k - 1) + Real.log (t k))) ≥
      1 / (2 * Real.pi) * (T * (1 - 1 / 2 ^ K) * Real.log T - 2 * T * Real.log 2 -
        K * Real.log T) - |C| * (T + K * Real.log T) := by
    have e1 : ∑ k ∈ range K, t k * Real.log (t k) =
        T * (1 - 1 / 2 ^ K) * Real.log T - Real.log 2 * ∑ k ∈ range K, t k * (k + 1) := by
      have h1 : ∀ k ∈ range K, t k * Real.log (t k) =
          t k * Real.log T - Real.log 2 * (t k * (k + 1)) := fun k hk => by
        rw [hlogt k hk]; ring
      rw [sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        show ∑ k ∈ range K, t k = T * (1 - 1 / 2 ^ K) from sum_geom_half T K]
    have e2 : ∑ k ∈ range K, t k * (k + 1) ≤ 2 * T := sum_mul_geom_half_le T hT0.le K
    have e3 : ∑ k ∈ range K, Real.log (t k) ≤ K * Real.log T := by
      calc ∑ k ∈ range K, Real.log (t k) ≤ ∑ k ∈ range K, Real.log T := sum_le_sum hlogle
        _ = K * Real.log T := by rw [sum_const, card_range, nsmul_eq_mul]
    have e4 : ∑ k ∈ range K, t k ≤ T := by
      rw [show ∑ k ∈ range K, t k = T * (1 - 1 / 2 ^ K) from sum_geom_half T K]
      have : 0 ≤ 1 / (2 : ℝ) ^ K := by positivity
      nlinarith
    have e5 : ∑ k ∈ range K, C * ((t k - 1) + Real.log (t k)) ≤ |C| * (T + K * Real.log T) := by
      calc ∑ k ∈ range K, C * ((t k - 1) + Real.log (t k))
          ≤ ∑ k ∈ range K, |C| * (t k + Real.log (t k)) := by
            refine sum_le_sum fun k hk => ?_
            have h0 : 0 ≤ (t k - 1) + Real.log (t k) := by
              linarith [htk k hk, le_max_right T₀ 2, hlogt0 k hk]
            calc C * ((t k - 1) + Real.log (t k)) ≤ |C| * ((t k - 1) + Real.log (t k)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self C) h0
              _ ≤ |C| * (t k + Real.log (t k)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
        _ = |C| * (∑ k ∈ range K, t k + ∑ k ∈ range K, Real.log (t k)) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ |C| * (T + K * Real.log T) :=
            mul_le_mul_of_nonneg_left (add_le_add e4 e3) (abs_nonneg C)
    have e6 : ∑ k ∈ range K, (1 / (2 * Real.pi) * (t k - 1) * Real.log (t k)) =
        1 / (2 * Real.pi) * (∑ k ∈ range K, t k * Real.log (t k) -
          ∑ k ∈ range K, Real.log (t k)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [Finset.sum_sub_distrib, e6, e1]
    have hl2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have hpi2 : 0 < 1 / (2 * Real.pi) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e2 hl2, mul_le_mul_of_nonneg_left e3 hpi2.le]
  have hfinal := (le_trans (le_trans hmain.le (sum_le_sum hbound)) hsum)
  have hKε : 1 / (2 : ℝ) ^ K ≤ ε / 2 := by
    rw [one_div, ← inv_pow]
    have : ((2 : ℝ)⁻¹) = 1 / 2 := by norm_num
    rw [this]
    exact hK.le
  have hKlog : (K : ℝ) * Real.log T ≤ K * T := by
    have := Real.log_le_sub_one_of_pos hT0
    nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hcT : 1 / (2 * Real.pi) * (2 * T * Real.log 2 + K * Real.log T) +
      |C| * (T + K * Real.log T) ≤ c * T := by
    rw [hc]
    have h1 : 1 / (2 * Real.pi) * (2 * T * Real.log 2 + K * Real.log T) ≤
        (2 * Real.log 2 + K) / (2 * Real.pi) * T := by
      have hk : 2 * T * Real.log 2 + K * Real.log T ≤ (2 * Real.log 2 + K) * T := by
        linarith [hKlog]
      calc 1 / (2 * Real.pi) * (2 * T * Real.log 2 + K * Real.log T)
          ≤ 1 / (2 * Real.pi) * ((2 * Real.log 2 + K) * T) :=
            mul_le_mul_of_nonneg_left hk (by positivity)
        _ = (2 * Real.log 2 + K) / (2 * Real.pi) * T := by ring
    have h2 : |C| * (T + K * Real.log T) ≤ |C| * (1 + K) * T := by
      have := abs_nonneg C
      nlinarith
    linarith
  have hεT : c * T ≤ ε / 2 * (T / (2 * Real.pi)) * Real.log T := by
    have h1 : c * (4 * Real.pi) ≤ ε * Real.log T := by
      rw [div_le_iff₀ hε] at hlogT
      linarith
    rw [show ε / 2 * (T / (2 * Real.pi)) * Real.log T = T * (ε * Real.log T) / (4 * Real.pi) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hmainT : (1 - ε / 2) * (T / (2 * Real.pi)) * Real.log T ≤
      1 / (2 * Real.pi) * (T * (1 - 1 / 2 ^ K) * Real.log T) := by
    rw [show 1 / (2 * Real.pi) * (T * (1 - 1 / 2 ^ K) * Real.log T) =
      (1 - 1 / 2 ^ K) * (T / (2 * Real.pi)) * Real.log T by field_simp]
    apply mul_le_mul_of_nonneg_right _ hlog0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  unfold zeroCount at hfinal ⊢
  nlinarith

end B0095
