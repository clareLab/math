module

public import B0165.Geometry.FrameCounts
public import B0165.Shape.UnbalancedExpander

@[expose] public section

namespace B0165

open Finset Real Classical Filter Topology

noncomputable section

variable {k : ℕ}

theorem generalLinearCount_le : generalLinearCount k ≤ (2 : ℝ) ^ ((k + k) * (k + k)) := by
  rw [pow_mul, generalLinearCount]
  calc ∏ i : Fin (k + k), ((2 : ℝ) ^ (k + k) - 2 ^ (i : ℕ))
      ≤ ∏ _i : Fin (k + k), (2 : ℝ) ^ (k + k) :=
        Finset.prod_le_prod₀ (fun i _ => (two_pow_sub_pos (by omega)).le)
          fun i _ => by have : (0 : ℝ) ≤ 2 ^ (i : ℕ) := by positivity
                        linarith
    _ = ((2 : ℝ) ^ (k + k)) ^ (k + k) := by rw [prod_const, card_univ, Fintype.card_fin]

theorem card_affineSample_le (hk : 1 ≤ k) :
    (Fintype.card (AffineSample k) : ℝ) ≤ 2 ^ (9 * k ^ 2) := by
  rw [card_affineSample, card_affineLinear_eq]
  have h1 := generalLinearCount_le (k := k)
  have h3 : (3 : ℝ) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h4 : (4 : ℝ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hG : 0 ≤ generalLinearCount k := (prod_pos fun i _ => two_pow_sub_pos (by omega)).le
  calc generalLinearCount k * 4 ^ k * 3 ^ k * 2 ^ k
      ≤ 2 ^ ((k + k) * (k + k)) * 4 ^ k * 4 ^ k * 2 ^ k := by gcongr
    _ = 2 ^ (4 * k ^ 2 + 5 * k) := by
        rw [h4, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ (9 * k ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem entropy_sample_tuple_le (hk : 1 ≤ k) :
    entropy (sampleWeight k)
        (fun ω => (samplePoint ω, sampleMap ω, sampleFlat id ω, sampleFlat negateCoins ω)) ≤
      9 * k ^ 2 * log 2 := by
  refine (entropy_sample_le _).trans ?_
  calc log (Fintype.card (AffineSample k)) ≤ log (2 ^ (9 * k ^ 2)) :=
        log_le_log card_affineSample_pos (card_affineSample_le hk)
    _ = 9 * k ^ 2 * log 2 := by rw [log_pow]; push_cast; ring

theorem deficit_sample (_hk : 1 ≤ k) :
    k * log (4 / 3) + log binaryProduct ≤
      mutualInfo (sampleWeight k) samplePoint sampleMap -
        mutualInfo (sampleWeight k) (sampleFlat id) (sampleFlat negateCoins) := by
  have h1 := mutualInfo_flats_bound (k := k)
  have h2 := log_frame_ratio_le (k := k)
  have h3 : log binaryProduct ≤ log (binaryPartialProduct k) :=
    log_le_log binaryProduct_pos (binaryProduct_le k)
  rw [mutualInfo_point_map]
  linarith

theorem deficit_sample_finite :
    k * log (4 / 3) +
        log (∏ i ∈ range k, (1 - (1 / 2 : ℝ) ^ (i + 1)) / (1 - (1 / 2) ^ (k + i + 1))) ≤
      mutualInfo (sampleWeight k) samplePoint sampleMap -
        mutualInfo (sampleWeight k) (sampleFlat id) (sampleFlat negateCoins) := by
  have h1 := mutualInfo_flats_bound (k := k)
  have h2 := log_frame_ratio_eq (k := k)
  rw [mutualInfo_point_map]
  linarith

theorem condMutualInfo_first_zero :
    condMutualInfo (sampleWeight k) samplePoint sampleMap (sampleFlat id) = 0 :=
  condMutualInfo_flat_eq_zero id fun τ a => card_coins_eq τ a

theorem condMutualInfo_second_zero :
    condMutualInfo (sampleWeight k) samplePoint sampleMap (sampleFlat negateCoins) = 0 :=
  condMutualInfo_flat_eq_zero negateCoins fun τ a => card_coins_negate_eq τ a

theorem ratio_pos_le_one (hk : 1 ≤ k) :
    0 < ((4 : ℝ) ^ k - 3 ^ k) / (4 ^ k - 1) ∧ ((4 : ℝ) ^ k - 3 ^ k) / (4 ^ k - 1) ≤ 1 := by
  have h1 : (1 : ℝ) < 4 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  have h2 : (3 : ℝ) ^ k < 4 ^ k := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have h3 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  refine ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem tendsto_ratio :
    Tendsto (fun k : ℕ => ((4 : ℝ) ^ k - 3 ^ k) / (4 ^ k - 1)) atTop (𝓝 1) := by
  have e : ∀ k : ℕ, ((4 : ℝ) ^ k - 3 ^ k) / (4 ^ k - 1) =
      (1 - (3 / 4 : ℝ) ^ k) / (1 - (1 / 4 : ℝ) ^ k) := by
    intro k
    have h4 : (0 : ℝ) < 4 ^ k := by positivity
    rw [div_pow, div_pow, one_pow]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp
    · have : (4 : ℝ) ^ k - 1 ≠ 0 := by
        have := one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (by omega : k ≠ 0)
        linarith
      have : (1 : ℝ) - 1 / 4 ^ k ≠ 0 := by
        rw [sub_ne_zero]
        intro h'
        have := one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (by omega : k ≠ 0)
        rw [eq_div_iff h4.ne', one_mul] at h'
        linarith
      field_simp
  simp only [e]
  have h1 : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h2) (by norm_num)
  rw [show ((1 : ℝ) - 0) / (1 - 0) = 1 by norm_num] at this
  refine Tendsto.congr (fun k => ?_) this
  rw [Pi.div_apply]

theorem entropy_le_pair_tuple {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ)
    (X : Ω → S₁) (Y : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) :
    mutualInfo μ X Y ≤ entropy μ (fun ω => (X ω, Y ω, A ω, B ω)) := by
  have h1 := condEntropy_nonneg hμ.1 Y X
  have h2 := condEntropy_nonneg hμ.1 X Y
  have h3 := condEntropy_nonneg hμ.1 (fun ω => (A ω, B ω)) (fun ω => (X ω, Y ω))
  have e1 : entropy μ (fun ω => (Y ω, X ω)) = entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_congr hμ.1 fun ω ω' _ _ => by simp only [Prod.mk.injEq]; tauto
  have e2 : entropy μ (fun ω => ((A ω, B ω), (X ω, Y ω))) =
      entropy μ (fun ω => (X ω, Y ω, A ω, B ω)) :=
    entropy_congr hμ.1 fun ω ω' _ _ => by simp only [Prod.mk.injEq]; tauto
  unfold condEntropy at h1 h2 h3
  unfold mutualInfo
  rw [e1] at h1
  rw [e2] at h3
  linarith

theorem larger_degree_ingleton_fails : LargerDegreeIngletonFails := by
  have witness : ∀ k : ℕ, 1 ≤ k →
      IsBiregular (ImageIncidence (k := k)) (Fintype.card (AffineLinear k) * 3 ^ k) (3 ^ k) ∧
      IsLaw (sampleWeight k) ∧ IsUniformEdge ImageIncidence (sampleWeight k) samplePoint sampleMap ∧
      singularValue (ImageIncidence (k := k)) 1 ^ 2 /
          ((max (Fintype.card (AffineLinear k) * 3 ^ k) (3 ^ k) : ℕ) : ℝ) =
        ((4 : ℝ) ^ k - 3 ^ k) / (4 ^ k - 1) ∧
      condMutualInfo (sampleWeight k) samplePoint sampleMap (sampleFlat id) = 0 ∧
      condMutualInfo (sampleWeight k) samplePoint sampleMap (sampleFlat negateCoins) = 0 ∧
      mutualInfo (sampleWeight k) samplePoint sampleMap = k * log (4 / 3) ∧
      k * log (4 / 3) + log binaryProduct ≤ mutualInfo (sampleWeight k) samplePoint sampleMap -
        mutualInfo (sampleWeight k) (sampleFlat id) (sampleFlat negateCoins) ∧
      entropy (sampleWeight k)
          (fun ω => (samplePoint ω, sampleMap ω, sampleFlat id ω, sampleFlat negateCoins ω)) ≤
        9 * k ^ 2 * log 2 := by
    intro k hk
    refine ⟨isBiregular_imageIncidence, isLaw_sampleWeight, isUniformEdge_sample, ?_,
      condMutualInfo_first_zero, condMutualInfo_second_zero, mutualInfo_point_map,
      deficit_sample hk, entropy_sample_tuple_le hk⟩
    rw [Nat.cast_max]
    exact singularValue_ratio_imageIncidence hk
  refine ⟨tendsto_ratio, fun k hk => ?_, fun ε C D hε => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9⟩ := witness k hk
    exact ⟨AffineSpace k, AffineMaps k, AffineSample k, Finset (AffineSpace k),
      Finset (AffineSpace k), inferInstance, inferInstance, inferInstance, ImageIncidence, _, _,
      sampleWeight k, samplePoint, sampleMap, sampleFlat id, sampleFlat negateCoins,
      h1, h2, h3, h4, h5, h6, h7, deficit_sample_finite, h9⟩
  · set T : ℝ := 16 * |C| + 4 * (8 * |C| + |D| + 2) + 4 + 4 * ε + 1 with hT
    have hT1 : 1 ≤ T := by
      have := abs_nonneg C
      have := abs_nonneg D
      linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (T ^ 2)
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) < k := by nlinarith
      exact_mod_cast this.le
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := witness k hk1
    refine ⟨AffineSpace k, AffineMaps k, AffineSample k, Finset (AffineSpace k),
      Finset (AffineSpace k), inferInstance, inferInstance, inferInstance, ImageIncidence, _, _,
      sampleWeight k, samplePoint, sampleMap, sampleFlat id, sampleFlat negateCoins,
      h1, h2, h3, ?_, ?_⟩
    · have hl : (1 / 4 : ℝ) ≤ log (4 / 3) := by
        have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
        have e : (1 : ℝ) - (4 / 3)⁻¹ = 1 / 4 := by norm_num
        linarith
      rw [h7]
      have hTT : T ≤ T ^ 2 := by nlinarith
      have hεT : 4 * ε ≤ T := by linarith [abs_nonneg C, abs_nonneg D]
      have : 4 * ε ≤ k := by linarith
      nlinarith
    · set H := entropy (sampleWeight k)
        (fun ω => (samplePoint ω, sampleMap ω, sampleFlat id ω, sampleFlat negateCoins ω))
      have hl : (1 / 4 : ℝ) ≤ log (4 / 3) := by
        have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
        have e : (1 : ℝ) - (4 / 3)⁻¹ = 1 / 4 := by norm_num
        linarith
      have hkT : T ^ 2 < k := hk
      have hsq : T ≤ √k := by
        rw [show T = √(T ^ 2) by rw [sqrt_sq (by linarith)]]
        exact sqrt_le_sqrt hkT.le
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have hsk : √(k : ℝ) * √k = k := mul_self_sqrt hk0
      have hI : (k : ℝ) / 4 ≤ mutualInfo (sampleWeight k) samplePoint sampleMap := by
        rw [h7]
        nlinarith
      have hH1 : 1 ≤ H := by
        have := entropy_le_pair_tuple (isLaw_sampleWeight (k := k)) (samplePoint (k := k))
          sampleMap (sampleFlat (k := k) id) (sampleFlat (k := k) negateCoins)
        have hT4 : 4 ≤ T := by linarith [abs_nonneg C, abs_nonneg D]
        have hTT : T ≤ T ^ 2 := by nlinarith
        have : (4 : ℝ) ≤ k := by linarith
        linarith
      have hlog2 : log 2 < 1 := by linarith [log_two_lt_d9]
      have hH2 : H ≤ 9 * k ^ 2 := by
        have := h9
        have : 0 ≤ (k : ℝ) ^ 2 := by positivity
        nlinarith [log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hlogH : log H ≤ log 9 + 2 * log k := by
        calc log H ≤ log (9 * k ^ 2) := log_le_log (by linarith) hH2
          _ = log 9 + 2 * log k := by
              rw [log_mul (by norm_num) (by positivity), log_pow]
              push_cast
              ring
      have hlog9 : log 9 ≤ 8 := by
        have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
        linarith
      have hlogk : log k ≤ 2 * √k := by
        have := log_le_rpow_div hk0 (by norm_num : (0 : ℝ) < 1 / 2)
        rw [← sqrt_eq_rpow] at this
        linarith
      have hCH : C * log H ≤ |C| * (8 + 4 * √k) := by
        calc C * log H ≤ |C| * log H := mul_le_mul_of_nonneg_right (le_abs_self C)
              (log_nonneg hH1)
          _ ≤ |C| * (8 + 4 * √k) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
      have hratio := ratio_pos_le_one hk1
      have hlr : log (singularValue (ImageIncidence (k := k)) 1 ^ 2 /
          ((max (Fintype.card (AffineLinear k) * 3 ^ k) (3 ^ k) : ℕ) : ℝ)) ≤ 0 := by
        rw [h4]
        exact log_nonpos hratio.1.le hratio.2
      have hP : -2 ≤ log binaryProduct := by
        have h14 : log (1 / 4 : ℝ) ≤ log binaryProduct := log_le_log (by norm_num) binaryProduct_ge
        have : log (1 / 4 : ℝ) = -(2 * log 2) := by
          rw [one_div, log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
          push_cast
          ring
        linarith
      have hdef : ingletonDeficit (sampleWeight k) samplePoint sampleMap (sampleFlat id)
          (sampleFlat negateCoins) = mutualInfo (sampleWeight k) samplePoint sampleMap -
            mutualInfo (sampleWeight k) (sampleFlat id) (sampleFlat negateCoins) := by
        unfold ingletonDeficit
        rw [h5, h6]
        ring
      rw [hdef]
      have hD : D ≤ |D| := le_abs_self D
      have hC0 : 0 ≤ |C| := abs_nonneg C
      have hD0 : 0 ≤ |D| := abs_nonneg D
      have hs1 : 1 ≤ √(k : ℝ) := le_trans hT1 hsq
      have key : |C| * (8 + 4 * √k) + D + 2 < (k : ℝ) * log (4 / 3) := by
        have : (k : ℝ) / 4 ≤ k * log (4 / 3) := by nlinarith
        nlinarith
      linarith

end

end B0165
