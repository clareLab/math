module

public import B0077.Choi.ProductApproximation

@[expose] public section

namespace B0077

open Matrix Finset Filter Topology

theorem log_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  rw [Real.log_sqrt hy.le] at h1
  linarith

theorem tendsto_sqrt_comp {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (f n)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp hf
  rwa [Real.sqrt_zero] at h

theorem choiEntropyIffProductUnitaryApproximation :
    Statements.ChoiEntropyIffProductUnitaryApproximation := by
  intro q hq U hU
  have hq0 : 0 < q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hl := Real.log_pos one_lt_two
  have hL1 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hinf0 : ∀ n (I : Finset (Fin n)), 0 ≤ ⨅ J : Finset (Fin n),
      vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector (U n)) (I.disjSum J)) :=
    fun n I => le_ciInf fun J =>
      vonNeumannEntropy_reducedState_nonneg _ (choiVector_norm hq0 (hU n)) _
  have he0 : ∀ n : ℕ, 0 ≤ (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n),
      vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector (U n)) (I.disjSum J))) /
        2 ^ n / n := fun n => by
    have := sum_nonneg fun I (_ : I ∈ univ) => hinf0 n I
    positivity
  constructor
  · intro hE
    have hd : 2 ≤ q * q := by nlinarith
    have key : ∀ n : ℕ, ∃ (σ : Equiv.Perm (Fin n)) (M : ℕ) (c : Fin M → ℂ)
        (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ) (H : ℝ),
        (∀ a i, V a i ∈ unitaryGroup (Fin q) ℂ) ∧ (0 < n → 0 ≤ H ∧
        H ≤ n * truncatedQaryEntropy (q * q) (500 * (312 * ((∑ I : Finset (Fin n),
          ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q)
            (choiVector (U n)) (I.disjSum J))) / 2 ^ n)) / n) ∧
        (M : ℝ) ≤ n * Real.exp (n * Real.sqrt (H / n + 1 / n) +
            Real.sqrt (n * q * (n * Real.sqrt (H / n + 1 / n)))) ^ 2 + 2 ∧
        ∑ a, ‖c a‖ ≤ Real.exp (n * Real.sqrt (H / n + 1 / n) +
            Real.sqrt (n * q * (n * Real.sqrt (H / n + 1 / n)))) ∧
        frobeniusNorm (U n - permutationOperator σ * ∑ a, c a • productOperator (V a)) /
            Real.sqrt (q ^ n) ≤ Real.sqrt (Real.sqrt (H / n)) + Real.sqrt (1 / n)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with hn | hn
      · exact ⟨1, 0, Fin.elim0, Fin.elim0, 0, fun a => a.elim0, fun h => absurd h (by omega)⟩
      · obtain ⟨σ, M, c, V, H, hV, hrest⟩ := exists_unitary_approximation hq hn (hU n)
        exact ⟨σ, M, c, V, H, hV, fun _ => hrest⟩
    choose σ M c V H hV hrest using key
    have ha : Tendsto (fun n : ℕ => H n / n) atTop (𝓝 0) := by
      have hT : Tendsto (fun n : ℕ => truncatedQaryEntropy (q * q) (500 * (312 *
          ((∑ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
            (reducedState (D := fun _ => q) (choiVector (U n)) (I.disjSum J))) / 2 ^ n)) / n))
          atTop (𝓝 0) := by
        have h0 := (continuous_truncatedQaryEntropy (q * q)).tendsto 0
        rw [truncatedQaryEntropy_zero hd] at h0
        refine h0.comp ?_
        have h5 := hE.const_mul 156000
        rw [mul_zero] at h5
        exact h5.congr fun n => by ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with n hn
        exact div_nonneg (hrest n hn).1 (Nat.cast_nonneg n)
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        exact (div_le_iff₀ hn').mpr (by linarith [(hrest n hn).2.1])
    set b : ℕ → ℝ := fun n => Real.sqrt (H n / n + 1 / n) with hbdef
    have hb : Tendsto b atTop (𝓝 0) := by
      have h1 := ha.add hL1
      rw [add_zero] at h1
      exact tendsto_sqrt_comp h1
    have hqb : Tendsto (fun n => Real.sqrt (q * b n)) atTop (𝓝 0) := by
      have h1 := hb.const_mul (q : ℝ)
      rw [mul_zero] at h1
      exact tendsto_sqrt_comp h1
    have hg : Tendsto (fun n => b n + Real.sqrt (q * b n)) atTop (𝓝 0) := by
      have h1 := hb.add hqb
      rwa [add_zero] at h1
    have hexp : ∀ n : ℕ, 0 < n → (n : ℝ) * Real.sqrt (H n / n + 1 / n) +
        Real.sqrt (n * q * (n * Real.sqrt (H n / n + 1 / n))) = n * (b n + Real.sqrt (q * b n)) :=
      fun n hn => by
        have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hb0 : 0 ≤ b n := Real.sqrt_nonneg _
        rw [show (n : ℝ) * q * (n * Real.sqrt (H n / n + 1 / n)) = n ^ 2 * (q * b n) by
          simp only [hbdef]; ring, Real.sqrt_mul (sq_nonneg (n : ℝ)), Real.sqrt_sq hn']
        simp only [hbdef]
        ring
    have hG1 : ∀ n : ℕ, 0 < n → 1 ≤ Real.exp (n * (b n + Real.sqrt (q * b n))) := fun n hn =>
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n)
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    refine ⟨σ, M, c, V, hV, ?_, ?_, ?_⟩
    · have hbound : Tendsto (fun n : ℕ => 2 * Real.sqrt 3 * Real.sqrt (1 / n) / Real.log 2 +
          2 * (b n + Real.sqrt (q * b n)) / Real.log 2) atTop (𝓝 0) := by
        have h1 := ((tendsto_sqrt_comp hL1).const_mul (2 * Real.sqrt 3)).div_const (Real.log 2)
        have h2 := (hg.const_mul 2).div_const (Real.log 2)
        have h3 := h1.add h2
        simp only [mul_zero, zero_div, add_zero] at h3
        exact h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
      · exact Eventually.of_forall fun n =>
          div_nonneg (logb_two_natCast_nonneg _) (Nat.cast_nonneg n)
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have hM := (hrest n hn).2.2.1
        rw [hexp n hn] at hM
        set G := Real.exp (n * (b n + Real.sqrt (q * b n))) with hG
        have hG1' := hG1 n hn
        have hM' : (M n : ℝ) ≤ (n + 2) * G ^ 2 := by nlinarith
        have hlogM : Real.logb 2 (M n) ≤ (Real.log (n + 2) +
            2 * (n * (b n + Real.sqrt (q * b n)))) / Real.log 2 := by
          rcases Nat.eq_zero_or_pos (M n) with h0 | hpos
          · rw [h0, Nat.cast_zero, Real.logb_zero]
            have : 0 ≤ Real.log (n + 2) := Real.log_nonneg (by linarith)
            have : 0 ≤ n * (b n + Real.sqrt (q * b n)) :=
              mul_nonneg hn'.le (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            positivity
          · rw [Real.logb]
            refine div_le_div_of_nonneg_right ?_ hl.le
            have hpos' : (0 : ℝ) < M n := by exact_mod_cast hpos
            calc Real.log (M n) ≤ Real.log ((n + 2) * G ^ 2) := Real.log_le_log hpos' hM'
              _ = Real.log (n + 2) + 2 * (n * (b n + Real.sqrt (q * b n))) := by
                  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hG,
                    Real.log_exp]
                  push_cast
                  ring
        have hlog2 : Real.log (n + 2) ≤ 2 * Real.sqrt 3 * Real.sqrt n := by
          calc Real.log (n + 2) ≤ 2 * Real.sqrt (n + 2) := log_le_two_mul_sqrt (by positivity)
            _ ≤ 2 * Real.sqrt (3 * n) := by
                gcongr
                have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                linarith
            _ = 2 * Real.sqrt 3 * Real.sqrt n := by rw [Real.sqrt_mul (by norm_num)]; ring
        have hsn : Real.sqrt n / n = Real.sqrt (1 / n) := by
          rw [Real.sqrt_div' _ hn'.le, Real.sqrt_one]
          field_simp
          rw [Real.sq_sqrt hn'.le]
        rw [div_le_iff₀ hn']
        calc Real.logb 2 (M n) ≤ (Real.log (n + 2) +
              2 * (n * (b n + Real.sqrt (q * b n)))) / Real.log 2 := hlogM
          _ ≤ (2 * Real.sqrt 3 * Real.sqrt n + 2 * (n * (b n + Real.sqrt (q * b n)))) /
                Real.log 2 := div_le_div_of_nonneg_right (by linarith) hl.le
          _ = (2 * Real.sqrt 3 * (Real.sqrt n / n) / Real.log 2 +
                2 * (b n + Real.sqrt (q * b n)) / Real.log 2) * n := by
              field_simp
          _ = _ := by rw [hsn]
    · have hbound : Tendsto (fun n : ℕ => 1 / (n : ℝ) +
          (b n + Real.sqrt (q * b n)) / Real.log 2) atTop (𝓝 0) := by
        have h3 := hL1.add (hg.div_const (Real.log 2))
        simp only [zero_div, add_zero] at h3
        exact h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
      · refine Eventually.of_forall fun n =>
          div_nonneg (Real.logb_nonneg one_lt_two ?_) (Nat.cast_nonneg n)
        have : 0 ≤ ∑ a, ‖c n a‖ := sum_nonneg fun a _ => norm_nonneg (c n a)
        linarith
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have hc := (hrest n hn).2.2.2.1
        rw [hexp n hn] at hc
        set G := Real.exp (n * (b n + Real.sqrt (q * b n))) with hG
        have hG1' := hG1 n hn
        have hc0 : 0 ≤ ∑ a, ‖c n a‖ := sum_nonneg fun a _ => norm_nonneg _
        have h2G : 1 + ∑ a, ‖c n a‖ ≤ 2 * G := by linarith
        rw [div_le_iff₀ hn', Real.logb]
        calc Real.log (1 + ∑ a, ‖c n a‖) / Real.log 2 ≤ Real.log (2 * G) / Real.log 2 :=
              div_le_div_of_nonneg_right (Real.log_le_log (by linarith) h2G) hl.le
          _ = (Real.log 2 + n * (b n + Real.sqrt (q * b n))) / Real.log 2 := by
              rw [Real.log_mul (by norm_num) (by positivity), hG, Real.log_exp]
          _ = _ := by field_simp
    · have hbound : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (H n / n)) +
          Real.sqrt (1 / n)) atTop (𝓝 0) := by
        have h3 := (tendsto_sqrt_comp (tendsto_sqrt_comp ha)).add (tendsto_sqrt_comp hL1)
        rwa [add_zero] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
      · exact Eventually.of_forall fun n =>
          div_nonneg (frobeniusNorm_nonneg _) (Real.sqrt_nonneg _)
      · filter_upwards [eventually_gt_atTop 0] with n hn
        exact (hrest n hn).2.2.2.2
  · rintro ⟨π, M, c, V, hV, hM, hc, hε⟩
    have hbound : ∀ n : ℕ, 0 < n → (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n),
        vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector (U n)) (I.disjSum J))) /
          2 ^ n / n ≤ 1 / n + Real.logb 2 (M n) / n + (frobeniusNorm (U n -
            permutationOperator (π n) * ∑ a, c n a • productOperator (V n a)) /
              Real.sqrt (q ^ n)) ^ 2 * (2 * Real.logb 2 q) := by
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hI := fun I => iInf_vonNeumannEntropy_choiVector_le hq0 (hU n) (π n) (c n) (V n) I
      have hsum := sum_le_sum fun I (_ : I ∈ univ) => hI I
      rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul] at hsum
      rw [div_div, div_le_iff₀ (by positivity)]
      calc _ ≤ ((2 ^ n : ℕ) : ℝ) * (1 + Real.logb 2 (M n) + (frobeniusNorm (U n -
            permutationOperator (π n) * ∑ a, c n a • productOperator (V n a)) /
              Real.sqrt (q ^ n)) ^ 2 * (2 * n * Real.logb 2 q)) := hsum
        _ = _ := by
            push_cast
            field_simp
    have hlim : Tendsto (fun n : ℕ => 1 / (n : ℝ) + Real.logb 2 (M n) / n +
        (frobeniusNorm (U n - permutationOperator (π n) * ∑ a, c n a • productOperator (V n a)) /
          Real.sqrt (q ^ n)) ^ 2 * (2 * Real.logb 2 q)) atTop (𝓝 0) := by
      have h1 := (hL1.add hM).add ((hε.pow 2).mul_const (2 * Real.logb 2 q))
      simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul] at h1
      exact h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Eventually.of_forall he0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact hbound n hn

end B0077
