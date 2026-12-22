import B0004.Instances
import B0004.Statements.Main

namespace B0004

open Finset Statements

theorem compiler_facts (P : CSP) (e : ℕ) (h : 2 * P.w ≤ e) :
    (reduceCSP P e).Exact3 ∧ ((reduceCSP P e).Sat ↔ P.Sat) ∧
      (reduceCSP P e).beta ≤ 1 / 2 ^ e ∧ (P.cons = [] → (reduceCSP P e).beta = 0) ∧
      (reduceCSP P e).card ≤ 1024 * (P.cons.length + 1) * 2 ^ e ∧
      (P.cons ≠ [] → 2 ^ e ≤ (reduceCSP P e).card) := by
  have hwe : P.w ≤ e := by omega
  exact ⟨compile_exact3 P e, compile_sat P e hwe, compile_beta P e hwe, compile_beta_zero P e,
    compile_card_le P e h, compile_card_ge P e⟩

theorem compilerCSP : CompilerCSP := by
  intro P e h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := compiler_facts P e h
  refine ⟨h1, h2, ?_, h4, h5, h6⟩
  have hq : (0 : ℝ) < 2 ^ e := by positivity
  calc (reduceCSP P e).beta * 2 ^ e ≤ 1 / 2 ^ e * 2 ^ e := mul_le_mul_of_nonneg_right h3 hq.le
    _ = 1 := by field_simp

lemma rpow_bound {ε : ℝ} (hε : 0 < ε) {a : ℕ} (ha : 1 ≤ ε * a) {T Q M : ℝ} (hT : 1 ≤ T)
    (hQ : T ^ a ≤ Q) (hM1 : 1 ≤ M) (hM : M ≤ T * Q) : 1 / Q ≤ M ^ (-1 + ε) := by
  have ha0 : (0 : ℝ) < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, Nat.cast_zero, mul_zero] at ha; linarith
    · exact_mod_cast h
  have hQ1 : 1 ≤ Q := le_trans (one_le_pow₀ hT) hQ
  have hQ0 : 0 < Q := by linarith
  have hM0 : 0 < M := by linarith
  by_cases h1 : 1 ≤ ε
  · have : 1 ≤ M ^ (-1 + ε) := Real.one_le_rpow hM1 (by linarith)
    calc 1 / Q ≤ 1 := by rw [div_le_one hQ0]; exact hQ1
      _ ≤ _ := this
  · push Not at h1
    have hs0 : 0 < 1 - ε := by linarith
    have hTQ : T ≤ Q ^ ε := by
      have hn : a ≠ 0 := by
        intro h; rw [h, Nat.cast_zero] at ha0; exact lt_irrefl _ ha0
      have e1 : T = (T ^ a) ^ ((a : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by linarith) hn).symm
      have hinv : (a : ℝ)⁻¹ ≤ ε := by
        rw [inv_eq_one_div, div_le_iff₀ ha0]
        exact ha
      calc T = (T ^ a) ^ ((a : ℝ)⁻¹) := e1
        _ ≤ Q ^ ((a : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hQ (by positivity)
        _ ≤ Q ^ ε := Real.rpow_le_rpow_of_exponent_le hQ1 hinv
    have hMs : M ^ (1 - ε) ≤ Q := by
      calc M ^ (1 - ε) ≤ (T * Q) ^ (1 - ε) := Real.rpow_le_rpow (by linarith) hM hs0.le
        _ = T ^ (1 - ε) * Q ^ (1 - ε) := Real.mul_rpow (by linarith) hQ0.le
        _ ≤ Q ^ ε * Q ^ (1 - ε) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc T ^ (1 - ε) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
            _ = T := Real.rpow_one T
            _ ≤ Q ^ ε := hTQ
        _ = Q ^ (ε + (1 - ε)) := (Real.rpow_add hQ0 _ _).symm
        _ = Q := by rw [show ε + (1 - ε) = 1 by ring, Real.rpow_one]
    rw [show -1 + ε = -(1 - ε) by ring, Real.rpow_neg hM0.le, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hM0 _) hMs

lemma two_pow_log_succ_le (T : ℕ) : 2 ^ (Nat.log 2 T + 1) ≤ 2 * (T + 1) := by
  rw [pow_succ, mul_comm]
  apply Nat.mul_le_mul_left
  rcases Nat.eq_zero_or_pos T with h | h
  · simp [h]
  · exact (Nat.pow_log_le_self 2 (by omega)).trans (by omega)

lemma two_pow_bits (N : ℕ) : 2 ^ (4 * bitsFor N) ≤ 16 * (N + 1) ^ 4 := by
  have h := two_pow_log_succ_le N
  rw [bitsFor, mul_comm, pow_mul]
  calc (2 ^ (Nat.log 2 N + 1)) ^ 4 ≤ (2 * (N + 1)) ^ 4 := Nat.pow_le_pow_left h 4
    _ = 16 * (N + 1) ^ 4 := by ring

theorem smallBiasHardness : SmallBiasHardness := by
  intro ε hε
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 1 ≤ ε * a := by
    refine ⟨⌈1 / ε⌉₊ + 1, ?_⟩
    have h1e : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hε] at h1e
    push_cast
    nlinarith
  refine ⟨a, fun H => ?_⟩
  have h2w : 2 * (satCSP H).w ≤ satLevel a H.clauses.length := by
    show 2 * 3 ≤ 6 + a * (Nat.log 2 (1024 * (H.clauses.length + 1)) + 1)
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    compiler_facts (satCSP H) (satLevel a H.clauses.length) h2w
  have hlen : (satCSP H).cons.length = H.clauses.length := satCSP_len H
  have hle : (reduceSAT a H).card ≤
      1024 * (H.clauses.length + 1) * 2 ^ satLevel a H.clauses.length :=
    h5.trans (le_of_eq (by rw [hlen]))
  obtain ⟨T, hT⟩ : ∃ T, T = 1024 * (H.clauses.length + 1) := ⟨_, rfl⟩
  have hTa : T ^ a ≤ 2 ^ satLevel a H.clauses.length := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) T
    calc T ^ a ≤ (2 ^ (Nat.log 2 T + 1)) ^ a := Nat.pow_le_pow_left hlt.le a
      _ = 2 ^ (a * (Nat.log 2 T + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ satLevel a H.clauses.length :=
          Nat.pow_le_pow_right (by norm_num) (by rw [satLevel, ← hT]; omega)
  refine ⟨h1, h2.trans (satCSP_sat H), ?_, ?_⟩
  · by_cases hc : (satCSP H).cons = []
    · rw [reduceSAT, h4 hc]
      exact Real.rpow_nonneg (by positivity) _
    · refine h3.trans ?_
      have hge := h6 hc
      apply rpow_bound hε ha (T := (T : ℝ))
      · have : (1 : ℕ) ≤ T := by rw [hT]; omega
        exact_mod_cast this
      · exact_mod_cast hTa
      · have : 1 ≤ 2 ^ satLevel a H.clauses.length := Nat.one_le_two_pow
        exact_mod_cast this.trans hge
      · rw [hT]
        exact_mod_cast hle
  · have hpow : 2 ^ satLevel a H.clauses.length ≤
        2 ^ 6 * (2048 ^ a * (H.clauses.length + 1) ^ a) := by
      have hl : 2 ^ (Nat.log 2 T + 1) ≤ 2 * T := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by rw [hT]; omega))
      calc 2 ^ satLevel a H.clauses.length = 2 ^ 6 * (2 ^ (Nat.log 2 T + 1)) ^ a := by
            rw [satLevel, pow_add, ← pow_mul, mul_comm (Nat.log 2 T + 1), hT]
        _ ≤ 2 ^ 6 * (2 * T) ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl a)
        _ = 2 ^ 6 * (2048 ^ a * (H.clauses.length + 1) ^ a) := by
            rw [hT, ← mul_assoc, mul_pow]
            norm_num
    calc (reduceSAT a H).card ≤ 1024 * (H.clauses.length + 1) * 2 ^ satLevel a H.clauses.length :=
          hle
      _ ≤ 1024 * (H.clauses.length + 1) * (2 ^ 6 * (2048 ^ a * (H.clauses.length + 1) ^ a)) :=
          Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (16 + 11 * a) * (H.clauses.length + 1) ^ (a + 1) := by
          rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul, pow_add, pow_succ]
          ring

lemma log_bound {C : ℝ} (hC : 0 < C) {a B e M : ℕ} (ha : 2048 ≤ C * a) (hB : 1 ≤ B)
    (he : a * B ≤ e) (hM1 : 2 ^ e ≤ M) (hM2 : M ≤ 1024 * (B + 1) * 2 ^ e) :
    1 / (2 : ℝ) ^ e ≤ C * Real.logb 2 (M + 2) / M := by
  have hQ : (0 : ℝ) < 2 ^ e := by positivity
  have hM0 : (0 : ℝ) < M := by
    have : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have h' : ((2 : ℕ) ^ e : ℝ) ≤ M := by exact_mod_cast hM1
    push_cast at h'
    linarith
  have hlog : (e : ℝ) ≤ Real.logb 2 (M + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_natCast]
    have h' : ((2 : ℕ) ^ e : ℝ) ≤ M := by exact_mod_cast hM1
    push_cast at h'
    linarith
  rw [div_le_div_iff₀ hQ hM0, one_mul]
  have hM2' : (M : ℝ) ≤ 1024 * (B + 1) * 2 ^ e := by exact_mod_cast hM2
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have he' : (a : ℝ) * B ≤ e := by exact_mod_cast he
  calc (M : ℝ) ≤ 1024 * (B + 1) * 2 ^ e := hM2'
    _ ≤ 2048 * B * 2 ^ e := by nlinarith
    _ ≤ C * a * B * 2 ^ e := by
        apply mul_le_mul_of_nonneg_right _ hQ.le
        nlinarith
    _ = C * (a * B) * 2 ^ e := by ring
    _ ≤ C * e * 2 ^ e := by
        apply mul_le_mul_of_nonneg_right _ hQ.le
        exact mul_le_mul_of_nonneg_left he' hC.le
    _ ≤ C * Real.logb 2 (M + 2) * 2 ^ e := by
        apply mul_le_mul_of_nonneg_right _ hQ.le
        exact mul_le_mul_of_nonneg_left hlog hC.le

theorem cliqueToLogBias : CliqueToLogBias := by
  intro C hC
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 2048 ≤ C * a := by
    refine ⟨⌈2048 / C⌉₊, ?_⟩
    have h1c : 2048 / C ≤ (⌈2048 / C⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hC] at h1c
    linarith
  refine ⟨a, fun N G _ k => ?_⟩
  have h2w : 2 * (cliqueCSP G k).w ≤ cliqueLevel a N k := by
    show 2 * (2 * bitsFor N) ≤ 4 * bitsFor N + a * (k * k)
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := compiler_facts (cliqueCSP G k) (cliqueLevel a N k) h2w
  have hlen : (cliqueCSP G k).cons.length = k * k := cliqueCSP_len G k
  have hle : (reduceClique a G k).card ≤ 1024 * (k * k + 1) * 2 ^ cliqueLevel a N k :=
    h5.trans (le_of_eq (by rw [hlen]))
  refine ⟨h1, h2.trans (cliqueCSP_sat G k), ?_, ?_⟩
  · by_cases hc : (cliqueCSP G k).cons = []
    · rw [reduceClique, h4 hc]
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply mul_nonneg hC.le
      apply Real.logb_nonneg (by norm_num)
      have : (0 : ℝ) ≤ (reduceCSP (cliqueCSP G k) (cliqueLevel a N k)).card := Nat.cast_nonneg _
      linarith
    · refine h3.trans ?_
      have hB : 1 ≤ k * k := by
        rw [← hlen]
        exact List.length_pos_iff.mpr hc
      exact log_bound hC ha hB (by simp only [cliqueLevel]; omega) (h6 hc) hle
  · have hpow : 2 ^ cliqueLevel a N k ≤ 16 * (N + 1) ^ 4 * 2 ^ (a * (k * k)) := by
      rw [cliqueLevel, pow_add]
      exact Nat.mul_le_mul_right _ (two_pow_bits N)
    calc (reduceClique a G k).card ≤ 1024 * (k * k + 1) * 2 ^ cliqueLevel a N k := hle
      _ ≤ 1024 * (k * k + 1) * (16 * (N + 1) ^ 4 * 2 ^ (a * (k * k))) :=
          Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (14 + a * (k * k)) * (k * k + 1) * (N + 1) ^ 4 := by
          rw [pow_add]
          ring

lemma slow_bound {f : ℕ → ℕ} (hf : Monotone f) {B e M M0 : ℕ} (hc : 1024 * (B + 1) ≤ f M0)
    (hM0 : M0 < 2 ^ e) (hM1 : 2 ^ e ≤ M) (hM2 : M ≤ 1024 * (B + 1) * 2 ^ e) :
    1 / (2 : ℝ) ^ e ≤ (f M : ℝ) / M := by
  have hQ : (0 : ℝ) < 2 ^ e := by positivity
  have hM0' : (0 : ℝ) < M := by
    have : (1 : ℕ) ≤ M := le_trans Nat.one_le_two_pow hM1
    exact_mod_cast this
  have hfM : 1024 * (B + 1) ≤ f M := hc.trans (hf (by omega))
  rw [div_le_div_iff₀ hQ hM0', one_mul]
  have : M ≤ f M * 2 ^ e := hM2.trans (Nat.mul_le_mul_right _ hfM)
  exact_mod_cast this

theorem cliqueToSlowBias : CliqueToSlowBias := by
  intro f hf hmono
  refine ⟨fun k => 2 ^ 14 * (k * k + 1) *
    2 ^ (Nat.log 2 (Nat.find (hf (1024 * (k * k + 1)))) + 1), fun N G _ k => ?_⟩
  have hspec : 1024 * (k * k + 1) ≤ f (Nat.find (hf (1024 * (k * k + 1)))) :=
    Nat.find_spec (hf (1024 * (k * k + 1)))
  have h2w : 2 * (cliqueCSP G k).w ≤ slowLevel f hf N k := by
    show 2 * (2 * bitsFor N) ≤
      4 * bitsFor N + (Nat.log 2 (Nat.find (hf (1024 * (k * k + 1)))) + 1)
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := compiler_facts (cliqueCSP G k) (slowLevel f hf N k) h2w
  have hlen : (cliqueCSP G k).cons.length = k * k := cliqueCSP_len G k
  have hle : (reduceSlow f hf G k).card ≤ 1024 * (k * k + 1) * 2 ^ slowLevel f hf N k :=
    h5.trans (le_of_eq (by rw [hlen]))
  refine ⟨h1, h2.trans (cliqueCSP_sat G k), ?_, ?_⟩
  · by_cases hc : (cliqueCSP G k).cons = []
    · rw [reduceSlow, h4 hc]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · refine h3.trans ?_
      apply slow_bound hmono hspec _ (h6 hc) hle
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2)
        (Nat.find (hf (1024 * (k * k + 1))))
      refine lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) ?_)
      simp only [slowLevel]
      omega
  · have hpow : 2 ^ slowLevel f hf N k ≤ 16 * (N + 1) ^ 4 *
        2 ^ (Nat.log 2 (Nat.find (hf (1024 * (k * k + 1)))) + 1) := by
      rw [slowLevel, pow_add]
      exact Nat.mul_le_mul_right _ (two_pow_bits N)
    calc (reduceSlow f hf G k).card ≤ 1024 * (k * k + 1) * 2 ^ slowLevel f hf N k := hle
      _ ≤ 1024 * (k * k + 1) * (16 * (N + 1) ^ 4 *
            2 ^ (Nat.log 2 (Nat.find (hf (1024 * (k * k + 1)))) + 1)) :=
          Nat.mul_le_mul_left _ hpow
      _ = 2 ^ 14 * (k * k + 1) * 2 ^ (Nat.log 2 (Nat.find (hf (1024 * (k * k + 1)))) + 1) *
            (N + 1) ^ 4 := by ring

end B0004
