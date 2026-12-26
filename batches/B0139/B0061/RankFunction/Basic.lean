module

public import B0061.Configuration.Basic
public import B0061.Bernoulli.Union
public import B0061.Bernoulli.Deriv

@[expose] public section

namespace B0061

open Finset Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

theorem expRank_submodular (C : Matrix ι ι K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Submodular (expRank C t) :=
  submodular_bern (F := fun S T => (cfgRank C S T : ℝ)) (fun T => cfgRank_submodular_left C T)
    ht0 ht1 univ

theorem expRank_monotone (C : Matrix ι ι K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Monotone (expRank C t) := fun _ _ h =>
  bern_mono ht0 ht1 fun T _ => Nat.cast_le.mpr (cfgRank_mono_left C T h)

theorem cfgRank_insert_erase (C : Matrix ι ι K) (x : ι) (S T : Finset ι) :
    cfgRank C (insert x S) T = cfgRank C (S.erase x) T ∨
      cfgRank C (insert x S) T = cfgRank C (S.erase x) T + 1 := by
  rw [← Finset.insert_erase_eq_insert]
  exact cfgRank_insert_left C x (S.erase x) T

theorem marginalGain_eq (C : Matrix ι ι K) (t : ℝ) (x : ι) (S : Finset ι) :
    marginalGain C t x S =
      bern t univ (fun T => (cfgRank C (insert x S) T : ℝ) - cfgRank C (S.erase x) T) := by
  unfold marginalGain grad expRank
  rw [bern_sub]

theorem marginalGain_mem_Icc (C : Matrix ι ι K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ι)
    (S : Finset ι) : marginalGain C t x S ∈ Set.Icc (0 : ℝ) 1 := by
  rw [marginalGain_eq]
  have h : ∀ T, (0 : ℝ) ≤ (cfgRank C (insert x S) T : ℝ) - cfgRank C (S.erase x) T ∧
      (cfgRank C (insert x S) T : ℝ) - cfgRank C (S.erase x) T ≤ 1 := fun T => by
    rcases cfgRank_insert_erase C x S T with h | h
    · rw [h, sub_self]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [h, Nat.cast_succ]
      constructor <;> linarith
  constructor
  · have h0 := bern_mono ht0 ht1 (φ := fun _ => (0 : ℝ)) (Ω := univ) fun T _ => (h T).1
    rwa [bern_const] at h0
  · have h1 := bern_mono ht0 ht1 (ψ := fun _ => (1 : ℝ)) (Ω := univ) fun T _ => (h T).2
    rwa [bern_const] at h1

theorem expRank_univ (C : Matrix ι ι K) (t : ℝ) : expRank C t univ = Fintype.card ι := by
  unfold expRank
  simp only [cfgRank_univ_left]
  exact bern_const t univ _

theorem expRank_empty {C : Matrix ι ι K} (hC : IsUnit C) (t : ℝ) :
    expRank C t ∅ = t * Fintype.card ι := by
  unfold expRank
  simp only [cfgRank_empty_left hC]
  rw [bern_card, Finset.card_univ]

theorem normExpRank_zero_left [Nonempty ι] {C : Matrix ι ι K} (hC : IsUnit C) (t : ℝ) :
    normExpRank C 0 t = t := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold normExpRank
  rw [bern_zero, expRank_empty hC, mul_div_assoc, div_self hn, mul_one]

theorem normExpRank_one_left [Nonempty ι] (C : Matrix ι ι K) (t : ℝ) : normExpRank C 1 t = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold normExpRank
  rw [bern_one, expRank_univ, div_self hn]

theorem normExpRank_le_min (C : Matrix ι ι K) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : normExpRank C s t ≤ min (s + t) 1 := by
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h1 : ∀ S, expRank C t S ≤ S.card + t * Fintype.card ι := fun S => by
    unfold expRank
    calc bern t univ (fun T => (cfgRank C S T : ℝ))
        ≤ bern t univ (fun T => (S.card : ℝ) + T.card) :=
          bern_mono ht0 ht1 fun T _ => by exact_mod_cast cfgRank_le_card C S T
      _ = S.card + t * Fintype.card ι := by rw [bern_add, bern_const, bern_card, Finset.card_univ]
  have h2 : ∀ S, expRank C t S ≤ Fintype.card ι := fun S => by
    unfold expRank
    calc bern t univ (fun T => (cfgRank C S T : ℝ))
        ≤ bern t univ (fun _ => (Fintype.card ι : ℝ)) :=
          bern_mono ht0 ht1 fun T _ => by exact_mod_cast cfgRank_le_card_univ C S T
      _ = Fintype.card ι := bern_const _ _ _
  have h3 : bern s univ (expRank C t) ≤ (s + t) * Fintype.card ι := by
    calc bern s univ (expRank C t) ≤ bern s univ (fun S => (S.card : ℝ) + t * Fintype.card ι) :=
          bern_mono hs0 hs1 fun S _ => h1 S
      _ = (s + t) * Fintype.card ι := by
          rw [bern_add, bern_const, bern_card, Finset.card_univ]
          ring
  have h4 : bern s univ (expRank C t) ≤ 1 * Fintype.card ι := by
    calc bern s univ (expRank C t) ≤ bern s univ (fun _ => (Fintype.card ι : ℝ)) :=
          bern_mono hs0 hs1 fun S _ => h2 S
      _ = 1 * Fintype.card ι := by rw [bern_const, one_mul]
  unfold normExpRank
  exact le_min (div_le_of_le_mul₀ hn (by linarith) h3) (div_le_of_le_mul₀ hn zero_le_one h4)

theorem normExpRank_monotoneOn_right (C : Matrix ι ι K) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    MonotoneOn (normExpRank C s) (Set.Icc 0 1) := by
  intro t ht t' ht' htt'
  show bern s univ (expRank C t) / Fintype.card ι ≤ bern s univ (expRank C t') / Fintype.card ι
  refine div_le_div_of_nonneg_right (bern_mono hs0 hs1 fun S _ => ?_) (Nat.cast_nonneg _)
  exact bern_monotoneOn (Ω := univ) (φ := fun T => (cfgRank C S T : ℝ))
    (fun T T' hTT' _ => Nat.cast_le.mpr (cfgRank_mono_right C S hTT')) ht ht' htt'

theorem hasDerivAt_normExpRank (C : Matrix ι ι K) (s t : ℝ) :
    HasDerivAt (fun s => normExpRank C s t) (meanGain C s t) s := by
  unfold normExpRank meanGain
  exact (hasDerivAt_bern univ (expRank C t) s).div_const _

theorem continuous_meanGain (C : Matrix ι ι K) (t : ℝ) : Continuous fun s => meanGain C s t := by
  unfold meanGain
  exact (continuous_finsetSum _ fun x _ => continuous_bern univ (marginalGain C t x)).div_const _

theorem meanGain_antitoneOn (C : Matrix ι ι K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    AntitoneOn (fun s => meanGain C s t) (Set.Icc 0 1) := by
  intro s hs s' hs' hss'
  show (∑ x, bern s' univ (marginalGain C t x)) / Fintype.card ι ≤
    (∑ x, bern s univ (marginalGain C t x)) / Fintype.card ι
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  exact bern_antitoneOn (Ω := univ) (φ := marginalGain C t x)
    (fun _ _ hSS' _ => (expRank_submodular C ht0 ht1).grad_antitone x hSS') hs hs' hss'

theorem meanGain_mem_Icc (C : Matrix ι ι K) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : meanGain C s t ∈ Set.Icc (0 : ℝ) 1 := by
  have hz : ∀ x, bern s univ (marginalGain C t x) ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨bern_nonneg hs0 hs1 fun S _ => (marginalGain_mem_Icc C ht0 ht1 x S).1,
      (bern_mono hs0 hs1 fun S _ => (marginalGain_mem_Icc C ht0 ht1 x S).2).trans_eq
        (bern_const s univ 1)⟩
  unfold meanGain
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun x _ => (hz x).1) (Nat.cast_nonneg _)
  · refine div_le_of_le_mul₀ (Nat.cast_nonneg _) zero_le_one ?_
    calc ∑ x, bern s univ (marginalGain C t x) ≤ ∑ _x : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => (hz x).2
      _ = 1 * Fintype.card ι := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem normExpRank_eq_add_integral_meanGain [Nonempty ι] {C : Matrix ι ι K}
    (hC : IsUnit C) (s t : ℝ) :
    normExpRank C s t = t + ∫ u in (0 : ℝ)..s, meanGain C u t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_normExpRank C u t)
    ((continuous_meanGain C t).intervalIntegrable 0 s), normExpRank_zero_left hC]
  ring

theorem meanGain_mul_one_sub (C : Matrix ι ι K) (s t : ℝ) :
    meanGain C s t * (1 - meanGain C s t) = bernGainVar C s t + gainVar C s t := by
  have hv : bernGainVar C s t = meanGain C s t -
      (∑ x, bern s univ fun S => marginalGain C t x S ^ 2) / Fintype.card ι := by
    unfold bernGainVar meanGain
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← bern_sub]
    exact bern_congr fun S _ => by ring
  rw [hv]
  unfold gainVar
  ring

theorem bernGainVar_mem_Icc (C : Matrix ι ι K) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : bernGainVar C s t ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  have hz : ∀ x S, marginalGain C t x S * (1 - marginalGain C t x S) ∈ Set.Icc (0 : ℝ) (1 / 4) :=
      fun x S => by
    obtain ⟨h0, h1⟩ := marginalGain_mem_Icc C ht0 ht1 x S
    constructor <;> nlinarith [sq_nonneg (marginalGain C t x S - 1 / 2)]
  have hb : ∀ x, bern s univ (fun S => marginalGain C t x S * (1 - marginalGain C t x S)) ∈
      Set.Icc (0 : ℝ) (1 / 4) := fun x =>
    ⟨bern_nonneg hs0 hs1 fun S _ => (hz x S).1,
      (bern_mono hs0 hs1 fun S _ => (hz x S).2).trans_eq (bern_const s univ _)⟩
  unfold bernGainVar
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun x _ => (hb x).1) (Nat.cast_nonneg _)
  · refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) ?_
    calc ∑ x, bern s univ (fun S => marginalGain C t x S * (1 - marginalGain C t x S)) ≤ ∑ _x : ι,
        (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun x _ => (hb x).2
      _ = 1 / 4 * Fintype.card ι := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem expRank_submatrix {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (C : Matrix ι ι K)
    (e : ι' ≃ ι) (t : ℝ) (S : Finset ι') :
    expRank (C.submatrix e e) t S = expRank C t (S.map e.toEmbedding) := by
  unfold expRank
  simp only [cfgRank_submatrix]
  exact (bern_finsetCongr e t (fun T => (cfgRank C (S.map e.toEmbedding) T : ℝ))).symm

theorem normExpRank_submatrix {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (C : Matrix ι ι K)
    (e : ι' ≃ ι) (s t : ℝ) : normExpRank (C.submatrix e e) s t = normExpRank C s t := by
  unfold normExpRank
  rw [show expRank (C.submatrix e e) t = fun S => expRank C t (S.map e.toEmbedding) from
    funext (expRank_submatrix C e t), ← bern_finsetCongr e s (expRank C t), Fintype.card_congr e]

end B0061
