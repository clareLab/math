module

public import B0157.Recursion
public import B0061.RandomSubmatrix

@[expose] public section

namespace B0157

open Finset Matrix B0034.Statements B0061.Statements B0061 B0157.Statements

variable {K : Type*} [Field K]

theorem deficit_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (hn : 0 < n) (a b : ℝ) :
    min a b - bernoulliAvg a b (fun I J => (subRank B I J : ℝ)) / (n : ℝ) =
      min ((1 - a) + b) 1 - normExpRank B (1 - a) b := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [bernoulliAvg_subRank, min_eq_min_sub]
  unfold normExpRank
  rw [Fintype.card_fin, sub_div, mul_div_assoc, div_self hnR, mul_one]
  ring

theorem log_le_six_mul {m L : ℕ} (hL1 : 1 ≤ L) (hm : m < 3 ^ (L + 1)) :
    Real.log (2 + m) ≤ 6 * L := by
  have h1 : 2 + m ≤ 3 ^ (L + 2) := by
    have : 3 ^ (L + 2) = 3 * 3 ^ (L + 1) := by ring
    have : 1 ≤ 3 ^ (L + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have h2 : (2 + m : ℝ) ≤ (3 : ℝ) ^ (L + 2) := by exact_mod_cast h1
  have h3 : Real.log (2 + m) ≤ (L + 2 : ℕ) * Real.log 3 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have h5 : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  push_cast at h3
  nlinarith

theorem rate_bound {D k : ℕ} {d : Fin k → ℕ} (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K)
    (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D) (hA : ∀ i, IsUnit (A i)) {a b : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ min a b - bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ) ∧
      min a b - bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) /
          ((∏ i, d i : ℕ) : ℝ) ≤
        3 * rateConstant D / Real.sqrt (Real.log (2 + nonMonomialCount A)) := by
  classical
  have hd1 : ∀ i, 1 ≤ d i := fun i => (hd i).1
  have hN : 0 < ∏ i, d i := Finset.prod_pos fun i _ => hd1 i
  rw [deficit_eq (kronProd A) hN a b]
  have hs0 : 0 ≤ 1 - a := by linarith
  have hs1 : 1 - a ≤ 1 := by linarith
  refine ⟨sub_nonneg.mpr (normExpRank_le_min _ hs0 hs1 hb0 hb1), ?_⟩
  set M := univ.filter fun i => ¬ IsMonomial (A i) with hMdef
  have hm : nonMonomialCount A = M.card := by
    rw [nonMonomialCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hm]
  have hRB : normExpRank (subKron A M) (1 - a) b ≤ normExpRank (kronProd A) (1 - a) b := by
    rw [normExpRank_kronProd]
    exact normExpRank_subKron_mono hA hd1 (subset_univ M) hs0 hs1 hb0 hb1
  have hR0 := normExpRank_nonneg (subKron A M) hs0 hs1 hb0 hb1
  have hY1 : min ((1 - a) + b) 1 - normExpRank (subKron A M) (1 - a) b ≤ 1 := by
    have := min_le_right ((1 - a) + b) (1 : ℝ)
    linarith
  have hC := rateConstant_pos D
  have hCge := rateConstant_ge D
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hlogpos : 0 < Real.log (2 + M.card) := by
    apply Real.log_pos
    have : (0 : ℝ) ≤ M.card := Nat.cast_nonneg _
    linarith
  have hsqrtpos := Real.sqrt_pos.mpr hlogpos
  by_cases hm3 : M.card < 3
  · have hlog : Real.log (2 + M.card) ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + M.card by positivity)
      have : (M.card : ℝ) ≤ 2 := by exact_mod_cast (show M.card ≤ 2 by omega)
      linarith
    have hsq : Real.sqrt (Real.log (2 + M.card)) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have : 1 ≤ 3 * rateConstant D / Real.sqrt (Real.log (2 + M.card)) := by
      rw [le_div_iff₀ hsqrtpos]
      nlinarith
    linarith
  · push Not at hm3
    obtain ⟨a₀, ha₀⟩ : M.Nonempty := card_pos.mp (by omega)
    have hD : 1 ≤ D := by
      have h2 := two_le_of_not_isMonomial (hA a₀) (mem_filter.mp ha₀).2
      have := (hd a₀).2
      omega
    set L := Nat.log 3 M.card with hL
    have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by simpa using hm3)
    have hLm : 3 ^ L ≤ M.card := Nat.pow_log_le_self 3 (by omega)
    have hLm' : M.card < 3 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hφmono := integralRank_mono hA hd1 hb0 hb1
    have hpow : ∀ i ≤ L, 3 ^ i ≤ M.card := fun i hi =>
      (Nat.pow_le_pow_right (by norm_num) hi).trans hLm
    set E : ℕ → ℝ := fun i => integralMin b - minOfCard (integralRank A b) M (3 ^ i) with hE
    have h0 : ∀ i ≤ L, 0 ≤ E i := by
      intro i hi
      obtain ⟨S, -, -, hSeq⟩ := exists_minOfCard_eq (integralRank A b) M (hpow i hi)
      have := integralRank_le_integralMin A hb0 hb1 S
      simp only [hE]
      rw [← hSeq]
      linarith
    have h1 : ∀ i ≤ L, E i ≤ 1 := by
      intro i hi
      obtain ⟨S, -, -, hSeq⟩ := exists_minOfCard_eq (integralRank A b) M (hpow i hi)
      have := integralRank_nonneg A hb0 hb1 S
      have := integralMin_le_one b
      simp only [hE]
      rw [← hSeq]
      linarith
    have hanti : ∀ i j, i ≤ j → j ≤ L → E j ≤ E i := by
      intro i j hij hj
      have := minOfCard_mono M hφmono (Nat.pow_le_pow_right (by norm_num) hij) (hpow j hj)
      simp only [hE]
      linarith
    have hlevel : ∀ i, i + 1 ≤ L → (2 : ℝ) ^ (2 * D + 2) ≤ (3 : ℝ) ^ i →
        E (i + 1) ≤ deficitBound D ((3 : ℝ) ^ i) (E i - E (i + 1)) ∧
          min ((1 - a) + b) 1 - normExpRank (subKron A M) (1 - a) b ≤
            deficitBound D ((3 : ℝ) ^ i) (E i - E (i + 1)) := by
      intro i hi hi3
      obtain ⟨S, hSM, hScard, hSeq⟩ := exists_minOfCard_eq (integralRank A b) M (hpow (i + 1) hi)
      have hlev : minOfCard (integralRank A b) M (3 ^ (i + 1)) =
          minOfCard (integralRank A b) M (3 * 3 ^ i) := by rw [pow_succ']
      have hcast : ((3 ^ i : ℕ) : ℝ) = (3 : ℝ) ^ i := by push_cast; ring
      have h3n : 3 * 3 ^ i ≤ M.card := by rw [← pow_succ']; exact hpow (i + 1) hi
      have hS3 : S.card = 3 * 3 ^ i := by rw [hScard, pow_succ']
      have hn : (2 : ℝ) ^ (2 * D + 2) ≤ ((3 ^ i : ℕ) : ℝ) := by rw [hcast]; exact hi3
      have hdef := deficit_le_deficitBound hD hA hd (M := M) (fun a ha => (mem_filter.mp ha).2)
        hb0 hb1 (Nat.one_le_pow _ _ (by norm_num)) h3n hn hSM hS3 (hSeq.trans hlev)
      rw [hcast] at hdef
      have eΔ : E i - E (i + 1) = minOfCard (integralRank A b) M (3 * 3 ^ i) -
          minOfCard (integralRank A b) M (3 ^ i) := by
        simp only [hE]
        rw [hlev]
        ring
      have eE : E (i + 1) = integralMin b - minOfCard (integralRank A b) M (3 * 3 ^ i) := by
        simp only [hE]
        rw [hlev]
      rw [eΔ, eE]
      exact ⟨hdef.2, hdef.1 M hSM (1 - a) hs0 hs1⟩
    have hY := deficit_bound E L h0 h1 hanti (fun i hi hi3 => (hlevel i hi hi3).1) hY1
      (fun i hi hi3 => (hlevel i hi hi3).2) hL1
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
    have hlog := log_le_six_mul hL1 hLm'
    have hfin : rateConstant D / Real.sqrt L ≤
        3 * rateConstant D / Real.sqrt (Real.log (2 + M.card)) := by
      rw [div_le_div_iff₀ hsL hsqrtpos]
      have hsq : Real.sqrt (Real.log (2 + M.card)) ≤ 3 * Real.sqrt L := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hLpos.le]
        linarith
      nlinarith
    linarith

end B0157
