module

public import B0150.Cost.Main
public import B0077.Determinant.Main
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0150

open B0077 Real Finset

theorem averageLeastChoiEntropy_le {n q : ℕ} {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ}
    {E₀ : ℝ} (h : ∀ A : Finset (Fin n),
      vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (A.disjSum A)) ≤ E₀) :
    averageLeastChoiEntropy U ≤ E₀ := by
  unfold averageLeastChoiEntropy
  rw [div_le_iff₀ (by positivity)]
  calc ∑ I : Finset (Fin n), ⨅ J : Finset (Fin n),
        vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))
      ≤ ∑ _I : Finset (Fin n), E₀ := sum_le_sum fun I _ =>
        (ciInf_le (Set.finite_range _).bddBelow I).trans (h I)
    _ = E₀ * 2 ^ n := by
        rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem mul_logb_two_add_div_le {E E₀ : ℝ} (n : ℕ) (hE : 0 ≤ E) (hEE : E ≤ E₀) :
    E * logb 2 (2 + n / E) ≤ E₀ * logb 2 (2 + n) + 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hL : 0 ≤ logb 2 (2 + n) := logb_nonneg one_lt_two (by linarith)
  have hR : E * logb 2 (2 + n) ≤ E₀ * logb 2 (2 + n) := mul_le_mul_of_nonneg_right hEE hL
  rcases hE.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    have := mul_nonneg (hE.trans hEE) hL
    linarith
  rcases le_or_gt 1 E with h1 | h1
  · have h2 : logb 2 (2 + n / E) ≤ logb 2 (2 + n) := by
      refine logb_le_logb_of_le one_lt_two (by positivity) ?_
      have : (n : ℝ) / E ≤ n := div_le_self hn h1
      linarith
    linarith [mul_le_mul_of_nonneg_left h2 hE]
  · have hle : 2 + n / E ≤ (2 + n) / E := by
      rw [add_div]
      have : 2 ≤ 2 / E := by rw [le_div_iff₀ h0]; linarith
      linarith
    have h2 : logb 2 (2 + n / E) ≤ logb 2 (2 + n) - logb 2 E := by
      rw [← logb_div (by positivity) h0.ne']
      exact logb_le_logb_of_le one_lt_two (by positivity) hle
    have h3 : -(E * log E) ≤ 1 := by
      have h4 := log_le_sub_one_of_pos (inv_pos.mpr h0)
      rw [log_inv] at h4
      have h5 : E * (-log E) ≤ E * (E⁻¹ - 1) := mul_le_mul_of_nonneg_left h4 hE
      rw [mul_sub, mul_inv_cancel₀ h0.ne'] at h5
      nlinarith
    have h6 : -(E * log E) / log 2 ≤ 2 := by
      rw [div_le_iff₀ hl2]
      linarith [log_two_gt_d9]
    have h7 : E * logb 2 E = E * log E / log 2 := by rw [logb, mul_div_assoc]
    have h8 := neg_div (log 2) (E * log E)
    linarith [mul_le_mul_of_nonneg_left h2 hE]

theorem logb_two_le_natCast (r : ℕ) (hr : 1 ≤ r) : logb 2 r ≤ r := by
  have h : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  calc logb 2 r ≤ logb 2 ((2 : ℝ) ^ r) :=
        logb_le_logb_of_le one_lt_two (by exact_mod_cast hr) h
    _ = r := by rw [logb_pow, logb_self_eq_one one_lt_two, mul_one]

theorem logb_two_add_le {r : ℕ} (hr : 2 ≤ r) :
    logb 2 (2 + ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) ≤ 14 * logb 2 r := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hle : (2 : ℝ) + ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) ≤ (r : ℝ) ^ 14 := by
    push_cast
    have e : (r : ℝ) ^ 14 = (r : ℝ) ^ 10 * ((r : ℝ) ^ 2 * (r : ℝ) ^ 2) := by ring
    rw [e]
    have ht : 1 ≤ (r : ℝ) ^ 10 := one_le_pow₀ (by linarith)
    have hs : 4 ≤ (r : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ) ^ 10 - 1)
        (by linarith : (0 : ℝ) ≤ (r : ℝ) ^ 2 - 4),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ) ^ 10)
        (by linarith : (0 : ℝ) ≤ (r : ℝ) ^ 2)) (by linarith : (0 : ℝ) ≤ (r : ℝ) ^ 2 - 4)]
  calc logb 2 (2 + ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ)) ≤ logb 2 ((r : ℝ) ^ 14) :=
        logb_le_logb_of_le one_lt_two (by positivity) hle
    _ = 14 * logb 2 r := by rw [logb_pow]; norm_num

theorem averageLeastChoiEntropy_mul_logb_le {r : ℕ} (hr : 2 ≤ r)
    {U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (hent : ∀ A : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
      vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
        6 * r + 20 * logb 2 r + 12) :
    0 ≤ averageLeastChoiEntropy U ∧ averageLeastChoiEntropy U ≤ 32 * r ∧
      averageLeastChoiEntropy U *
          logb 2 (2 + ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) / averageLeastChoiEntropy U) ≤
        448 * r * logb 2 r + 2 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE0 := averageLeastChoiEntropy_nonneg (by norm_num : 0 < 2) hU
  have hLr := logb_two_le_natCast r (by omega)
  have hE32 : averageLeastChoiEntropy U ≤ 32 * r := (averageLeastChoiEntropy_le hent).trans
    (by linarith)
  have h34 := mul_logb_two_add_div_le (r ^ 10 * (r ^ 2 + 1)) hE0 hE32
  have h14 := logb_two_add_le hr
  refine ⟨hE0, hE32, h34.trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left h14 (by linarith : (0 : ℝ) ≤ 32 * r)]

theorem coefficientCost_le : ∀ q : ℕ, 2 ≤ q →
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
      ∃ σ : Equiv.Perm (Fin n), ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ (M : ℕ) (c : Fin M → ℂ)
          (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ),
          (∀ a b, ‖c a‖ = ‖c b‖) ∧
          (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧
          frobeniusNorm (U - permutationOperator σ * ∑ a, c a • productOperator (V a)) /
              Real.sqrt (q ^ n) ≤ ε ∧
          Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤
            138000000 * q * Real.logb 2 q * (1 + averageLeastChoiEntropy U *
              Real.logb 2 (2 + n / averageLeastChoiEntropy U) / ε ^ 2 + Real.logb 2 (1 / ε)) := by
  intro q hq n U hU
  obtain ⟨σ, hσ⟩ := uniformCoefficientCost q hq n U hU
  refine ⟨σ, ?_⟩
  intro ε hε0 hε1
  obtain ⟨M, c, V, heq, hV, herr, hcost⟩ := hσ ε hε0 hε1
  refine ⟨M, c, V, heq, hV, herr, hcost.trans (mul_le_mul_of_nonneg_right
    (coefficientCostConstant_le hq) ?_)⟩
  have hE0 := averageLeastChoiEntropy_nonneg (by omega : 0 < q) hU
  have hΛ0 : 0 ≤ averageLeastChoiEntropy U *
      logb 2 (2 + n / averageLeastChoiEntropy U) := by
    have : 0 ≤ (n : ℝ) / averageLeastChoiEntropy U := div_nonneg (Nat.cast_nonneg n) hE0
    exact mul_nonneg hE0 (logb_nonneg one_lt_two (by linarith))
  have hℓ0 : 0 ≤ logb 2 (1 / ε) :=
    logb_nonneg one_lt_two (by rw [le_div_iff₀ hε0]; linarith)
  have : 0 ≤ averageLeastChoiEntropy U *
      logb 2 (2 + n / averageLeastChoiEntropy U) / ε ^ 2 := div_nonneg hΛ0 (by positivity)
  linarith

theorem optimalOrderOnLogarithmicFamily : ∀ r : ℕ, 2 ≤ r →
    (∃ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ ∧
      (∀ A : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
          6 * r + 20 * Real.logb 2 r + 12) ∧
      ∀ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
        (V : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j i, V j i ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
        frobeniusNorm (U - ∑ j, c j • (permutationOperator (σ j) * productOperator (V j))) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 →
          (r.factorial : ℝ) ^ (1 / 16 : ℝ) / (2 ^ (r + 1) * r ^ 5) ≤ ∑ j, ‖c j‖) ∧
    ∀ U : Matrix (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) (Fin (r ^ 10 * (r ^ 2 + 1)) → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup _ ℂ →
      (∀ A : Finset (Fin (r ^ 10 * (r ^ 2 + 1))),
        vonNeumannEntropy (reducedState (D := fun _ => 2) (choiVector U) (A.disjSum A)) ≤
          6 * r + 20 * Real.logb 2 r + 12) →
      ∃ (σ : Equiv.Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (M : ℕ) (c : Fin M → ℂ)
        (V : Fin M → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ a b, ‖c a‖ = ‖c b‖) ∧
        (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        frobeniusNorm (U - permutationOperator σ * ∑ a, c a • productOperator (V a)) /
            Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ 1 / 3 ∧
        Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ 1120000000000 * r * Real.logb 2 r := by
  have hA := coefficientCost_le 2 le_rfl
  set K : ℝ := 138000000 * ((2 : ℕ) : ℝ) * logb 2 ((2 : ℕ) : ℝ) with hKdef
  have hK2 : K = 2 * 138000000 := by
    rw [hKdef, Nat.cast_ofNat, logb_self_eq_one one_lt_two]
    ring
  have hK : 0 < K := by rw [hK2]; norm_num
  intro r hr
  obtain ⟨U₀, hU₀, hent₀, hlow⟩ := logarithmicCoefficientCost r hr
  refine ⟨⟨U₀, hU₀, hent₀, hlow⟩, ?_⟩
  intro U hU hent
  obtain ⟨σ, hσ⟩ := hA _ U hU
  obtain ⟨M, c, V, heq, hV, herr, hcost⟩ := hσ (1 / 3) (by norm_num) (by norm_num)
  refine ⟨σ, M, c, V, heq, hV, by simpa only [Nat.cast_ofNat] using herr, hcost.trans ?_⟩
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hL1 : 1 ≤ logb 2 r := by
    rw [← logb_self_eq_one one_lt_two]
    exact logb_le_logb_of_le one_lt_two (by norm_num) hr'
  obtain ⟨-, -, hΛ⟩ := averageLeastChoiEntropy_mul_logb_le hr hU hent
  have h3 : logb 2 (1 / (1 / 3 : ℝ)) ≤ 2 := by
    have e : (1 : ℝ) / (1 / 3) = 3 := by norm_num
    rw [e]
    calc logb 2 (3 : ℝ) ≤ logb 2 ((2 : ℝ) ^ 2) :=
          logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
      _ = 2 := by rw [logb_pow, logb_self_eq_one one_lt_two]; norm_num
  have e9 : ∀ x : ℝ, x / (1 / 3) ^ 2 = 9 * x := fun x => by ring
  have hrL : 2 * 1 ≤ (r : ℝ) * logb 2 r := mul_le_mul hr' hL1 (by norm_num) (by linarith)
  calc K * (1 + averageLeastChoiEntropy U *
        logb 2 (2 + ((r ^ 10 * (r ^ 2 + 1) : ℕ) : ℝ) / averageLeastChoiEntropy U) / (1 / 3) ^ 2 +
          logb 2 (1 / (1 / 3)))
      ≤ K * (1 + 9 * (448 * r * logb 2 r + 2) + 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hK.le
        rw [e9]
        linarith
    _ ≤ 4043 * K * r * logb 2 r := by
        linarith [mul_le_mul_of_nonneg_left hrL hK.le]
    _ ≤ 1120000000000 * r * logb 2 r := by
        rw [hK2]
        nlinarith

theorem two_pow_lt_factorial (k : ℕ) :
    ((2 : ℕ) ^ (2 ^ (1664 * k + 200) + 1) * (2 ^ (1664 * k + 200)) ^ 5 *
        2 ^ (k * (1 + 52 * 2 ^ (1664 * k + 200)))) ^ 16 <
      (2 ^ (1664 * k + 200)).factorial := by
  obtain ⟨m, hm⟩ : ∃ m, m = 1664 * k + 200 := ⟨_, rfl⟩
  rw [← hm]
  have hlhs : ((2 : ℕ) ^ (2 ^ m + 1) * (2 ^ m) ^ 5 * 2 ^ (k * (1 + 52 * 2 ^ m))) ^ 16 =
      2 ^ (16 * (2 ^ m + 1 + m * 5 + k * (1 + 52 * 2 ^ m))) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
    congr 1
    ring
  rw [hlhs]
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h, h = 2 ^ j := ⟨_, rfl⟩
  have hr : 2 ^ (j + 1) = h + h := by rw [pow_succ, hh]; ring
  have hjh : j < h := by rw [hh]; exact Nat.lt_two_pow_self
  have hfac : 2 ^ (j * h) ≤ (h + h).factorial := by
    calc 2 ^ (j * h) = h ^ h := by rw [hh, ← pow_mul]
      _ ≤ (h + 1) ^ h := Nat.pow_le_pow_left (Nat.le_succ h) h
      _ ≤ h.factorial * (h + 1) ^ h :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)
      _ ≤ (h + h).factorial := Nat.factorial_mul_pow_le_factorial
  rw [hr]
  refine lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) ?_) hfac
  obtain rfl : j = 1664 * k + 199 := by omega
  clear hh hfac hr
  nlinarith [hjh]

theorem linearEntropyCostFails : ¬ ∃ K : ℝ,
    ∀ (n : ℕ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ), U ∈ Matrix.unitaryGroup _ ℂ →
    ∃ (σ : Equiv.Perm (Fin n)) (M : ℕ) (c : Fin M → ℂ)
      (V : Fin M → Fin n → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      frobeniusNorm (U - permutationOperator σ * ∑ a, c a • productOperator (V a)) /
          Real.sqrt (2 ^ n) ≤ 1 / 3 ∧
      Real.logb 2 (1 + M + ∑ a, ‖c a‖) ≤ K * (1 + averageLeastChoiEntropy U) := by
  rintro ⟨K, hK⟩
  obtain ⟨k, hk⟩ := exists_nat_ge K
  obtain ⟨m, hm⟩ : ∃ m, m = 1664 * k + 200 := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = 2 ^ m := ⟨_, rfl⟩
  have hr : 2 ≤ r := by
    rw [hrdef]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨U, hU, hent, hlow⟩ := logarithmicCoefficientCost r hr
  obtain ⟨σ, M, c, V, hV, herr, hcost⟩ := hK _ U hU
  obtain ⟨hE0, hE32, -⟩ := averageLeastChoiEntropy_mul_logb_le hr hU hent
  have hcomb : ∑ j, c j • (permutationOperator σ * productOperator (V j)) =
      permutationOperator σ * ∑ a, c a • productOperator (V a) := by
    rw [Matrix.mul_sum]
    exact sum_congr rfl fun a _ => (Matrix.mul_smul _ _ _).symm
  have hlow' := hlow M (fun _ => σ) c V hV (by simpa only [hcomb] using herr)
  set X := ∑ a, ‖c a‖ with hX
  have hX0 : 0 ≤ X := sum_nonneg fun a _ => norm_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hcost' : logb 2 (1 + M + X) ≤ ((k * (1 + 52 * r) : ℕ) : ℝ) := by
    refine hcost.trans ?_
    push_cast
    have h1 : K * (1 + averageLeastChoiEntropy U) ≤ k * (1 + averageLeastChoiEntropy U) :=
      mul_le_mul_of_nonneg_right hk (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hE32 hk0, mul_nonneg hk0 (by positivity : (0 : ℝ) ≤ r)]
  have hXle : X ≤ ((2 ^ (k * (1 + 52 * r)) : ℕ) : ℝ) := by
    have hpos : 0 < 1 + (M : ℝ) + X := by positivity
    have h1 : 1 + (M : ℝ) + X ≤ (2 : ℝ) ^ (((k * (1 + 52 * r) : ℕ) : ℝ)) := by
      rw [← rpow_logb (b := 2) (by norm_num) (by norm_num) hpos]
      exact rpow_le_rpow_of_exponent_le (by norm_num) hcost'
    rw [rpow_natCast] at h1
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hY : ((r.factorial : ℕ) : ℝ) ^ (1 / 16 : ℝ) ≤
      ((2 ^ (r + 1) * r ^ 5 * 2 ^ (k * (1 + 52 * r)) : ℕ) : ℝ) := by
    have hD : (0 : ℝ) < 2 ^ (r + 1) * (r : ℝ) ^ 5 := by positivity
    have h1 := (div_le_iff₀ hD).mp (hlow'.trans hXle)
    push_cast at h1 ⊢
    linarith
  have hY16 : ((r.factorial : ℕ) : ℝ) ≤
      ((2 ^ (r + 1) * r ^ 5 * 2 ^ (k * (1 + 52 * r)) : ℕ) : ℝ) ^ 16 := by
    have h0 : (0 : ℝ) ≤ ((r.factorial : ℕ) : ℝ) ^ (1 / 16 : ℝ) := by positivity
    have h1 := pow_le_pow_left₀ h0 hY 16
    rwa [← rpow_natCast (((r.factorial : ℕ) : ℝ) ^ (1 / 16 : ℝ)), ← rpow_mul (by positivity),
      show (1 / 16 : ℝ) * ((16 : ℕ) : ℝ) = 1 by norm_num, rpow_one] at h1
  have hnat : r.factorial ≤ (2 ^ (r + 1) * r ^ 5 * 2 ^ (k * (1 + 52 * r))) ^ 16 := by
    exact_mod_cast hY16
  have := two_pow_lt_factorial k
  rw [← hm, ← hrdef] at this
  exact absurd hnat (not_le.mpr this)

theorem coefficientCost : Statements.CoefficientCost := by
  refine ⟨coefficientCost_le, ?_, optimalOrderOnLogarithmicFamily, linearEntropyCostFails⟩
  intro q hq n U hU σ M _ c V
  have hI := iInf_vonNeumannEntropy_choiVector_le (by omega : 0 < q) hU σ c V
  have hsum := sum_le_sum fun I (_ : I ∈ univ) => hI I
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold averageLeastChoiEntropy
  rw [div_le_iff₀ (by positivity), mul_comm _ (2 ^ n)]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsum

end B0150
