module

public import B0061.Defs
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.SymmDiff

@[expose] public section

namespace B0061

open Finset Real

theorem choose_mul_pow_le (N L : ℕ) (h : L ≤ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (N.choose L : ℝ) * p ^ L * (1 - p) ^ (N - L) ≤ 1 := by
  have h1 := add_pow p (1 - p) N
  rw [show p + (1 - p) = 1 by ring, one_pow] at h1
  have h2 := Finset.single_le_sum (f := fun m => p ^ m * (1 - p) ^ (N - m) * (N.choose m : ℝ))
    (fun m _ => mul_nonneg (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _))
      (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  rw [← h1] at h2
  linarith

theorem choose_term_succ (N L j : ℕ) (hj : j < N) :
    (N.choose (j + 1) : ℝ) * (L : ℝ) ^ (j + 1) * ((N : ℝ) - L) ^ (N - (j + 1)) *
        ((j + 1) * ((N : ℝ) - L)) =
      (N.choose j : ℝ) * (L : ℝ) ^ j * ((N : ℝ) - L) ^ (N - j) * (((N : ℝ) - j) * L) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N j)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_add, Nat.cast_one] at h
  have hp : ((N : ℝ) - L) ^ (N - j) = ((N : ℝ) - L) ^ (N - (j + 1)) * ((N : ℝ) - L) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hp, pow_succ]
  linear_combination ((L : ℝ) ^ j * L * ((N : ℝ) - L) ^ (N - (j + 1)) * ((N : ℝ) - L)) * h

theorem choose_term_le (N L : ℕ) (hL : L ≤ N) (j : ℕ) (hj : j ≤ N) :
    (N.choose j : ℝ) * (L : ℝ) ^ j * ((N : ℝ) - L) ^ (N - j) ≤
      (N.choose L : ℝ) * (L : ℝ) ^ L * ((N : ℝ) - L) ^ (N - L) := by
  have hT0 : ∀ i, 0 ≤ (N.choose i : ℝ) * (L : ℝ) ^ i * ((N : ℝ) - L) ^ (N - i) := fun i =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      (pow_nonneg (sub_nonneg.mpr (by exact_mod_cast hL)) _)
  have hup : ∀ i, i < L → (N.choose i : ℝ) * (L : ℝ) ^ i * ((N : ℝ) - L) ^ (N - i) ≤
      (N.choose (i + 1) : ℝ) * (L : ℝ) ^ (i + 1) * ((N : ℝ) - L) ^ (N - (i + 1)) := by
    intro i hi
    rcases Nat.lt_or_ge L N with hLN | hLN
    · have hid := choose_term_succ N L i (by omega)
      have hNL : (0 : ℝ) < (N : ℝ) - L := sub_pos.mpr (by exact_mod_cast hLN)
      have hpos : (0 : ℝ) < ((i : ℝ) + 1) * ((N : ℝ) - L) := by positivity
      have hcmp : ((i : ℝ) + 1) * ((N : ℝ) - L) ≤ ((N : ℝ) - i) * L := by
        have h1 : ((i : ℝ) + 1) ≤ L := by exact_mod_cast hi
        have h2 : (L : ℝ) ≤ N := by exact_mod_cast hL
        nlinarith
      refine le_of_mul_le_mul_right ?_ hpos
      rw [hid]
      exact mul_le_mul_of_nonneg_left hcmp (hT0 i)
    · have hLe : L = N := le_antisymm hL hLN
      subst hLe
      have hz : ((L : ℝ) - L) ^ (L - i) = 0 := by
        rw [sub_self]
        exact zero_pow (by omega)
      rw [hz, mul_zero]
      exact hT0 (i + 1)
  have hdown : ∀ i, L ≤ i → i < N →
      (N.choose (i + 1) : ℝ) * (L : ℝ) ^ (i + 1) * ((N : ℝ) - L) ^ (N - (i + 1)) ≤
        (N.choose i : ℝ) * (L : ℝ) ^ i * ((N : ℝ) - L) ^ (N - i) := by
    intro i hi hiN
    have hid := choose_term_succ N L i hiN
    have hLN : L < N := lt_of_le_of_lt hi hiN
    have hNL : (0 : ℝ) < (N : ℝ) - L := sub_pos.mpr (by exact_mod_cast hLN)
    have hpos : (0 : ℝ) < ((i : ℝ) + 1) * ((N : ℝ) - L) := by positivity
    have hcmp : ((N : ℝ) - i) * L ≤ ((i : ℝ) + 1) * ((N : ℝ) - L) := by
      have h1 : (L : ℝ) ≤ i := by exact_mod_cast hi
      have h2 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hiN
      nlinarith
    refine le_of_mul_le_mul_right ?_ hpos
    rw [hid]
    exact mul_le_mul_of_nonneg_left hcmp (hT0 i)
  have hupL : ∀ m i, i + m = L → (N.choose i : ℝ) * (L : ℝ) ^ i * ((N : ℝ) - L) ^ (N - i) ≤
      (N.choose L : ℝ) * (L : ℝ) ^ L * ((N : ℝ) - L) ^ (N - L) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      exact le_of_eq (by rw [← hi, Nat.add_zero])
    | succ m ih =>
      intro i hi
      exact (hup i (by omega)).trans (ih (i + 1) (by omega))
  have hdownL : ∀ m i, L + m = i → i ≤ N →
      (N.choose i : ℝ) * (L : ℝ) ^ i * ((N : ℝ) - L) ^ (N - i) ≤
        (N.choose L : ℝ) * (L : ℝ) ^ L * ((N : ℝ) - L) ^ (N - L) := by
    intro m
    induction m with
    | zero =>
      intro i hi _
      exact le_of_eq (by rw [← hi, Nat.add_zero])
    | succ m ih =>
      intro i hi hiN
      have e : i = (L + m) + 1 := by omega
      rw [e]
      exact (hdown (L + m) (by omega) (by omega)).trans (ih (L + m) rfl (by omega))
  rcases le_total j L with hjL | hjL
  · exact hupL (L - j) j (by omega)
  · exact hdownL (j - L) j (by omega) hj

theorem choose_mul_ge (N L : ℕ) (h : L ≤ N) (hN : 0 < N) :
    1 / ((N : ℝ) + 1) ≤ (N.choose L : ℝ) * ((L : ℝ) / N) ^ L * (1 - (L : ℝ) / N) ^ (N - L) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * (L : ℝ) ^ j * ((N : ℝ) - L) ^ (N - j) =
      (N : ℝ) ^ N := by
    have h1 := add_pow (L : ℝ) ((N : ℝ) - L) N
    rw [show (L : ℝ) + ((N : ℝ) - L) = N by ring] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hle : (N : ℝ) ^ N ≤
      ((N : ℝ) + 1) * ((N.choose L : ℝ) * (L : ℝ) ^ L * ((N : ℝ) - L) ^ (N - L)) := by
    rw [← hsum]
    refine (Finset.sum_le_sum fun j hj => choose_term_le N L h j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
  have e1 : 1 - (L : ℝ) / N = ((N : ℝ) - L) / N := by
    rw [eq_div_iff hNR.ne', sub_mul, div_mul_cancel₀ _ hNR.ne', one_mul]
  have e2 : (N : ℝ) ^ N = (N : ℝ) ^ L * (N : ℝ) ^ (N - L) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  have e : (N.choose L : ℝ) * ((L : ℝ) / N) ^ L * (1 - (L : ℝ) / N) ^ (N - L) =
      (N.choose L : ℝ) * (L : ℝ) ^ L * ((N : ℝ) - L) ^ (N - L) / (N : ℝ) ^ N := by
    rw [e1, div_pow, div_pow, e2]
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem pow_mul_pow_eq_exp (N L : ℕ) (h : L ≤ N) (hN : 0 < N) :
    ((L : ℝ) / N) ^ L * (1 - (L : ℝ) / N) ^ (N - L) =
      exp (-(N * binEntropy ((L : ℝ) / N))) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases Nat.eq_zero_or_pos L with hL0 | hL0
  · subst hL0
    simp
  rcases Nat.lt_or_ge L N with hLN | hLN
  · have hp : 0 < (L : ℝ) / N := div_pos (Nat.cast_pos.mpr hL0) hNR
    have hq : 0 < 1 - (L : ℝ) / N := by
      rw [sub_pos, div_lt_one hNR]
      exact_mod_cast hLN
    rw [← exp_log (mul_pos (pow_pos hp L) (pow_pos hq (N - L))),
      log_mul (pow_pos hp L).ne' (pow_pos hq _).ne', log_pow, log_pow, Nat.cast_sub h]
    congr 1
    simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
    have e1 : (N : ℝ) * ((L : ℝ) / N) = L := mul_div_cancel₀ _ hNR.ne'
    have e2 : (N : ℝ) * (1 - (L : ℝ) / N) = N - L := by rw [mul_sub, mul_one, e1]
    linear_combination (-log ((L : ℝ) / N)) * e1 + (-log (1 - (L : ℝ) / N)) * e2
  · have hLe : L = N := le_antisymm h hLN
    subst hLe
    simp [div_self hNR.ne']

theorem choose_le_exp (N L : ℕ) (h : L ≤ N) (hN : 0 < N) :
    (N.choose L : ℝ) ≤ exp (N * binEntropy ((L : ℝ) / N)) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 := choose_mul_pow_le N L h (p := (L : ℝ) / N) (div_nonneg (Nat.cast_nonneg _) hNR.le)
    ((div_le_one hNR).mpr (by exact_mod_cast h))
  rw [mul_assoc, pow_mul_pow_eq_exp N L h hN] at h1
  calc (N.choose L : ℝ) = (N.choose L : ℝ) * exp (-(N * binEntropy ((L : ℝ) / N))) *
        exp (N * binEntropy ((L : ℝ) / N)) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ ≤ 1 * exp (N * binEntropy ((L : ℝ) / N)) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (N * binEntropy ((L : ℝ) / N)) := one_mul _

theorem exp_div_le_choose (N L : ℕ) (h : L ≤ N) (hN : 0 < N) :
    exp (N * binEntropy ((L : ℝ) / N)) / ((N : ℝ) + 1) ≤ (N.choose L : ℝ) := by
  have h1 := choose_mul_ge N L h hN
  rw [mul_assoc, pow_mul_pow_eq_exp N L h hN] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (N * binEntropy ((L : ℝ) / N))).le
  rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h2
  rw [div_le_iff₀ (by positivity)]
  calc exp (N * binEntropy ((L : ℝ) / N)) =
        1 / ((N : ℝ) + 1) * exp (N * binEntropy ((L : ℝ) / N)) * ((N : ℝ) + 1) := by
        rw [one_div, mul_comm _ (exp _), mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ (N.choose L : ℝ) * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_right h2 (by positivity)

theorem exp_neg_le_pow_mul_pow {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2) (N j : ℕ)
    (hj : (j : ℝ) ≤ c * N) (hjN : j ≤ N) :
    exp (-(N * binEntropy c)) ≤ c ^ j * (1 - c) ^ (N - j) := by
  have hq : 0 < 1 - c := by linarith
  rw [← exp_log (mul_pos (pow_pos hc0 j) (pow_pos hq (N - j))),
    log_mul (pow_pos hc0 j).ne' (pow_pos hq _).ne', log_pow, log_pow, Nat.cast_sub hjN,
    exp_le_exp]
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  have hl : log c ≤ log (1 - c) := log_le_log hc0 (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hl)]

theorem sum_choose_le_exp (N : ℕ) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2) :
    (∑ j ∈ range (⌊c * N⌋₊ + 1), (N.choose j : ℝ)) ≤ exp (N * binEntropy c) := by
  have hR : ⌊c * N⌋₊ ≤ N := Nat.floor_le_of_le (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hq : 0 ≤ 1 - c := by linarith
  have key : (∑ j ∈ range (⌊c * N⌋₊ + 1), (N.choose j : ℝ)) * exp (-(N * binEntropy c)) ≤ 1 := by
    rw [Finset.sum_mul]
    calc ∑ j ∈ range (⌊c * N⌋₊ + 1), (N.choose j : ℝ) * exp (-(N * binEntropy c)) ≤
          ∑ j ∈ range (⌊c * N⌋₊ + 1), (N.choose j : ℝ) * (c ^ j * (1 - c) ^ (N - j)) :=
        Finset.sum_le_sum fun j hj => by
          have hj' : j ≤ ⌊c * N⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          refine mul_le_mul_of_nonneg_left (exp_neg_le_pow_mul_pow hc0 hc N j ?_ (by omega))
            (Nat.cast_nonneg _)
          exact (Nat.cast_le.mpr hj').trans (Nat.floor_le (by positivity))
      _ ≤ ∑ j ∈ range (N + 1), (N.choose j : ℝ) * (c ^ j * (1 - c) ^ (N - j)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hc0.le _) (pow_nonneg hq _))
      _ = 1 := by
        have h1 := add_pow c (1 - c) N
        rw [show c + (1 - c) = 1 by ring, one_pow] at h1
        exact (Finset.sum_congr rfl fun j _ => by ring).trans h1.symm
  calc (∑ j ∈ range (⌊c * N⌋₊ + 1), (N.choose j : ℝ)) =
        (∑ j ∈ range (⌊c * N⌋₊ + 1), (N.choose j : ℝ)) * exp (-(N * binEntropy c)) *
          exp (N * binEntropy c) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ ≤ 1 * exp (N * binEntropy c) := mul_le_mul_of_nonneg_right key (exp_pos _).le
    _ = exp (N * binEntropy c) := one_mul _

theorem card_ball_le {N : ℕ} (I₀ : Finset (Fin N)) (r : ℕ) :
    ((univ : Finset (Finset (Fin N))).filter fun I => (symmDiff I I₀).card ≤ r).card ≤
      ∑ j ∈ range (r + 1), N.choose j := by
  refine (Finset.card_le_card_of_injOn (fun I => symmDiff I I₀)
    (t := (range (r + 1)).biUnion fun j => powersetCard j univ) ?_ ?_).trans ?_
  · intro I hI
    rw [Finset.mem_coe, Finset.mem_filter] at hI
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hI.2),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  · intro I _ I' _ h
    exact symmDiff_left_injective I₀ h
  · refine Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end B0061
