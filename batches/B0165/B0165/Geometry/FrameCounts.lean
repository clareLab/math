module

public import B0165.Geometry.AffineInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

namespace B0165

open Finset Real Classical Filter Topology

noncomputable section

variable {k : ℕ}

def independentCount (k : ℕ) : ℝ := ∏ i : Fin k, ((2 : ℝ) ^ (k + k) - 2 ^ (i : ℕ))

def generalLinearCount (k : ℕ) : ℝ := ∏ i : Fin (k + k), ((2 : ℝ) ^ (k + k) - 2 ^ (i : ℕ))

def binaryPartialProduct (k : ℕ) : ℝ := ∏ i ∈ range k, (1 - (1 / 2 : ℝ) ^ (i + 1))

def binaryProduct : ℝ := ∏' i : ℕ, (1 - (1 / 2 : ℝ) ^ (i + 1))

theorem two_pow_sub_pos {n i : ℕ} (h : i < n) : (0 : ℝ) < 2 ^ n - 2 ^ i := by
  have : (2 : ℝ) ^ i < 2 ^ n := pow_lt_pow_right₀ (by norm_num) h
  linarith

theorem independentCount_pos : 0 < independentCount k :=
  prod_pos fun i _ => two_pow_sub_pos (by omega)

theorem natCard_independent :
    (Nat.card {s : Fin k → AffineSpace k // LinearIndependent (ZMod 2) s} : ℝ) =
      independentCount k := by
  have hn : Module.finrank (ZMod 2) (AffineSpace k) = k + k := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [card_linearIndependent (K := ZMod 2) (V := AffineSpace k) (by rw [hn]; omega), hn,
    ZMod.card, Nat.cast_prod, independentCount]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
  push_cast
  rfl

theorem card_affineLinear_eq :
    (Fintype.card (AffineLinear k) : ℝ) = generalLinearCount k := by
  rw [← Fintype.card_congr (linearEquivGL k), ← Nat.card_eq_fintype_card, Matrix.card_GL_field,
    ZMod.card, Nat.cast_prod, generalLinearCount]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by omega))]
  push_cast
  rfl

theorem mutualInfo_flats_bound :
    mutualInfo (sampleWeight k) (sampleFlat id) (sampleFlat negateCoins) ≤
      2 * log (independentCount k) - log (generalLinearCount k) := by
  have h1 := mutualInfo_flats_le (k := k)
  have h2 := entropy_frame_le (k := k) id (Or.inl rfl)
  have h3 := entropy_frame_le (k := k) negateCoins (Or.inr rfl)
  have h4 := entropy_frames_ge (k := k)
  rw [natCard_independent] at h2 h3
  rw [card_affineLinear_eq] at h4
  have h5 : mutualInfo (sampleWeight k) (sampleFrame id) (sampleFrame negateCoins) ≤
      2 * log (independentCount k) - log (generalLinearCount k) := by
    unfold mutualInfo
    linarith
  exact h1.trans h5

theorem term_bound {i : ℕ} (hi : i < k) :
    ((2 : ℝ) ^ (k + k) - 2 ^ i) * (1 - (1 / 2 : ℝ) ^ (k - i)) ≤ 2 ^ (k + k) - 2 ^ (k + i) := by
  set a : ℝ := 2 ^ i with ha
  set b : ℝ := 2 ^ (k - i) with hb
  have hk : (2 : ℝ) ^ k = a * b := by rw [ha, hb, ← pow_add]; congr 1; omega
  have hb1 : 1 ≤ b := one_le_pow₀ (by norm_num)
  have ha0 : 0 < a := by positivity
  have e1 : (2 : ℝ) ^ (k + k) = a ^ 2 * b ^ 2 := by rw [pow_add, hk]; ring
  have e2 : (2 : ℝ) ^ (k + i) = a ^ 2 * b := by rw [pow_add, hk, ha]; ring
  have e3 : (1 / 2 : ℝ) ^ (k - i) = 1 / b := by rw [hb, one_div_pow]
  rw [e1, e2, e3]
  have hb0 : 0 < b := by linarith
  have : a / b ≤ a := div_le_self ha0.le hb1
  have e4 : (a ^ 2 * b ^ 2 - a) * (1 - 1 / b) = a ^ 2 * b ^ 2 - a ^ 2 * b - a + a / b := by
    field_simp
    ring
  rw [e4]
  linarith

theorem binaryPartialProduct_eq :
    binaryPartialProduct k = ∏ i : Fin k, (1 - (1 / 2 : ℝ) ^ (k - (i : ℕ))) := by
  rw [binaryPartialProduct, ← prod_range_reflect,
    ← Fin.prod_univ_eq_prod_range (fun j => 1 - (1 / 2 : ℝ) ^ (k - 1 - j + 1)) k]
  refine prod_congr rfl fun i _ => ?_
  have := i.2
  congr 2
  omega

theorem binaryPartialProduct_pos : 0 < binaryPartialProduct k := by
  unfold binaryPartialProduct
  refine prod_pos fun i _ => ?_
  have : (1 / 2 : ℝ) ^ (i + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

theorem log_frame_ratio_le :
    2 * log (independentCount k) - log (generalLinearCount k) ≤
      -log (binaryPartialProduct k) := by
  have hsplit : generalLinearCount k = independentCount k *
      ∏ i : Fin k, ((2 : ℝ) ^ (k + k) - 2 ^ (k + (i : ℕ))) := by
    rw [generalLinearCount, Fin.prod_univ_add, independentCount]
    rfl
  have hM : 0 < ∏ i : Fin k, ((2 : ℝ) ^ (k + k) - 2 ^ (k + (i : ℕ))) :=
    prod_pos fun i _ => two_pow_sub_pos (by omega)
  have hle : independentCount k * binaryPartialProduct k ≤
      ∏ i : Fin k, ((2 : ℝ) ^ (k + k) - 2 ^ (k + (i : ℕ))) := by
    rw [binaryPartialProduct_eq, independentCount, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (two_pow_sub_pos (by omega)).le ?_)
      fun i _ => term_bound i.2
    have : (1 / 2 : ℝ) ^ (k - (i : ℕ)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hN := independentCount_pos (k := k)
  have hP := binaryPartialProduct_pos (k := k)
  have h1 := log_le_log (mul_pos hN hP) hle
  rw [log_mul hN.ne' hP.ne'] at h1
  rw [hsplit, log_mul hN.ne' hM.ne']
  linarith

theorem frame_term {i : ℕ} (hi : i < k) :
    ((2 : ℝ) ^ (k + k) - 2 ^ i) * ((1 - (1 / 2 : ℝ) ^ (k - i)) / (1 - (1 / 2) ^ (k + k - i))) =
      2 ^ (k + k) - 2 ^ (k + i) := by
  set a : ℝ := 2 ^ i with ha
  set b : ℝ := 2 ^ (k - i) with hb
  have hk : (2 : ℝ) ^ k = a * b := by rw [ha, hb, ← pow_add]; congr 1; omega
  have hb2 : 2 ≤ b := by
    rw [hb]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - i) := pow_le_pow_right₀ (by norm_num) (by omega)
  have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num)
  have e1 : (2 : ℝ) ^ (k + k) = a ^ 2 * b ^ 2 := by rw [pow_add, hk]; ring
  have e2 : (2 : ℝ) ^ (k + i) = a ^ 2 * b := by rw [pow_add, hk, ha]; ring
  have e3 : (1 / 2 : ℝ) ^ (k - i) = 1 / b := by rw [hb, one_div_pow]
  have e4 : (1 / 2 : ℝ) ^ (k + k - i) = 1 / (a * b ^ 2) := by
    rw [one_div_pow, show k + k - i = i + (k - i) + (k - i) by omega, pow_add, pow_add, ← ha,
      ← hb]
    ring
  rw [e1, e2, e3, e4]
  have ha0 : a ≠ 0 := (show (0 : ℝ) < a by linarith).ne'
  have hb0 : b ≠ 0 := (show (0 : ℝ) < b by linarith).ne'
  have hab : a * b ^ 2 - 1 ≠ 0 := by nlinarith
  have hab' : 1 - 1 / (a * b ^ 2) = (a * b ^ 2 - 1) / (a * b ^ 2) := by field_simp
  rw [hab']
  field_simp

theorem independentCount_mul_frameRatio :
    independentCount k *
        ∏ i ∈ range k, (1 - (1 / 2 : ℝ) ^ (i + 1)) / (1 - (1 / 2) ^ (k + i + 1)) =
      ∏ i : Fin k, ((2 : ℝ) ^ (k + k) - 2 ^ (k + (i : ℕ))) := by
  rw [← prod_range_reflect,
    ← Fin.prod_univ_eq_prod_range
      (fun j => (1 - (1 / 2 : ℝ) ^ (k - 1 - j + 1)) / (1 - (1 / 2) ^ (k + (k - 1 - j) + 1))) k,
    independentCount, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hi := i.2
  rw [show k - 1 - (i : ℕ) + 1 = k - i by omega,
    show k + (k - 1 - (i : ℕ)) + 1 = k + k - i by omega]
  exact frame_term hi

theorem log_frame_ratio_eq :
    2 * log (independentCount k) - log (generalLinearCount k) =
      -log (∏ i ∈ range k, (1 - (1 / 2 : ℝ) ^ (i + 1)) / (1 - (1 / 2) ^ (k + i + 1))) := by
  have hsplit : generalLinearCount k = independentCount k *
      ∏ i : Fin k, ((2 : ℝ) ^ (k + k) - 2 ^ (k + (i : ℕ))) := by
    rw [generalLinearCount, Fin.prod_univ_add, independentCount]
    rfl
  have hN := independentCount_pos (k := k)
  have hM : 0 < ∏ i : Fin k, ((2 : ℝ) ^ (k + k) - 2 ^ (k + (i : ℕ))) :=
    prod_pos fun i _ => two_pow_sub_pos (by omega)
  have hP : 0 < ∏ i ∈ range k, (1 - (1 / 2 : ℝ) ^ (i + 1)) / (1 - (1 / 2) ^ (k + i + 1)) := by
    refine prod_pos fun i _ => div_pos ?_ ?_
    · have : (1 / 2 : ℝ) ^ (i + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
    · have : (1 / 2 : ℝ) ^ (k + i + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
  rw [hsplit, log_mul hN.ne' hM.ne', ← independentCount_mul_frameRatio, log_mul hN.ne' hP.ne']
  ring

theorem multipliable_binary : Multipliable fun i : ℕ => 1 - (1 / 2 : ℝ) ^ (i + 1) := by
  apply multipliable_one_sub_of_summable
  have : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) :=
    (summable_geometric_two.mul_right (1 / 2)).congr fun i => by rw [pow_succ]
  simpa only [Real.norm_eq_abs] using this.abs

theorem tendsto_binaryPartialProduct :
    Tendsto binaryPartialProduct atTop (𝓝 binaryProduct) :=
  multipliable_binary.hasProd.tendsto_prod_nat

theorem binaryPartialProduct_antitone : Antitone (binaryPartialProduct) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [binaryPartialProduct, binaryPartialProduct, prod_range_succ]
  have h0 : 0 ≤ ∏ i ∈ range n, (1 - (1 / 2 : ℝ) ^ (i + 1)) := binaryPartialProduct_pos.le
  have h1 : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
  nlinarith

theorem binaryProduct_le (k : ℕ) : binaryProduct ≤ binaryPartialProduct k :=
  binaryPartialProduct_antitone.le_of_tendsto tendsto_binaryPartialProduct k

theorem binaryPartialProduct_ge (k : ℕ) (hk : 1 ≤ k) :
    1 / 4 + (1 / 2 : ℝ) ^ (k + 1) ≤ binaryPartialProduct k := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      norm_num [binaryPartialProduct]
    · have ih' := ih h
      rw [binaryPartialProduct, prod_range_succ, ← binaryPartialProduct]
      set u : ℝ := (1 / 2) ^ (n + 1) with hu
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 / 4 := by
        rw [hu]
        calc (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 4 := by norm_num
      have e : (1 / 2 : ℝ) ^ (n + 1 + 1) = u / 2 := by rw [hu, pow_succ]; ring
      rw [e]
      have : 0 ≤ 1 - u := by linarith
      nlinarith [mul_le_mul_of_nonneg_right ih' this]

theorem binaryProduct_ge : 1 / 4 ≤ binaryProduct := by
  refine ge_of_tendsto tendsto_binaryPartialProduct ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have := binaryPartialProduct_ge k hk
  have : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
  linarith

theorem binaryProduct_pos : 0 < binaryProduct := by
  have := binaryProduct_ge
  linarith

end

end B0165
