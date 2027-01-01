module

public import B0207.Metric.PathMetric
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace B0207

noncomputable section

open B0207 B0207.DiscreteHeisenberg

theorem discreteHeisenberg_mul_p (g h : DiscreteHeisenberg) : (g * h).p = g.p + h.p := rfl

theorem discreteHeisenberg_mul_q (g h : DiscreteHeisenberg) : (g * h).q = g.q + h.q := rfl

theorem discreteHeisenberg_mul_r (g h : DiscreteHeisenberg) :
    (g * h).r = g.r + h.r + g.p * h.q := rfl

theorem discreteHeisenberg_inv_p (g : DiscreteHeisenberg) : g⁻¹.p = -g.p := rfl

theorem discreteHeisenberg_inv_q (g : DiscreteHeisenberg) : g⁻¹.q = -g.q := rfl

theorem discreteHeisenberg_inv_r (g : DiscreteHeisenberg) : g⁻¹.r = -g.r + g.p * g.q := rfl

theorem discreteHeisenberg_one : (1 : DiscreteHeisenberg) = ⟨0, 0, 0⟩ := rfl

def generatorStep (i : Fin 4) : Fin 2 × ℝ :=
  ![(0, 1), (0, -1), (1, 1), (1, -1)] i

theorem ofDiscrete_generator (i : Fin 4) :
    ofDiscrete (generator i) = horizontalStep (generatorStep i).1 (generatorStep i).2 := by
  fin_cases i <;>
    simp [ofDiscrete, generator, generatorStep, horizontalStep, a, b, discreteHeisenberg_inv_p,
      discreteHeisenberg_inv_q, discreteHeisenberg_inv_r]

theorem ofDiscrete_word (w : List (Fin 4)) :
    ofDiscrete (w.map generator).prod = pathProduct (w.map generatorStep) := by
  induction w with
  | nil => simp [ofDiscrete_one]
  | cons i w ih => simp [ofDiscrete_mul, ih, ofDiscrete_generator]

theorem pathLength_word (w : List (Fin 4)) :
    pathLength (w.map generatorStep) = w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, pathLength_cons, ih, List.length_cons, Nat.cast_succ]
    fin_cases i <;> simp [generatorStep] <;> ring

theorem heisenbergDist_le_word_length {g h : DiscreteHeisenberg} (w : List (Fin 4))
    (hw : g * (w.map generator).prod = h) :
    heisenbergDist (ofDiscrete g) (ofDiscrete h) ≤ w.length := by
  rw [← pathLength_word]
  refine heisenbergNorm_le_pathLength _ ?_
  rw [← ofDiscrete_word, ← hw, ofDiscrete_mul, heisenbergInv_mul_cancel_left]

theorem generator_pow_zero (n : ℕ) : generator 0 ^ n = ⟨n, 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [discreteHeisenberg_mul_p, discreteHeisenberg_mul_q,
      discreteHeisenberg_mul_r, generator, a]

theorem generator_pow_one (n : ℕ) : generator 1 ^ n = ⟨-n, 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [discreteHeisenberg_mul_p, discreteHeisenberg_mul_q,
      discreteHeisenberg_mul_r, generator, a, discreteHeisenberg_inv_p, discreteHeisenberg_inv_q,
      discreteHeisenberg_inv_r]
    ring

theorem generator_pow_two (n : ℕ) : generator 2 ^ n = ⟨0, n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [discreteHeisenberg_mul_p, discreteHeisenberg_mul_q,
      discreteHeisenberg_mul_r, generator, b]

theorem generator_pow_three (n : ℕ) : generator 3 ^ n = ⟨0, -n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [discreteHeisenberg_mul_p, discreteHeisenberg_mul_q,
      discreteHeisenberg_mul_r, generator, b, discreteHeisenberg_inv_p, discreteHeisenberg_inv_q,
      discreteHeisenberg_inv_r]
    ring

def letterPower (i : Fin 4) (n : ℕ) : List (Fin 4) :=
  List.replicate n i

theorem prod_letterPower (i : Fin 4) (n : ℕ) :
    ((letterPower i n).map generator).prod = generator i ^ n := by
  simp [letterPower, List.map_replicate, List.prod_replicate]

def signedPower (i j : Fin 4) (n : ℤ) : List (Fin 4) :=
  if 0 ≤ n then letterPower i n.toNat else letterPower j (-n).toNat

theorem prod_signedPower_a (n : ℤ) :
    ((signedPower 0 1 n).map generator).prod = ⟨n, 0, 0⟩ := by
  unfold signedPower
  split_ifs with h
  · rw [prod_letterPower, generator_pow_zero]; simp [Int.toNat_of_nonneg h]
  · rw [prod_letterPower, generator_pow_one]; simp [Int.toNat_of_nonneg (by omega : 0 ≤ -n)]

theorem prod_signedPower_b (n : ℤ) :
    ((signedPower 2 3 n).map generator).prod = ⟨0, n, 0⟩ := by
  unfold signedPower
  split_ifs with h
  · rw [prod_letterPower, generator_pow_two]; simp [Int.toNat_of_nonneg h]
  · rw [prod_letterPower, generator_pow_three]; simp [Int.toNat_of_nonneg (by omega : 0 ≤ -n)]

theorem length_signedPower (i j : Fin 4) (n : ℤ) : (signedPower i j n).length = n.natAbs := by
  unfold signedPower letterPower
  split_ifs with h <;> simp <;> omega

def centralWordPositive (n : ℕ) : List (Fin 4) :=
  letterPower 0 (Nat.sqrt n) ++ letterPower 2 (Nat.sqrt n) ++ letterPower 1 (Nat.sqrt n) ++
    letterPower 3 (Nat.sqrt n) ++ letterPower 0 (n - Nat.sqrt n ^ 2) ++ [2] ++
    letterPower 1 (n - Nat.sqrt n ^ 2) ++ [3]

def centralWordNegative (n : ℕ) : List (Fin 4) :=
  letterPower 2 (Nat.sqrt n) ++ letterPower 0 (Nat.sqrt n) ++ letterPower 3 (Nat.sqrt n) ++
    letterPower 1 (Nat.sqrt n) ++ [2] ++ letterPower 0 (n - Nat.sqrt n ^ 2) ++ [3] ++
    letterPower 1 (n - Nat.sqrt n ^ 2)

theorem prod_centralWordPositive (n : ℕ) :
    ((centralWordPositive n).map generator).prod = ⟨0, 0, n⟩ := by
  have hn : ((n - Nat.sqrt n ^ 2 : ℕ) : ℤ) = n - (Nat.sqrt n : ℤ) ^ 2 := by
    have := Nat.sqrt_le' n
    push_cast [this]; ring
  simp only [centralWordPositive, List.map_append, List.prod_append, prod_letterPower,
    generator_pow_zero, generator_pow_one, generator_pow_two, generator_pow_three,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ext <;> simp [discreteHeisenberg_mul_p, discreteHeisenberg_mul_q, discreteHeisenberg_mul_r,
    generator, b, hn, discreteHeisenberg_inv_p, discreteHeisenberg_inv_q,
    discreteHeisenberg_inv_r]
  ring

theorem prod_centralWordNegative (n : ℕ) :
    ((centralWordNegative n).map generator).prod = ⟨0, 0, -n⟩ := by
  have hn : ((n - Nat.sqrt n ^ 2 : ℕ) : ℤ) = n - (Nat.sqrt n : ℤ) ^ 2 := by
    have := Nat.sqrt_le' n
    push_cast [this]; ring
  simp only [centralWordNegative, List.map_append, List.prod_append, prod_letterPower,
    generator_pow_zero, generator_pow_one, generator_pow_two, generator_pow_three,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ext <;> simp [discreteHeisenberg_mul_p, discreteHeisenberg_mul_q, discreteHeisenberg_mul_r,
    generator, b, hn, discreteHeisenberg_inv_p, discreteHeisenberg_inv_q,
    discreteHeisenberg_inv_r]
  ring

theorem length_centralWordPositive (n : ℕ) :
    (centralWordPositive n).length = 4 * Nat.sqrt n + 2 * (n - Nat.sqrt n ^ 2) + 2 := by
  simp [centralWordPositive, letterPower]; ring

theorem length_centralWordNegative (n : ℕ) :
    (centralWordNegative n).length = 4 * Nat.sqrt n + 2 * (n - Nat.sqrt n ^ 2) + 2 := by
  simp [centralWordNegative, letterPower]; ring

def centralWord (n : ℤ) : List (Fin 4) :=
  if n = 0 then [] else if 0 < n then centralWordPositive n.toNat
    else centralWordNegative (-n).toNat

theorem prod_centralWord (n : ℤ) : ((centralWord n).map generator).prod = ⟨0, 0, n⟩ := by
  unfold centralWord
  split_ifs with h0 h1
  · subst h0; rfl
  · rw [prod_centralWordPositive, Int.toNat_of_nonneg h1.le]
  · rw [prod_centralWordNegative, Int.toNat_of_nonneg (by omega : 0 ≤ -n)]; simp

theorem central_length_le (n : ℕ) (hn : 1 ≤ n) :
    ((4 * Nat.sqrt n + 2 * (n - Nat.sqrt n ^ 2) + 2 : ℕ) : ℝ) ≤ 10 * Real.sqrt n := by
  have h1 := Nat.sqrt_le' n
  have h2 := Nat.lt_succ_sqrt' n
  have hm : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa using hn)
  have hr : n - Nat.sqrt n ^ 2 ≤ 2 * Nat.sqrt n := by
    have : n < (Nat.sqrt n + 1) ^ 2 := h2
    have : (Nat.sqrt n + 1) ^ 2 = Nat.sqrt n ^ 2 + 2 * Nat.sqrt n + 1 := by ring
    omega
  have hle : 4 * Nat.sqrt n + 2 * (n - Nat.sqrt n ^ 2) + 2 ≤ 10 * Nat.sqrt n := by omega
  have hs : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast h1
  calc ((4 * Nat.sqrt n + 2 * (n - Nat.sqrt n ^ 2) + 2 : ℕ) : ℝ) ≤ ((10 * Nat.sqrt n : ℕ) : ℝ) :=
        by exact_mod_cast hle
    _ = 10 * (Nat.sqrt n : ℝ) := by push_cast; ring
    _ ≤ 10 * Real.sqrt n := by linarith

theorem length_centralWord_le (n : ℤ) :
    ((centralWord n).length : ℝ) ≤ 10 * Real.sqrt |(n : ℝ)| := by
  unfold centralWord
  split_ifs with h0 h1
  · simp
  · rw [length_centralWordPositive]
    have := central_length_le n.toNat (by omega)
    have e : ((n.toNat : ℕ) : ℝ) = |(n : ℝ)| := by
      rw [abs_of_pos (by exact_mod_cast h1)]; exact_mod_cast Int.toNat_of_nonneg h1.le
    rwa [e] at this
  · rw [length_centralWordNegative]
    have := central_length_le (-n).toNat (by omega)
    have e : (((-n).toNat : ℕ) : ℝ) = |(n : ℝ)| := by
      rw [abs_of_neg (by exact_mod_cast (by omega : n < 0))]
      have : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rwa [e] at this

def discreteWord (k : DiscreteHeisenberg) : List (Fin 4) :=
  signedPower 2 3 k.q ++ signedPower 0 1 k.p ++ centralWord k.r

theorem prod_discreteWord (k : DiscreteHeisenberg) : ((discreteWord k).map generator).prod = k := by
  simp only [discreteWord, List.map_append, List.prod_append, prod_signedPower_a,
    prod_signedPower_b, prod_centralWord]
  ext <;> simp [discreteHeisenberg_mul_p, discreteHeisenberg_mul_q, discreteHeisenberg_mul_r]

theorem length_discreteWord_le (k : DiscreteHeisenberg) :
    ((discreteWord k).length : ℝ) ≤ 12 * homogeneousNorm (ofDiscrete k) := by
  have hl : ((discreteWord k).length : ℝ) =
      |(k.q : ℝ)| + |(k.p : ℝ)| + ((centralWord k.r).length : ℝ) := by
    simp only [discreteWord, List.length_append, length_signedPower, Nat.cast_add,
      Nat.cast_natAbs, Int.cast_abs]
  have hc := length_centralWord_le k.r
  have h1 : |(k.p : ℝ)| ≤ homogeneousNorm (ofDiscrete k) :=
    le_max_of_le_left (le_max_left _ _)
  have h2 : |(k.q : ℝ)| ≤ homogeneousNorm (ofDiscrete k) :=
    le_max_of_le_left (le_max_right _ _)
  have h3 : Real.sqrt |(k.r : ℝ)| ≤ homogeneousNorm (ofDiscrete k) := le_max_right _ _
  rw [hl]
  linarith

theorem wordDist_set_nonempty (g h : DiscreteHeisenberg) :
    {n | ∃ w : List (Fin 4), w.length = n ∧ g * (w.map generator).prod = h}.Nonempty :=
  ⟨_, discreteWord (g⁻¹ * h), rfl, by rw [prod_discreteWord, mul_inv_cancel_left]⟩

theorem heisenbergDist_le_wordDist (g h : DiscreteHeisenberg) :
    heisenbergDist (ofDiscrete g) (ofDiscrete h) ≤ wordDist g h := by
  obtain ⟨w, hw, hgh⟩ := Nat.sInf_mem (wordDist_set_nonempty g h)
  have := heisenbergDist_le_word_length w hgh
  rw [hw] at this
  exact this

theorem wordDist_le_heisenbergDist (g h : DiscreteHeisenberg) :
    (wordDist g h : ℝ) ≤ 12 * heisenbergDist (ofDiscrete g) (ofDiscrete h) := by
  have h1 : wordDist g h ≤ (discreteWord (g⁻¹ * h)).length :=
    Nat.sInf_le ⟨_, rfl, by rw [prod_discreteWord, mul_inv_cancel_left]⟩
  have h2 := length_discreteWord_le (g⁻¹ * h)
  have h3 : homogeneousNorm (ofDiscrete (g⁻¹ * h)) ≤
      heisenbergDist (ofDiscrete g) (ofDiscrete h) := by
    rw [ofDiscrete_mul, ofDiscrete_inv]
    exact homogeneousNorm_le_heisenbergDist _ _
  calc (wordDist g h : ℝ) ≤ (discreteWord (g⁻¹ * h)).length := by exact_mod_cast h1
    _ ≤ 12 * homogeneousNorm (ofDiscrete (g⁻¹ * h)) := h2
    _ ≤ 12 * heisenbergDist (ofDiscrete g) (ofDiscrete h) := by linarith

theorem one_le_homogeneousNorm_ofDiscrete {k : DiscreteHeisenberg} (hk : k ≠ 1) :
    1 ≤ homogeneousNorm (ofDiscrete k) := by
  by_cases hp : k.p = 0
  · by_cases hq : k.q = 0
    · have hr : k.r ≠ 0 := by
        intro hr; apply hk; ext <;> simp [hp, hq, hr, discreteHeisenberg_one]
      refine le_max_of_le_right ?_
      simp only [ofDiscrete]
      rw [Real.le_sqrt zero_le_one (abs_nonneg _), one_pow]
      have : (1 : ℤ) ≤ |k.r| := Int.one_le_abs hr
      exact_mod_cast this
    · refine le_max_of_le_left (le_max_of_le_right ?_)
      simp only [ofDiscrete]
      have : (1 : ℤ) ≤ |k.q| := Int.one_le_abs hq
      exact_mod_cast this
  · refine le_max_of_le_left (le_max_of_le_left ?_)
    simp only [ofDiscrete]
    have : (1 : ℤ) ≤ |k.p| := Int.one_le_abs hp
    exact_mod_cast this

theorem one_le_heisenbergDist_ofDiscrete {g h : DiscreteHeisenberg} (hgh : g ≠ h) :
    1 ≤ heisenbergDist (ofDiscrete g) (ofDiscrete h) := by
  have hk : g⁻¹ * h ≠ 1 := by
    intro hk; apply hgh; rw [inv_mul_eq_one] at hk; exact hk
  have := one_le_homogeneousNorm_ofDiscrete hk
  rw [ofDiscrete_mul, ofDiscrete_inv] at this
  exact this.trans (homogeneousNorm_le_heisenbergDist _ _)

end

end B0207
