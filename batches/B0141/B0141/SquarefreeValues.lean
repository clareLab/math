module

public import B0141.WeightedSum
public import B0141.LargeSquares
public import B0141.LogarithmicWeights
public import B0141.Statements.Main
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Filter
open scoped Classical Topology
noncomputable section

def squareMultiples (c N p : ℕ) : Finset ℕ := (range N).filter fun i => p ^ 2 ∣ value c N i

def largeSquareDivisorOffsets (c N Y : ℕ) : Finset ℕ :=
  (range N).filter fun i => ∃ p : ℕ, Y ≤ p ∧ p ^ 2 ∣ value c N i

theorem card_squareMultiples_le (c : ℕ) (hc : c = 1 ∨ c = 3) {N p : ℕ} (hp : p.Prime) :
    ((squareMultiples c N p).card : ℝ) ≤ 4 * (2 * N / p ^ 2 + 1) := by
  have h := powers_sum_le (N := N) (X := 2 * N) hc le_rfl hp (by norm_num : 0 < 2)
  unfold squareMultiples
  rw [card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  push_cast at h
  exact h

theorem card_largeSquareDivisorOffsets_le (c N Y : ℕ) (hc : c = 1 ∨ c = 3) (hY : 1 ≤ Y) :
    (largeSquareDivisorOffsets c N Y).card ≤ 4 * N ^ 2 / Y ^ 2 := by
  refine le_trans ?_ (card_large_square_le c N Y hc hY)
  refine card_le_card_of_injOn (fun i => N + i) ?_ (fun _ _ _ _ => Nat.add_left_cancel)
  intro i hi
  have hi' : i ∈ largeSquareDivisorOffsets c N Y := hi
  unfold largeSquareDivisorOffsets at hi'
  obtain ⟨hr, h⟩ := mem_filter.mp hi'
  have := mem_range.mp hr
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right N i, by show N + i < 2 * N; omega⟩, h⟩

theorem sum_inv_sq_primes_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ p ∈ (Ico a b).filter Nat.Prime, (1:ℝ) / (p:ℝ) ^ 2 ≤ 2 / a := by
  have e : Ioo (a - 1) b = Ico a b := by
    ext x
    simp only [mem_Ioo, mem_Ico]
    omega
  have c : ((a - 1 : ℕ) : ℝ) + 1 = a := by
    rw [Nat.cast_sub ha]
    push_cast
    ring
  calc ∑ p ∈ (Ico a b).filter Nat.Prime, (1:ℝ) / (p:ℝ) ^ 2
      ≤ ∑ p ∈ Ico a b, (1:ℝ) / (p:ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ∑ p ∈ Ioo (a - 1) b, ((p:ℝ) ^ 2)⁻¹ := by
        rw [e]
        simp only [one_div]
    _ ≤ 2 / (((a - 1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
    _ = 2 / a := by rw [c]

theorem card_mul_le_of_nonneg (s : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (s.card : ℝ) * t ≤ ((s.filter fun i => f i < t).card : ℝ) * t + ∑ i ∈ s, f i := by
  have hc := card_filter_add_card_filter_not (s := s) (fun i => f i < t)
  have hc' : ((s.filter fun i => f i < t).card : ℝ) +
      ((s.filter fun i => ¬f i < t).card : ℝ) = s.card := by exact_mod_cast hc
  have h1 : ((s.filter fun i => ¬f i < t).card : ℝ) * t ≤
      ∑ i ∈ s.filter (fun i => ¬f i < t), f i := by
    have := card_nsmul_le_sum (s.filter fun i => ¬f i < t) f t
      (fun i hi => not_lt.mp (mem_filter.mp hi).2)
    rwa [nsmul_eq_mul] at this
  have h2 : ∑ i ∈ s.filter (fun i => ¬f i < t), f i ≤ ∑ i ∈ s, f i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hf i hi
  rw [← hc', add_mul]
  linarith

theorem card_le_of_subset_union {X G A B C D : Finset ℕ} (h : X ⊆ G ∪ (A ∪ B ∪ C ∪ D)) :
    (X.card : ℝ) ≤ G.card + A.card + B.card + C.card + D.card := by
  have h1 := card_le_card h
  have h2 := card_union_le G (A ∪ B ∪ C ∪ D)
  have h3 := card_union_le (A ∪ B ∪ C) D
  have h4 := card_union_le (A ∪ B) C
  have h5 := card_union_le A B
  have : X.card ≤ G.card + A.card + B.card + C.card + D.card := by omega
  exact_mod_cast this

theorem factorWeight_nonneg {N : ℕ} (hz : 1 < siftingLimit N) (i : ℕ) :
    0 ≤ factorWeight N i := by
  unfold factorWeight
  refine sum_nonneg fun p hp => ?_
  obtain ⟨hpI, pr, -⟩ := mem_filter.mp hp
  have hlt : (p : ℝ) < siftingLimit N ^ ((48:ℝ) / 5) := Nat.lt_ceil.mp (mem_Ico.mp hpI).2
  have l := Real.log_lt_log (by exact_mod_cast pr.pos) hlt
  rw [Real.log_rpow (by linarith)] at l
  unfold logWeight
  linarith

theorem sum_logWeight_le {N i m : ℕ} (hz : 1 < siftingLimit N)
    (hm : m ∣ value 1 N i * value 3 N i)
    (low : ∀ p, p.Prime → p ∣ value 1 N i * value 3 N i → siftingBound N ≤ p) :
    ∑ p ∈ m.primeFactors, (if Real.log p < 48 / 5 * Real.log (siftingLimit N)
      then 48 / 5 * Real.log (siftingLimit N) - Real.log p else 0) ≤ factorWeight N i := by
  have key : ∀ p : ℕ, 0 < p → (Real.log p < 48 / 5 * Real.log (siftingLimit N) ↔
      p < ⌈siftingLimit N ^ ((48:ℝ) / 5)⌉₊) := by
    intro p hp
    have p0 : (0:ℝ) < p := by exact_mod_cast hp
    rw [Nat.lt_ceil, ← Real.log_rpow (x := siftingLimit N) (by linarith),
      Real.log_lt_log_iff p0 (Real.rpow_pos_of_pos (by linarith) _)]
  rw [← sum_filter]
  unfold factorWeight logWeight
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
  · obtain ⟨hpf, hlt⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors hpf
    have pd : p ∣ value 1 N i * value 3 N i := (Nat.dvd_of_mem_primeFactors hpf).trans hm
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨low p pr pd, (key p pr.pos).mp hlt⟩, pr, pd⟩
  · obtain ⟨hpI, pr, -⟩ := mem_filter.mp hp
    have := (key p pr.pos).mpr (mem_Ico.mp hpI).2
    linarith

theorem cardFactors_mul_le_weight {N i m : ℕ} (hz : 1 < siftingLimit N) (hm0 : 0 < m)
    (hsq : Squarefree m) (hm : m ∣ value 1 N i * value 3 N i)
    (low : ∀ p, p.Prime → p ∣ value 1 N i * value 3 N i → siftingBound N ≤ p) :
    (ArithmeticFunction.cardFactors m : ℝ) * (48 / 5 * Real.log (siftingLimit N)) ≤
      Real.log m + factorWeight N i := by
  have h := cardFactors_mul_le hm0 (48 / 5 * Real.log (siftingLimit N)) fun p hp _ => by
    have h1 := hsq.natFactorization_le_one p
    have h2 : m.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hp
    omega
  linarith [sum_logWeight_le hz hm low]

theorem log_value_le {N i c : ℕ} (hc : c ≤ 3) (hi : i < N) :
    Real.log (value c N i) ≤ Real.log 4 + 2 * Real.log N := by
  have b := (value_bounds hc (le_refl (2 * N)) hi).2
  have v0 : 0 < value c N i := (pow_pos (by omega : 0 < N) 2).trans_le
    (value_bounds hc (le_refl (2 * N)) hi).1
  have N0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have br : (value c N i : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
    have h : ((value c N i : ℕ) : ℝ) ≤ (((2 * N) ^ 2 : ℕ) : ℝ) := by exact_mod_cast b
    have e : (((2 * N) ^ 2 : ℕ) : ℝ) = 4 * (N : ℝ) ^ 2 := by push_cast; ring
    linarith
  calc Real.log (value c N i) ≤ Real.log (4 * (N : ℝ) ^ 2) :=
        Real.log_le_log (by exact_mod_cast v0) br
    _ = Real.log 4 + 2 * Real.log N := by
        rw [Real.log_mul (by norm_num) (pow_pos N0 2).ne', Real.log_pow]
        push_cast
        ring

theorem fewFactors_of_sieve_conditions {N i : ℕ} (S : Finset ℕ) (hi : i < N)
    (hz : 3 ≤ siftingLimit N)
    (hL : 7000 ≤ Real.log N)
    (low : ∀ p, p.Prime → p < siftingBound N → ¬p ∣ value 1 N i * value 3 N i)
    (sq : ∀ p, p.Prime → siftingBound N ≤ p → ¬p ^ 2 ∣ value 1 N i ∧ ¬p ^ 2 ∣ value 3 N i)
    (fw : factorWeight N i < 3279 / 100 * Real.log (siftingLimit N))
    (hS : ∀ p ∈ S, ¬p ∣ value 1 N i * value 3 N i) :
    Statements.SquarefreeWithFewFactors S (N + i) := by
  have N0 : 0 < N := by omega
  have n3 : 3 ≤ siftingBound N := by
    have : (3:ℝ) ≤ siftingBound N := hz.trans (Nat.le_ceil _)
    exact_mod_cast this
  have low' : ∀ p, p.Prime → p ∣ value 1 N i * value 3 N i → siftingBound N ≤ p :=
    fun p pr d => by
      by_contra h
      exact low p pr (by omega) d
  have v1 : 0 < value 1 N i := by unfold value; positivity
  have v3 : 0 < value 3 N i := by unfold value; positivity
  have v1r : (0:ℝ) < value 1 N i := by exact_mod_cast v1
  have v3r : (0:ℝ) < value 3 N i := by exact_mod_cast v3
  have sqf : Squarefree (value 1 N i * value 3 N i) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p pp hpp
    have pr : p.Prime := pp
    have h2 : p ^ 2 ∣ value 1 N i * value 3 N i := by rw [pow_two]; exact hpp
    have pd : p ∣ value 1 N i * value 3 N i := (dvd_pow_self p two_ne_zero).trans h2
    have pn := low' p pr pd
    have p2 : 2 < p := by omega
    obtain ⟨s1, s3⟩ := sq p pr pn
    rcases pr.dvd_mul.mp pd with h1 | h3
    · have c : Nat.Coprime (p ^ 2) (value 3 N i) :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd pr).mpr
          fun h3 => prime_dvd_both (x := N + i) pr p2 h1 h3)
      exact s1 (c.dvd_of_dvd_mul_right h2)
    · have c : Nat.Coprime (p ^ 2) (value 1 N i) :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd pr).mpr
          fun h1 => prime_dvd_both (x := N + i) pr p2 h1 h3)
      exact s3 (c.dvd_of_dvd_mul_left h2)
  have hz1 : 1 < siftingLimit N := by linarith
  have c1 := cardFactors_mul_le_weight hz1 v1 sqf.of_mul_left (dvd_mul_right _ _) low'
  have c3 := cardFactors_mul_le_weight hz1 v3 sqf.of_mul_right (dvd_mul_left _ _) low'
  have c13 := cardFactors_mul_le_weight hz1 (Nat.mul_pos v1 v3) sqf dvd_rfl low'
  rw [ArithmeticFunction.cardFactors_mul v1.ne' v3.ne', Nat.cast_add, Nat.cast_mul,
    Real.log_mul v1r.ne' v3r.ne'] at c13
  have l1 := log_value_le (c := 1) (by norm_num) hi
  have l3 := log_value_le (c := 3) (by norm_num) hi
  have l4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have lz : Real.log (siftingLimit N) = Real.log N / 11 := log_siftingLimit N0
  have ℓ0 : 600 ≤ Real.log (siftingLimit N) := by rw [lz]; linarith
  have w0 : (0:ℝ) ≤ 48 / 5 * Real.log (siftingLimit N) := by linarith
  refine ⟨sqf, ?_, ?_, ?_, hS⟩
  · show ArithmeticFunction.cardFactors (value 1 N i) ≤ 5
    by_contra h
    have h6 : (6:ℝ) ≤ ArithmeticFunction.cardFactors (value 1 N i) := by
      exact_mod_cast (by omega : 6 ≤ ArithmeticFunction.cardFactors (value 1 N i))
    have := mul_le_mul_of_nonneg_right h6 w0
    linarith
  · show ArithmeticFunction.cardFactors (value 3 N i) ≤ 5
    by_contra h
    have h6 : (6:ℝ) ≤ ArithmeticFunction.cardFactors (value 3 N i) := by
      exact_mod_cast (by omega : 6 ≤ ArithmeticFunction.cardFactors (value 3 N i))
    have := mul_le_mul_of_nonneg_right h6 w0
    linarith
  · show ArithmeticFunction.cardFactors (value 1 N i) +
      ArithmeticFunction.cardFactors (value 3 N i) ≤ 7
    by_contra h
    have h8 : (8:ℝ) ≤ (ArithmeticFunction.cardFactors (value 1 N i) : ℝ) +
        ArithmeticFunction.cardFactors (value 3 N i) := by
      exact_mod_cast (by omega : 8 ≤ ArithmeticFunction.cardFactors (value 1 N i) +
        ArithmeticFunction.cardFactors (value 3 N i))
    have := mul_le_mul_of_nonneg_right h8 w0
    linarith

theorem deficit_two_hundred_lt : deficit 200 < 1 / 2 := by
  have h : deficitBound 200 < 5 * 10 ^ 17 := by decide +kernel
  have h' : (deficitBound 200 : ℝ) < 5 * 10 ^ 17 := by exact_mod_cast h
  unfold deficit
  rw [div_lt_iff₀ (by norm_num)]
  linarith

theorem gridPoint_two_hundred_le : gridPoint 200 ≤ 2 := by
  unfold gridPoint gridScaled
  rw [ite_eq_left (by norm_num)]
  norm_num

theorem card_siftedMultiples_le_of_prime_in_range : ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, p.Prime →
    siftingLimit N < p → (p : ℝ) < siftingLimit N ^ (6:ℝ) →
    ((siftedMultiples N p (sieveSet localDensity (siftingBound N))).card : ℝ) ≤
      9 * (N * sieveProduct (sieveSet localDensity (siftingBound N)) localDensity) * (1 / p) +
        4 * (sieveLevel N p * (1 + Real.log (sieveLevel N p)) ^ 4) ^ 2 := by
  filter_upwards [eventually_level_ratio_limit (b := 6) (v := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    tendsto_siftingLimit.eventually (eventually_massDeficit_lt_deficit (by norm_num : 200 ≤ 720)
      gridPoint_two_hundred_le (by norm_num : (0:ℝ) < 1 / 100)),
    eventually_sifting_bounds] with N hlev hdz hb p pr pz pz6
  obtain ⟨-, -, hz, -, -, -, -⟩ := hb
  obtain ⟨xi, hv⟩ := hlev p pr.one_lt.le pz6
  have pn : siftingBound N ≤ p := Nat.ceil_le.mpr pz.le
  have pP : p ∉ sieveSet localDensity (siftingBound N) := fun h => by
    have := (mem_sieveSet.mp h).1
    omega
  have b := card_siftedMultiples_le_mass (N := N) pr
    (fun q hq => ⟨(mem_sieveSet.mp hq).2.1, (mem_sieveSet.mp hq).2.2⟩) pP xi
  have Q := selbergMass_eq_one_sub (w := siftingLimit N) (ξ := sieveLevel N p) (by linarith)
    (by linarith)
  rw [show siftingBound N = ⌈siftingLimit N⌉₊ from rfl] at b ⊢
  rw [Q] at b
  have md := massDeficit_anti (w := siftingLimit N) (by linarith) hv
  have d2 := deficit_two_hundred_lt
  have V0 : 0 ≤ sieveProduct (sieveSet localDensity ⌈siftingLimit N⌉₊) localDensity :=
    (sieveProduct_pos fun q hq => (mem_sieveSet.mp hq).2.1).le
  set m := massDeficit (siftingLimit N) (Real.log (sieveLevel N p) / Real.log (siftingLimit N))
  set V := sieveProduct (sieveSet localDensity ⌈siftingLimit N⌉₊) localDensity
  have Qp : 49 / 100 < 1 - m := by linarith
  have hg := localDensity_le pr
  have g0 := localDensity_nonneg p
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have p0 : (0:ℝ) < p := by exact_mod_cast pr.pos
  have main : (N:ℝ) * localDensity p * V / (1 - m) ≤ 9 * (N * V) * (1 / p) := by
    rw [div_le_iff₀ (by linarith)]
    have hg' : localDensity p ≤ 4 * (1 / p) := by rw [mul_one_div]; exact hg
    have A0 : 0 ≤ (N:ℝ) * V := mul_nonneg N0 V0
    have t0 : (0:ℝ) ≤ 1 / p := by positivity
    have s1 := mul_le_mul_of_nonneg_right hg' A0
    have s2 := mul_le_mul_of_nonneg_left Qp.le (mul_nonneg A0 t0)
    have X0 := mul_nonneg A0 t0
    linarith
  linarith

theorem squarefreeFewFactors : Statements.SquarefreeFewFactors := by
  have tlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [card_siftedSet_ge, sum_factorWeight_le, sieveProduct_siftingBound_ge,
    eventually_sifting_bounds, tlog.eventually (eventually_ge_atTop 7000),
    tendsto_siftingLimit.eventually (eventually_ge_atTop 3),
    tendsto_siftingLimit.eventually (eventually_log_pow_le (10 ^ 11) 2),
    card_siftedMultiples_le_of_prime_in_range,
    eventually_level_ratio_limit (b := 6) (v := 0) (by norm_num) (by norm_num) le_rfl
      (by norm_num)] with N hS0 hW hV hb hL hz3 hlz hMultiples hlev
  intro S hSp
  obtain ⟨h3, hL1, hz, hzn, -, -, -⟩ := hb
  have N0 : 0 < N := by omega
  have Nr : (0:ℝ) < N := by exact_mod_cast N0
  have L0 : 0 < Real.log N := by linarith
  have hN : (N:ℝ) = siftingLimit N ^ 11 := by
    rw [siftingLimit, ← Real.rpow_natCast, ← Real.rpow_mul Nr.le]
    norm_num
  have lz : Real.log (siftingLimit N) = Real.log N / 11 := log_siftingLimit N0
  set z := siftingLimit N with hzdef
  set n := siftingBound N with hndef
  set P := sieveSet localDensity n with hPdef
  set V := sieveProduct P localDensity with hVdef
  set M := ⌈z ^ ((48:ℝ) / 5)⌉₊ with hMdef
  have z0 : 0 < z := by linarith
  have z1 : 1 < z := by linarith
  have ℓ0 : 0 < Real.log z := Real.log_pos z1
  have n3 : 3 ≤ n := by
    have : (3:ℝ) ≤ n := hz3.trans hzn
    exact_mod_cast this
  have V0 : 0 < V := sieveProduct_pos fun q hq => (mem_sieveSet.mp hq).2.1
  have fw0 : ∀ i, 0 ≤ factorWeight N i := fun i => factorWeight_nonneg z1 i
  have hX : 44 / 1000 * (N * V) ≤
      (((siftedSet N P).filter fun i => factorWeight N i < 3279 / 100 * Real.log z).card : ℝ) := by
    have mk := card_mul_le_of_nonneg (siftedSet N P) (factorWeight N) (3279 / 100 * Real.log z)
      (fun i _ => fw0 i)
    have Tℓ : 0 < 3279 / 100 * Real.log z := mul_pos (by norm_num) ℓ0
    have a1 := mul_le_mul_of_nonneg_right hS0 Tℓ.le
    have NV : 0 ≤ (N:ℝ) * V * Real.log z := mul_nonneg (mul_nonneg Nr.le V0.le) ℓ0.le
    refine le_of_mul_le_mul_right ?_ Tℓ
    linarith
  have zM9 : z ^ ((9:ℕ):ℝ) ≤ z ^ ((48:ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_le z1.le (by norm_num)
  have zM10 : z ^ ((48:ℝ) / 5) ≤ z ^ ((10:ℕ):ℝ) :=
    Real.rpow_le_rpow_of_exponent_le z1.le (by norm_num)
  rw [Real.rpow_natCast] at zM9 zM10
  have M_ge : z ^ 9 ≤ (M:ℝ) := zM9.trans (Nat.le_ceil _)
  have M_le : (M:ℝ) ≤ z ^ 10 + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg z0.le _)).le.trans (by linarith)
  have M1 : 1 ≤ M := by
    have : (1:ℝ) ≤ M := le_trans (one_le_pow₀ z1.le) M_ge
    exact_mod_cast this
  have Mr : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hB1 : ((((Ico n M).filter Nat.Prime).biUnion fun p =>
      squareMultiples 1 N p ∪ squareMultiples 3 N p).card : ℝ) ≤ 32 * N / n + 8 * M := by
    have c1 := card_biUnion_le (s := (Ico n M).filter Nat.Prime)
      (t := fun p => squareMultiples 1 N p ∪ squareMultiples 3 N p)
    have c2 : ∑ p ∈ (Ico n M).filter Nat.Prime,
        (squareMultiples 1 N p ∪ squareMultiples 3 N p).card ≤
        ∑ p ∈ (Ico n M).filter Nat.Prime,
          ((squareMultiples 1 N p).card + (squareMultiples 3 N p).card) :=
      sum_le_sum fun p _ => card_union_le _ _
    have c3 : ((((Ico n M).filter Nat.Prime).biUnion fun p =>
        squareMultiples 1 N p ∪ squareMultiples 3 N p).card : ℝ) ≤
        ∑ p ∈ (Ico n M).filter Nat.Prime,
          (((squareMultiples 1 N p).card : ℝ) + (squareMultiples 3 N p).card) := by
      exact_mod_cast c1.trans c2
    refine c3.trans ?_
    have c4 : ∀ p ∈ (Ico n M).filter Nat.Prime,
        (((squareMultiples 1 N p).card : ℝ) + (squareMultiples 3 N p).card) ≤
          16 * N * (1 / (p:ℝ) ^ 2) + 8 := fun p hp => by
      have pr := (mem_filter.mp hp).2
      have a := card_squareMultiples_le 1 (Or.inl rfl) (N := N) pr
      have b := card_squareMultiples_le 3 (Or.inr rfl) (N := N) pr
      have e : (4:ℝ) * (2 * N / p ^ 2 + 1) = 8 * N * (1 / (p:ℝ) ^ 2) + 4 := by ring
      linarith
    refine (sum_le_sum c4).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have s := sum_inv_sq_primes_le (a := n) (b := M) (by omega)
    have cardQ : (((Ico n M).filter Nat.Prime).card : ℝ) ≤ M := by
      have : ((Ico n M).filter Nat.Prime).card ≤ M :=
        (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
      exact_mod_cast this
    have h16 : 16 * (N:ℝ) * ∑ p ∈ (Ico n M).filter Nat.Prime, 1 / (p:ℝ) ^ 2 ≤
        16 * N * (2 / n) := by gcongr
    have e : (16:ℝ) * N * (2 / n) = 32 * N / n := by ring
    linarith
  have hB2 : ∀ c, c = 1 ∨ c = 3 → ((largeSquareDivisorOffsets c N M).card : ℝ) ≤ 4 * z ^ 4 := by
    intro c hc
    have h := card_largeSquareDivisorOffsets_le c N M hc M1
    have h' : ((largeSquareDivisorOffsets c N M).card : ℝ) ≤ ((4 * N ^ 2 / M ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    refine h'.trans (Nat.cast_div_le.trans ?_)
    push_cast
    rw [div_le_iff₀ (pow_pos Mr 2), hN]
    have hm := pow_le_pow_left₀ (pow_nonneg z0.le 9) M_ge 2
    have := mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 4 * z ^ 4)
    linarith
  have Nn : 32 * (N:ℝ) / n ≤ 32 * z ^ 10 := by
    have h1 : (N:ℝ) / n ≤ N / z := div_le_div_of_nonneg_left Nr.le z0 hzn
    have h2 : (N:ℝ) / z = z ^ 10 := by
      rw [hN, div_eq_iff z0.ne']
      ring
    have e : 32 * (N:ℝ) / n = 32 * (N / n) := by ring
    rw [e]
    linarith
  have z4 : z ^ 4 ≤ z ^ 10 := pow_le_pow_right₀ z1.le (by norm_num)
  have z10 : 1 ≤ z ^ 10 := one_le_pow₀ z1.le
  have LN : Real.log N = 11 * Real.log z := by rw [lz]; ring
  have key : 56000 * z ^ 10 * (10 ^ 4 * Real.log N ^ 2) ≤ N := by
    rw [LN, hN]
    have h1 := mul_le_mul_of_nonneg_right hlz (pow_nonneg z0.le 10)
    have h2 := mul_nonneg (sq_nonneg (Real.log z)) (pow_nonneg z0.le 10)
    linarith
  have NVbig : 56000 * z ^ 10 ≤ N * V := by
    have LL : 0 < 10 ^ 4 * Real.log N ^ 2 := mul_pos (by norm_num) (pow_pos L0 2)
    have h1 : 56000 * z ^ 10 ≤ N / (10 ^ 4 * Real.log N ^ 2) := by
      rw [le_div_iff₀ LL]
      exact key
    have h2 : (N:ℝ) / (10 ^ 4 * Real.log N ^ 2) ≤ N * V := by
      have := mul_le_mul_of_nonneg_left hV Nr.le
      calc (N:ℝ) / (10 ^ 4 * Real.log N ^ 2) = N * (1 / (10 ^ 4 * Real.log N ^ 2)) := by ring
        _ ≤ N * V := this
    linarith
  have hSp' : ∀ p ∈ S, p.Prime ∧ z < p ∧ (p:ℝ) < z ^ (6:ℝ) := fun p hp => by
    obtain ⟨pr, h1, h2⟩ := hSp p hp
    exact ⟨pr, h1, h2.trans_eq (siftingLimit_rpow 6).symm⟩
  have SN : S ⊆ Icc 1 N := fun p hp => by
    obtain ⟨pr, h1, h2⟩ := hSp p hp
    refine mem_Icc.mpr ⟨pr.one_lt.le, ?_⟩
    have : (p:ℝ) ≤ N := h2.le.trans (by
      calc (N:ℝ) ^ ((6:ℝ) / 11) ≤ (N:ℝ) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
        _ = N := Real.rpow_one _)
    exact_mod_cast this
  have hBS : ((S.biUnion fun p => siftedMultiples N p P).card : ℝ) ≤
      9 * (N * V) * (∑ p ∈ S, (1:ℝ) / p) + 1 / 1000 * (N * V) := by
    have c1 : ((S.biUnion fun p => siftedMultiples N p P).card : ℝ) ≤
        ∑ p ∈ S, ((siftedMultiples N p P).card : ℝ) := by exact_mod_cast card_biUnion_le
    refine c1.trans ?_
    have c2 : ∀ p ∈ S, ((siftedMultiples N p P).card : ℝ) ≤ 9 * (N * V) * (1 / p) +
        4 * (sieveLevel N p * (1 + Real.log (sieveLevel N p)) ^ 4) ^ 2 := fun p hp => by
      obtain ⟨pr, h1, h2⟩ := hSp' p hp
      exact hMultiples p pr h1 h2
    refine (sum_le_sum c2).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have errs := sum_remainder_le (A := S) (N := N) SN h3 (fun p hp => by
      obtain ⟨pr, -, h2⟩ := hSp' p hp
      exact (hlev p pr.one_lt.le h2).1.le)
    have errs' : 4 * N * (1 + Real.log N) ^ 9 / Real.log N ^ 30 ≤ 1 / 1000 * (N * V) := by
      have r := remainder_small hL1
      have e : 4 * (N : ℝ) * (1 + Real.log N) ^ 9 / Real.log N ^ 30 =
          N * (4 * (1 + Real.log N) ^ 9 / Real.log N ^ 30) := by ring
      rw [e]
      calc (N : ℝ) * (4 * (1 + Real.log N) ^ 9 / Real.log N ^ 30)
          ≤ N * (1 / 1000 * (1 / (10 ^ 4 * Real.log N ^ 2))) := by gcongr
        _ ≤ N * (1 / 1000 * V) := by gcongr
        _ = 1 / 1000 * (N * V) := by ring
    linarith
  have cover : (siftedSet N P).filter (fun i => factorWeight N i < 3279 / 100 * Real.log z) ⊆
      ((siftedSet N P).filter (fun i => factorWeight N i < 3279 / 100 * Real.log z)).filter
        (fun i => (∀ p, p.Prime → n ≤ p → ¬p ^ 2 ∣ value 1 N i ∧ ¬p ^ 2 ∣ value 3 N i) ∧
          ∀ p ∈ S, ¬p ∣ value 1 N i * value 3 N i) ∪
      ((((Ico n M).filter Nat.Prime).biUnion fun p =>
          squareMultiples 1 N p ∪ squareMultiples 3 N p) ∪
        largeSquareDivisorOffsets 1 N M ∪ largeSquareDivisorOffsets 3 N M ∪
        S.biUnion fun p => siftedMultiples N p P) := by
    intro i hi
    have hiS : i ∈ siftedSet N P := (mem_filter.mp hi).1
    have hiS' := hiS
    unfold siftedSet at hiS'
    have hr : i ∈ range N := (mem_filter.mp hiS').1
    by_cases hR : i ∈ (((Ico n M).filter Nat.Prime).biUnion fun p =>
          squareMultiples 1 N p ∪ squareMultiples 3 N p) ∪
        largeSquareDivisorOffsets 1 N M ∪ largeSquareDivisorOffsets 3 N M ∪
        S.biUnion fun p => siftedMultiples N p P
    · exact mem_union_right _ hR
    · refine mem_union_left _ (mem_filter.mpr ⟨hi, fun p pr pn => ⟨fun hd => hR ?_,
        fun hd => hR ?_⟩, fun p hp hd => hR ?_⟩)
      · by_cases pM : p < M
        · refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
            ⟨p, mem_filter.mpr ⟨mem_Ico.mpr ⟨pn, pM⟩, pr⟩, mem_union_left _ ?_⟩)))
          unfold squareMultiples
          exact mem_filter.mpr ⟨hr, hd⟩
        · refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
          unfold largeSquareDivisorOffsets
          exact mem_filter.mpr ⟨hr, p, by omega, hd⟩
      · by_cases pM : p < M
        · refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
            ⟨p, mem_filter.mpr ⟨mem_Ico.mpr ⟨pn, pM⟩, pr⟩, mem_union_right _ ?_⟩)))
          unfold squareMultiples
          exact mem_filter.mpr ⟨hr, hd⟩
        · refine mem_union_left _ (mem_union_right _ ?_)
          unfold largeSquareDivisorOffsets
          exact mem_filter.mpr ⟨hr, p, by omega, hd⟩
      · refine mem_union_right _ (mem_biUnion.mpr ⟨p, hp, ?_⟩)
        unfold siftedMultiples
        exact mem_filter.mpr ⟨hiS, hd⟩
  have hcard := card_le_of_subset_union cover
  have hG := card_le_dyadicCount (N := N) (Statements.SquarefreeWithFewFactors S)
    (((siftedSet N P).filter (fun i => factorWeight N i < 3279 / 100 * Real.log z)).filter
      (fun i => (∀ p, p.Prime → n ≤ p → ¬p ^ 2 ∣ value 1 N i ∧ ¬p ^ 2 ∣ value 3 N i) ∧
        ∀ p ∈ S, ¬p ∣ value 1 N i * value 3 N i)) (fun i hi => by
      obtain ⟨hiX, hsq, hS'⟩ := mem_filter.mp hi
      obtain ⟨hiS, hfw⟩ := mem_filter.mp hiX
      have hiS' := hiS
      unfold siftedSet at hiS'
      obtain ⟨hr, hsift⟩ := mem_filter.mp hiS'
      refine ⟨mem_range.mp hr,
          fewFactors_of_sieve_conditions S (mem_range.mp hr) hz3 hL ?_ hsq hfw hS'⟩
      intro p pr pn
      by_cases g0 : 0 < localDensity p
      · exact hsift p (mem_sieveSet.mpr ⟨pn, pr, g0⟩)
      · have : localDensity p = 0 := le_antisymm (not_lt.mp g0) (localDensity_nonneg p)
        exact not_dvd_of_localDensity_eq_zero pr this)
  have hG' := (Nat.cast_le (α := ℝ)).mpr hG
  have b1 := hB2 1 (Or.inl rfl)
  have b3 := hB2 3 (Or.inr rfl)
  have D0 : (0:ℝ) ≤ Statements.dyadicCount (Statements.SquarefreeWithFewFactors S) N :=
    Nat.cast_nonneg _
  have δ0 : 0 ≤ ∑ p ∈ S, (1:ℝ) / p := sum_nonneg fun p _ => by positivity
  rcases le_or_gt (1 - 250 * ∑ p ∈ S, (1:ℝ) / p) 0 with h | h
  · have := mul_le_mul_of_nonneg_right h Nr.le
    have : (0:ℝ) ≤ 250000 * Real.log N ^ 2 *
        Statements.dyadicCount (Statements.SquarefreeWithFewFactors S) N := by positivity
    linarith
  · have NV0 : (0:ℝ) ≤ N * V := mul_nonneg Nr.le V0.le
    have lowD : (42 / 1000 - 9 * ∑ p ∈ S, (1:ℝ) / p) * (N * V) ≤
        Statements.dyadicCount (Statements.SquarefreeWithFewFactors S) N := by
      linarith
    have NVL : (N:ℝ) ≤ N * V * (10 ^ 4 * Real.log N ^ 2) := by
      have LL : 0 < 10 ^ 4 * Real.log N ^ 2 := mul_pos (by norm_num) (pow_pos L0 2)
      have h1 := (div_le_iff₀ LL).mp hV
      have := mul_le_mul_of_nonneg_left h1 Nr.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left lowD (by positivity : (0:ℝ) ≤ 250000 * Real.log N ^ 2)
    have h3 := mul_le_mul_of_nonneg_left NVL h.le
    have h4 := mul_nonneg NV0 (sq_nonneg (Real.log N))
    have h5 := mul_nonneg δ0 h4
    linarith

end
end B0141
