module

public import B0141.Bonferroni
public import B0141.MixedMoment
public import B0141.QuadraticResidues
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter
open scoped Classical
noncomputable section

variable {N p i : ℕ}

def sieveLimit (N : ℕ) := iroot 80 N

def sievePrimes (N : ℕ) := primesIoc (sieveLimit N) (sieveLimit N ^ 5)

def rootSet (N p : ℕ) := (range p).filter fun r => p ∣ value 1 N r * value 3 N r

def siftedOffsets (N : ℕ) :=
  (range N).filter fun i => ∀ p ∈ sievePrimes N, ¬p ∣ value 1 N i * value 3 N i

theorem sum_indicator {S : Finset ℕ} (sub : S ⊆ range N) (c : ℝ) :
    ∑ i ∈ range N, (if i ∈ S then c else 0) = S.card * c := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, sum_const, nsmul_eq_mul]

theorem mod_mem_rootSet (hp : 0 < p) :
    i % p ∈ rootSet N p ↔ p ∣ value 1 N i * value 3 N i := by
  have e1 : value 1 N (i%p) ≡ value 1 N i [MOD p] :=
    (((Nat.mod_modEq i p).add_left N).pow 2).add_right 1
  have e3 : value 3 N (i%p) ≡ value 3 N i [MOD p] :=
    (((Nat.mod_modEq i p).add_left N).pow 2).add_right 3
  rw [rootSet, mem_filter, mem_range, (e1.mul e3).dvd_iff (dvd_refl _)]
  exact and_iff_right (Nat.mod_lt i hp)

theorem rootSet_eq (hp : p.Prime) (big : 3 < p) :
    rootSet N p = shiftedRoots 1 3 N p ∪ shiftedRoots 3 3 N p := by
  ext r
  simp only [rootSet, shiftedRoots, mem_union, mem_filter, mem_range, hp.dvd_mul]
  tauto

theorem shiftedRoots_disjoint (big : 3 < p) : Disjoint (shiftedRoots 1 3 N p)
    (shiftedRoots 3 3 N p) := by
  refine disjoint_left.mpr fun r h1 h3 => ?_
  have d := Nat.dvd_sub (mem_filter.mp h3).2.2 (mem_filter.mp h1).2.2
  have e : value 3 N r - value 1 N r = 2 := by rw [value, value, Nat.add_sub_add_left]
  rw [e] at d
  exact absurd (Nat.le_of_dvd (by decide) d) (by omega)

theorem rootSet_card (hp : p.Prime) (big : 3 < p) :
    ((rootSet N p).card : ℝ) = rootWeight 1 p + rootWeight 3 p := by
  rw [rootSet_eq hp big, card_union_of_disjoint (shiftedRoots_disjoint big), Nat.cast_add,
    shiftedRoots_card_eq (Or.inl rfl) N hp big big, shiftedRoots_card_eq (Or.inr rfl) N hp big big]

def residues (T : Finset ℕ) (R : ℕ → Finset ℕ) :=
  (range (∏ p ∈ T, p)).filter fun r => ∀ p ∈ T, r % p ∈ R p

theorem card_residues {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {R : ℕ → Finset ℕ}
    (hR : ∀ p ∈ T, R p ⊆ range p) : (residues T R).card = ∏ p ∈ T, (R p).card := by
  induction T using Finset.induction_on with
  | empty => simp [residues]
  | insert a T ha ih =>
    have pa := hT a (mem_insert_self a T)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (mem_insert_of_mem hp)
    have hR' : ∀ p ∈ T, R p ⊆ range p := fun p hp => hR p (mem_insert_of_mem hp)
    have cop : a.Coprime (∏ p ∈ T, p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes pa (hT' p hp)).mpr fun e => ha (e ▸ hp)
    have dpos : 0 < ∏ p ∈ T, p := prod_pos fun p hp => (hT' p hp).pos
    have dv (p : ℕ) (hp : p ∈ T) : p ∣ ∏ q ∈ T, q := dvd_prod_of_mem (fun q => q) hp
    have eq : residues (insert a T) R = (range (a * ∏ p ∈ T, p)).filter
        fun r => r % a ∈ R a ∧ r % (∏ p ∈ T, p) ∈ residues T R := by
      unfold residues
      rw [prod_insert ha]
      ext r
      simp only [mem_filter, mem_range, forall_mem_insert]
      constructor
      · rintro ⟨hr, h1, h2⟩
        refine ⟨hr, h1, Nat.mod_lt _ dpos, fun p hp => ?_⟩
        rw [Nat.mod_mod_of_dvd r (dv p hp)]
        exact h2 p hp
      · rintro ⟨hr, h1, _, h2⟩
        refine ⟨hr, h1, fun p hp => ?_⟩
        have := h2 p hp
        rwa [Nat.mod_mod_of_dvd r (dv p hp)] at this
    rw [eq, crt_card (S := R a) (T := residues T R) pa.pos dpos cop (hR a (mem_insert_self a T))
      (filter_subset _ _), ih hT' hR', prod_insert ha]

theorem residueOffsets_prod_eq {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (R : ℕ → Finset ℕ) :
    (range N).filter (fun i => ∀ p ∈ T, i % p ∈ R p) =
      residueOffsets N (∏ p ∈ T, p) (residues T R) := by
  have dpos : 0 < ∏ p ∈ T, p := prod_pos fun p hp => (hT p hp).pos
  have dv (p : ℕ) (hp : p ∈ T) : p ∣ ∏ q ∈ T, q := dvd_prod_of_mem (fun q => q) hp
  ext i
  simp only [residueOffsets, residues, mem_filter, mem_range]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, Nat.mod_lt _ dpos, fun p hp => ?_⟩
    rw [Nat.mod_mod_of_dvd i (dv p hp)]
    exact h p hp
  · rintro ⟨hi, _, h⟩
    refine ⟨hi, fun p hp => ?_⟩
    have := h p hp
    rwa [Nat.mod_mod_of_dvd i (dv p hp)] at this

theorem residueOffsets_prod_card_bounds {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {R : ℕ → Finset ℕ}
    (hR : ∀ p ∈ T, R p ⊆ range p) :
    |(((range N).filter fun i => ∀ p ∈ T, i % p ∈ R p).card : ℝ) -
      N * ∏ p ∈ T, ((R p).card : ℝ) / p| ≤ ∏ p ∈ T, ((R p).card : ℝ) := by
  have dpos : 0 < ∏ p ∈ T, p := prod_pos fun p hp => (hT p hp).pos
  rw [residueOffsets_prod_eq hT R]
  have up := residueOffsets_card_le N dpos (residues T R)
  have lo := residueOffsets_card_ge (S := residues T R) N dpos (filter_subset _ _)
  rw [card_residues hT hR] at up lo
  push_cast at up lo
  rw [prod_div_distrib, abs_le]
  generalize (∏ x ∈ T, ((R x).card : ℝ)) = A at up lo ⊢
  generalize (∏ x ∈ T, (x : ℝ)) = P at up lo ⊢
  have e1 : (N:ℝ) * (A / P) = (N / P) * A := by ring
  have e2 : A * (N / P + 1) = (N / P) * A + A := by ring
  rw [e1]
  rw [e2] at up
  constructor <;> linarith

theorem powerset_eq_filter {D P : Finset ℕ} (h : D ⊆ P) :
    D.powerset = P.powerset.filter (· ⊆ D) := by
  ext T
  simp only [mem_powerset, mem_filter]
  exact ⟨fun t => ⟨t.trans h, t⟩, fun t => t.2⟩

def sieveDivisors (N i : ℕ) := (sievePrimes N).filter fun p => i % p ∈ rootSet N p

def brunWeight (k : ℕ) (T : Finset ℕ) : ℝ := if T.card ≤ k then (-1)^T.card else 0

theorem indicator_le (k : ℕ) (even : Even k) :
    (if i ∈ siftedOffsets N then (1:ℝ) else 0) ≤
      bonferroniSum (sieveDivisors N i) (fun _ => 1) k := by
  split
  · rename_i h
    have e : sieveDivisors N i = ∅ := by
      refine filter_eq_empty_iff.mpr fun p hp => ?_
      rw [mod_mem_rootSet (mem_primesIoc.mp hp).1.pos]
      exact (mem_filter.mp h).2 p hp
    rw [e, bonferroniSum_empty]
  · exact (prod_nonneg fun _ _ => by norm_num).trans
      (prod_le_bonferroniSum (fun _ _ => zero_le_one) (fun _ _ => le_rfl) even)

theorem bonferroniSum_sieveDivisors (k : ℕ) :
    bonferroniSum (sieveDivisors N i) (fun _ => 1) k =
      ∑ T ∈ (sievePrimes N).powerset,
        if ∀ p ∈ T, i % p ∈ rootSet N p then brunWeight k T else 0 := by
  rw [bonferroniSum, powerset_eq_filter (D := sieveDivisors N i) (P := sievePrimes N)
    (filter_subset _ _), sum_filter]
  refine sum_congr rfl fun T hT => ?_
  have iff : T ⊆ sieveDivisors N i ↔ ∀ p ∈ T, i % p ∈ rootSet N p := by
    constructor
    · intro h p hp
      exact (mem_filter.mp (h hp)).2
    · intro h p hp
      exact mem_filter.mpr ⟨mem_powerset.mp hT hp, h p hp⟩
  simp only [iff, brunWeight, prod_const_one, mul_one]

theorem sifted_card_le (k : ℕ) (even : Even k) :
    ((siftedOffsets N).card : ℝ) ≤ ∑ T ∈ (sievePrimes N).powerset,
      brunWeight k T * (((range N).filter fun i => ∀ p ∈ T, i % p ∈ rootSet N p).card : ℝ) := by
  have h := sum_le_sum (s := range N) fun i _ => indicator_le (N := N) (i := i) k even
  simp_rw [bonferroniSum_sieveDivisors] at h
  rw [sum_comm, sum_indicator (S := siftedOffsets N) (filter_subset _ _), mul_one] at h
  refine h.trans_eq (sum_congr rfl fun T _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem brun_term (k : ℕ) {T : Finset ℕ} (hT : T ∈ (sievePrimes N).powerset) :
    brunWeight k T * (((range N).filter fun i => ∀ p ∈ T, i % p ∈ rootSet N p).card : ℝ) ≤
      N * (if T.card ≤ k then (-1)^T.card * ∏ p ∈ T, ((rootSet N p).card : ℝ) / p else 0) +
      (if T.card ≤ k then ∏ p ∈ T, ((rootSet N p).card : ℝ) else 0) := by
  have primes : ∀ p ∈ T, p.Prime := fun p hp => (mem_primesIoc.mp (mem_powerset.mp hT hp)).1
  have b := residueOffsets_prod_card_bounds (N := N) primes
      (R := rootSet N) fun p _ => filter_subset _ _
  rw [abs_le] at b
  unfold brunWeight
  split_ifs with h
  · rcases neg_one_pow_eq_or ℝ T.card with e|e <;> rw [e] <;> linarith [b.1, b.2]
  · simp

theorem sifted_card_le_main (k : ℕ) (even : Even k) :
    ((siftedOffsets N).card : ℝ) ≤
      N * bonferroniSum (sievePrimes N) (fun p => ((rootSet N p).card : ℝ) / p) k +
      ∑ T ∈ (sievePrimes N).powerset,
        if T.card ≤ k then ∏ p ∈ T, ((rootSet N p).card : ℝ) else 0 := by
  refine (sifted_card_le k even).trans ((sum_le_sum fun T hT => brun_term k hT).trans_eq ?_)
  rw [sum_add_distrib, ← mul_sum, bonferroniSum]

theorem sum_card_le_eq {ι : Type*} (s : Finset ι) (f : Finset ι → ℝ) (k : ℕ) :
    ∑ T ∈ s.powerset, (if T.card ≤ k then f T else 0) =
      ∑ j ∈ range (k+1), ∑ T ∈ s.powerset, (if T.card = j then f T else 0) := by
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_ite_eq]
  simp only [mem_range, Nat.lt_add_one_iff]

theorem sum_small_subsets_le {ι : Type*} {s : Finset ι} {g : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ g i)
    (k : ℕ) :
    ∑ T ∈ s.powerset, (if T.card ≤ k then ∏ i ∈ T, g i else 0) ≤
      (k+1)*(∑ i ∈ s, g i + 1)^k := by
  rw [sum_card_le_eq]
  have S0 : 0 ≤ ∑ i ∈ s, g i := sum_nonneg h0
  have term (j : ℕ) (hj : j ∈ range (k+1)) :
      ∑ T ∈ s.powerset, (if T.card = j then ∏ i ∈ T, g i else 0) ≤ (∑ i ∈ s, g i + 1)^k := by
    have e := elementarySymmetric_le h0 j
    have nn := elementarySymmetric_nonneg h0 j
    have f1 : (1:ℝ) ≤ j.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (factorial_ne_zero j)
    have up : elementarySymmetric s g j ≤ (∑ i ∈ s, g i)^j := by nlinarith
    calc ∑ T ∈ s.powerset, (if T.card = j then ∏ i ∈ T, g i else 0)
        = elementarySymmetric s g j := rfl
      _ ≤ (∑ i ∈ s, g i)^j := up
      _ ≤ (∑ i ∈ s, g i + 1)^j := pow_le_pow_left₀ S0 (by linarith) j
      _ ≤ (∑ i ∈ s, g i + 1)^k :=
          pow_le_pow_right₀ (by linarith) (Nat.lt_add_one_iff.mp (mem_range.mp hj))
  refine (sum_le_sum term).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem sum_weight_eq (big : 3 ≤ sieveLimit N) :
    ∑ p ∈ sievePrimes N, ((rootSet N p).card : ℝ) / p =
      ∑ p ∈ sievePrimes N, scaled (rootWeight 1) p +
        ∑ p ∈ sievePrimes N, scaled (rootWeight 3) p := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨pr, lo, _⟩ := mem_primesIoc.mp hp
  rw [rootSet_card pr (by omega), scaled, scaled, add_div]

theorem scaled_rootWeight_sum_bounds {b : ℕ} (hb : b = 1 ∨ b = 3) :
    ∀ᶠ y : ℕ in atTop, 1.55 ≤ ∑ p ∈ primesIoc y (y^5), scaled (rootWeight b) p ∧
      ∑ p ∈ primesIoc y (y^5), scaled (rootWeight b) p ≤ 1.65 := by
  have reg := rootWeight_hasWeightedPNT hb
  have law := reg.eventually_mertens_bounds (ε := 1/10000) (by norm_num) (by norm_num)
  obtain ⟨B, hB⟩ := eventually_atTop.mp law
  filter_upwards [eventually_ge_atTop B, sum_scaled_le reg (law.mono fun _ k => k.2),
    sum_scaled_ge reg (law.mono fun _ k => k.1), eventually_ge_atTop 2] with y hy up down two
  have y5 : y ≤ y^5 := Nat.le_self_pow (by decide) y
  have dn := down (y^5) y5
  have upp := up (y^5) y5
  obtain ⟨l1, u1⟩ := hB y hy
  obtain ⟨l5, u5⟩ := hB (y^5) (hy.trans y5)
  have yp : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have y5p : (0:ℝ) < ↑(y^5:ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (pow_ne_zero 5 (by omega)))
  have m1 := zero_lt_one.trans_le (reg.one y)
  have m5 := zero_lt_one.trans_le (reg.one (y^5))
  have e5 : Real.log (↑(y^5:ℕ)) = 5*Real.log y := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have s1 := Real.log_le_log yp (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_succ y))
  have s5 := Real.log_le_log y5p (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_succ (y^5)))
  rw [e5] at u5 s5
  have four : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have p1 : 0 < 4*mertens (rootWeight b) y := mul_pos (by norm_num) m1
  have q1 : mertens (rootWeight b) (y^5)/(4*mertens (rootWeight b) y) ≤
      5*(1+2*(1/10000))/(4*(1-2*(1/10000))) := by
    rw [div_le_div_iff₀ p1 (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (l1.trans' (mul_le_mul_of_nonneg_left s1
      (by norm_num : (0:ℝ) ≤ 1-2*(1/10000)))) (by norm_num : (0:ℝ) ≤ 20*(1+2*(1/10000)))]
  have q2 : 4*mertens (rootWeight b) y/mertens (rootWeight b) (y^5) ≤
      4*(1+2*(1/10000))/(5*(1-2*(1/10000))) := by
    rw [div_le_div_iff₀ m5 (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (l5.trans' (mul_le_mul_of_nonneg_left s5
      (by norm_num : (0:ℝ) ≤ 1-2*(1/10000)))) (by norm_num : (0:ℝ) ≤ 4*(1+2*(1/10000)))]
  have r1 := Real.log_le_sub_one_of_pos (div_pos m5 p1)
  have r2 := Real.log_le_sub_one_of_pos (div_pos p1 m5)
  rw [Real.log_div m5.ne' p1.ne', Real.log_mul (by norm_num) m1.ne', four] at r1
  rw [Real.log_div p1.ne' m5.ne', Real.log_mul (by norm_num) m1.ne', four] at r2
  constructor
  · refine le_trans ?_ dn
    nlinarith [Real.log_two_gt_d9]
  · refine upp.trans ?_
    nlinarith [Real.log_two_lt_d9]

theorem exp_neg_le : Real.exp (-3.1) ≤ 0.04527 := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.add_one_le_exp (0.1:ℝ)
  have split : Real.exp 3.1 = Real.exp 1 ^ 3 * Real.exp 0.1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have cube : (2.7182818283:ℝ)^3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) e1.le 3
  have big : (2.7182818283:ℝ)^3*1.1 ≤ Real.exp 3.1 := by
    rw [split]
    exact mul_le_mul cube (by linarith) (by norm_num) (by positivity)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  exact le_trans (by norm_num) big

theorem card_primesIoc_le (a b : ℕ) : (primesIoc a b).card ≤ b := by
  calc (primesIoc a b).card ≤ (Ioc 0 b).card := card_le_card fun p hp => by
        obtain ⟨pr, _, le⟩ := mem_primesIoc.mp hp
        exact mem_Ioc.mpr ⟨pr.pos, le⟩
    _ = b := by simp

theorem sieveLimit_bounds (N : ℕ) : sieveLimit N ^ 80 ≤ N ∧ N < (sieveLimit N + 1)^80 :=
  iroot_bounds (by decide) N

theorem sifted_card_le_of {y : ℕ} (hy : sieveLimit N = y) (yl : y^80 ≤ N) (y22 : 22 ≤ y)
    (a1 : 1.55 ≤ ∑ p ∈ primesIoc y (y^5), scaled (rootWeight 1) p)
    (b1 : ∑ p ∈ primesIoc y (y^5), scaled (rootWeight 1) p ≤ 1.65)
    (a3 : 1.55 ≤ ∑ p ∈ primesIoc y (y^5), scaled (rootWeight 3) p)
    (b3 : ∑ p ∈ primesIoc y (y^5), scaled (rootWeight 3) p ≤ 1.65) :
    ((siftedOffsets N).card : ℝ) ≤ 0.05*N := by
  have sp : sievePrimes N = primesIoc y (y^5) := by rw [sievePrimes, hy]
  have sum_eq := sum_weight_eq (N := N) (by omega)
  rw [sp] at sum_eq
  have big (p : ℕ) (hp : p ∈ sievePrimes N) : p.Prime ∧ 22 < p := by
    rw [sp] at hp
    obtain ⟨pr, lo, _⟩ := mem_primesIoc.mp hp
    exact ⟨pr, by omega⟩
  have g0 : ∀ p ∈ sievePrimes N, (0:ℝ) ≤ ((rootSet N p).card : ℝ) / p :=
    fun p _ => by positivity
  have g1 : ∀ p ∈ sievePrimes N, ((rootSet N p).card : ℝ) / p ≤ 1 := by
    intro p hp
    obtain ⟨pr, lo⟩ := big p hp
    have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
    rw [div_le_one pp, rootSet_card pr (by omega)]
    have : (22:ℝ) ≤ p := by exact_mod_cast lo.le
    linarith [rootWeight_le_two 1 p, rootWeight_le_two 3 p]
  have main := bonferroniSum_le_exp g0 g1 (k := 14) ⟨7, by norm_num⟩
  have Sl : 3.1 ≤ ∑ p ∈ sievePrimes N, ((rootSet N p).card : ℝ) / p := by
    rw [sp, sum_eq]
    linarith
  have Su : ∑ p ∈ sievePrimes N, ((rootSet N p).card : ℝ) / p ≤ 3.3 := by
    rw [sp, sum_eq]
    linarith
  generalize ∑ p ∈ sievePrimes N, ((rootSet N p).card : ℝ) / p = S at main Sl Su
  have ex : Real.exp (-S) ≤ 0.04527 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_le
  have pw : S^(14+1) / ((14+1).factorial:ℝ) ≤ 0.0000459 := by
    have := pow_le_pow_left₀ (by linarith) Su (14+1)
    rw [div_le_iff₀ (by positivity)]
    refine this.trans ?_
    norm_num [Nat.factorial]
  have err := sum_small_subsets_le (s := sievePrimes N)
    (g := fun p => ((rootSet N p).card : ℝ)) (fun _ _ => by positivity) 14
  have rho : ∑ p ∈ sievePrimes N, ((rootSet N p).card : ℝ) ≤ 4*(y:ℝ)^5 := by
    have each : ∀ p ∈ sievePrimes N, ((rootSet N p).card : ℝ) ≤ 4 := by
      intro p hp
      obtain ⟨pr, lo⟩ := big p hp
      rw [rootSet_card pr (by omega)]
      linarith [rootWeight_le_two 1 p, rootWeight_le_two 3 p]
    have c : (sievePrimes N).card ≤ y^5 := by
      rw [sp]
      exact card_primesIoc_le y (y^5)
    have cc : ((sievePrimes N).card : ℝ) ≤ (y:ℝ)^5 := by exact_mod_cast c
    have := sum_le_sum each
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  have R0 : (0:ℝ) ≤ ∑ p ∈ sievePrimes N, ((rootSet N p).card : ℝ) :=
    sum_nonneg fun _ _ => by positivity
  generalize ∑ p ∈ sievePrimes N, ((rootSet N p).card : ℝ) = R at err rho R0
  have one : (1:ℝ) ≤ (y:ℝ)^5 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ y by omega))
  have base : R + 1 ≤ 5*(y:ℝ)^5 := by linarith
  have r0 : 0 ≤ R + 1 := by linarith
  have pow14 := pow_le_pow_left₀ r0 base 14
  have yN : (y:ℝ)^80 ≤ N := by exact_mod_cast yl
  have y10 : (22:ℝ)^10 ≤ (y:ℝ)^10 := pow_le_pow_left₀ (by norm_num)
    (by exact_mod_cast y22) 10
  have p70 : (0:ℝ) ≤ (y:ℝ)^70 := by positivity
  have tail : (14+1:ℝ)*(5*(y:ℝ)^5)^14 ≤ 0.0045*N := by
    have e : (5*(y:ℝ)^5)^14 = 5^14*(y:ℝ)^70 := by ring
    have f : (y:ℝ)^80 = (y:ℝ)^10*(y:ℝ)^70 := by ring
    rw [e]
    linarith [mul_le_mul_of_nonneg_right y10 p70]
  have total := sifted_card_le_main (N := N) 14 ⟨7, by norm_num⟩
  have nn : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have bm : N * bonferroniSum (sievePrimes N) (fun p => ((rootSet N p).card : ℝ) / p) 14 ≤
      N*(0.04527 + 0.0000459) := mul_le_mul_of_nonneg_left (main.trans (by linarith)) nn
  have em : ∑ T ∈ (sievePrimes N).powerset,
      (if T.card ≤ 14 then ∏ p ∈ T, ((rootSet N p).card : ℝ) else 0) ≤ 0.0045*N := by
    refine err.trans ?_
    have := mul_le_mul_of_nonneg_left pow14 (by norm_num : (0:ℝ) ≤ 14+1)
    push_cast at this ⊢
    linarith
  linarith

theorem sifted_card_le_eventually :
    ∀ᶠ N : ℕ in atTop, ((siftedOffsets N).card : ℝ) ≤ 0.05*N := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((scaled_rootWeight_sum_bounds (Or.inl rfl)).and (scaled_rootWeight_sum_bounds (Or.inr rfl)))
  filter_upwards [eventually_ge_atTop ((max Y 22 + 1)^80)] with N hN
  obtain ⟨yl, yu⟩ := sieveLimit_bounds N
  have yY : max Y 22 ≤ sieveLimit N := by
    by_contra no
    have := Nat.pow_le_pow_left (show sieveLimit N + 1 ≤ max Y 22 + 1 by omega) 80
    omega
  obtain ⟨⟨a1, b1⟩, ⟨a3, b3⟩⟩ := hY (sieveLimit N) (le_of_max_le_left yY)
  exact sifted_card_le_of rfl yl (le_of_max_le_right yY) a1 b1 a3 b3

end
end B0141
