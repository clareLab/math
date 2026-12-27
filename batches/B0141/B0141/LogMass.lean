module

public import B0141.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter
open scoped Classical
noncomputable section

variable {b K N X v p i e : ℕ} {S : Finset ℕ} {u w : ℕ → ℝ}

def logPart (p v : ℕ) : ℝ := v.factorization p * Real.log (p:ℝ)

def smoothLog (X v : ℕ) := ∑ p ∈ primesLE X, logPart p v

def primeLogSum (b K N X i : ℕ) :=
  ∑ p ∈ primesLE X, if i%p ∈ shiftedRoots b K N p then Real.log (p:ℝ) else 0

theorem logPart_nonneg (p v : ℕ) : 0 ≤ logPart p v :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem sum_logPart (pos : 0 < v) : ∑ p ∈ v.primeFactors, logPart p v = Real.log v := by
  have eq := congrArg (fun n : ℕ => Real.log (n:ℝ))
    (Nat.prod_primeFactors_pow_factorization pos.ne')
  rw [Nat.cast_prod, Real.log_prod (by
    intro q h
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero)] at eq
  simpa only [Nat.cast_pow, Real.log_pow, logPart] using eq.symm

theorem smoothLog_le (X : ℕ) (pos : 0 < v) : smoothLog X v ≤ Real.log v := by
  rw [← sum_logPart pos]
  have sub : ∑ p ∈ primesLE X, logPart p v ≤ ∑ p ∈ primesLE X ∪ v.primeFactors, logPart p v :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => logPart_nonneg ..)
  apply sub.trans_eq
  symm
  refine sum_subset subset_union_right ?_
  intro p h no
  have prime := prime_of_mem_primesLE ((mem_union.mp h).resolve_right no)
  have miss : ¬p ∣ v := fun dv => no (prime.mem_primeFactors dv pos.ne')
  simp [logPart, Nat.factorization_eq_zero_of_not_dvd miss]

theorem smoothLog_eq (pos : 0 < v) (bad : ¬HasPrimeAbove X v) : smoothLog X v = Real.log v := by
  refine (smoothLog_le X pos).antisymm ?_
  rw [← sum_logPart pos]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => logPart_nonneg ..)
  intro p hp
  obtain ⟨pr, dv, _⟩ := mem_primeFactors.mp hp
  exact mem_primesLE.mpr ⟨le_of_not_gt fun h => bad ⟨p, pr, h, dv⟩, pr⟩

theorem primeLogSum_le (b K X : ℕ) (pos : 0 < value b N i) :
    primeLogSum b K N X i ≤ smoothLog X (value b N i) := by
  apply sum_le_sum
  intro p hp
  have pr := prime_of_mem_primesLE hp
  split
  · rename_i h
    have low : 1 ≤ (value b N i).factorization p :=
      (pr.pow_dvd_iff_le_factorization pos.ne').mp
        (by rw [pow_one]; exact ((mod_mem_shiftedRoots pr.pos).mp h).2)
    exact le_mul_of_one_le_left (Real.log_natCast_nonneg _) (by exact_mod_cast low)
  exact logPart_nonneg ..

theorem value_log_bounds (hb : b = 1 ∨ b = 3) (fit : 2*N ≤ X) (hi : i < N) :
    0 < value b N i ∧ 2*Real.log N ≤ Real.log (value b N i) ∧
      Real.log (value b N i) ≤ 2*Real.log X := by
  obtain ⟨l, r⟩ := value_bounds (b := b) (by omega) fit hi
  have pos : 0 < N := by omega
  have hValuePos := (Nat.pow_pos (n:=2) pos).trans_le l
  have a := Real.log_le_log (by positivity : 0 < (N:ℝ)^2) (by exact_mod_cast l :
    (N:ℝ)^2 ≤ value b N i)
  have c := Real.log_le_log (by exact_mod_cast hValuePos : 0 < (value b N i:ℝ))
      (by exact_mod_cast r :
    (value b N i:ℝ) ≤ (X:ℝ)^2)
  rw [Real.log_pow] at a c
  push_cast at a c
  exact ⟨hValuePos, a, c⟩

def residueOffsets (N p : ℕ) (S : Finset ℕ) := (range N).filter fun i => i%p ∈ S

def jointResidueOffsets (N p q : ℕ) (S T : Finset ℕ) :=
  (range N).filter fun i => i%p ∈ S ∧ i%q ∈ T

theorem residueOffsets_card_le (N : ℕ) (hp : 0 < p) (S : Finset ℕ) :
    ((residueOffsets N p S).card:ℝ) ≤ S.card*((N:ℝ)/p+1) := by
  have cmp : (residueOffsets N p S).card ≤ (S ×ˢ range (N/p+1)).card := by
    refine card_le_card_of_injOn (fun i => (i%p, i/p)) ?_ ?_
    · intro i hi
      obtain ⟨le, k⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp le).le))⟩
    intro i _ j _ eq
    obtain ⟨u, v⟩ := Prod.mk.inj eq
    have hModAddDiv := Nat.mod_add_div i p
    rw [u, v, Nat.mod_add_div] at hModAddDiv
    exact hModAddDiv.symm
  rw [card_product, card_range] at cmp
  have d : (↑(N/p):ℝ) ≤ N/(p:ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N p)
  exact (Nat.cast_le.mpr cmp).trans (by push_cast;gcongr)

theorem residueOffsets_card_ge (N : ℕ) (hp : 0 < p) (a : S ⊆ range p) :
    (N:ℝ)/p*S.card ≤ (residueOffsets N p S).card + S.card := by
  let f (i : ℕ × ℕ) := i.2 + p*i.1
  have exacts (i) (hi : i ∈ range (N/p) ×ˢ S) : f i < N ∧ f i%p = i.2 := by
    obtain ⟨entry, s⟩ := mem_product.mp hi
    have low := mem_range.mp (a s)
    have d := Nat.mul_le_mul_left p (show i.1+1 ≤ N/p from mem_range.mp entry)
    have bd := d.trans (Nat.mul_div_le N p)
    rw [Nat.mul_succ] at bd
    exact ⟨by unfold f;omega, by unfold f;rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low]⟩
  have cmp : (range (N/p) ×ˢ S).card ≤ (residueOffsets N p S).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      obtain ⟨l, s⟩ := exacts _ hi
      exact mem_filter.mpr ⟨mem_range.mpr l, by rw [s]; exact (mem_product.mp hi).2⟩
    intro i hi j hj eq
    obtain ⟨_, s⟩ := exacts _ hi
    obtain ⟨_, t⟩ := exacts _ hj
    rw [eq, t] at s
    unfold f at eq
    rw [s] at eq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel eq)) s.symm
  rw [card_product, card_range] at cmp
  have bd := Nat.cast_le (α:=ℝ) |>.mpr cmp
  push_cast at bd
  have d : (N:ℝ)/p ≤ ↑(N/p) + 1 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (N/p))).le
  linarith only [bd, mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α:=ℝ) S.card)]

theorem powers_sum_le (hb : b = 1 ∨ b = 3) (fit : 2*N ≤ X) (pr : p.Prime) (pos : 0 < e) :
    (∑ i ∈ range N, if p^e ∣ value b N i then (1:ℝ) else 0) ≤ 4*((X:ℝ)/p^e+1) := by
  have pp := Nat.pow_pos (n:=e) pr.pos
  have maps : ((range N).filter fun i => p^e ∣ value b N i).card ≤
      (residueOffsets X (p^e) (rootsMod b (p^e))).card := by
    refine card_le_card_of_injOn (fun i => N+i) ?_ (fun _ _ _ _ => Nat.add_left_cancel)
    intro i hi
    obtain ⟨l, h⟩ := mem_filter.mp hi
    have lt := mem_range.mp l
    show N+i ∈ residueOffsets X (p^e) (rootsMod b (p^e))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ pp), ((((Nat.mod_modEq _ _).pow 2).add_right b).dvd_iff
        (dvd_refl _)).mpr h⟩⟩
  have le := (Nat.cast_le (α:=ℝ)).mpr maps
  rw [card_filter, Nat.cast_sum] at le
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at le
  refine le.trans ((residueOffsets_card_le X pp _).trans ?_)
  rw [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast rootsMod_card_le_four hb pr pos)
    (by positivity)

def depth (p X : ℕ) := Nat.log p (X^2)

def higherPowers (p X v : ℕ) : ℝ :=
  ∑ e ∈ range (depth p X), if p^(e+2) ∣ v then (1:ℝ) else 0

def firstPower (p v : ℕ) : ℝ := if p ∣ v then 1 else 0

theorem factorization_le_powers (pr : p.Prime) (pos : 0 < v) (cap : v ≤ X^2) :
    (v.factorization p:ℝ) ≤ firstPower p v + higherPowers p X v := by
  have fit : v.factorization p ≤ depth p X :=
    Nat.le_log_of_pow_le pr.one_lt ((Nat.le_of_dvd pos (Nat.ordProj_dvd v p)).trans cap)
  let r := v.factorization p-1
  have step : (r:ℝ) ≤ higherPowers p X v := by
    have hPowerCount : (∑ e ∈ range r, if p^(e+2) ∣ v then (1:ℝ) else 0) = r := by
      rw [sum_ite_of_true (fun i hi => (pr.pow_dvd_iff_le_factorization pos.ne').mpr
        (by have := mem_range.mp hi;unfold r at this;omega))]
      simp
    rw [← hPowerCount]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le .. |>.trans fit))
      (fun _ _ _ => by split <;> norm_num)
  rw [firstPower]
  split
  · have l : (v.factorization p:ℝ) ≤ 1+r := by
      exact_mod_cast (show v.factorization p ≤ 1+r by unfold r;omega)
    exact l.trans (by gcongr)
  rename_i h
  rw [factorization_eq_zero_of_not_dvd h, Nat.cast_zero, zero_add]
  exact (Nat.cast_nonneg _).trans step

theorem sum_div_pow_le (pr : p.Prime) (X n : ℕ) :
    (∑ e ∈ range n, (X:ℝ)/p^(e+2)) ≤ 2*X/(p:ℝ)^2 := by
  have low : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
  have pp := pr.pos
  induction n with
  | zero => simp;positivity
  | succ n ih =>
    rw [sum_range_succ']
    have step (i : ℕ) : (X:ℝ)/p^(i+1+2) = (X/p^(i+2):ℝ)/p := by
      rw [show i+1+2=i+2+1 by omega, pow_succ]
      field_simp
    simp_rw [step]
    rw [← sum_div]
    refine le_trans (add_le_add_left (div_le_div_of_nonneg_right ih
      (by positivity : 0 ≤ (p:ℝ))) _) ?_
    rw [zero_add]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right low (Nat.cast_nonneg (α:=ℝ) X)]

theorem higherPowers_sum_le (hb : b = 1 ∨ b = 3) (fit : 2*N ≤ X) (pr : p.Prime) (pos : 0 < X) :
    (∑ i ∈ range N, higherPowers p X (value b N i))*Real.log p ≤
      8*X*(Real.log p/(p:ℝ)^2) + 8*Real.log X := by
  have pp := pr.pos
  have lev : (depth p X:ℝ)*Real.log p ≤ 2*Real.log X := by
    have size : (p:ℝ)^depth p X ≤ (X:ℝ)^2 := by
      exact_mod_cast Nat.pow_log_le_self p (by positivity : X^2 ≠ 0)
    have bd := Real.log_le_log (by positivity) size
    rw [Real.log_pow, Real.log_pow] at bd
    simpa using bd
  unfold higherPowers
  rw [sum_comm]
  apply (mul_le_mul_of_nonneg_right (sum_le_sum (s:=range (depth p X))
    fun e _ => powers_sum_le hb fit pr (by omega : 0 < e+2)) (Real.log_natCast_nonneg _)).trans
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  have bd := mul_le_mul_of_nonneg_right (sum_div_pow_le pr X (depth p X))
    (Real.log_natCast_nonneg p)
  linarith only [bd, lev, show 2*(X:ℝ)/p^2*Real.log p = 2*X*(Real.log p/(p:ℝ)^2) by ring]

def weight (b K N p : ℕ) := (shiftedRoots b K N p).card*Real.log p/(p:ℝ)

def rootLogWeight (b p : ℕ) := rootWeight b p*Real.log p/p

def primeSum (a : ℕ → ℝ) (X : ℕ) := ∑ p ∈ primesLE X, a p

def smoothTotal (b N X : ℕ) := ∑ i ∈ range N, smoothLog X (value b N i)

def smallPrimeConstant (K : ℕ) := 40+4*mertens (fun _ => 1) K

theorem weight_nonneg (b K N p : ℕ) : 0 ≤ weight b K N p :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

theorem weight_le_rootLogWeight (hb : b = 1 ∨ b = 3) (N : ℕ) (big : 3 ≤ K) (pr : p.Prime) :
    weight b K N p ≤ rootLogWeight b p :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (shiftedRoots_card_le hb N big pr)
    (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

theorem firstPower_sum_le (hb : b = 1 ∨ b = 3) (fit : 2*N ≤ X) (pr : p.Prime) (big : 3 ≤ K) :
    (∑ i ∈ range N, firstPower p (value b N i))*Real.log p ≤
      N*weight b K N p + 4*X*(if p ≤ K then Real.log p/(p:ℝ) else 0)+4*Real.log p := by
  have lg := Real.log_natCast_nonneg p
  by_cases small : p ≤ K
  · rw [ite_eq_left small]
    have cmp := powers_sum_le hb fit pr (by decide : 0 < 1)
    rw [pow_one] at cmp
    simp only [pow_one] at cmp
    unfold firstPower
    linarith only [mul_le_mul_of_nonneg_right cmp lg,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (weight_nonneg b K N p),
      show (X:ℝ)/p*Real.log p = X*(Real.log p/(p:ℝ)) by ring]
  have bd := residueOffsets_card_le N pr.pos (shiftedRoots b K N p)
  rw [residueOffsets, card_filter, Nat.cast_sum] at bd
  simp only [mod_mem_shiftedRoots pr.pos, lt_of_not_ge small, true_and, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] at bd
  have le : ((shiftedRoots b K N p).card:ℝ) ≤ 4 :=
    (shiftedRoots_card_le hb N big pr).trans ((rootWeight_le_two ..).trans (by norm_num))
  rw [ite_eq_right small]
  unfold firstPower weight
  linarith only [mul_le_mul_of_nonneg_right bd lg, mul_le_mul_of_nonneg_right le lg,
    show (((shiftedRoots b K N p).card:ℝ)*(N/(p:ℝ)))*Real.log p =
      N*((shiftedRoots b K N p).card*Real.log p/(p:ℝ)) by ring]

theorem logPart_sum_le (hb : b = 1 ∨ b = 3) (fit : 2*N ≤ X) (pr : p.Prime) (big : 3 ≤ K)
    (top : p ≤ X) :
    (∑ i ∈ range N, logPart p (value b N i)) ≤
      N*weight b K N p + 4*X*(if p ≤ K then Real.log p/(p:ℝ) else 0) +
      8*X*(Real.log p/(p:ℝ)^2) + 12*Real.log X := by
  have pp := pr.pos
  have cap := sum_le_sum (s:=range N) fun i hi =>
    factorization_le_powers pr (value_log_bounds hb fit (mem_range.mp hi)).1
      (value_bounds (by omega) fit (mem_range.mp hi)).2
  rw [sum_add_distrib] at cap
  simp only [logPart, ← sum_mul]
  have px := pp.trans_le top
  have lg := Real.log_le_log (by positivity : 0 < (p:ℝ)) (Nat.cast_le (α:=ℝ) |>.mpr top)
  linarith only [mul_le_mul_of_nonneg_right cap (Real.log_natCast_nonneg p),
    firstPower_sum_le hb fit pr big, higherPowers_sum_le hb fit pr px, lg]

theorem smoothTotal_le (hb : b = 1 ∨ b = 3) (fit : 2*N ≤ X) (big : 3 ≤ K) (lt : K ≤ X)
    (hpc : ((primesLE X).card:ℝ)*Real.log X ≤ 2*X) :
    smoothTotal b N X ≤ N*primeSum (weight b K N) X + smallPrimeConstant K*X := by
  have bd := sum_le_sum (s:=primesLE X) fun p hp =>
    logPart_sum_le hb fit (prime_of_mem_primesLE hp) big (mem_primesLE.mp hp).1
  have truncate : (primesLE X).filter (· ≤ K) = primesLE K := by
    ext p
    simp only [mem_filter, mem_primesLE]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans lt, h.2⟩, h.1⟩⟩
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← sum_filter, truncate, sum_const, nsmul_eq_mul] at bd
  rw [smoothTotal]
  unfold smoothLog
  rw [sum_comm]
  unfold smallPrimeConstant mertens primeSum
  simp only [one_mul]
  linarith only [bd, hpc,
    mul_le_mul_of_nonneg_left (sum_log_div_sq_le X) (Nat.cast_nonneg (α:=ℝ) X)]

theorem primeSum_le (le : ∀ p, p.Prime → u p ≤ w p) (X : ℕ) : primeSum u X ≤ primeSum w X :=
  sum_le_sum fun p hp => le p (prime_of_mem_primesLE hp)

def primeLogTerm (b K N p i : ℕ) : ℝ :=
  if i%p ∈ shiftedRoots b K N p then Real.log p else 0

end
end B0141
