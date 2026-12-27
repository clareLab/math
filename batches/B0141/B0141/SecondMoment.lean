module

public import B0141.LogMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter
open scoped Classical
noncomputable section

variable {b K N X p q z : ℕ} {C a : ℝ}

theorem jointResidueOffsets_card_le (N : ℕ) (hp : 0 < p) (hq : 0 < q) (cop : p.Coprime q)
    (S T : Finset ℕ) :
    ((jointResidueOffsets N p q S T).card:ℝ) ≤ S.card*T.card*((N:ℝ)/(p*q)+1) := by
  let U := (S ×ˢ T) ×ˢ range (N/(p*q)+1)
  have bd : (jointResidueOffsets N p q S T).card ≤ U.card := by
    refine card_le_card_of_injOn (fun i => ((i%p, i%q), i/(p*q))) ?_ ?_
    · intro i hi
      obtain ⟨le, k⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨mem_product.mpr k, mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp le).le))⟩
    intro i _ j _ eq
    obtain ⟨a, b⟩ := Prod.mk.inj eq
    have same : i%(p*q) = j%(p*q) :=
      (Nat.modEq_and_modEq_iff_modEq_mul cop).mp (Prod.mk.inj a)
    have hModAddDiv := Nat.mod_add_div i (p*q)
    rw [same, b, Nat.mod_add_div] at hModAddDiv
    exact hModAddDiv.symm
  unfold U at bd
  rw [card_product, card_product, card_range] at bd
  have cmp : (↑(N/(p*q)):ℝ) ≤ N/(p*q:ℝ) :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N (p*q))
  exact (Nat.cast_le.mpr bd).trans (by push_cast;gcongr)

theorem sum_primeLogTerm (b K N : ℕ) (_pr : p.Prime) :
    (∑ i ∈ range N, primeLogTerm b K N p i) =
      (residueOffsets N p (shiftedRoots b K N p)).card*Real.log p := by
  rw [residueOffsets, ← nsmul_eq_mul, ← sum_const, sum_filter]
  rfl

theorem weight_le_sum_primeLogTerm (hb : b = 1 ∨ b = 3) (N : ℕ) (big : 3 ≤ K) (pr : p.Prime) :
    N*weight b K N p ≤ (∑ i ∈ range N, primeLogTerm b K N p i) + 2*Real.log p := by
  have cmp := residueOffsets_card_ge N pr.pos (shiftedRoots_subset b K N p)
  rw [sum_primeLogTerm b K N pr, weight]
  have lg := Real.log_natCast_nonneg p
  linarith only [mul_le_mul_of_nonneg_right cmp lg,
    mul_le_mul_of_nonneg_right ((shiftedRoots_card_le hb N big pr).trans (rootWeight_le_two ..)) lg,
    show (N:ℝ)*((shiftedRoots b K N p).card*Real.log p/p) =
      N/(p:ℝ)*(shiftedRoots b K N p).card*Real.log p by ring]

theorem sum_primeLogTerm_mul_le (hb : b = 1 ∨ b = 3) (N : ℕ) (big : 3 ≤ K) (pr : p.Prime)
    (qr : q.Prime) :
    (∑ i ∈ range N, primeLogTerm b K N p i * primeLogTerm b K N q i) ≤
      N*weight b K N p*weight b K N q + 4*Real.log p*Real.log q +
      (if q = p then N*rootLogWeight b p*Real.log p else 0) := by
  have a := (shiftedRoots_card_le hb N big pr).trans (rootWeight_le_two ..)
  have bq := (shiftedRoots_card_le hb N big qr).trans (rootWeight_le_two ..)
  have u := Real.log_natCast_nonneg p
  have v := Real.log_natCast_nonneg q
  have pp := pr.pos
  have pq := qr.pos
  by_cases same : q = p
  · subst q
    have eq (i : ℕ) :
        primeLogTerm b K N p i * primeLogTerm b K N p i = primeLogTerm b K N p i*Real.log p := by
      unfold primeLogTerm
      split <;> simp
    simp_rw [eq]
    rw [← sum_mul, sum_primeLogTerm b K N pr, ite_true]
    have bd := mul_le_mul_of_nonneg_right (residueOffsets_card_le N pp (shiftedRoots b K N p))
      (sq_nonneg (Real.log p))
    have cap := mul_le_mul_of_nonneg_left (weight_le_rootLogWeight hb N big pr)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) u)
    unfold weight at cap
    have id : ((shiftedRoots b K N p).card:ℝ)*(N/(p:ℝ)+1)*Real.log p^2 =
        N*Real.log p*((shiftedRoots b K N p).card*Real.log p/p) +
          (shiftedRoots b K N p).card*Real.log p^2 := by ring
    linarith only [bd, cap, id, mul_le_mul_of_nonneg_right a (sq_nonneg (Real.log p)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg (weight b K N p)), sq_nonneg (Real.log p)]
  have eq : (∑ i ∈ range N, primeLogTerm b K N p i * primeLogTerm b K N q i) =
      (jointResidueOffsets N p q (shiftedRoots b K N p) (shiftedRoots b K N q)).card*
        (Real.log p*Real.log q) := by
    rw [jointResidueOffsets, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i%p ∈ shiftedRoots b K N p <;> by_cases k : i%q ∈ shiftedRoots b K N q <;>
      simp [h, k, primeLogTerm]
  rw [eq, ite_eq_right same, add_zero]
  apply (mul_le_mul_of_nonneg_right (jointResidueOffsets_card_le N pp pq
    ((Nat.coprime_primes pr qr).mpr (Ne.symm same)) _ _) (mul_nonneg u v)).trans
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul a bq (Nat.cast_nonneg _) (by norm_num))
    (mul_nonneg u v)
  unfold weight
  rw [show (N:ℝ)*((shiftedRoots b K N p).card*Real.log p/p)*
      ((shiftedRoots b K N q).card*Real.log q/q) =
    (N:ℝ)/(p*q:ℝ)*((shiftedRoots b K N p).card*(shiftedRoots b K N q).card:ℝ)*
      (Real.log p*Real.log q) by ring]
  linarith only [hi]

def smallSum (b K N z i : ℕ) :=
  ∑ p ∈ primesLE z, primeLogTerm b K N p i

def diagonalSum (b z : ℕ) := ∑ p ∈ primesLE z, rootLogWeight b p*Real.log p

theorem primeSum_weight_le (hb : b = 1 ∨ b = 3) (N : ℕ) (big : 3 ≤ K)
    (bound : ∀ X : ℕ, theta (fun _ => 1) X ≤ C*X)
    (z : ℕ) :
    N*primeSum (weight b K N) z ≤ (∑ i ∈ range N, smallSum b K N z i) + 2*C*z := by
  have cmp := sum_le_sum (s:=primesLE z) fun p hp =>
    weight_le_sum_primeLogTerm hb N big (prime_of_mem_primesLE hp)
  rw [← mul_sum, sum_add_distrib, sum_comm, ← mul_sum] at cmp
  have cap := bound z
  simp only [theta, one_mul] at cap
  exact cmp.trans (add_le_add le_rfl (by rw [mul_assoc];gcongr))

theorem second_moment (hb : b = 1 ∨ b = 3) (N : ℕ) (big : 3 ≤ K)
    (bound : ∀ X : ℕ, theta (fun _ => 1) X ≤ C*X)
    (fit : z^2 ≤ N) :
    ∑ i ∈ range N, smallSum b K N z i^2 ≤
      N*(primeSum (weight b K N) z)^2 + N*diagonalSum b z + 4*C^2*N := by
  let S := primesLE z
  have eq : ∑ i ∈ range N, smallSum b K N z i^2 =
      ∑ p ∈ S, ∑ q ∈ S, ∑ i ∈ range N, primeLogTerm b K N p i * primeLogTerm b K N q i := by
    simp only [smallSum, sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [eq]
  apply (sum_le_sum (s:=S) fun p hp => sum_le_sum (s:=S) fun q hq =>
    sum_primeLogTerm_mul_le hb N big (prime_of_mem_primesLE hp) (prime_of_mem_primesLE hq)).trans
  have same (p : ℕ) (hp : p ∈ S) :
      ∑ q ∈ S, (if q = p then N*rootLogWeight b p*Real.log p else 0) =
        N*rootLogWeight b p*Real.log p := by
    rw [sum_ite_eq', ite_eq_left hp]
  simp only [sum_add_distrib, ← mul_sum]
  rw [sum_congr rfl same, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum]
  have low := sum_nonneg (s:=S) fun p _ => Real.log_natCast_nonneg p
  have cap : ∑ p ∈ S, Real.log p ≤ C*z := by simpa only [theta, one_mul] using bound z
  have sqb := pow_le_pow_left₀ low cap 2
  rw [mul_pow] at sqb
  have le : (z:ℝ)^2 ≤ N := by exact_mod_cast fit
  unfold diagonalSum primeSum
  unfold S at *
  rw [mul_sum (a:=(N:ℝ)) (s:=primesLE z) (f:=fun p => rootLogWeight b p*Real.log p)]
  simp_rw [← mul_assoc (N:ℝ)]
  linarith only [sqb.trans (mul_le_mul_of_nonneg_left le (sq_nonneg C))]

theorem sum_residual_le (hb : b = 1 ∨ b = 3) (fit : 2*N ≤ X) (big : 3 ≤ K) (lo : K ≤ X)
    (hpc : ((primesLE X).card:ℝ)*Real.log X ≤ 2*X) (bound : ∀ X : ℕ, theta (fun _ => 1) X ≤ C*X) :
    ∑ i ∈ range N, (smoothLog X (value b N i)-primeLogSum b K N X i) ≤
      (smallPrimeConstant K+2*C)*X := by
  rw [sum_sub_distrib]
  have bd := primeSum_weight_le hb N big bound X
  change smoothTotal b N X - ∑ i ∈ range N, smallSum b K N X i ≤ _
  linarith only [bd, smoothTotal_le hb fit big lo hpc]

def logRatioPrimeSum (u : ℕ → ℝ) (N : ℕ) :=
  ∑ p ∈ primesLE N, u p*(Real.log N-Real.log p)

theorem mertens_rootWeight (b X : ℕ) : mertens (rootWeight b) X = 1+primeSum
    (rootLogWeight b) X := rfl

theorem primeSum_rootLogWeight_bounds (hb : b = 1 ∨ b = 3) {ε : ℝ} (pos : 0 < ε) (small : ε < 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
      (1-ε)*Real.log (↑(n+1:ℕ)) ≤ primeSum (rootLogWeight b) n + C ∧
      primeSum (rootLogWeight b) n ≤ (1+ε)*Real.log n + C := by
  obtain ⟨L, h⟩ := eventually_atTop.mp ((rootWeight_hasWeightedPNT hb).eventually_mertens_bounds
    (by linarith : 0 < ε/2) (by linarith))
  let C := mertens (rootWeight b) L+Real.log (↑(L+1:ℕ))
  have hg := Real.log_natCast_nonneg (L+1)
  have high := (rootWeight_hasWeightedPNT hb).one L
  have one : 1 ≤ C := by unfold C;linarith
  refine ⟨C, one, fun n => ?_⟩
  rcases le_or_gt L n with le|lt
  · have cap := h n le
    rw [mertens_rootWeight] at cap
    constructor <;> linarith only [cap, one]
  have low := Real.log_natCast_nonneg (n+1)
  have step := Real.log_le_log (by positivity : 0 < (↑(n+1:ℕ):ℝ))
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.add_le_add_right lt.le 1))
  have big := (rootWeight_hasWeightedPNT hb).mono lt.le
  have start := (rootWeight_hasWeightedPNT hb).one n
  unfold C
  rw [mertens_rootWeight] at big start
  constructor <;> linarith only [step, big, start, hg, high, mul_nonneg pos.le low,
    mul_nonneg (show 0 ≤ 1+ε by linarith) (Real.log_natCast_nonneg n)]

theorem logRatioPrimeSum_succ (u : ℕ → ℝ) (n : ℕ) :
    logRatioPrimeSum u (n+1) = logRatioPrimeSum u n +
      primeSum u n*(Real.log (↑(n+1:ℕ))-Real.log n) := by
  have miss : n+1 ∉ primesLE n := fun h => (Nat.lt_succ_self _).not_ge (mem_primesLE.mp h).1
  unfold logRatioPrimeSum primeSum
  rw [primesLE_succ]
  split <;>
    simp only [sum_insert miss, sub_self, mul_zero, zero_add, sum_mul, ← sum_add_distrib] <;>
    exact sum_congr rfl fun p _ => by ring

theorem logRatioPrimeSum_ge (u : ℕ → ℝ) (pa : 0 ≤ a)
    (low : ∀ n : ℕ, a*Real.log (↑(n+1:ℕ)) ≤ primeSum u n + C) (pos : 0 < N) :
    a/2*Real.log N^2 ≤ logRatioPrimeSum u N+C*Real.log N := by
  induction N, pos using Nat.le_induction with
  | base => simp [logRatioPrimeSum]
  | succ n hn ih =>
    have step := Real.log_le_log (by exact_mod_cast hn : (0:ℝ) < n)
      (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_succ n))
    have gain := mul_le_mul_of_nonneg_right (low n) (sub_nonneg.mpr step)
    rw [logRatioPrimeSum_succ]
    linarith only [ih, gain, mul_nonneg pa (sq_nonneg (Real.log (↑(n+1:ℕ))-Real.log n))]

theorem diagonalSum_le (hb : b = 1 ∨ b = 3) :
    ∀ᶠ z : ℕ in atTop, diagonalSum b z ≤ 0.50001*Real.log z^2 := by
  obtain ⟨A, _, law⟩ :=
    primeSum_rootLogWeight_bounds hb (by norm_num : (0:ℝ) < 0.000001) (by norm_num)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_log_nat.eventually (eventually_ge_atTop (1000000*A))] with z pos high
  have lg := Real.log_natCast_nonneg z
  have bd := logRatioPrimeSum_ge (rootLogWeight b) (by norm_num : (0:ℝ) ≤ 1-0.000001)
      (fun n => (law n).1) pos
  have eq : logRatioPrimeSum (rootLogWeight b) z =
      primeSum (rootLogWeight b) z * Real.log z-diagonalSum b z := by
    simp only [logRatioPrimeSum, mul_sub, sum_sub_distrib, primeSum, sum_mul, diagonalSum]
  rw [eq] at bd
  linarith only [bd, mul_le_mul_of_nonneg_right (law z).2 lg,
    mul_le_mul_of_nonneg_right high lg, sq_nonneg (Real.log z)]

end
end B0141
