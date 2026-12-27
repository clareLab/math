module

public import B0141.SecondMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter
open scoped Classical
noncomputable section

variable {b K N X z i : ℕ} {A R L E W C : ℝ}

def breakRatio : ℝ := 131/160

def smallPrimeWeight (L t : ℝ) := (t-L/5)^2/2

def largePrimeWeight (L : ℝ) (p : ℕ) :=
  Real.log p/2 + 9/80*L + 2/5*max 0 (Real.log p - breakRatio*L)

theorem largePrimeWeight_nonneg (pos : 0 ≤ L) (p : ℕ) : 0 ≤ largePrimeWeight L p := by
  have := Real.log_natCast_nonneg p
  unfold largePrimeWeight
  positivity

theorem largePrimeWeight_ge (p : ℕ) (L : ℝ) :
    Real.log p/2 + 9/80*L ≤ largePrimeWeight L p ∧ 9/10*Real.log p - 43/200*L
        ≤ largePrimeWeight L p := by
  unfold largePrimeWeight breakRatio
  constructor <;> linarith only [le_max_left (0:ℝ) (Real.log p-131/160*L),
    le_max_right (0:ℝ) (Real.log p-131/160*L)]

theorem weights_cover (pos : 0 ≤ L) (err : 0 ≤ E) (need : 2*L ≤ A+R+E) (k : ℕ)
    (l : R/2 + k*(9/80*L) ≤ W) (r : 9/10*R - k*(43/200*L) ≤ W) :
    L^2 ≤ smallPrimeWeight L A + L*W + L*E := by
  unfold smallPrimeWeight
  rcases le_or_gt k 1 with h|h
  · have tiny : (k:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_left need pos, mul_le_mul_of_nonneg_left r pos,
      mul_le_mul_of_nonneg_right tiny (sq_nonneg L), mul_nonneg pos err, sq_nonneg (A-11/10*L)]
  have some : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k from h)
  linarith only [mul_le_mul_of_nonneg_left need pos, mul_le_mul_of_nonneg_left l pos,
    mul_le_mul_of_nonneg_right some (sq_nonneg L), mul_nonneg pos err, sq_nonneg (A-7/10*L)]

def primeDivisorsIoc (b K N X z i : ℕ) :=
  (primesIoc z X).filter fun p => i%p ∈ shiftedRoots b K N p

def residual (b K N X i : ℕ) := smoothLog X (value b N i)-primeLogSum b K N X i

def largePrimeOffsets (b N X : ℕ) :=
  (range N).filter fun i => HasPrimeAbove X (value b N i)

theorem log_split (b K N X i : ℕ) (h : z ≤ X) :
    smallSum b K N z i + (∑ p ∈ primeDivisorsIoc b K N X z i, Real.log p) + residual b K N X i =
      smoothLog X (value b N i) := by
  have eq := sum_sdiff (primesLE_mono h) (f:=fun p => primeLogTerm b K N p i)
  unfold residual smallSum primeDivisorsIoc primesIoc
  rw [sum_filter]
  change _ + (∑ p ∈ primesLE X \ primesLE z, primeLogTerm b K N p i) + _ = _
  rw [add_comm _ (∑ p ∈ primesLE X \ primesLE z, _), eq]
  unfold primeLogSum primeLogTerm
  ring

theorem offset_weight_bound (hb : b = 1 ∨ b = 3) (K : ℕ) (fit : 2*N ≤ X) (h : z ≤ X) (hi : i < N)
    (pos : 0 ≤ L)
    (low : L ≤ Real.log N) :
    L^2 ≤ smallPrimeWeight L (smallSum b K N z i) + L*(∑ p ∈ primeDivisorsIoc b K N X z i,
        largePrimeWeight L p) +
      L*residual b K N X i + (if i ∈ largePrimeOffsets b N X then L^2 else 0) := by
  obtain ⟨px, le, _⟩ := value_log_bounds hb fit hi
  have nn : 0 ≤ residual b K N X i := sub_nonneg.mpr (primeLogSum_le b K X px)
  split
  · exact le_add_of_nonneg_left (add_nonneg
      (add_nonneg (by unfold smallPrimeWeight;positivity)
        (mul_nonneg pos (sum_nonneg fun p _ => largePrimeWeight_nonneg pos p))) (mul_nonneg pos nn))
  rename_i no
  have bad : ¬HasPrimeAbove X (value b N i) := fun k =>
    no (mem_filter.mpr ⟨mem_range.mpr hi, k⟩)
  rw [add_zero]
  let S := primeDivisorsIoc b K N X z i
  have l := sum_le_sum (s:=S) fun p _ => (largePrimeWeight_ge p L).1
  have r := sum_le_sum (s:=S) fun p _ => (largePrimeWeight_ge p L).2
  rw [sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul] at l
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at r
  exact weights_cover pos nn
    (by unfold S; rw [log_split _ _ _ _ _ h, smoothLog_eq px bad]; linarith) S.card l r

theorem sum_offset_weight_bound (hb : b = 1 ∨ b = 3) (K : ℕ) (fit : 2*N ≤ X) (h : z ≤ X)
    (pos : 0 ≤ L)
    (low : L ≤ Real.log N) :
    N*L^2 ≤ (∑ i ∈ range N, smallPrimeWeight L (smallSum b K N z i)) +
      L*(∑ i ∈ range N, ∑ p ∈ primeDivisorsIoc b K N X z i, largePrimeWeight L p) +
      L*(∑ i ∈ range N, residual b K N X i) + (largePrimeOffsets b N X).card*L^2 := by
  have s := sum_le_sum (s:=range N) fun i hi => offset_weight_bound hb K fit h
      (mem_range.mp hi) pos low
  have sub : largePrimeOffsets b N X ⊆ range N := filter_subset ..
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub,
    sum_const, nsmul_eq_mul] at s
  exact s

theorem center_bound {M : ℝ} (pos : 0 ≤ L) (low : 0 ≤ M) (high : M ≤ 0.50001*L) :
    (M^2+0.12501*L^2)-2*(L/5)*M+(L/5)^2 ≤ 2*0.10752*L^2 := by
  linarith only [sq_nonneg L, mul_nonneg (sub_nonneg.mpr high)
    (show 0 ≤ M+0.10001*L by positivity)]

theorem smallPrimeSum_le (hb : b = 1 ∨ b = 3) (N : ℕ) (big : 3 ≤ K) (pc : 1 ≤ C)
    (bound : ∀ X : ℕ, theta (fun _ => 1) X ≤ C*X) (strong : 1 ≤ L) (fit : z^2 ≤ N)
    (d : diagonalSum b z ≤ 0.12501*L^2) (cap : mertens (rootWeight b) z ≤ 0.50001*L) :
    (∑ i ∈ range N, smallPrimeWeight L (smallSum b K N z i)) ≤
      0.10752*N*L^2+(2*C^2+C)*N*L := by
  let M := primeSum (weight b K N) z
  have low : 0 ≤ M := sum_nonneg fun p _ => weight_nonneg b K N p
  have high : M ≤ 0.50001*L := by
    rw [mertens_rootWeight] at cap
    exact (primeSum_le (fun _ => weight_le_rootLogWeight hb N big) z).trans (by linarith only [cap])
  have ctr := center_bound (by linarith : 0 ≤ L) low high
  have s := second_moment hb N big bound fit
  have sqb := mul_le_mul_of_nonneg_left ctr (Nat.cast_nonneg (α:=ℝ) N)
  have pl : 0 < L := by linarith
  have cp : 0 < C := by linarith
  have t := mul_le_mul_of_nonneg_left (primeSum_weight_le hb N big bound z) pl.le
  have room := mul_le_mul_of_nonneg_left
    ((Nat.cast_le (α:=ℝ) |>.mpr ((Nat.le_self_pow (by decide : 2 ≠ 0) z).trans fit)))
    (mul_nonneg cp.le pl.le)
  have eq (x : ℝ) : smallPrimeWeight L x =
      (x^2-2*(L/5)*x+(L/5)^2)/2 := by unfold smallPrimeWeight;ring
  simp_rw [eq]
  rw [← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  unfold M at sqb
  linarith only [s, sqb, t, mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) N), room,
    mul_le_mul_of_nonneg_left strong (show 0 ≤ C^2*N by positivity),
    show 0 ≤ C*(N:ℝ)*L by positivity]

end
end B0141
