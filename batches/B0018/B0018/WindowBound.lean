module

public import B0018.DyadicBand
public import B0018.HalfSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat Statements
variable {n k h x : ℕ}

def factorPair (x : ℕ) : Pair := (x.minFac, cofactor x)

structure WindowPoint (n k h : ℕ) (z : Pair) : Prop where
  low : n < 2^k*z.1
  left : z.1 ≤ n
  right : n < z.2
  lower : n^2 < z.1*z.2
  upper : z.1*z.2 ≤ n^2+2*n
  live : RoughPair (2^h) z

theorem dyadic_sum {S : Finset Pair} {fee bound : ℕ}
    (live : ∀ z ∈ S, WindowPoint n k h z)
    (pay : ∀ j ≤ k, ∀ T ⊆ S, (∀ z ∈ T, BandPoint n (2^j) z.1 z.2 ∧ RoughPair (2^h) z) →
      fee*T.card ≤ bound) :
    fee*S.card ≤ k*bound := by
  induction k generalizing S with
  | zero =>
    have empty : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have p := live z hz
      exact (not_lt_of_ge p.left) (by simpa using p.low)
    simp [empty]
  | succ k ih =>
    let earlier (z : Pair) := n < 2^k*z.1
    have old : fee*(S.filter earlier).card ≤ k*bound := by
      apply ih
      · intro z hz
        obtain ⟨hz, lt⟩ := mem_filter.mp hz
        have p := live z hz
        exact ⟨lt, p.left, p.right, p.lower, p.upper, p.live⟩
      exact fun j le T sub => pay j (Nat.le_succ_of_le le) T (sub.trans (filter_subset _ _))
    have last : fee*(S.filter (fun z => ¬ earlier z)).card ≤ bound := by
      apply pay (k+1) le_rfl _ (filter_subset _ _)
      intro z hz
      obtain ⟨hz, hi⟩ := mem_filter.mp hz
      have p := live z hz
      refine ⟨⟨p.low, ?_, p.left, p.right, p.lower, p.upper⟩, p.live⟩
      rw [pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left 2 (le_of_not_gt hi)
    rw [← card_filter_add_card_filter_not earlier, mul_add, Nat.succ_mul]
    exact Nat.add_le_add old last

theorem dyadic_bound {S : Finset Pair} (room : 2^(10*k+72*h) ≤ n)
    (live : ∀ z ∈ S, WindowPoint n k h z) :
    h^2*S.card ≤ 3276*k*n := by
  rw [show 3276*k*n = k*(3276*n) by ring]
  apply dyadic_sum live
  intro j le T _
  have area : (2^j)^10*(2^h)^72 ≤ n := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans room
  exact dyadic_band_bound (by positivity) area

theorem factorPair_mem (room : 2^(k+h) ≤ n) (hx : x ∈ roughComposites n (n / 2 ^ k)) :
    WindowPoint n k h (factorPair x) := by
  obtain ⟨hx, composite⟩ := mem_filter.mp hx
  obtain ⟨win, large⟩ := mem_filter.mp hx
  obtain ⟨lo, hi⟩ := mem_Ioo.mp win
  have pos := (show 0 < 2^(k+h) by positivity).trans_le room
  have one : 1 < x := by nlinarith
  have prime := minFac_prime (ne_of_gt one)
  have small : x.minFac ≤ n := by
    have := minFac_sq_le_self (by omega : 0 < x) composite
    nlinarith
  have big : n < cofactor x := by
    by_contra! h
    have := Nat.mul_le_mul small h
    rw [minFac_mul_cofactor] at this
    nlinarith
  have le : x.minFac ≤ (cofactor x).minFac :=
    minFac_le_of_dvd (minFac_prime (by omega : cofactor x ≠ 1)).two_le
      ((minFac_dvd (cofactor x)).trans (Nat.div_dvd_of_dvd (minFac_dvd x)))
  have strict : n < 2^k*x.minFac := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp large
  rw [pow_add] at room
  have gt := Nat.lt_of_mul_lt_mul_left (room.trans_lt strict)
  refine ⟨strict, small, big, ?_, ?_, ?_, gt.trans_le le⟩
  · simpa only [factorPair, minFac_mul_cofactor]
  · simp only [factorPair, minFac_mul_cofactor]
    nlinarith
  · simpa only [factorPair, prime.minFac_eq]

theorem factorPair_injective : Function.Injective factorPair := by
  intro x y eq
  simpa only [factorPair, minFac_mul_cofactor] using congrArg (fun z : Pair => z.1*z.2) eq

theorem rough_composite_bound (room : 2^(10*k+72*h) ≤ n) :
    h^2*(roughComposites n (n / 2 ^ k)).card ≤ 3276*k*n := by
  have area : 2^(k+h) ≤ n := (Nat.pow_le_pow_right (by decide) (by omega)).trans room
  rw [← card_image_of_injective (roughComposites n (n / 2 ^ k)) factorPair_injective]
  apply dyadic_bound room
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  exact factorPair_mem area hx

end B0018
