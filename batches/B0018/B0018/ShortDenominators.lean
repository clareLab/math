module

public import B0018.LargeDenominators
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat
variable {n C Q a b r s x y h : ℕ} {S : Finset Pair}

theorem BandPoint.antichain (p : BandPoint n C r s) (q : BandPoint n C x y)
    (lt : r < x) : y ≤ s := by
  by_contra! gt
  have large : 2*n < r+s := by
    by_contra! le
    nlinarith only [p.lower, Nat.pow_le_pow_left le 2,
      show 4*r*s ≤ (r+s)^2 by nlinarith [sq_nonneg ((r:ℤ)-(s:ℤ))]]
  have inc : (r+1)*(s+1) ≤ x*y := Nat.mul_le_mul lt gt
  nlinarith only [inc, large, p.lower, q.upper]

theorem recover (p : BandPoint n C r s) (q : BandPoint n C x y) (pa : 0 < a) (pb : 0 < b)
    (same : approxError a b r s = approxError a b x y) : (r, s) = (x, y) := by
  unfold approxError at same
  rcases lt_trichotomy r x with lt|eq|gt
  · have l : (a:ℤ)*r < (a:ℤ)*x := by exact_mod_cast Nat.mul_lt_mul_of_pos_left lt pa
    have u : (b:ℤ)*y ≤ (b:ℤ)*s := by exact_mod_cast Nat.mul_le_mul_left b (p.antichain q lt)
    omega
  · rw [eq] at same
    have e : (b:ℤ)*s = (b:ℤ)*y := by omega
    have : s = y := by exact_mod_cast mul_left_cancel₀ (by omega : (b:ℤ) ≠ 0) e
    rw [eq, this]
  · have l : (a:ℤ)*x < (a:ℤ)*r := by exact_mod_cast Nat.mul_lt_mul_of_pos_left gt pa
    have u : (b:ℤ)*s ≤ (b:ℤ)*y := by exact_mod_cast Nat.mul_le_mul_left b (q.antichain p gt)
    omega

private theorem exists_smallDenominator_approx (p : BandPoint n C r s) (pq : 0 < Q)
    (short : ¬ LargeDenominatorApprox h Q (r, s)) :
    ∃ a b, 0 < a ∧ 0 < b ∧ b < (2^h)^8 ∧ a ≤ 4*C^2*(2^h)^8 ∧
      |approxError a b r s| ≤ (↑(n/Q):ℤ) := by
  obtain ⟨a, b, pa, pb, den, co, close⟩ :=
    exists_coprime_dirichletApprox p.rpos pq (p.left.trans_lt p.right)
  have small : b < (2^h)^8 := lt_of_not_ge fun big => short ⟨a, b, pb, den, co, close, big⟩
  have err : |approxError a b r s| ≤ (↑(r/Q):ℤ) := by
    rw [← Int.natCast_natAbs, Int.ofNat_le, Nat.le_div_iff_mul_le pq]
    unfold DirichletApprox at close
    rw [← Int.natCast_natAbs] at close
    exact_mod_cast close
  refine ⟨a, b, pa, pb, small, ?_, err.trans (by exact_mod_cast Nat.div_le_div_right p.left)⟩
  have diff : a*r ≤ b*s+r := by
    have t : approxError a b r s ≤ (r:ℤ) := (le_abs_self _).trans
      (err.trans (by exact_mod_cast Nat.div_le_self r Q))
    unfold approxError at t
    have k : (a:ℤ)*r ≤ (b:ℤ)*s+r := by omega
    exact_mod_cast k
  have pc := p.cpos
  apply Nat.le_of_mul_le_mul_right _ p.rpos
  calc
    _ ≤ b*s+r := diff
    _ ≤ b*(3*C*(C*r)) + b*C^2*r := Nat.add_le_add
      (Nat.mul_le_mul_left b (p.height.trans (Nat.mul_le_mul_left (3*C) p.low.le)))
      (Nat.le_mul_of_pos_left _ (by positivity))
    _ = 4*C^2*b*r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small.le)

theorem short_count (pq : 0 < Q)
    (hS : ∀ z ∈ S, BandPoint n C z.1 z.2 ∧ ¬ LargeDenominatorApprox h Q z) :
    S.card ≤ 4*C^2*(2^h)^8 * ((2^h)^8 * (2*(n/Q)+1)) := by
  choose! a b pa pb small bound err using
    (fun z hz => exists_smallDenominator_approx (hS z hz).1 pq (hS z hz).2)
  let d (z : Pair) := approxError (a z) (b z) z.1 z.2
  let f (z : Pair) := (a z, b z, (d z + (↑(n/Q):ℤ)).toNat)
  let T := Icc 1 (4*C^2*(2^h)^8) ×ˢ range ((2^h)^8) ×ˢ range (2*(n/Q)+1)
  have inside : Set.MapsTo f (↑S) (↑T) := by
    intro z hz
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨pa z hz, bound z hz⟩,
      mem_product.mpr ⟨mem_range.mpr (small z hz), mem_range.mpr ?_⟩⟩
    have e : |d z| ≤ (↑(n/Q):ℤ) := err z hz
    simp only [f]
    rw [abs_le] at e
    omega
  have inj : Set.InjOn f (↑S) := by
    intro z hz w hw eq
    simp only [f, Prod.mk.injEq] at eq
    obtain ⟨e₁, e₂, e₃⟩ := eq
    have l : |d z| ≤ (↑(n/Q):ℤ) := err z hz
    have r : |d w| ≤ (↑(n/Q):ℤ) := err w hw
    rw [abs_le] at l r
    have same : d z = d w := by omega
    unfold d at same
    rw [← e₁, ← e₂] at same
    exact recover (hS z hz).1 (hS w hw).1 (pa z hz) (pb z hz) same
  simpa [T] using card_le_card_of_injOn f inside inj

end B0018
