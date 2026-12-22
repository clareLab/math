module

public import B0018.HyperbolaBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat
variable {n C Q a b r s h : ℕ} {S : Finset Pair}

def LargeDenominatorApprox (h Q : ℕ) (z : Pair) : Prop :=
  ∃ a b, 0 < b ∧ b ≤ Q ∧ a.Coprime b ∧ DirichletApprox Q z.1 z.2 a b ∧ (2^h)^8 ≤ b

theorem segment_bound (base : BandPoint n C r s) (hsize : C^2*Q^4 ≤ n)
    (pb : 0 < b) (den : b ≤ Q) (co : a.Coprime b)
    (close : DirichletApprox Q r s a b) (wide : (2^h)^8 ≤ b)
    (hS : ∀ z ∈ S, BandPoint n C z.1 z.2 ∧ RoughPair (2^h) z ∧ r ≤ z.1 ∧ z.1 < r+b*Q) :
    h^2*S.card ≤ 1088*C*(b*Q) := by
  let c := (a:ℤ)*r+b*s-8*C*b
  have pc := base.cpos
  have width : (2^h)^8 ≤ 17*C*b := wide.trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [show 1088*C*(b*Q) = 64*(17*C*b)*Q by ring]
  apply residueInjective_sieve_bound (shear_residueInjective co r c) width (wide.trans den)
    (fun z hz => (hS z hz).2.1)
  intro z hz
  obtain ⟨reg, _, lo, hi⟩ := hS z hz
  obtain ⟨low, high⟩ := abs_le.mp (straighten base reg hsize den close lo hi)
  apply shear_covers co pb (by exact_mod_cast lo) (by exact_mod_cast hi)
  · unfold c
    linarith only [low]
  · unfold c
    push_cast
    linarith only [high, show (0:ℤ) < (C:ℤ)*b by positivity]

theorem sweep_bound {A c : ℕ}
    (piece : ∀ p ∈ S, ∃ d : ℕ, 0 < d ∧ C*(p.1+d) ≤ 3*n ∧
      ∀ T ⊆ S, (∀ z ∈ T, p.1 ≤ z.1 ∧ z.1 < p.1+d) → c*T.card ≤ A*C*d)
    (L : ℕ) (start : ∀ z ∈ S, L ≤ z.1) (hL : C*L ≤ 3*n) :
    c*S.card + A*C*L ≤ A*(3*n) := by
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty | ne
    · rw [empty, card_empty, mul_zero, zero_add, mul_assoc]
      exact Nat.mul_le_mul_left _ hL
    obtain ⟨p, hp, minimal⟩ := S.exists_min_image Prod.fst ne
    obtain ⟨d, pos, endpt, localBound⟩ := piece p hp
    let before (z : Pair) := z.1 < p.1+d
    have inFirst : before p := Nat.lt_add_of_pos_right pos
    have sub : S.filter (fun z => ¬ before z) ⊂ S :=
      ⟨filter_subset _ _, fun hsub => (mem_filter.mp (hsub hp)).2 inFirst⟩
    have tail := ih _ sub (fun z hz => by
      obtain ⟨l, pl, hl, t⟩ := piece z (sub.1 hz)
      exact ⟨l, pl, hl, fun T hT => t T (hT.trans sub.1)⟩)
      (p.1+d) (fun z hz => le_of_not_gt (mem_filter.mp hz).2) endpt
    have front := localBound (S.filter before) (filter_subset ..) (fun z hz =>
      ⟨minimal z (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩)
    rw [← card_filter_add_card_filter_not before, mul_add]
    linarith only [front, tail, Nat.mul_le_mul_left (A*C) (start p hp)]

theorem largeDenominatorApprox_count (hsize : C^2*Q^4 ≤ n)
    (hS : ∀ z ∈ S, BandPoint n C z.1 z.2 ∧ RoughPair (2^h) z ∧ LargeDenominatorApprox h Q z) :
    h^2*S.card ≤ 3264*n := by
  rw [show 3264*n = 1088*(3*n) by ring, ← Nat.add_zero (h^2*S.card)]
  apply sweep_bound (C := C) _ 0 (by simp) (by simp)
  intro p hp
  obtain ⟨base, _, a, b, pb, den, co, close, wide⟩ := hS p hp
  have pq := pb.trans_le den
  have le : b*Q ≤ Q^4 :=
    (Nat.mul_le_mul_right _ den).trans (by
      rw [← sq]; exact Nat.pow_le_pow_right pq (by decide))
  have stretch := (Nat.mul_le_mul_left C le).trans ((base.scale hsize).trans base.left)
  refine ⟨b*Q, by positivity, by rw [mul_add]; linarith only [stretch, base.high], ?_⟩
  intro T sub bounds
  exact segment_bound base hsize pb den co close wide fun z hz =>
    ⟨(hS z (sub hz)).1, (hS z (sub hz)).2.1, bounds z hz⟩

end B0018
