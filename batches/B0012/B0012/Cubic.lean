module

public import B0012.Outer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0012
open Statements Finset

variable {X : Finset ℕ} {q : Block} {a : Assignment} {d k : ℕ}

theorem cubic (k b : ℕ) (small : b ≤ k) :
    outerRadius k b 3 ≤ 57*(k+1)^3 := by
  have cap : radius b 3 ≤ 3*(k+1)^2 :=
    (count_order b 3).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have gap : (k + radius b 3)*2 + 1 ≤ 9*(k+1)^2 := by nlinarith
  unfold outerRadius
  rw [show 3-2 = (1:ℕ) by decide, pow_one]
  nlinarith only [Nat.mul_le_mul_left (k*2) gap, show 3 ≤ 3*(k+1)^2 by nlinarith,
    Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3)]

theorem width_three {f : CNF} (width : Width f 3) (cap : (X ∪ q.2).card ≤ k)
    (bad : Fails X q f.toFinset a) :
    ∃ I ⊆ vars f.toFinset, Disjoint I (remaining X q) ∧ I.card ≤ 57*(k+1)^3 ∧
      ∀ b : Assignment, (∀ i ∈ I, b i = a i) → Fails X q f.toFinset b := by
  obtain ⟨I, sub, dis, size, keep⟩ := fails_on_subcube width cap bad
  exact ⟨I, sub, dis, size.trans (cubic _ _ ((card_le_card subset_union_right).trans cap)), keep⟩

theorem upper (k : ℕ) : CertificateBound k (57*(k+1)^3) := by
  intro f Y X q a w _ closed cap bad
  obtain ⟨I, inside, away, size, keep⟩ := width_three w cap bad
  exact ⟨I, fun i hi => (mem_union.mp (closed (inside hi))).resolve_right
    (disjoint_left.mp away hi), size, keep⟩

theorem outer_order {k b d : ℕ} (width : 2 ≤ d) (cap : b ≤ k) :
    outerRadius k b d ≤
      (1 + 2 * (2 * d + 3) ^ (d - 2)) * d * (k + 1) ^ (1 + (d - 1) * (d - 2)) := by
  let L := (k+1)^(d-1)
  have grow : k+1 ≤ L := Nat.le_self_pow (by omega : d-1 ≠ 0) _
  have estimate : radius b d ≤ d * L :=
    (count_order b d).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have base : (k + radius b d)*2 + 1 ≤ (2*d+3)*L := by
    rw [add_mul (2*d), mul_assoc 2 d]
    omega
  have pow := Nat.pow_le_pow_left base (d-2)
  have pos : 1 ≤ L^(d-2)*(k+1) := by
    exact Nat.mul_pos (Nat.pow_pos (by omega : 0 < L)) (Nat.succ_pos _)
  have step : k*2 * ((k + radius b d)*2 + 1)^(d-2) ≤
      ((k+1)*2) * (((2*d+3)*L)^(d-2)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ k)) pow
  apply (Nat.mul_le_mul_right d (Nat.add_le_add pos step)).trans_eq
  rw [Nat.add_comm 1 ((d-1)*(d-2)), pow_succ, pow_mul, mul_pow]
  unfold L
  ring

theorem outer_certificates {f : CNF} (width : Width f d) (two : 2 ≤ d)
    (cap : (X ∪ q.2).card ≤ k) (bad : Fails X q f.toFinset a) :
    ∃ I ⊆ vars f.toFinset, Disjoint I (remaining X q) ∧
      I.card ≤ (1 + 2 * (2 * d + 3) ^ (d - 2)) * d * (k + 1) ^ (1 + (d - 1) * (d - 2)) ∧
      ∀ b : Assignment, (∀ i ∈ I, b i = a i) → Fails X q f.toFinset b := by
  obtain ⟨I, sub, dis, size, keep⟩ := fails_on_subcube width cap bad
  exact ⟨I, sub, dis, size.trans
    (outer_order two ((card_le_card subset_union_right).trans cap)), keep⟩

end B0012
