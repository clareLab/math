module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Module.NatInt

@[expose] public section

namespace B0198.Criteria

variable {R : Type*} [Ring R]

theorem pow_odd_of_sq {a t : R} (ht : a * a = 2 * t) (w : ℕ) :
    ∃ b d : R, (1 + 2 * a) ^ (2 * w + 1) = 1 + 2 * b ∧ b = a + 2 * d := by
  induction w with
  | zero => exact ⟨a, 0, by simp, by simp⟩
  | succ w ih =>
    obtain ⟨b, d, hb, rfl⟩ := ih
    refine ⟨a + 2 * d + 2 * (a + 2 * t) + 4 * ((a + 2 * d) * (a + 2 * t)),
      d + (a + 2 * t) + 2 * ((a + 2 * d) * (a + 2 * t)), ?_, by noncomm_ring⟩
    have e1 : (1 + 2 * a) * (1 + 2 * a) = 1 + 4 * a + 4 * (a * a) := by noncomm_ring
    rw [show 2 * (w + 1) + 1 = (2 * w + 1) + 2 by ring, pow_add, hb, sq, e1, ht]
    noncomm_ring

theorem one_add_mul_sq {c b : R} (hc : Commute c b) :
    (1 + c * b) ^ 2 = 1 + 2 * c * b + c * c * (b * b) := by
  calc (1 + c * b) ^ 2 = 1 + 2 * c * b + c * (b * c) * b := by noncomm_ring
    _ = 1 + 2 * c * b + c * c * (b * b) := by rw [← hc.eq]; noncomm_ring

theorem pow_two_pow_mul_of_sq {a t : R} (ht : a * a = 2 * t) {u : ℕ} (hu : Odd u) (v : ℕ) :
    ∃ b d : R, (1 + 2 * a) ^ (2 ^ v * u) = 1 + 2 ^ (v + 1) * b ∧ b = a + 2 * d := by
  induction v with
  | zero =>
    obtain ⟨w, rfl⟩ := hu
    obtain ⟨b, d, hb, hd⟩ := pow_odd_of_sq ht w
    exact ⟨b, d, by simpa using hb, hd⟩
  | succ v ih =>
    obtain ⟨b, d, hb, rfl⟩ := ih
    obtain ⟨s, hs⟩ : ∃ s, (a + 2 * d) * (a + 2 * d) = 2 * s := by
      refine ⟨t + a * d + d * a + 2 * (d * d), ?_⟩
      have e : (a + 2 * d) * (a + 2 * d) = a * a + 2 * (a * d + d * a + 2 * (d * d)) := by
        noncomm_ring
      rw [e, ht]
      noncomm_ring
    refine ⟨a + 2 * d + 2 ^ v * (2 * s), d + 2 ^ v * s, ?_, ?_⟩
    · rw [show 2 ^ (v + 1) * u = 2 ^ v * u * 2 by ring, pow_mul, hb,
        one_add_mul_sq ((Commute.ofNat_left 2 _).pow_left (v + 1)), hs]
      simp only [pow_succ]
      generalize (2 : R) ^ v = p
      noncomm_ring
    · generalize (2 : R) ^ v = p
      noncomm_ring

end B0198.Criteria
