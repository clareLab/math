module

public import B0073.Statements.Main
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace B0073

def pairingSum (F : Type*) [Field F] (s u v : ℕ) : F :=
  if (u = s - 1 ∧ v = s - 1) ∨ (u = 2 * s - 2 ∧ v = 2 * s - 2) then -1 else 0

open Finset Polynomial

variable {F : Type*} [Field F] [Fintype F]

theorem sum_pow_eq (n : ℕ) :
    ∑ z : F, z ^ n = if 0 < n ∧ Fintype.card F - 1 ∣ n then -1 else 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hφ : univ.map ⟨fun x : Fˣ => (x : F), Units.val_injective⟩ = univ \ {0} := by
    ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, mem_sdiff,
      mem_singleton]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.ne_zero, fun h => ⟨Units.mk0 x h, rfl⟩⟩
  calc ∑ z : F, z ^ n = ∑ x ∈ univ \ {(0 : F)}, x ^ n := by
        rw [← sum_sdiff ({0} : Finset F).subset_univ, sum_singleton, zero_pow hn.ne', add_zero]
    _ = ∑ x : Fˣ, ((x : F) ^ n) := by rw [← hφ, sum_map]; rfl
    _ = _ := by rw [FiniteField.sum_pow_units]; simp [hn]

theorem two_le_of_eq_ringChar_pow {s : ℕ} (hs : ∃ e, 0 < e ∧ s = ringChar F ^ e) : 2 ≤ s := by
  obtain ⟨e, he, rfl⟩ := hs
  have hp := CharP.char_is_prime F (ringChar F)
  exact hp.two_le.trans (le_self_pow hp.one_lt.le he.ne')

theorem sub_pow_of_eq_ringChar_pow {R : Type*} [CommRing R] [CharP R (ringChar F)] {s : ℕ}
    (hs : ∃ e, 0 < e ∧ s = ringChar F ^ e) (x y : R) : (x - y) ^ s = x ^ s - y ^ s := by
  obtain ⟨e, he, rfl⟩ := hs
  have := Fact.mk (CharP.char_is_prime F (ringChar F))
  exact sub_pow_char_pow x y e

theorem neg_one_pow_eq_neg_one {R : Type*} [CommRing R] [CharP R (ringChar F)] {s : ℕ}
    (hs : ∃ e, 0 < e ∧ s = ringChar F ^ e) : (-1 : R) ^ s = -1 := by
  have h2 := two_le_of_eq_ringChar_pow hs
  have := sub_pow_of_eq_ringChar_pow (R := R) hs 0 1
  simpa [zero_pow (by omega : s ≠ 0)] using this

theorem neg_one_pow_of_eq_ringChar_pow {s : ℕ} (hs : ∃ e, 0 < e ∧ s = ringChar F ^ e) :
    (-1 : F) ^ (s - 1) = 1 := by
  have h2 := two_le_of_eq_ringChar_pow hs
  have h : (-1 : F) ^ s = -1 := neg_one_pow_eq_neg_one hs
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ s), pow_succ, mul_neg_one, neg_inj] at h
  exact h

theorem choose_eq_zero_of_eq_ringChar_pow {s v : ℕ} (hs : ∃ e, 0 < e ∧ s = ringChar F ^ e)
    (h₁ : s ≤ v) (h₂ : v ≤ 2 * s - 2) : (v.choose (s - 1) : F) = 0 := by
  have h2 := two_le_of_eq_ringChar_pow hs
  have hX : ((X : F[X]) + 1) ^ s = X ^ s + 1 := by
    have := sub_pow_of_eq_ringChar_pow (R := F[X]) hs X (-1)
    rwa [sub_neg_eq_add, neg_one_pow_eq_neg_one hs, sub_neg_eq_add] at this
  rw [← coeff_X_add_one_pow F v (s - 1), ← Nat.add_sub_cancel' h₁, pow_add, hX, add_mul,
    one_mul, coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), coeff_X_add_one_pow,
    Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_add]

theorem pairing_condition_iff {s u m : ℕ} (hs : 2 ≤ s) (hu : u ≤ 2 * s - 2)
    (hm : m ≤ 2 * s - 2) :
    (0 < s * u + m ∧ s ^ 2 - 1 ∣ s * u + m) ↔
      (u = s - 1 ∧ m = s - 1) ∨ (u = 2 * s - 2 ∧ m = 2 * s - 2) := by
  rw [sq]
  have e2 : s * (2 * s) = 2 * (s * s) := by ring
  have hE := Nat.mul_le_mul_left s (show u + 2 ≤ 2 * s by omega)
  rw [mul_add, e2] at hE
  have h4 := Nat.mul_le_mul hs hs
  have hs1 : s * (s - 1) + s = s * s := by
    have : s * (s - 1 + 1) = s * s := by rw [Nat.sub_add_cancel (by omega)]
    rwa [mul_add, mul_one] at this
  have hs2 : s * (2 * s - 2) + s * 2 = 2 * (s * s) := by
    have : s * (2 * s - 2 + 2) = 2 * (s * s) := by rw [Nat.sub_add_cancel (by omega), e2]
    rwa [mul_add] at this
  constructor
  · rintro ⟨hpos, k, hk⟩
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · omega
      · exact h
    have hk2 : k ≤ 2 := by
      refine Nat.le_of_mul_le_mul_left (c := s * s - 1) ?_ (by omega)
      omega
    interval_cases k
    · rcases Nat.lt_or_ge u (s - 1) with h | h
      · have := Nat.mul_le_mul_left s (show u + 2 ≤ s by omega)
        rw [mul_add] at this
        omega
      rcases Nat.lt_or_ge (s - 1) u with h' | h'
      · have := Nat.mul_le_mul_left s (show s ≤ u by omega)
        omega
      have hu' : u = s - 1 := le_antisymm h' h
      subst hu'
      left; omega
    · rcases Nat.lt_or_ge u (2 * s - 2) with h | h
      · have := Nat.mul_le_mul_left s (show u + 3 ≤ 2 * s by omega)
        rw [mul_add, e2] at this
        omega
      have hu' : u = 2 * s - 2 := le_antisymm hu h
      subst hu'
      right; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by omega, ⟨1, by omega⟩⟩
    · exact ⟨by omega, ⟨2, by omega⟩⟩

theorem sum_frobenius_pow_mul_sub_pow {s : ℕ} (hs : ∃ e, 0 < e ∧ s = ringChar F ^ e)
    (hq : Fintype.card F = s ^ 2) {u v : ℕ} (hu : u ≤ 2 * s - 2) (hv : v ≤ 2 * s - 2)
    (c : F) : ∑ z : F, (z ^ s) ^ u * (c - z) ^ v = pairingSum F s u v := by
  classical
  have hs2 := two_le_of_eq_ringChar_pow hs
  have hterm : ∀ z : F, (z ^ s) ^ u * (c - z) ^ v = ∑ m ∈ range (v + 1),
      ((-1) ^ m * c ^ (v - m) * (v.choose m : F)) * z ^ (s * u + m) := by
    intro z
    rw [sub_eq_neg_add, add_pow, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [neg_pow, pow_add, pow_mul]
    ring
  rw [sum_congr rfl fun z _ => hterm z, sum_comm]
  simp_rw [← mul_sum, sum_pow_eq, hq]
  have hc : ∀ m ∈ range (v + 1),
      (-1) ^ m * c ^ (v - m) * (v.choose m : F) *
          (if 0 < s * u + m ∧ s ^ 2 - 1 ∣ s * u + m then -1 else 0) =
        (-1) ^ m * c ^ (v - m) * (v.choose m : F) *
          (if (u = s - 1 ∧ m = s - 1) ∨ (u = 2 * s - 2 ∧ m = 2 * s - 2) then -1 else 0) := by
    intro m hm
    rw [mem_range] at hm
    rw [if_congr (pairing_condition_iff hs2 hu (by omega)) rfl rfl]
  rw [sum_congr rfl hc]
  unfold pairingSum
  by_cases hu1 : u = s - 1
  · have hc' : ∀ m ∈ range (v + 1),
        (-1) ^ m * c ^ (v - m) * (v.choose m : F) *
            (if (u = s - 1 ∧ m = s - 1) ∨ (u = 2 * s - 2 ∧ m = 2 * s - 2) then -1 else 0) =
          if m = s - 1 then -((-1) ^ m * c ^ (v - m) * (v.choose m : F)) else 0 := by
      intro m _
      rw [if_congr (show _ ↔ m = s - 1 by omega) rfl rfl]
      split_ifs <;> ring
    rw [sum_congr rfl hc', sum_ite_eq']
    simp only [mem_range]
    rcases Nat.lt_or_ge v (s - 1) with h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases Nat.lt_or_ge (s - 1) v with h' | h'
    · rw [ite_eq_left (by omega), ite_eq_right (by omega),
        choose_eq_zero_of_eq_ringChar_pow hs (by omega) hv, mul_zero, neg_zero]
    · have hv' : v = s - 1 := le_antisymm h' h
      subst hv'
      rw [ite_eq_left (by omega), ite_eq_left (by omega), neg_one_pow_of_eq_ringChar_pow hs]
      simp
  by_cases hu2 : u = 2 * s - 2
  · have hc' : ∀ m ∈ range (v + 1),
        (-1) ^ m * c ^ (v - m) * (v.choose m : F) *
            (if (u = s - 1 ∧ m = s - 1) ∨ (u = 2 * s - 2 ∧ m = 2 * s - 2) then -1 else 0) =
          if m = 2 * s - 2 then -((-1) ^ m * c ^ (v - m) * (v.choose m : F)) else 0 := by
      intro m _
      rw [if_congr (show _ ↔ m = 2 * s - 2 by omega) rfl rfl]
      split_ifs <;> ring
    rw [sum_congr rfl hc', sum_ite_eq']
    simp only [mem_range]
    rcases Nat.lt_or_ge v (2 * s - 2) with h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · have hv' : v = 2 * s - 2 := le_antisymm hv h
      subst hv'
      rw [ite_eq_left (by omega), ite_eq_left (by omega), show 2 * s - 2 = 2 * (s - 1) by omega,
        pow_mul]
      simp
  · rw [ite_eq_right (by omega)]
    refine sum_eq_zero fun m _ => ?_
    rw [ite_eq_right (by omega), mul_zero]

end B0073
