module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace B0166

open Finset

theorem Icc_eq_insert {i m : ℕ} (h : i ≤ m) : Icc i m = insert i (Icc (i + 1) m) := by
  ext k
  simp only [mem_Icc, mem_insert]
  omega

def suffixGcd (n m i : ℕ) : ℕ := (Icc i m).gcd n.choose

theorem suffixGcd_succ {n m i : ℕ} (h : i ≤ m) :
    suffixGcd n m i = Nat.gcd (n.choose i) (suffixGcd n m (i + 1)) := by
  rw [suffixGcd, Icc_eq_insert h, gcd_insert]
  rfl

theorem suffixGcd_self (n m : ℕ) : suffixGcd n m m = n.choose m := by
  rw [suffixGcd, Icc_self, gcd_singleton, normalize_eq]

theorem suffixGcd_dvd {n m i k : ℕ} (hik : i ≤ k) (hkm : k ≤ m) :
    suffixGcd n m i ∣ n.choose k :=
  gcd_dvd (by simp [hik, hkm])

theorem choose_pos_of_le {n k : ℕ} (h : k ≤ n) : 0 < n.choose k := Nat.choose_pos h

theorem exists_step {u L r : ℕ} (hL : 0 < L) (hcop : Nat.Coprime u L) (hu : 0 < u) :
    ∃ a : ℕ, r ≤ a * u ∧ L ∣ a * u - r ∧ a * u - r < L * u := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℕ, a₀ < L ∧ (a₀ * u) % L = r % L := by
    have : NeZero L := ⟨by omega⟩
    let v := ZMod.unitOfCoprime u hcop
    refine ⟨((r : ZMod L) * (v⁻¹ : (ZMod L)ˣ)).val, ZMod.val_lt _, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id,
      mul_assoc]
    have : ((v⁻¹ : (ZMod L)ˣ) : ZMod L) * (u : ZMod L) = 1 := by
      rw [show (u : ZMod L) = (v : ZMod L) from rfl, Units.inv_mul]
    rw [this, mul_one]
  have hex : ∃ t : ℕ, r ≤ (a₀ + L * t) * u :=
    ⟨r, by nlinarith [Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_of_lt hL) (le_refl r)) hu]⟩
  classical
  let t := Nat.find hex
  have ht : r ≤ (a₀ + L * t) * u := Nat.find_spec hex
  refine ⟨a₀ + L * t, ht, ?_, ?_⟩
  · apply (Nat.modEq_iff_dvd' ht).mp
    unfold Nat.ModEq
    rw [add_mul, mul_assoc L, Nat.add_mul_mod_self_left, ha₀.2]
  · rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0, mul_zero, add_zero]
      have : a₀ * u < L * u := Nat.mul_lt_mul_of_pos_right ha₀.1 hu
      omega
    · have hmin := Nat.find_min hex (show t - 1 < t by omega)
      push Not at hmin
      have : (a₀ + L * t) * u = (a₀ + L * (t - 1)) * u + L * u := by
        obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        rw [hs]
        simp only [Nat.add_sub_cancel]
        ring
      omega

theorem alternating_downward (n : ℕ) (m : ℕ) (hmn : 2 * m ≤ n) (hm : 1 ≤ m) :
    ∀ j : ℕ, j < m → ∀ r : ℕ, suffixGcd n m (m - j) ∣ r → r < (m - j) * n.choose (m - j) →
      ∃ a : ℕ → ℕ, (∀ k, m - j ≤ k → k < m → a k < n) ∧ a m < m ∧
        (r : ℤ) = ∑ k ∈ Icc (m - j) m, (-1 : ℤ) ^ (k - (m - j)) * a k * n.choose k := by
  intro j
  induction j with
  | zero =>
    intro _ r hd hr
    simp only [Nat.sub_zero] at hd hr ⊢
    rw [suffixGcd_self] at hd
    obtain ⟨q, rfl⟩ := hd
    have hb : 0 < n.choose m := choose_pos_of_le (by omega)
    have hq : q < m := by
      by_contra h
      push Not at h
      have := Nat.mul_le_mul_left (n.choose m) h
      rw [mul_comm m] at hr
      omega
    refine ⟨fun _ => q, fun k hk hk' => by omega, hq, ?_⟩
    rw [Icc_self, sum_singleton, Nat.sub_self, pow_zero, one_mul]
    push_cast
    ring
  | succ j ih =>
    intro hj r hd hr
    set i := m - (j + 1) with hi
    have hi1 : i + 1 = m - j := by omega
    have him : i < m := by omega
    have hb : 0 < n.choose i := choose_pos_of_le (by omega)
    have hb1 : 0 < n.choose (i + 1) := choose_pos_of_le (by omega)
    set d := suffixGcd n m i
    set d' := suffixGcd n m (i + 1)
    have hdd : d = Nat.gcd (n.choose i) d' := suffixGcd_succ him.le
    have hd0 : 0 < d :=
      Nat.pos_of_dvd_of_pos (suffixGcd_dvd (n := n) (m := m) (le_refl i) him.le) hb
    have hd'pos : 0 < d' :=
      Nat.pos_of_dvd_of_pos (suffixGcd_dvd (n := n) (m := m) (le_refl (i + 1)) (by omega)) hb1
    have hdb : d ∣ n.choose i := hdd ▸ Nat.gcd_dvd_left _ _
    have hdd' : d ∣ d' := hdd ▸ Nat.gcd_dvd_right _ _
    obtain ⟨u, hu⟩ := hdb
    obtain ⟨L, hL⟩ := hdd'
    have hu0 : 0 < u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · rw [h, mul_zero] at hu; omega
      · exact h
    have hL0 : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h | h
      · rw [h, mul_zero] at hL; omega
      · exact h
    have hcop : Nat.Coprime u L := by
      have h1 : Nat.gcd (d * u) (d * L) = d := by rw [← hu, ← hL, ← hdd]
      rw [Nat.gcd_mul_left] at h1
      show Nat.gcd u L = 1
      exact Nat.eq_of_mul_eq_mul_left hd0 (by rw [mul_one]; exact h1)
    have hLdiv : L ∣ n - i := by
      have h1 : d' ∣ n.choose (i + 1) := suffixGcd_dvd le_rfl (by omega)
      have h2 : d' ∣ n.choose i * (n - i) := by
        rw [← Nat.choose_succ_right_eq]
        exact Dvd.dvd.mul_right h1 _
      rw [hL, hu, mul_assoc] at h2
      have h3 := Nat.dvd_of_mul_dvd_mul_left hd0 h2
      exact hcop.symm.dvd_of_dvd_mul_left (by simpa [mul_comm] using h3)
    have hLle : L ≤ n - i := Nat.le_of_dvd (by omega) hLdiv
    obtain ⟨r', hr'⟩ := hd
    obtain ⟨a, ha1, ha2, ha3⟩ := exists_step (r := r') hL0 hcop hu0
    have hrel : (n - i) * n.choose i = (i + 1) * n.choose (i + 1) := by
      rw [mul_comm, ← Nat.choose_succ_right_eq, mul_comm]
    have hr2 : a * n.choose i - r = d * (a * u - r') := by
      rw [hu, hr', Nat.mul_sub]
      congr 1
      ring
    have hlt : a * n.choose i - r < L * n.choose i := by
      rw [hr2, hu]
      calc d * (a * u - r') < d * (L * u) := Nat.mul_lt_mul_of_pos_left ha3 hd0
        _ = L * (d * u) := by ring
    have hrle : r ≤ a * n.choose i := by
      rw [hu, hr']
      calc d * r' ≤ d * (a * u) := Nat.mul_le_mul_left d ha1
        _ = a * (d * u) := by ring
    have hr2div : d' ∣ a * n.choose i - r := by
      rw [hr2, hL]
      exact Nat.mul_dvd_mul_left d ha2
    have hr2lt : a * n.choose i - r < (i + 1) * n.choose (i + 1) := by
      rw [← hrel]
      exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ hLle)
    obtain ⟨a', ha'1, ha'2, ha'3⟩ := ih (by omega) (a * n.choose i - r)
      (by rw [← hi1]; exact hr2div) (by rw [← hi1]; exact hr2lt)
    refine ⟨Function.update a' i a, ?_, ?_, ?_⟩
    · intro k hk hk'
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self]
        have h1 : a * n.choose i < (i + L) * n.choose i := by
          rw [add_mul]
          omega
        have := lt_of_mul_lt_mul_right h1
        omega
      · rw [Function.update_of_ne hki]
        exact ha'1 k (by omega) hk'
    · rw [Function.update_of_ne (by omega)]
      exact ha'2
    · rw [Icc_eq_insert him.le, sum_insert (by simp), Function.update_self, Nat.sub_self,
        pow_zero, one_mul]
      have hsum : ∑ k ∈ Icc (i + 1) m, (-1 : ℤ) ^ (k - i) * (Function.update a' i a k : ℕ) *
          n.choose k = -∑ k ∈ Icc (m - j) m, (-1 : ℤ) ^ (k - (m - j)) * a' k * n.choose k := by
        rw [← hi1, ← sum_neg_distrib]
        refine sum_congr rfl fun k hk => ?_
        simp only [mem_Icc] at hk
        rw [Function.update_of_ne (by omega)]
        have : k - i = (k - (i + 1)) + 1 := by omega
        rw [this, pow_succ]
        ring
      rw [hsum, ← ha'3]
      push_cast [hrle]
      ring

theorem gcd_half_choose (n : ℕ) (hn : 1 < n) (hpp : ¬ IsPrimePow n) :
    suffixGcd n (n / 2) 1 = 1 := by
  have h := Choose.gcd_choose_eq_one_of_not_isPrimePow hn hpp
  have hd : suffixGcd n (n / 2) 1 ∣ (Icc 1 (n - 1)).gcd n.choose := by
    refine Finset.dvd_gcd fun k hk => ?_
    simp only [mem_Icc] at hk
    by_cases hkm : k ≤ n / 2
    · exact suffixGcd_dvd hk.1 hkm
    · rw [← Nat.choose_symm (by omega)]
      exact suffixGcd_dvd (by omega) (by omega)
  exact Nat.eq_one_of_dvd_one (hd.trans (dvd_of_eq h))

theorem exists_alternating_binomial (n : ℕ) (hn : 1 < n) (hpp : ¬ IsPrimePow n) :
    ∃ a : ℕ → ℕ, (∀ k, 1 ≤ k → k < n / 2 → a k < n) ∧ a (n / 2) < n / 2 ∧
      1 + ∑ k ∈ Icc 1 (n / 2), (-1 : ℤ) ^ k * a k * n.choose k = 0 := by
  have hm : 1 ≤ n / 2 := by
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      · exact absurd Nat.prime_two.isPrimePow hpp
      · exact absurd Nat.prime_three.isPrimePow hpp
    · omega
  obtain ⟨a, h1, h2, h3⟩ := alternating_downward n (n / 2) (by omega) hm (n / 2 - 1) (by omega) 1
    (by rw [show n / 2 - (n / 2 - 1) = 1 by omega, gcd_half_choose n hn hpp])
    (by rw [show n / 2 - (n / 2 - 1) = 1 by omega, Nat.choose_one_right]; omega)
  rw [show n / 2 - (n / 2 - 1) = 1 by omega] at h1 h3
  refine ⟨a, fun k hk hk' => h1 k hk hk', h2, ?_⟩
  have e : ∑ k ∈ Icc 1 (n / 2), (-1 : ℤ) ^ k * a k * n.choose k =
      -∑ k ∈ Icc 1 (n / 2), (-1 : ℤ) ^ (k - 1) * a k * n.choose k := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_Icc] at hk
    have hk1 : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k - 1)) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ]
      ring
    rw [hk1]
    ring
  rw [e, ← h3]
  push_cast

end B0166
