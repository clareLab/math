module

public import B0180.Algorithm.CenterLattice
public import B0180.Algorithm.Constants
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n r c : ℕ}

theorem boxCount_le_mul (d k : ℕ) (hr : 1 ≤ r) :
    (2 * (k * r) + 1) ^ d ≤ (2 * k + 1) ^ d * r ^ d := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem latticeCost_le (d : ℕ) (hr : 1 ≤ r) :
    latticeCost d r ≤ latticeCost d 1 * (r ^ d * r) := by
  have hp := Nat.one_le_pow d r hr
  have hpr : 1 ≤ r ^ d * r := hp.trans (Nat.le_mul_of_pos_right _ hr)
  have hadd : ∀ a b A B : ℕ, a ≤ A * (r ^ d * r) → b ≤ B * (r ^ d * r) →
      a + b ≤ (A + B) * (r ^ d * r) := fun _ _ _ _ h1 h2 => by
    rw [Nat.add_mul]
    exact Nat.add_le_add h1 h2
  have hc : ∀ a, a ≤ a * (r ^ d * r) := fun _ => Nat.le_mul_of_pos_right _ hpr
  have hm : ∀ a b B, b ≤ B * (r ^ d * r) → a * b ≤ a * B * (r ^ d * r) :=
    fun a b B h => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h
  have hbnd : ∀ k a b : ℕ,
      (2 * (k * r) + 1) ^ d * (a + b * r) ≤
        (2 * k + 1) ^ d * (a + b) * (r ^ d * r) := by
    intro k a b
    have h : a + b * r ≤ (a + b) * r := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hr) _
    exact (Nat.mul_le_mul (boxCount_le_mul d k hr) h).trans (le_of_eq (by ring))
  have ch : chainLevelCost d (2 * r) ≤ chainLevelCost d (2 * 1) * (r ^ d * r) := by
    unfold chainLevelCost
    apply hadd _ _ _ _ (hc _)
    convert hbnd 2 (1800 + d * (4400 + 300 * d)) (d * 2 * 500) using 1 <;> ring
  have h1 : centerChainCost d r ≤ centerChainCost d 1 * (r ^ d * r) :=
    hadd _ _ _ _ (hc _) (hm d _ _ (hadd _ _ _ _ (hc _) ch))
  have hh : heightSearchCost d (kRho d * r) ≤
      heightSearchCost d (kRho d * 1) * (r ^ d * r) := by
    unfold heightSearchCost selectCost heightTestCost
    refine hadd _ _ _ _ (hadd _ _ _ _ (hc _) ?_) (hadd _ _ _ _ (hadd _ _ _ _ (hc _) ?_) (hc _))
    · convert hbnd (kRho d) (1000 + d * (2000 + d * 300) + 300 + d * 400)
        (d * kRho d * 500) using 1 <;> ring
    · convert hbnd (kRho d) (1000 + d * (2000 + d * 300) + 30 + 800 + d * 1400)
        (d * kRho d * 500) using 1 <;> ring
  have h2 : heightsCost d (kRho d * r) ≤ heightsCost d (kRho d * 1) * (r ^ d * r) :=
    hadd _ _ _ _ (hc _) (hm d _ _ (hadd _ _ _ _ (hc _) (hadd _ _ _ _ (hc _) hh)))
  exact hadd _ _ _ _ (hadd _ _ _ _ h1 (hc _)) (hadd _ _ _ _ (hc _) h2)

theorem latticeCost_le_sq (hd : 1 ≤ d) (hr : 1 ≤ r) (hn : r ^ d ≤ n) :
    latticeCost d r ≤ latticeCost d 1 * n ^ 2 := by
  have h : r ≤ r ^ d := by simpa using Nat.pow_le_pow_right hr hd
  rw [sq]
  exact (latticeCost_le d hr).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hn (h.trans hn)))

theorem kRho_le_pow (d : ℕ) : kRho d ≤ 2 ^ ((d + 4) ^ 2) := by
  have dt : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have ht := tau_le_pow d
  have ht' : 1 + tau d ≤ 2 ^ 1 * 2 ^ ((d + 2) ^ 2) := by
    have := one_le_tau d
    omega
  have h0 : c0B d ≤ 2 ^ (d + (1 + (d + 2) ^ 2)) := by
    rw [pow_add, pow_add _ 1]
    exact Nat.mul_le_mul_left _ ht'
  have h1 : kRho d ≤ 2 ^ 4 * (2 ^ d * c0B d) := by
    have := one_le_c0B d
    have h : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    unfold kRho c1B
    nlinarith [Nat.mul_le_mul_right (c0B d) dt, Nat.le_mul_of_pos_left (c0B d) h,
      Nat.le_mul_of_pos_right (2 ^ d) this]
  refine h1.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h0)).trans ?_)
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem radius_power (hd : 2 ≤ d) (hr : r ≤ n) :
    2 * (kRho d * r) + 1 ≤ (n + 2) ^ 2 ^ (d * 6) := by
  have ht : d + 6 ≤ 2 ^ (d + 2) := by
    rw [pow_add]
    have h : d < 2 ^ d := Nat.lt_two_pow_self
    omega
  have he : (d + 4) ^ 2 + 2 ≤ 2 ^ (d * 6) := by
    calc
      _ ≤ (d + 6) ^ 2 := by nlinarith
      _ ≤ (2 ^ (d + 2)) ^ 2 := Nat.pow_le_pow_left ht _
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2 ^ ((d + 4) ^ 2) * 2 * (n + 2) := by
      have := one_le_c0B d
      have hk : 1 ≤ kRho d := by unfold kRho; omega
      nlinarith [Nat.mul_le_mul (kRho_le_pow d) hr, kRho_le_pow d]
    _ ≤ (n + 2) ^ ((d + 4) ^ 2) * (n + 2) * (n + 2) := by gcongr <;> omega
    _ ≤ _ := by
      rw [← pow_succ, ← pow_succ]
      exact Nat.pow_le_pow_right (by omega) he

theorem latticeBounds_of_le (hd : 2 ≤ d) (hc : 8 ≤ c) (hr : r ≤ n) :
    LatticeBounds d r ((n + 2) ^ 2 ^ (d * c)) := by
  let Q := (n + 2) ^ 2 ^ (d * c)
  let a := 2 * (kRho d * r) + 1
  have ht : a ^ 2 ^ (d + 1) ≤ Q := by
    refine (Nat.pow_le_pow_left (radius_power hd hr) _).trans ?_
    unfold Q
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hl : d < 2 ^ d := Nat.lt_two_pow_self
  have hle : d ≤ 2 ^ (d + 1) := by rw [pow_succ]; omega
  have ha : a ^ d ≤ Q := (Nat.pow_le_pow_right (by unfold a; omega) hle).trans ht
  have hq : d * d + d < Q := by
    calc
      _ < (2 ^ d) ^ 2 := by nlinarith
      _ ≤ 2 ^ 2 ^ (d + 1) := by
        rw [← pow_mul, pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ Q := by
        unfold Q
        exact (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) (by nlinarith)))
  refine ⟨by change 4 ≤ Q; nlinarith, hq, ?_, ha, ?_⟩
  · have h := Nat.pow_le_pow_right (n := a) (by unfold a; omega) (show 1 ≤ d by omega)
    rw [pow_one] at h
    exact h.trans ha
  · have h := two_mul_elimBound_le (kRho d * r) (d + 1)
    have h' := (Nat.pow_le_pow_left (show 2 * (kRho d * r) ≤ a by unfold a; omega) _).trans ht
    exact (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans (h.trans h')

end B0180.Ram
