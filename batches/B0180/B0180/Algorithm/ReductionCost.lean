module

public import B0180.Algorithm.ReductionLoop
public import B0180.Algorithm.LatticeCost
public import B0180.Cover.ConstantBound
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d B n r c : ℕ}

theorem reductionFactor_le (d : ℕ) :
    reductionFactor d ≤ 2 ^ (2 * d ^ 2 + 6 * d + 10) := by
  have hn : kX d 1 ≤ kNorm d :=
    kX_mono d (by have := one_le_tau d; omega)
  exact le_two_pow_of_le (one_add_le_two_pow
    (le_two_pow_mul (le_refl (2 ^ d)) (hn.trans (kNorm_le d)))) (by omega)

theorem reductionSizes_of_bound (hd : 2 ≤ d) (hc : 10 ≤ c)
    (hB : B ≤ (n + 2) ^ 2 ^ (d * 6)) :
    ReductionSizes d B ((n + 2) ^ 2 ^ (d * c)) := by
  let e := 2 ^ (d * 6)
  let N := n + 2
  have hN : 2 ≤ N := by unfold N; omega
  have ht : d + 4 ≤ 2 ^ (d + 1) := by
    rw [pow_add]
    have := Nat.lt_two_pow_self (n := d)
    omega
  have hp : (2 * d ^ 2 + 6 * d + 10) * d ≤ e := by
    calc
      _ ≤ 2 * (d + 4) ^ 3 := by nlinarith
      _ ≤ 2 * (2 ^ (d + 1)) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : reductionFactor d ^ d ≤ N ^ e :=
    (le_two_pow_pow (reductionFactor_le d) d).trans
      ((Nat.pow_le_pow_right (by decide) hp).trans (Nat.pow_le_pow_left hN _))
  have hr : reductionRadius d B 0 ≤ N ^ (e + e) := by
    rw [pow_add]
    exact Nat.mul_le_mul hpow hB
  have hs : 2 * reductionRadius d B 0 + 1 ≤ N ^ (e + e + 2) := by
    rw [pow_add, sq]
    have h1 : 1 ≤ N ^ (e + e) := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left (N ^ (e + e)) (show 4 ≤ N * N by nlinarith)]
  have hrows : rowCount d B 0 ≤ N ^ ((e + e + 2) * d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hs _
  have hdim := (latticeBounds_of_le hd (show 8 ≤ c by omega) (Nat.zero_le n)).dim
  have h1 : d + 1 ≤ N ^ d :=
    (Nat.lt_two_pow_self (n := d)).trans_le (Nat.pow_le_pow_left hN _)
  have h2 : (d + 1) * rowCount d B 0 * d + d ≤
      N ^ (d + (e + e + 2) * d + d + 1) := by
    have hu : (d + 1) * rowCount d B 0 * d ≤ N ^ (d + (e + e + 2) * d + d) := by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 hrows) (by omega)
    have hv : d ≤ N ^ (d + (e + e + 2) * d + d) :=
      (show d ≤ N ^ d by omega).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [pow_succ]
    nlinarith
  have he : d + (e + e + 2) * d + d + 1 < 2 ^ (d * c) := by
    have hu : 1 ≤ e := Nat.one_le_two_pow
    calc
      _ < e * (8 * 2 ^ d) := by
        have hle : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
        nlinarith
      _ = 2 ^ (d * 6 + (3 + d)) := by unfold e; rw [pow_add, pow_add 2 3]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  refine ⟨hdim, hs.trans (Nat.pow_le_pow_right (by omega) (le_trans ?_ he.le)),
    lt_of_le_of_lt h2 ?_⟩
  · have := Nat.le_mul_of_pos_right (e + e + 2) (show 0 < d by omega)
    omega
  · exact Nat.pow_lt_pow_right hN he

theorem reductionTablesCost_le (d B : ℕ) (hr : 1 ≤ r) :
    reductionTablesCost d (B * r) ≤ reductionTablesCost d B * (r ^ d * r) := by
  have hp := Nat.one_le_pow d r hr
  have hpr : 1 ≤ r ^ d * r := hp.trans (Nat.le_mul_of_pos_right _ hr)
  have hc : ∀ a, a ≤ a * (r ^ d * r) := fun _ => Nat.le_mul_of_pos_right _ hpr
  have hadd : ∀ a b A C : ℕ, a ≤ A * (r ^ d * r) → b ≤ C * (r ^ d * r) →
      a + b ≤ (A + C) * (r ^ d * r) := fun _ _ _ _ h1 h2 => by
    rw [Nat.add_mul]
    exact Nat.add_le_add h1 h2
  have hm : ∀ a b C, b ≤ C * (r ^ d * r) → a * b ≤ a * C * (r ^ d * r) :=
    fun a b C h => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h
  have htab : ∀ a b t, t ≤ b * r →
      tableCost d (a * r) t ≤ tableCost d a b * (r ^ d * r) := by
    intro a b t ht
    apply hadd _ _ _ _ (hc _)
    have h : t + 250 + d * 650 ≤ (b + 250 + d * 650) * r := by
      nlinarith [Nat.mul_le_mul_left (d * 650) hr]
    exact (Nat.mul_le_mul (boxCount_le_mul d a hr) h).trans (le_of_eq (by ring))
  have hred : ∀ a, reductionCost d (a * r) ≤ reductionCost d a * r := by
    intro a
    unfold reductionCost
    nlinarith [Nat.mul_le_mul_left (d * 1100) hr]
  unfold reductionTablesCost nextTableCost
  rw [show reductionRadius d (B * r) 0 = reductionRadius d B 0 * r by
    unfold reductionRadius; rw [Nat.mul_assoc]]
  exact hadd _ _ _ _ (hadd _ _ _ _ (hc _) (htab _ _ _ (Nat.le_mul_of_pos_right _ hr)))
    (hadd _ _ _ _ (hc _) (hm d _ _ (hadd _ _ _ _ (hc _)
      (hadd _ _ _ _ (hc _) (htab _ _ _ (hred _))))))

end B0180.Ram
