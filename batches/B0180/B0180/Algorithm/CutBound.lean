module

public import B0180.Algorithm.WorkingRadius
public import B0180.Cover.BlockMap
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d r i b t K j : ℕ} [NeZero d] {Λ : AddSubgroup (Fin d → ℤ)}

def cutFactor (d : ℕ) :=
  2 * c0B d + (kNorm d + kD d + qB d) * 2 ^ (d + 1) + 6 * c1B d + 3 * c0B d + 2

def cutRadius (d r t : ℕ) := cutFactor d ^ (t + 1) * r

theorem cutFactor_pos (d : ℕ) : 1 ≤ cutFactor d := by unfold cutFactor; omega

theorem cutFactor_le (d : ℕ) : cutFactor d ≤ 2 ^ (4 * (d + 4) ^ 2) := by
  let e := 2 * d ^ 2 + 5 * d + 9
  have ha : c0B d ≤ 2 ^ e := le_two_pow_of_le (c0B_le d) (by unfold e; omega)
  have hb : c1B d ≤ 2 ^ e := le_two_pow_of_le (c1B_le d) (by unfold e; omega)
  have hc : kD d ≤ 2 ^ e := le_two_pow_of_le (kD_le d) (by unfold e; omega)
  have hq : qB d ≤ 2 ^ e := le_two_pow_of_le (qB_le d) (by unfold e; omega)
  have hk : kNorm d ≤ 2 ^ e := kNorm_le d
  have hm : kNorm d + kD d + qB d ≤ 2 ^ (e + 2) := by rw [pow_add]; omega
  have hu := le_two_pow_mul hm (le_refl (2 ^ (d + 1)))
  have he : 2 ^ e ≤ 2 ^ (e + 2 + (d + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  apply le_two_pow_of_le (a := e + 2 + (d + 1) + 4)
  · unfold cutFactor
    rw [pow_add _ _ 4]
    omega
  · unfold e
    nlinarith

omit [NeZero d] in
theorem cutRadius_le (hd : 2 ≤ d) (ht : t ≤ 2 * d + 1) :
    cutRadius d r t ≤ radiusMultiplier d * r := by
  apply Nat.mul_le_mul_right
  have h1 : d + 4 ≤ 2 ^ (d + 1) := by
    have := Nat.lt_two_pow_self (n := d)
    rw [pow_succ]
    omega
  have h2 : t + 1 ≤ 2 ^ (d + 1) := by
    have := Nat.lt_two_pow_self (n := d)
    rw [pow_succ]
    omega
  have h3 : 4 * (d + 4) ^ 2 * (t + 1) < 2 ^ (d * 6) := by
    calc
      _ ≤ 4 * (2 ^ (d + 1)) ^ 2 * 2 ^ (d + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)) h2
      _ = 2 ^ (2 + (d + 1) * 2 + (d + 1)) := by
        ring
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  exact le_two_pow_of_le (le_two_pow_pow (cutFactor_le d) _) (by omega)

theorem cutRadius_mono (d r : ℕ) {u v : ℕ} (h : u ≤ v) :
    cutRadius d r u ≤ cutRadius d r v :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (cutFactor_pos d) (by omega))

theorem cutRadius_ge (d r t : ℕ) : 2 * r ≤ cutRadius d r t := by
  have h := cutRadius_mono d r (Nat.zero_le t)
  exact le_trans (Nat.mul_le_mul_right _ (by
    rw [pow_one]
    unfold cutFactor
    omega)) h

theorem cutRadius_succ (d r t : ℕ) :
    cutRadius d r (t + 1) = cutFactor d * cutRadius d r t := by
  unfold cutRadius
  rw [pow_succ' _ (t + 1), Nat.mul_assoc]

theorem redS_radius (hi : i ≤ lev Λ (2 * r)) {z : Fin d → ℤ}
    (hz : nrm z ≤ cutRadius d r t) :
    nrm (redS Λ i z) ≤ c0B d * cutRadius d r t := by
  let R := cutRadius d r t
  have hR : 2 * r ≤ R := cutRadius_ge d r t
  have hid := hi.trans (lev_le_d Λ (2 * r))
  have hs := secOK_lev Λ (2 * r) hi
  have hw : ∀ q, |(z q : ℚ)| ≤ R := fun q => (abs_le_nrm z q).trans (by exact_mod_cast hz)
  rw [nrm_le_iff]
  intro q
  apply natAbs_le_of_abs_le
  have h1 := hs.abs_red_le (L := R)
    (fun m hm => (out_of_lt_lev Λ (hm.trans_le hi)).1)
    (fun m hm => (out_of_lt_lev Λ (hm.trans_le hi)).2.trans hR)
    z (show (0 : ℚ) ≤ R by positivity) hw (fun _ _ => hw _) q
  refine h1.trans ?_
  have h2 : (2 : ℚ) ^ i ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hid
  have h3 := mul_le_mul_of_nonneg_right h2
    (show (0 : ℚ) ≤ R + tau d * R by positivity)
  change _ ≤ ((c0B d * R : ℕ) : ℚ)
  have h4 : (0 : ℚ) ≤ tau d * R := by positivity
  have h5 : ((R : ℚ) + (2 ^ i - 1) * (R + tau d * R)) = 2 ^ i * (R + tau d * R) - tau d * R := by
    ring
  unfold c0B
  push_cast
  nlinarith

theorem shifted_radius (hi : i < lev Λ (2 * r)) {z : Fin d → ℤ}
    (hz : nrm z ≤ c0B d * cutRadius d r t) {k : ℤ}
    (hk : k.natAbs ≤ kNorm d + kD d + qB d) :
    nrm (z + k • hv Λ i) ≤ cutRadius d r (t + 1) := by
  obtain ⟨ho, hc⟩ := out_of_lt_lev Λ hi
  have hvb := (hv_spec ho).2.2.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (lt_d_of_out Λ ho)) (hc.trans (cutRadius_ge d r t)))
  have hu := Nat.mul_le_mul hk hvb
  have key : c0B d + (kNorm d + kD d + qB d) * 2 ^ d ≤ cutFactor d := by
    have h := Nat.mul_le_mul_left (kNorm d + kD d + qB d)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ d + 1))
    unfold cutFactor
    omega
  calc nrm (z + k • hv Λ i) ≤ nrm z + nrm (k • hv Λ i) := nrm_add_le _ _
    _ ≤ c0B d * cutRadius d r t + (kNorm d + kD d + qB d) * (2 ^ d * cutRadius d r t) :=
      Nat.add_le_add hz ((nrm_zsmul_le _ _).trans hu)
    _ = (c0B d + (kNorm d + kD d + qB d) * 2 ^ d) * cutRadius d r t := by ring
    _ ≤ cutFactor d * cutRadius d r t := Nat.mul_le_mul_right _ key
    _ = cutRadius d r (t + 1) := (cutRadius_succ d r t).symm

end B0180.Ram
