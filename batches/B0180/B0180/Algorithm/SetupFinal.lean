module

public import B0180.Algorithm.SetupInstance
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Finset

variable {d n : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n} {j : ℕ}

def recordFactor (d : ℕ) := 9 * bigM d ^ 5 + 3

theorem scale_of (hd : 2 ≤ d) (hnc : ¬PairwiseCommuting s) (j : ℕ) :
    Scale d n (scl (scaleIndex s) j) ((n + 2) ^ 2 ^ (d * 6)) ((n + 2) ^ 2 ^ (d * 11)) where
  dim := hd
  size := by
    calc n + 2 = (n + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) Nat.one_le_two_pow
  radius := scale_le_card hnc j
  one := one_le_scl _ _
  power := scale_pow_le hnc j
  constant := Nat.pow_le_pow_left (by omega) _
  multiplier := radiusMultiplier_mul_le d (scale_le_card hnc j)
  big := fun k hk => by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    have h1 : 1024 ≤ 2 ^ (d * 5) :=
      (show 1024 = 2 ^ 10 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc 2 ^ (d * 6) * k ≤ 2 ^ (d * 6) * 2 ^ (d * 5) := Nat.mul_le_mul_left _ (hk.trans h1)
      _ = 2 ^ (d * 11) := by rw [← pow_add]; ring_nf

theorem upperBounds_hold (hd : 2 ≤ d) (hnc : ¬PairwiseCommuting s) (hj : j ≤ scaleIndex s)
    (hx : x ∈ cent s (scaleIndex s) j) {y : Fin n} (hy : y ∈ earlierCenters s (scaleIndex s) j x) :
    UpperBounds (latC s x (scl (scaleIndex s) j)) (levC s x (scl (scaleIndex s) j))
      (lev (latC s x (scl (scaleIndex s) j)) (scl (scaleIndex s) (jOf s (scaleIndex s) y)))
      (2 * scl (scaleIndex s) j) (radiusMultiplier d * scl (scaleIndex s) j) (kNorm d)
      (stageBound d (scl (scaleIndex s) j))
      (c0B d * (radiusMultiplier d * scl (scaleIndex s) j)) (2 ^ d * (2 * scl (scaleIndex s) j))
      (neighborSet s x (scl (scaleIndex s) j) (scl (scaleIndex s) (jOf s (scaleIndex s) y))
        (cfC s x (scl (scaleIndex s) j) y)) (upperCap d (scl (scaleIndex s) j))
      ((n + 2) ^ 2 ^ (d * 11)) := by
  have sc := scale_of hd hnc j
  obtain ⟨hs1, hs2⟩ := earlier_scale hj hx hy
  have hbL := lev_mono (latC s x (scl (scaleIndex s) j)) hs2
  have hlb : levC s x (scl (scaleIndex s) j) ≤ lev (latC s x (scl (scaleIndex s) j))
      (scl (scaleIndex s) (jOf s (scaleIndex s) y)) :=
    lev_mono (latC s x (scl (scaleIndex s) j)) hs1
  have hbd := lev_le_d (latC s x (scl (scaleIndex s) j))
    (scl (scaleIndex s) (jOf s (scaleIndex s) y))
  have h1 := sc.pos
  have h2 := sc.two
  refine ⟨reductionSizes_of_bound hd (by norm_num) sc.multiplier, hbL, hlb, fun t ht a ha => ?_,
    chain_le sc, fun i hi => ?_, ⟨?_, ?_⟩, fun t => by unfold upperCap upFactor; ring⟩
  · have hb := levelSets_bounded (Λ := latC s x (scl (scaleIndex s) j))
      (l := levC s x (scl (scaleIndex s) j)) (K := kNorm d) (t0 := 0) (by omega) (by omega)
      (stage_tau d _) (neighborSet_bounded hj hx hy) t ht a ha
    exact bounded_rows hd (by omega) (by omega) hb
  · have p := level_products sc sc.kN_le (lt_of_lt_of_le hi hbL)
    exact ⟨p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  · have a := sc.upper_le (t := lev (latC s x (scl (scaleIndex s) j))
      (scl (scaleIndex s) (jOf s (scaleIndex s) y)) - levC s x (scl (scaleIndex s) j)) (by omega)
    exact sc.lt_Q (pw_mul (pw_add h2 a (one_le_pw h1 _)) sc.d2_le) (by norm_num)
  · have a := sc.upper_le (t := lev (latC s x (scl (scaleIndex s) j))
      (scl (scaleIndex s) (jOf s (scaleIndex s) y)) - levC s x (scl (scaleIndex s) j)) (by omega)
    have b := pw_mul (pw_one (by have := sc.four; omega : 3 ≤ (n + 2) ^ 2 ^ (d * 6))) a
    exact sc.le_Q (pw_add h2 b (pw_mono h1 (pw_one (by have := sc.four; omega)) (by norm_num)))
      (by norm_num)

theorem descentBounds_hold (hd : 2 ≤ d) (hnc : ¬PairwiseCommuting s) (hj : j ≤ scaleIndex s)
    (hx : x ∈ cent s (scaleIndex s) j) :
    DescentBounds (latC s x (scl (scaleIndex s) j)) (levC s x (scl (scaleIndex s) j))
      (2 * scl (scaleIndex s) j) (radiusMultiplier d * scl (scaleIndex s) j)
      (stageBound d (scl (scaleIndex s) j))
      (c0B d * (radiusMultiplier d * scl (scaleIndex s) j)) (2 ^ d * (2 * scl (scaleIndex s) j))
      (blockCuts s (scaleIndex s) j x) (downCap d (scl (scaleIndex s) j))
      ((n + 2) ^ 2 ^ (d * 11)) := by
  have sc := scale_of hd hnc j
  have hlL : levC s x (scl (scaleIndex s) j) ≤
      lev (latC s x (scl (scaleIndex s) j)) (2 * scl (scaleIndex s) j) :=
    lev_mono _ (by omega)
  have hld : levC s x (scl (scaleIndex s) j) ≤ d := lev_le_d _ _
  have h1 := sc.pos
  have h2 := sc.two
  have hdn := sc.down_le (t := levC s x (scl (scaleIndex s) j)) hld
  refine ⟨reductionSizes_of_bound hd (by norm_num) sc.multiplier,
    (globalBounds n hd (show 10 ≤ 11 by norm_num)).tau, hlL, fun t ht a ha => ?_,
    chain_le sc, fun i hi => level_products sc sc.kD_le' (lt_of_lt_of_le hi hlL), ?_,
    ⟨?_, ?_, ?_⟩, fun t => rfl⟩
  · have hb := cutsAt_bounded (Λ := latC s x (scl (scaleIndex s) j)) hlL (stage_tau d _)
      (blockCuts_bounded (d := d) hj hx) t ht a ha
    exact bounded_rows hd (by omega) (by omega) hb
  · exact sc.le_Q (pw_add h2 sc.stage_le (pw_mono h1 sc.Y_le (by norm_num))) (by norm_num)
  · exact sc.lt_Q (pw_mul (pw_add h2 hdn (one_le_pw h1 _)) sc.d2_le) (by norm_num)
  · have b := pw_mul (pw_one (by have := sc.four; omega : 3 ≤ (n + 2) ^ 2 ^ (d * 6))) hdn
    exact sc.le_Q (pw_add h2 b (pw_mono h1 (pw_one (by have := sc.four; omega)) (by norm_num)))
      (by norm_num)
  · have h16 : 16 ≤ (n + 2) ^ 2 ^ (d * 6) := by
      have := sc.constant
      have : 16 ≤ bigM d := by
        unfold bigM
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ((show 4 ≤ 2 ^ 2 by norm_num).trans
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
      omega
    have hl1 : levC s x (scl (scaleIndex s) j) + 1 ≤ (n + 2) ^ 2 ^ (d * 6) := by
      have := sc.d2_le
      rw [pow_one] at this
      omega
    have b : 8 * levC s x (scl (scaleIndex s) j) + 8 ≤ ((n + 2) ^ 2 ^ (d * 6)) ^ 7 := by
      rw [show 8 * levC s x (scl (scaleIndex s) j) + 8 =
        8 * (levC s x (scl (scaleIndex s) j) + 1) by ring]
      exact pw_mono h1 (pw_mul (pw_one (by omega)) (pw_one hl1)) (by norm_num)
    exact sc.le_Q (pw_add h2 b hdn) (by norm_num)

end B0180.Ram
