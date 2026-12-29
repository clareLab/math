module

public import B0180.Algorithm.SetupCost
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements Finset

variable {d n : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)} {x : Fin n} {j : ℕ}

theorem record_values (hd : 2 ≤ d) (hnc : ¬PairwiseCommuting s) {i : ℕ}
    (hi : i ≤ levC s x (scl (scaleIndex s) j)) :
    stageBound d (scl (scaleIndex s) j) + c0B d * (radiusMultiplier d * scl (scaleIndex s) j) +
      sgB d * levelLength (latC s x (scl (scaleIndex s) j)) i ≤ valueBound d n := by
  have sc := scale_of (s := s) hd hnc j
  have hP4 := sc.four
  have hm := sc.multiplier
  have hr1 := sc.one
  have hc0 := (radiusMultiplier_ge hd).2
  have ht := tau_le_c0B d
  have hsg : sgB d ≤ 3 * c0B d := by
    unfold sgB c0B
    nlinarith [Nat.one_le_two_pow (n := d)]
  have hL : levelLength (latC s x (scl (scaleIndex s) j)) i ≤ scl (scaleIndex s) j := by
    unfold levelLength
    split_ifs with h0
    · exact Nat.zero_le _
    · exact cl_le_C (by omega)
  have hv : valueBound d n = 4 * ((n + 2) ^ 2 ^ (d * 6) * (n + 2) ^ 2 ^ (d * 6)) := by
    unfold valueBound
    rw [big_sq]
  rw [hv]
  obtain ⟨P, hPd⟩ : ∃ P, P = (n + 2) ^ 2 ^ (d * 6) := ⟨_, rfl⟩
  rw [← hPd] at hP4 hm ⊢
  obtain ⟨R, hR⟩ : ∃ R, R = radiusMultiplier d := ⟨_, rfl⟩
  rw [← hR] at hm hc0 ⊢
  obtain ⟨r, hr⟩ : ∃ r, r = scl (scaleIndex s) j := ⟨_, rfl⟩
  rw [← hr] at hm hr1 hL ⊢
  have h1 : R ≤ R * r := Nat.le_mul_of_pos_right R hr1
  have h2 : c0B d * r ≤ R * r := Nat.mul_le_mul_right r hc0
  have h3 : c0B d * (R * r) ≤ R * r * (R * r) := Nat.mul_le_mul_right _ (hc0.trans h1)
  have h4 : R * r * (R * r) ≤ P * P := Nat.mul_le_mul hm hm
  have h5 := Nat.mul_le_mul hsg hL
  have h6 : tau d * r ≤ c0B d * r := Nat.mul_le_mul_right r ht
  have h7 : 4 * P ≤ P * P := Nat.mul_le_mul_right P hP4
  unfold stageBound
  nlinarith

theorem setupNumbers_hold (hd : 2 ≤ d) (hnc : ¬PairwiseCommuting s) (hj : j ≤ scaleIndex s)
    (hx : x ∈ cent s (scaleIndex s) j) :
    SetupNumbers s (scaleIndex s) j x ((n + 2) ^ 2 ^ (d * 11)) (2 + 2 * d * n)
      (stageBound d (scl (scaleIndex s) j))
      (c0B d * (radiusMultiplier d * scl (scaleIndex s) j)) (2 ^ d * (2 * scl (scaleIndex s) j))
      (valueBound d n) (recordFactor d * (n + 1)) (upperCap d (scl (scaleIndex s) j) d)
      (upperCap d (scl (scaleIndex s) j)) (downCap d (scl (scaleIndex s) j)) := by
  have sc := scale_of (s := s) hd hnc j
  have g := globalBounds n hd (show 10 ≤ 11 by norm_num)
  have hq := latticeBounds_of_le hd (show 8 ≤ 11 by norm_num) (scale_le_card hnc j)
  have h1 := sc.pos
  have h2 := sc.two
  have hld : levC s x (scl (scaleIndex s) j) ≤ d := lev_le_d _ _
  refine ⟨g.sizes, hq, sc.le_Q (pw_one ((constBound_le_bigM hd).trans sc.constant))
    (by norm_num), ?_, ?_, g.history, sc.le_Q (pw_mul sc.d_le (pw_mul sc.c1_le sc.r_le))
    (by norm_num), fun y hy => upperBounds_hold hd hnc hj hx hy, by unfold upperCap; simp, ?_,
    le_rfl, ?_, le_rfl, descentBounds_hold hd hnc hj hx,
    fun i hi => record_values hd hnc hi, ?_⟩
  · have hL := lev_le_d (latC s x (scl (scaleIndex s) j)) (2 * scl (scaleIndex s) j)
    have := Nat.mul_le_mul_right d (show lev (latC s x (scl (scaleIndex s) j))
      (2 * scl (scaleIndex s) j) + 1 ≤ d + 1 by omega)
    have e : (d + 1) * d = d * d + d := by ring
    have := hq.dim
    omega
  · exact sc.le_Q (pw_mul (pw_add h2 (pw_mul (pw_mul (pw_one h2) sc.d_le) sc.positive_le)
      (one_le_pw h1 _)) sc.d2_le) (by norm_num)
  · exact sc.le_Q (pw_mul (pw_add h2 (pw_mul (pw_mul (pw_one h2) sc.d_le) sc.box_le)
      (one_le_pw h1 _)) sc.d2_le) (by norm_num)
  · exact sc.le_Q (pw_mul (pw_add h2 sc.start_le (one_le_pw h1 _)) sc.d2_le) (by norm_num)
  · have := downCap_le hd sc.one sc.power hld
    unfold recordFactor
    nlinarith

theorem setupCore_holds : SetupCore setupCommand 11 := by
  intro d _ hd
  refine ⟨budget d, recordFactor d, fun n s hnc j hj x hx => ?_⟩
  have sc := scale_of (s := s) hd hnc j
  have g := globalBounds n hd (show 10 ≤ 11 by norm_num)
  have h1 := sc.pos
  have h2 := sc.two
  have hr := sc.radius
  have hr1 := sc.one
  have hpow := sc.power
  have hld : levC s x (scl (scaleIndex s) j) ≤ d := lev_le_d _ _
  refine ⟨BlockFrame s (scaleIndex s) j x, setupFrame_block g.sizes, ?_, ?_⟩
  · have h9 : 9 ≤ (n + 2) ^ 2 ^ (d * 6) := by
      have := sc.constant
      have : 16 ≤ bigM d := by
        unfold bigM
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ((show 4 ≤ 2 ^ 2 by norm_num).trans
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
      omega
    have a : 9 * bigM d ^ 5 ≤ ((n + 2) ^ 2 ^ (d * 6)) ^ (1 + 5) :=
      pw_mul (pw_one h9) (Nat.pow_le_pow_left sc.constant 5)
    have b := pw_add h2 a (pw_mono h1 (pw_one (show 3 ≤ (n + 2) ^ 2 ^ (d * 6) by
      have := sc.four; omega)) (by norm_num))
    exact sc.le_Q (pw_mul b (pw_one (by have := sc.size; omega))) (by norm_num)
  · refine (triple_setupCommand hj hx (setupNumbers_hold hd hnc hj hx)).mono (fun _ h => h)
      (fun _ h => h) ?_
    have hP := (positiveCount_le hd hr1).trans (Nat.mul_le_mul_left _ (hpow.trans (Nat.le_succ n)))
    have hN := (shiftCount_le hd hr1).trans (Nat.mul_le_mul_left _ (hpow.trans (Nat.le_succ n)))
    have hB := (boxCount_le hd hr1).trans (Nat.mul_le_mul_left _ (hpow.trans (Nat.le_succ n)))
    have hU := (upperCap_le hd hr1 hpow (le_refl d)).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ n))
    have hL := downCap_le hd hr1 hpow hld
    exact setupCost_le (T := n + 1) (by omega) rfl (hr.trans (Nat.le_succ n)) hP hN hB hU hL

theorem setupCommand_writes : setupCommand.writesArray 29 = false := by decide

theorem setupCommand_wf : setupCommand.wf 256 2 = true := by decide

theorem commuting_correction_poly_time : CommutingCorrectionPolyTime :=
  polyTime_of_setupCore setupCommand 11 (by norm_num) setupCommand_writes setupCommand_wf
    setupCore_holds

end B0180.Ram
