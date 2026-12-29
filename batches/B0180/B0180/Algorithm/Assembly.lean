module

public import B0180.Algorithm.ScaleLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0180.Statements

variable {d n c Q : ℕ}

def correctionCommand (body : Command) :=
  Command.seq (.seq startCommand (processScales body)) writeAnswers

def correctionTime (d U : ℕ) :=
  startCost d 1 + 100 + 47 + (3 * scaleFactor d + U) + (100 + d * 400)

theorem small_power (hd : 2 ≤ d) (hc : 6 ≤ c) :
    2 ^ (d ^ 2 + 6 * d + 11) * (n + 1) ≤ (n + 2) ^ 2 ^ (d * c) := by
  have ht : d + 6 ≤ 2 ^ (d + 2) := by
    rw [pow_add]
    have h : d < 2 ^ d := Nat.lt_two_pow_self
    omega
  have he : d ^ 2 + 6 * d + 11 + 1 ≤ 2 ^ (d * c) := by
    calc
      _ ≤ (d + 6) ^ 2 := by nlinarith
      _ ≤ (2 ^ (d + 2)) ^ 2 := Nat.pow_le_pow_left ht _
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) _)
    (show n + 1 ≤ n + 2 by omega)).trans ?_
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by omega) he

structure GlobalBounds (d n Q : ℕ) : Prop where
  sizes : Sizes d n Q (2 + 2 * d * n)
  power : (n + 1) * 2 ^ d ≤ Q
  tau : 2 ^ ((d + 3) ^ 2) ≤ Q
  constant : aB d ≤ Q
  radius : aB d * n ≤ Q
  history : n * n + n < Q
  four : 4 ≤ Q

theorem globalBounds (n : ℕ) (hd : 2 ≤ d) (hc : 10 ≤ c) :
    GlobalBounds d n ((n + 2) ^ 2 ^ (d * c)) := by
  have h := small_power (n := n) hd (show 6 ≤ c by omega)
  have he : 2 ^ (d ^ 2 + 6 * d + 11) ≤ (n + 2) ^ 2 ^ (d * c) :=
    (Nat.le_mul_of_pos_right _ (show 0 < n + 1 by omega)).trans h
  have h2 : 2 ^ (d + 1) ≤ 2 ^ (d ^ 2 + 6 * d + 11) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have ht : d < 2 ^ d := Nat.lt_two_pow_self
  rw [pow_succ 2 d] at h2
  have hn : (n + 2) ^ 2 ≤ (n + 2) ^ 2 ^ (d * c) := by
    have hu : d * c < 2 ^ (d * c) := Nat.lt_two_pow_self
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  refine ⟨⟨rfl, ?_⟩, ?_, ?_, (aB_le _).trans he, ?_, by nlinarith, by nlinarith⟩
  · have := Nat.mul_le_mul_right (n + 1) (show 2 * (d + 1) ≤ 2 ^ (d ^ 2 + 6 * d + 11) by
      omega)
    nlinarith
  · rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (show 2 ^ d ≤ 2 ^ (d ^ 2 + 6 * d + 11) by omega)).trans h
  · exact (Nat.pow_le_pow_right (by decide) (by nlinarith)).trans he
  · exact (Nat.mul_le_mul (aB_le _) (Nat.le_succ n)).trans h

theorem startCost_le (d n : ℕ) : startCost d n ≤ startCost d 1 * (n + 1) := by
  unfold startCost
  nlinarith

theorem correction_cost_le (d n U : ℕ) :
    startCost d n + (100 + (n + 1) * 47 + (3 * scaleFactor d + U) * (n + 1) ^ 3) +
      (100 + d * n * 400) ≤ correctionTime d U * (n + 1) ^ 3 := by
  have hn : n + 1 ≤ (n + 1) ^ 3 := by
    simpa using Nat.pow_le_pow_right (show 0 < n + 1 by omega) (show 1 ≤ 3 by decide)
  have h1 := (startCost_le d n).trans (Nat.mul_le_mul_left _ hn)
  have h2 := Nat.mul_le_mul_left (d * 400) hn
  unfold correctionTime
  nlinarith

theorem polyTime_of_center (body : Command) (A c : ℕ) (hA : 3 ≤ A) (hc : 10 ≤ c)
    (hw : (correctionCommand body).wf A 0 = true)
    (h : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ U : ℕ, ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)),
      ¬PairwiseCommuting s → ∀ j ≤ scaleIndex s,
        CenterStepSpec body s (scaleIndex s) j ((n + 2) ^ 2 ^ (d * c)) (2 + 2 * d * n) U) :
    CorrectionProgram (fun d => 2 ^ (d * c + 1) + 3 * d + 2 * A + 10) := by
  refine polyTime_of_command (correctionCommand body) A c hA (by omega) hw fun d _ hd => ?_
  obtain ⟨U, hu⟩ := h d hd
  refine ⟨correctionTime d U, fun n s hnc σ hin hz => ?_⟩
  have g := globalBounds n hd hc
  have init := triple_start (s := s) g.sizes g.power g.tau g.constant
  have scales := triple_processScales g.sizes hnc g.four g.radius (hu n s hnc)
  have output := triple_writeAnswers g.sizes hnc
  have run := (init.seq scales).seq (output.mono
    (fun _ h => ⟨h.1.input.1, h.2⟩) (fun _ h => h) le_rfl)
  obtain ⟨hp, ht⟩ := run σ ⟨hin, hz⟩
  exact ⟨hp, ht.trans (correction_cost_le _ _ _)⟩

end B0180.Ram
