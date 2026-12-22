module

public import B0009.Cumulative
import Mathlib.Tactic.Ring

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated.Downloads
open Finset Resolution XorPebbling Bounds Batch

variable {r n s d l z : Nat} {hr : 0 < r} {hn : 0 < n}

theorem lower_small_space (tall : r ≤ n) (large : 3 ≤ r*n) (small : 4*s ≤ r)
    (h : Cumulative (problem (shape r n hr hn).graph 1) 1 s Semantic d l z) :
    r*n*n ≤ 8*z ∧ r*n*n ≤ 8*(s*d) ∧ d ≤ l := by
  obtain ⟨x, hrun, le⟩ := h.weighted card (fun _ => le_rfl)
  have hlow := restricted tall large small hrun
  have cap := hrun.bound (c := s) (fun _ ok => ok.1)
  rw [Nat.mul_comm] at cap
  exact ⟨hlow.trans (Nat.mul_le_mul_left _ le), hlow.trans (Nat.mul_le_mul_left _ cap),
    source_downloads h.refutes⟩

theorem lower_any_space (tall : r ≤ n) (large : 3 ≤ r*n)
    (h : Cumulative (problem (shape r n hr hn).graph 1) 1 s Semantic d l z) :
    r*r*n ≤ 32*z ∧ 2*r*n+1 ≤ 4*d ∧ d ≤ l := by
  obtain ⟨x, hrun, le⟩ := h.weighted (minCard r) (fun _ => min_le_right ..)
  exact ⟨(minCard_lower tall large hrun).trans (Nat.mul_le_mul_left _ le),
    baseline (by decide) h.refutes⟩

theorem upper_linear_cumulative (hr : 0 < r) (hn : 0 < n) :
    ∃ d l z, Cumulative (problem (shape r n hr hn).graph 1) 1 (threshold 1*r) Syntax d l z ∧
      l ≤ 3 * stepLength 1 * (r*n) ∧ z ≤ 6 * threshold 1 * stepLength 1 * (r*r*n) := by
  obtain ⟨d, l, path, bound⟩ := upper_linear 1 hr hn
  rw [Nat.mul_comm r (threshold 1)] at path
  obtain ⟨z, hrun⟩ := path.cumulative
  have linear : l ≤ 3 * stepLength 1 * (r*n) := by
    calc
      _ ≤ (2*r*n+1) * stepLength 1 := bound
      _ ≤ 3*(r*n) * stepLength 1 := Nat.mul_le_mul_right _ (by
        have := Nat.mul_pos hr hn
        rw [Nat.mul_assoc]
        omega)
      _ = _ := by ring
  refine ⟨d, l, z, hrun, linear, hrun.bound.trans ?_⟩
  calc
    _ ≤ 2*(threshold 1*r * (3 * stepLength 1 * (r*n))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ linear)
    _ = _ := by ring

theorem curve :
    ∃ C K : Nat, 0 < C ∧ ∀ r n : Nat, 0 < r → r ≤ n → 3 ≤ r*n → ∃ Q : BlockCNF,
      (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1)*64) ∧
      (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
      (∀ s d l z, Cumulative Q 1 s Semantic d l z →
        r*r*n ≤ 32*z ∧ 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
      (∀ s, C ≤ s → 4*s ≤ r →
        (∀ d l z, Cumulative Q 1 s Semantic d l z →
          r*n*n ≤ 8*z ∧ r*n*n ≤ 8*(s*d) ∧ d ≤ l) ∧
        (∃ d l z, Cumulative Q 1 s Syntax d l z ∧
          s*l ≤ K * (r*n*n) ∧ z ≤ K * (r*n*n))) ∧
      (∃ d l z, Cumulative Q 1 (C*r) Syntax d l z ∧
        l ≤ K * (r*n) ∧ z ≤ K * (r*r*n)) := by
  let K := 2 * factor 1 + 3 * stepLength 1 + 6 * threshold 1 * stepLength 1
  refine ⟨threshold 1, K, threshold_pos 1, ?_⟩
  intro r n hr tall large
  have hn := hr.trans_le tall
  obtain ⟨lo, hi, width⟩ := dimensions (by decide : 0 < 1) hr hn
  refine ⟨problem (shape r n hr hn).graph 1, ⟨lo, hi⟩, width,
    fun _ _ _ _ => lower_any_space tall large, ?_, ?_⟩
  · intro s hspace small
    obtain ⟨d, l, path, bound⟩ := upper (hr := hr) (hn := hn) (by omega) hspace
    obtain ⟨z, hrun⟩ := path.cumulative
    refine ⟨fun _ _ _ => lower_small_space tall large small, d, l, z, hrun,
      bound.trans (Nat.mul_le_mul_right _ (by unfold K; omega)), ?_⟩
    have le := hrun.bound.trans (Nat.mul_le_mul_left 2 bound)
    rw [← Nat.mul_assoc] at le
    exact le.trans (Nat.mul_le_mul_right _ (by unfold K; omega))
  · obtain ⟨d, l, z, hrun, len, vol⟩ := upper_linear_cumulative hr hn
    exact ⟨d, l, z, hrun, len.trans (Nat.mul_le_mul_right _ (by unfold K; omega)),
      vol.trans (Nat.mul_le_mul_right _ (by unfold K; omega))⟩

end B0009.Pebbling.Repeated.Downloads
