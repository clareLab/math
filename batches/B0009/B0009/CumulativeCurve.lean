module

public import B0009.Cumulative
import Mathlib.Tactic.Ring

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated.Cost
open Finset Resolution Replay Bounds Batch

variable {r n s d l z : Nat} {hr : 0 < r} {hn : 0 < n}

theorem low_budget (tall : r ≤ n) (large : 3 ≤ r*n) (small : 4*s ≤ r)
    (h : Cumulative (problem (shape r n hr hn).graph 1) 1 s Semantic d l z) :
    r*n*n ≤ 8*z ∧ r*n*n ≤ 8*(s*d) ∧ d ≤ l := by
  obtain ⟨x, bill, le⟩ := h.bill card (fun _ => le_rfl)
  have pay := restricted tall large small bill
  have cap := bill.bound (c := s) (fun _ ok => ok.1)
  rw [Nat.mul_comm] at cap
  exact ⟨pay.trans (Nat.mul_le_mul_left _ le), pay.trans (Nat.mul_le_mul_left _ cap),
    source_downloads h.refutes⟩

theorem any_budget (tall : r ≤ n) (large : 3 ≤ r*n)
    (h : Cumulative (problem (shape r n hr hn).graph 1) 1 s Semantic d l z) :
    r*r*n ≤ 32*z ∧ 2*r*n+1 ≤ 4*d ∧ d ≤ l := by
  obtain ⟨x, bill, le⟩ := h.bill (clipped r) (fun _ => min_le_right ..)
  exact ⟨(clipped_lower tall large bill).trans (Nat.mul_le_mul_left _ le),
    baseline (by decide) h.refutes⟩

theorem cheap (hr : 0 < r) (hn : 0 < n) :
    ∃ d l z, Cumulative (problem (shape r n hr hn).graph 1) 1 (threshold 1*r) Syntax d l z ∧
      l ≤ 3 * charge 1 * (r*n) ∧ z ≤ 6 * threshold 1 * charge 1 * (r*r*n) := by
  obtain ⟨d, l, path, bound⟩ := fast 1 hr hn
  rw [Nat.mul_comm r (threshold 1)] at path
  obtain ⟨z, bill⟩ := path.cumulative
  have linear : l ≤ 3 * charge 1 * (r*n) := by
    calc
      _ ≤ (2*r*n+1) * charge 1 := bound
      _ ≤ 3*(r*n) * charge 1 := Nat.mul_le_mul_right _ (by
        have := Nat.mul_pos hr hn
        rw [Nat.mul_assoc]
        omega)
      _ = _ := by ring
  refine ⟨d, l, z, bill, linear, bill.bound.trans ?_⟩
  calc
    _ ≤ 2*(threshold 1*r * (3 * charge 1 * (r*n))) :=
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
  let K := 2 * factor 1 + 3 * charge 1 + 6 * threshold 1 * charge 1
  refine ⟨threshold 1, K, threshold_pos 1, ?_⟩
  intro r n hr tall large
  have hn := hr.trans_le tall
  obtain ⟨lo, hi, width⟩ := dimensions (by decide : 0 < 1) hr hn
  refine ⟨problem (shape r n hr hn).graph 1, ⟨lo, hi⟩, width,
    fun _ _ _ _ => any_budget tall large, ?_, ?_⟩
  · intro s room small
    obtain ⟨d, l, path, bound⟩ := upper (hr := hr) (hn := hn) (by omega) room
    obtain ⟨z, bill⟩ := path.cumulative
    refine ⟨fun _ _ _ => low_budget tall large small, d, l, z, bill,
      bound.trans (Nat.mul_le_mul_right _ (by unfold K; omega)), ?_⟩
    have le := bill.bound.trans (Nat.mul_le_mul_left 2 bound)
    rw [← Nat.mul_assoc] at le
    exact le.trans (Nat.mul_le_mul_right _ (by unfold K; omega))
  · obtain ⟨d, l, z, bill, len, vol⟩ := cheap hr hn
    exact ⟨d, l, z, bill, len.trans (Nat.mul_le_mul_right _ (by unfold K; omega)),
      vol.trans (Nat.mul_le_mul_right _ (by unfold K; omega))⟩

end B0009.Pebbling.Repeated.Cost
