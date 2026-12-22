module

public import B0009.BatchBounds

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated
open Finset Resolution XorPebbling

theorem Shape.all_forced (p : Shape) {E : Finset Nat}
    (hit : p.graph.target ∈ E) (h : Frontier p.graph E ∅) : p.vertices ⊆ E := by
  have row (j : Nat) (hj : j < p.h) (i : Nat) (hi : i < p.r) : high j i ∈ E :=
    p.closed_row h j (p.forced E hit h (mem_image_of_mem _ (mem_range.mpr hj))) (by simp) i hi
  intro v hv
  rcases mem_union.mp hv with leg | path
  · obtain ⟨i, hi, j, hj, rfl⟩ := mem_rectangle.mp leg
    have top := row 0 p.rows i (mem_range.mp hi)
    have edge : p.anchor i ∈ p.graph.parents (high 0 i) := by
      change p.anchor i ∈ p.parents _
      rw [Shape.parents_high]
      exact mem_insert_self ..
    have ready := (mem_union.mp (h _ top edge)).resolve_right (notMem_empty _)
    exact p.closed_leg h i ready (by simp) j hj
  · obtain ⟨j, hj, i, hi, rfl⟩ := mem_rectangle.mp path
    exact row j (mem_range.mp hj) i hi

theorem Shape.work (p : Shape) {s t : Nat} (h : Complete p.graph s t) : p.vertices.card ≤ t := by
  obtain ⟨X, Y, E, past, small, win⟩ := Play.cut h t
  rw [Nat.sub_self] at past
  cases past
  have last : p.graph.target ∈ E := by simpa using win.black (mem_singleton_self _)
  have closed : Frontier p.graph E ∅ := by simpa using win.boundary
  exact (card_le_card (p.all_forced last closed)).trans small

namespace Bounds
open Batch

variable {r n s k d l : Nat} {hr : 0 < r} {hn : 0 < n}

theorem baseline (hk : 0 < k)
    (h : Refutes (problem (shape r n hr hn).graph k) k s Semantic d l) :
    2*r*n+1 ≤ 4*d ∧ d ≤ l := by
  let p := shape r n hr hn
  obtain ⟨t, run, le, _⟩ := xor_strategy hk (XorBlocks.apart k _)
    (fun _ _ => XorBlocks.row_card ..) h
  rw [← size hr hn]
  exact ⟨(Nat.succ_le_succ (p.work run)).trans le, source_downloads h⟩

theorem resolution_curve :
    ∃ C K : Nat, 0 < C ∧ ∀ r n : Nat, 0 < r → r ≤ n → ∃ Q : BlockCNF,
      (2*r*n ≤ Q.card * 6 ∧ Q.card ≤ (2*r*n+1) * 64) ∧
      (∀ A ∈ Q, ProperClause A ∧ A.card ≤ 6) ∧
      (∀ s d l, Refutes Q 1 s Semantic d l → 2*r*n+1 ≤ 4*d ∧ d ≤ l) ∧
      (∀ s, C ≤ s → 12*s ≤ r →
        (∀ d l, Refutes Q 1 s Semantic d l → r*n*n ≤ 192*s*d ∧ d ≤ l) ∧
        (∃ d l, Refutes Q 1 s Syntax d l ∧ s*l ≤ K * (r*n*n))) ∧
      (∃ d l, Refutes Q 1 (C*r) Syntax d l ∧ l ≤ K * (2*r*n+1)) := by
  refine ⟨threshold 1, factor 1 + stepLength 1, threshold_pos 1, ?_⟩
  intro r n hr tall
  have hn := hr.trans_le tall
  obtain ⟨lo, hi, width⟩ := dimensions (by decide : 0 < 1) hr hn
  refine ⟨problem (shape r n hr hn).graph 1, ⟨lo, hi⟩, width,
    fun _ _ _ => baseline (by decide), ?_, ?_⟩
  · intro s hspace wide
    have pos := (threshold_pos 1).trans_le hspace
    obtain ⟨d, l, path, bound⟩ := upper (hr := hr) (hn := hn) (by omega) hspace
    exact ⟨fun _ _ => resolution_lower pos wide tall, d, l, path,
      bound.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))⟩
  · obtain ⟨d, l, h, bound⟩ := upper_linear 1 hr hn
    rw [Nat.mul_comm (threshold 1)]
    rw [Nat.mul_comm] at bound
    exact ⟨d, l, h, bound.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))⟩

end Bounds
end B0009.Pebbling.Repeated
