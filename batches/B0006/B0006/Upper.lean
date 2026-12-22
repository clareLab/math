module

public import B0006.PebbleDerivation
public import B0006.PathGrid

@[expose] public section

namespace B0006
open Finset Statements

namespace PathGrid

variable (p : PathGrid) {k s l i j : Nat} {U : Finset Nat}

theorem derive_path {bound : Nat} (hk : 0 < k) (hspace : spaceFor k (bound+1) ≤ s) (hi : i < p.r)
    (hj : j < p.b)
    (cap : U.card ≤ bound) (keep : PebblesDerived p.graph k s U l) :
    PebblesDerived p.graph k s (insert (pathNode i j) U) (l + (j+1)*stepLength k) := by
  induction j with
  | zero =>
    have step := derive_vertex hk hspace keep (by omega) (p.mem_pathNode hi hj)
      (p.edges _ (p.mem_pathNode hi hj)).1
      (by change p.parents (pathNode i 0) ⊆ U; simp [parents_pathNode]) (Subset.refl _)
    rwa [zero_add, one_mul]
  | succ j ih =>
    have old := ih (by omega)
    have cap' := (card_insert_le (pathNode i j) U).trans (show U.card + 1 ≤ bound+1 by omega)
    have step := derive_vertex hk hspace old cap' (p.mem_pathNode hi hj)
      (p.edges _ (p.mem_pathNode hi hj)).1
      (by change p.parents (pathNode i (j+1)) ⊆ _; simp [parents_pathNode]) (subset_insert _ _)
    rw [Nat.succ_mul (j+1), ← Nat.add_assoc]
    exact step

def crossLength (p : PathGrid) (k : Nat) := p.r * ((p.b+1) * stepLength k)

theorem derive_cross (hk : 0 < k) (hspace : space k ≤ s) (hj : j < p.h)
    (old : PebblesDerived p.graph k s (p.crossPred j 0) l) :
    PebblesDerived p.graph k s {p.crossSink j} (l + p.crossLength k) := by
  have upto (i : Nat) (hi : i ≤ p.r) :
      PebblesDerived p.graph k s (p.crossPred j i) (l + i*((p.b+1)*stepLength k)) := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have cap : (p.crossPred j i).card ≤ 1 := by unfold crossPred; split_ifs <;> simp
      have pathDone := p.derive_path (bound := 1) hk hspace (i := i) hi
        (Nat.sub_lt p.b_pos (by decide : 0 < 1)) cap
        (ih (by omega))
      have sz : (insert (p.pathSink i) (p.crossPred j i)).card ≤ 2 :=
        (card_insert_le ..).trans (by omega)
      have top := derive_vertex hk hspace pathDone sz (p.mem_crossNode hj hi)
        (p.edges _ (p.mem_crossNode hj hi)).1 (by
          change p.parents (crossNode j i) ⊆ _
          rw [parents_crossNode]; exact Subset.refl _) (empty_subset _)
      have e : p.crossPred j (i+1) = {crossNode j i} := by simp [crossPred]
      rw [e, Nat.succ_mul i, Nat.succ_mul p.b, ← Nat.add_assoc, ← Nat.add_assoc]
      rw [Nat.sub_add_cancel p.b_pos, Nat.succ_mul p.b] at top
      exact top
  have e : p.crossPred j p.r = {p.crossSink j} := by
    simp [crossPred, show p.r ≠ 0 from Nat.ne_of_gt p.r_pos, crossSink]
  rw [← e]
  exact upto p.r le_rfl

theorem upper_clausal (hk : 0 < k) (hspace : space k ≤ s) :
    ∃ d l, Refutes (problem p.graph k) k s (Clausal (lineWidth k)) d l ∧
      l ≤ p.h * p.crossLength k + stepLength k := by
  have crosses (j : Nat) (hj : j ≤ p.h) :
      PebblesDerived p.graph k s (p.crossPred j 0) (j * p.crossLength k) := by
    induction j with
    | zero => simpa [crossPred] using pebblesDerived_empty p.graph k s
    | succ j ih =>
      have last := p.derive_cross hk hspace (j := j) hj (ih (by omega))
      simpa [crossPred, Nat.succ_mul] using last
  have done := crosses p.h le_rfl
  have e : p.crossPred p.h 0 = {p.graph.target} := by
    simp [crossPred, show p.h ≠ 0 from Nat.ne_of_gt p.h_pos, graph]
  rw [e] at done
  exact finish_clausal hk hspace done

theorem parent_width (A : Clause) (h : A ∈ formula p.graph) : A.card ≤ 3 := by
  rcases mem_insert.mp h with rfl | old
  · simp
  obtain ⟨v, hv, rfl⟩ := mem_image.mp old
  exact (card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans (p.edges v hv).1))

theorem input_size (k : Nat) :
    (problem p.graph k).card ≤ (p.vertices.card + 1)*axiomSize k ∧
    ∀ A ∈ problem p.graph k, ProperClause A ∧ A.card ≤ 3*(k+1) := by
  have sizes (A : Clause) (ha : A ∈ formula p.graph) :=
    expansion_size (read := xorRead (bits k)) (B := bits k) (r := k+1)
      (p.parent_width A ha) (fun _ _ => (row_card ..).le)
  constructor
  · have step : (formula p.graph).card ≤ p.vertices.card + 1 :=
      (card_insert_le ..).trans (Nat.succ_le_succ card_image_le)
    exact (card_biUnion_le_card_mul (formula p.graph) _ (axiomSize k)
      (fun A ha => (sizes A ha).1)).trans (Nat.mul_le_mul_right _ step)
  · intro U hu
    obtain ⟨A, ha, hU⟩ := mem_biUnion.mp hu
    exact (sizes A ha).2 U hU

end PathGrid

end B0006
