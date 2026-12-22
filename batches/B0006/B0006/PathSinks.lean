module

public import B0006.Quadratic
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0006
open Finset Statements

variable {k s n d l : Nat}

namespace PathGrid

variable (p : PathGrid)

def pathSinks (r : Nat) := (range r).image p.pathSink

theorem card_pathSinks_le (r : Nat) : (p.pathSinks r).card ≤ r :=
  card_image_le.trans (card_range _).le

theorem derive_pathSinks (hk : 0 < k) (hspace : spaceFor k (p.r+1) ≤ s) :
    PebblesDerived p.graph k s (p.pathSinks p.r) (p.r * (p.b * stepLength k)) := by
  have aux (i : Nat) (hi : i ≤ p.r) :
      PebblesDerived p.graph k s (p.pathSinks i) (i * (p.b * stepLength k)) := by
    induction i with
    | zero => simpa [pathSinks] using pebblesDerived_empty p.graph k s
    | succ i ih =>
      have old := ih (by omega)
      have done := p.derive_path hk hspace (i := i) hi (Nat.sub_lt p.b_pos (by decide : 0 < 1))
        ((p.card_pathSinks_le i).trans (by omega)) old
      rw [Nat.sub_add_cancel p.b_pos] at done
      rw [pathSinks, range_add_one, image_insert, Nat.succ_mul]
      exact done
  exact aux _ le_rfl

theorem derive_cross_pathSinks {j : Nat} (hk : 0 < k) (hspace : spaceFor k (p.r+1) ≤ s)
    (hj : j < p.h) (old : PebblesDerived p.graph k s (p.crossPred j 0 ∪ p.pathSinks p.r) l) :
    PebblesDerived p.graph k s (insert (p.crossSink j) (p.pathSinks p.r))
      (l + p.r * stepLength k) := by
  have upto (i : Nat) (hi : i ≤ p.r) :
      PebblesDerived p.graph k s (p.crossPred j i ∪ p.pathSinks p.r) (l + i * stepLength k) := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have cap : (p.crossPred j i).card ≤ 1 := by unfold crossPred; split_ifs <;> simp
      have total := (card_union_le (p.crossPred j i) (p.pathSinks p.r)).trans
        (Nat.add_le_add cap (p.card_pathSinks_le p.r))
      have ready : p.graph.parents (crossNode j i) ⊆ p.crossPred j i ∪ p.pathSinks p.r := by
        change p.parents _ ⊆ _
        rw [parents_crossNode]
        exact insert_subset (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi)))
          subset_union_left
      have step := derive_vertex hk hspace (ih (by omega)) (by omega) (p.mem_crossNode hj hi)
        (p.edges _ (p.mem_crossNode hj hi)).1 ready subset_union_right
      have e : p.crossPred j (i+1) = {crossNode j i} := by simp [crossPred]
      rw [e, singleton_union, Nat.succ_mul, ← Nat.add_assoc]
      exact step
  have e : p.crossPred j p.r = {p.crossSink j} := by
    simp [crossPred, show p.r ≠ 0 from Nat.ne_of_gt p.r_pos, crossSink]
  rw [← singleton_union, ← e]
  exact upto p.r le_rfl

theorem upper_clausal_pathSinks (hk : 0 < k) :
    ∃ d l, Refutes (problem p.graph k) k (spaceFor k (p.r+1)) (Clausal (lineWidth k)) d l ∧
      l ≤ (p.vertices.card + 1) * stepLength k := by
  let S := spaceFor k (p.r+1)
  have hspace : space k ≤ S := Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ p.r_pos)) _
  have crosses (j : Nat) (hj : j ≤ p.h) :
      PebblesDerived p.graph k S (p.crossPred j 0 ∪ p.pathSinks p.r)
        (p.r * (p.b * stepLength k) + j * (p.r * stepLength k)) := by
    induction j with
    | zero =>
      simpa [crossPred] using p.derive_pathSinks hk (show spaceFor k (p.r+1) ≤ S from le_rfl)
    | succ j ih =>
      have step := p.derive_cross_pathSinks hk le_rfl (j := j) hj (ih (by omega))
      simpa [crossPred, Nat.succ_mul, Nat.add_assoc] using step
  have done := crosses p.h le_rfl
  have e : p.crossPred p.h 0 = {p.graph.target} := by
    simp [crossPred, show p.h ≠ 0 from Nat.ne_of_gt p.h_pos, graph]
  rw [e] at done
  have sub : pebbleFormulas k {p.graph.target} ⊆
      pebbleFormulas k ({p.graph.target} ∪ p.pathSinks p.r) := by
    intro X hx
    obtain ⟨i, hi, mem⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i, mem_union_left _ hi, mem⟩
  obtain ⟨d, l, path, bound⟩ := finish_clausal (g := p.graph) hk hspace (Derivable.erase done sub)
  exact ⟨d, l, path, bound.trans (by rw [size]; exact le_of_eq (by ring))⟩

theorem h_le_length {t : Nat} (run : Complete p.graph s t) : p.h ≤ t := by
  obtain ⟨X, Y, E, past, small, win⟩ := Play.split run t
  rw [Nat.sub_self] at past
  cases past
  have last : p.graph.target ∈ E := by simpa using win.black (mem_singleton_self _)
  have closed : ParentClosed p.graph E ∅ := by simpa using win.boundary
  rw [← p.card_crossSinks]
  exact (card_le_card (p.forced E last closed)).trans small

end PathGrid

def largeSpace (k s : Nat) := spaceFor k ((2 * pebbleBound k s + 1) + 1)

def largeSpaceFactor (k s : Nat) :=
  let r := 2 * pebbleBound k s + 1
  (r + r*r + 1) * stepLength k

theorem linear_length_clausal (hk : 0 < k) (s n : Nat) :
    ∃ d l, Refutes (hardFormula k s n) k (largeSpace k s) (Clausal (lineWidth k)) d l ∧
      l ≤ largeSpaceFactor k s * (n+1) := by
  let p := pathGridOf (pebbleBound k s) n
  obtain ⟨d, l, run, hlen⟩ := p.upper_clausal_pathSinks hk
  refine ⟨d, l, run, hlen.trans ?_⟩
  unfold largeSpaceFactor
  dsimp only
  rw [Nat.mul_right_comm _ (stepLength k), Nat.add_mul _ 1 (n+1), one_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (linear_size (pebbleBound k s) n) (by omega))

theorem any_space_lower {t : Nat} (hk : 0 < k)
    (h : Refutes (hardFormula k s n) k t Semantic d l) : n+1 ≤ 4*d ∧ d ≤ l := by
  let p := pathGridOf (pebbleBound k s) n
  obtain ⟨u, run, hlen, _⟩ := xor_pebbling_of_refutes (g := p.graph) (B := bits k) hk
    (apart k _) (fun _ _ => row_card ..) h
  have le := p.h_le_length run
  have enough : n ≤ n*(2*pebbleBound k s) :=
    Nat.le_mul_of_pos_right _ (by unfold pebbleBound; omega)
  change n*(2*pebbleBound k s)+1 ≤ u at le
  exact ⟨by omega, downloads_le_length h⟩

theorem lt_largeSpace (hk : 0 < k) (s : Nat) : s < largeSpace k s := by
  have pos : 0 < (fanout (k+1) k)^(k-1) := Nat.pow_pos (by unfold fanout; omega)
  have lower : s ≤ s^k := by
    cases s with
    | zero => exact Nat.zero_le _
    | succ i =>
      simpa using Nat.pow_le_pow_right (n := i+1) (by omega) hk
  have big : s ≤ supportBound k (k+1) s :=
    lower.trans (Nat.le_mul_of_pos_left _ pos)
  have nonzero : 0 < unitSize k := Nat.pow_pos (by decide)
  exact lt_of_lt_of_le (b := 2 * pebbleBound k s + 1 + 1) (by unfold pebbleBound; omega)
    ((Nat.le_mul_of_pos_right _ nonzero).trans (Nat.le_add_right _ _))

end B0006
