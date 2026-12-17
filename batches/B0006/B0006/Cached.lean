module

public import B0006.Quadratic
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0006
open Finset Statements

variable {k s n d l : Nat}

namespace Shape

variable (p : Shape)

def cache (r : Nat) := (range r).image p.anchor

theorem cache_size (r : Nat) : (p.cache r).card ≤ r :=
  card_image_le.trans (card_range _).le

theorem warm (hk : 0 < k) (room : roomFor k (p.r+1) ≤ s) :
    Stored p.graph k s (p.cache p.r) (p.r * (p.b * cost k)) := by
  have aux (i : Nat) (hi : i ≤ p.r) :
      Stored p.graph k s (p.cache i) (i * (p.b * cost k)) := by
    induction i with
    | zero => simpa [cache] using start p.graph k s
    | succ i ih =>
      have old := ih (by omega)
      have done := p.leg hk room (i := i) hi (Nat.sub_lt p.depth (by decide : 0 < 1))
        ((p.cache_size i).trans (by omega)) old
      rw [Nat.sub_add_cancel p.depth] at done
      rw [cache, range_add_one, image_insert, Nat.succ_mul]
      exact done
  exact aux _ le_rfl

theorem cached_row {j : Nat} (hk : 0 < k) (room : roomFor k (p.r+1) ≤ s) (hj : j < p.h)
    (old : Stored p.graph k s (p.prior j 0 ∪ p.cache p.r) l) :
    Stored p.graph k s (insert (p.last j) (p.cache p.r)) (l + p.r * cost k) := by
  have upto (i : Nat) (hi : i ≤ p.r) :
      Stored p.graph k s (p.prior j i ∪ p.cache p.r) (l + i * cost k) := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have cap : (p.prior j i).card ≤ 1 := by unfold prior; split_ifs <;> simp
      have total := (card_union_le (p.prior j i) (p.cache p.r)).trans
        (Nat.add_le_add cap (p.cache_size p.r))
      have ready : p.graph.parents (high j i) ⊆ p.prior j i ∪ p.cache p.r := by
        change p.parents _ ⊆ _
        rw [parents_high]
        exact insert_subset (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi)))
          subset_union_left
      have step := place hk room (ih (by omega)) (by omega) (p.mem_high hj hi)
        (p.edges _ (p.mem_high hj hi)).1 ready subset_union_right
      have e : p.prior j (i+1) = {high j i} := by simp [prior]
      rw [e, singleton_union, Nat.succ_mul, ← Nat.add_assoc]
      exact step
  have e : p.prior j p.r = {p.last j} := by
    simp [prior, show p.r ≠ 0 from Nat.ne_of_gt p.cols, last]
  rw [← singleton_union, ← e]
  exact upto p.r le_rfl

theorem cached_upper_clausal (hk : 0 < k) :
    ∃ d l, Refutes (problem p.graph k) k (roomFor k (p.r+1)) (Clausal (lineWidth k)) d l ∧
      l ≤ (p.vertices.card + 1) * cost k := by
  let S := roomFor k (p.r+1)
  have room : space k ≤ S := Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ p.cols)) _
  have rows (j : Nat) (hj : j ≤ p.h) :
      Stored p.graph k S (p.prior j 0 ∪ p.cache p.r)
        (p.r * (p.b * cost k) + j * (p.r * cost k)) := by
    induction j with
    | zero => simpa [prior] using p.warm hk (show roomFor k (p.r+1) ≤ S from le_rfl)
    | succ j ih =>
      have step := p.cached_row hk le_rfl (j := j) hj (ih (by omega))
      simpa [prior, Nat.succ_mul, Nat.add_assoc] using step
  have done := rows p.h le_rfl
  have e : p.prior p.h 0 = {p.graph.target} := by
    simp [prior, show p.h ≠ 0 from Nat.ne_of_gt p.rows, graph]
  rw [e] at done
  have sub : board k {p.graph.target} ⊆ board k ({p.graph.target} ∪ p.cache p.r) := by
    intro X hx
    obtain ⟨i, hi, mem⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i, mem_union_left _ hi, mem⟩
  obtain ⟨d, l, path, bound⟩ := finish_clausal (g := p.graph) hk room (Built.erase done sub)
  exact ⟨d, l, path, bound.trans (by rw [size]; exact le_of_eq (by ring))⟩

theorem compulsory {t : Nat} (run : Complete p.graph s t) : p.h ≤ t := by
  obtain ⟨X, Y, E, past, small, win⟩ := Play.cut run t
  rw [Nat.sub_self] at past
  cases past
  have last : p.graph.target ∈ E := by simpa using win.black (mem_singleton_self _)
  have closed : Frontier p.graph E ∅ := by simpa using win.boundary
  rw [← p.marks_card]
  exact (card_le_card (p.forced E last closed)).trans small

end Shape

def cacheSpace (k s : Nat) := roomFor k ((2 * budget k s + 1) + 1)

def cacheFactor (k s : Nat) :=
  let r := 2 * budget k s + 1
  (r + r*r + 1) * cost k

theorem cached_length_clausal (hk : 0 < k) (s n : Nat) :
    ∃ d l, Refutes (hard k s n) k (cacheSpace k s) (Clausal (lineWidth k)) d l ∧
      l ≤ cacheFactor k s * (n+1) := by
  let p := instanceAt (budget k s) n
  obtain ⟨d, l, run, price⟩ := p.cached_upper_clausal hk
  refine ⟨d, l, run, price.trans ?_⟩
  unfold cacheFactor
  dsimp only
  rw [Nat.mul_right_comm _ (cost k), Nat.add_mul _ 1 (n+1), one_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (linear_size (budget k s) n) (by omega))

theorem any_space_lower {t : Nat} (hk : 0 < k)
    (h : Refutes (hard k s n) k t Semantic d l) : n+1 ≤ 4*d ∧ d ≤ l := by
  let p := instanceAt (budget k s) n
  obtain ⟨u, run, price, _⟩ := xor_strategy (g := p.graph) (B := bits k) hk
    (apart k _) (fun _ _ => row_card ..) h
  have le := p.compulsory run
  have enough : n ≤ n*(2*budget k s) := Nat.le_mul_of_pos_right _ (by unfold budget; omega)
  change n*(2*budget k s)+1 ≤ u at le
  exact ⟨by omega, source_downloads h⟩

theorem cache_larger (hk : 0 < k) (s : Nat) : s < cacheSpace k s := by
  have pos : 0 < (fanout (k+1) k)^(k-1) := Nat.pow_pos (by unfold fanout; omega)
  have lower : s ≤ s^k := by
    cases s with
    | zero => exact Nat.zero_le _
    | succ i =>
      simpa using Nat.pow_le_pow_right (n := i+1) (by omega) hk
  have big : s ≤ supportBound k (k+1) s :=
    lower.trans (Nat.le_mul_of_pos_left _ pos)
  have nonzero : 0 < bundleCost k := Nat.pow_pos (by decide)
  exact lt_of_lt_of_le (b := 2 * budget k s + 1 + 1) (by unfold budget; omega)
    ((Nat.le_mul_of_pos_right _ nonzero).trans (Nat.le_add_right _ _))

end B0006
