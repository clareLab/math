module

public import B0009.PathAssignment

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated.Downloads
open Finset Resolution XorPebbling

private theorem past_sum (d L : Nat) (f : Nat → Nat) (zero : f 0 = 0) :
    ∑ i ∈ range (d+L), f (i-L) = ∑ i ∈ range d, f i := by
  rw [Nat.add_comm, sum_range_add]
  have first : ∑ i ∈ range L, f (i-L) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [Nat.sub_eq_zero_of_le (mem_range.mp hi).le, zero]
  simp [first]

private theorem future_sum (d L : Nat) (f : Nat → Nat) :
    ∑ i ∈ range (d+L), f (min i d) = (∑ i ∈ range d, f i) + L * f d := by
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [min_eq_left (mem_range.mp hi).le]
  · simp

theorem window_sum_bound (d L : Nat) (f w : Nat → Nat) (start : f 0 = 0)
    (left : w 0 = 0) (right : w d = 0)
    (step : ∀ i j, i ≤ j → j ≤ d → j-i ≤ L → f j ≤ f i + w i + w j) :
    L * f d ≤ 2 * ∑ i ∈ range d, w i := by
  have bound : ∑ i ∈ range (d+L), f (min i d) ≤
      ∑ i ∈ range (d+L), (f (i-L) + w (i-L) + w (min i d)) := by
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    exact step _ _ (by omega) (by omega) (by omega)
  rw [sum_add_distrib, sum_add_distrib, future_sum, past_sum _ _ _ start,
    past_sum _ _ _ left, future_sum, right, Nat.mul_zero] at bound
  omega

open scoped Classical
noncomputable def refutedRows (p : Shape) (k : Nat) (D : Family) :=
  (range p.h).filter (fun j => ¬realized p k D (rowAssignment j))

variable {p : Shape} {k d l z s : Nat} {D E : Family} {weight : Family → Nat}

theorem refutedRows_le (p : Shape) (k : Nat) (D : Family) : (refutedRows p k D).card ≤ p.h :=
  (card_filter_le ..).trans (card_range _).le

theorem at_start (hk : 0 < k) (p : Shape) (yes : ∀ a, Models D a) :
    (refutedRows p k D).card = 0 ∧ boundary p k D = ∅ := by
  have all (y : Assignment) : realized p k D y := by
    have free := xor_free (k := k) (B := bits k) (J := names p)
      (fun _ _ => by simp [bits, XorBlocks.bits, XorBlocks.row_card])
    have proj : projection ∅ (xorSubst (bits k)) (names p) = ∅ :=
      empty_projection hk (Nat.succ_pos k) (XorBlocks.apart k _)
        (fun _ _ => (XorBlocks.row_card ..).le) free
    obtain ⟨x, _, ok⟩ := (projection_spec (D := ∅) (read := xorSubst (bits k))
      (J := names p) y).mpr (by simp [proj])
    exact ⟨x, yes x, ok⟩
  constructor
  · simp [refutedRows, all]
  · exact subset_empty.mp (protects_iff.mp (fun _ _ y _ => all y))

theorem at_end (p : Shape) (k : Nat) (done : (∅ : Formula) ∈ D) :
    (refutedRows p k D).card = p.h ∧ boundary p k D = ∅ := by
  have bad (a : Assignment) (ha : Models D a) : False := by
    obtain ⟨_, mem, _⟩ := ha _ done
    contradiction
  have no (y : Assignment) : ¬realized p k D y := fun ⟨x, hx, _⟩ => bad x hx
  constructor
  · simp [refutedRows, no]
  · exact subset_empty.mp (protects_iff.mp (fun a ha => (bad a ha).elim))

theorem progress (pass : Reach p k D E d) (short : 2*d < p.r*p.b) :
    let a := (boundary p k D).card
    let b := (boundary p k E).card
    (refutedRows p k E).card ≤ (refutedRows p k D).card + a + b ∨ p.r < 2*(a+b) := by
  intro a b
  by_cases large : p.r < 2*(a+b)
  · exact .inr large
  let W := boundary p k D ∪ boundary p k E
  have cap : W.card ≤ a+b := card_union_le ..
  have sub : refutedRows p k E ⊆ refutedRows p k D ∪ W.image index := by
    intro j hj
    obtain ⟨row, fail⟩ := mem_filter.mp hj
    by_cases start : realized p k D (rowAssignment j)
    · apply mem_union_right
      by_contra miss
      have le := boundary_needed pass (mem_range.mp row) start fail W
        subset_union_left subset_union_right miss
      have cmp := Nat.mul_le_mul_right p.b (show p.r ≤ 2*(p.r-W.card) by omega)
      rw [Nat.mul_assoc] at cmp
      omega
    · exact mem_union_left _ (mem_filter.mpr ⟨row, start⟩)
  have size := (card_le_card sub).trans (card_union_le ..)
  have img : (W.image index).card ≤ a+b := card_image_le.trans cap
  exact .inl (by omega)

theorem weight_sum_lower (hk : 0 < k)
    (h : WeightedRefutes (problem p.graph k) k s Semantic weight d l z)
    (L : Nat) (w : Family → Nat)
    (empty : ∀ D, boundary p k D = ∅ → w D = 0)
    (hw : ∀ D, Within k s D → w D ≤ weight D)
    (step : ∀ D E a, Reach p k D E a → a ≤ L → Within k s D → Within k s E →
      (refutedRows p k E).card ≤ (refutedRows p k D).card + w D + w E) :
    L*p.h ≤ 2*z := by
  obtain ⟨F, run, done⟩ := h
  obtain ⟨S, tape⟩ := exists_checkpoints run
  obtain ⟨beginning, free⟩ := at_start hk p tape.first
  obtain ⟨finish, stop⟩ := at_end p k (D := S d) (by rwa [tape.last])
  have lower := window_sum_bound d L (fun i => (refutedRows p k (S i)).card) (fun i => w (S i))
    beginning (empty _ free) (empty _ stop)
    (fun i j le endAt short => step _ _ _ (tape.span i j le endAt) short
      (tape.valid _ (le.trans endAt)) (tape.valid _ endAt))
  rw [finish] at lower
  rw [← tape.total]
  exact lower.trans (Nat.mul_le_mul_left _ (sum_le_sum
    (fun i hi => hw _ (tape.valid i (mem_range.mp hi).le))))

end B0009.Pebbling.Repeated.Downloads
