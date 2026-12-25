module

public import B0107.Statements.Main

@[expose] public section

namespace B0107

open Finset

theorem two_mul_add_one_eq_zero (k : ℕ) : (2 * (k : Coordinate k) + 1) = 0 := by
  have h := ZMod.natCast_self (2 * k + 1)
  push_cast at h
  exact h

theorem natCast_inj_of_lt (k n m : ℕ) (hn : n < 2 * k + 1) (hm : m < 2 * k + 1)
    (h : (n : Coordinate k) = (m : Coordinate k)) : n = m := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at h
  exact h

theorem oddOffsets_injOn (k : ℕ) (i : Coordinate k) :
    Set.InjOn (fun t : ℕ => i + 1 + 2 * (t : Coordinate k)) (range k) := by
  intro t ht t' ht' h
  simp only [coe_range, Set.mem_Iio] at ht ht'
  have h2 : ((2 * t : ℕ) : Coordinate k) = ((2 * t' : ℕ) : Coordinate k) := by
    push_cast
    simpa using h
  have := natCast_inj_of_lt k _ _ (by omega) (by omega) h2
  omega

theorem prod_oddOffsets {R : Type*} [CommMonoid R] (k : ℕ) (i : Coordinate k)
    (f : Coordinate k → R) :
    ∏ j ∈ oddOffsets k i, f j = ∏ t ∈ range k, f (i + 1 + 2 * (t : Coordinate k)) :=
  prod_image (oddOffsets_injOn k i)

theorem prod_shift {R : Type*} [CommMonoid R] (k : ℕ) (f : Coordinate k → R) (j : Coordinate k) :
    f (j - 1) * ∏ t ∈ range k, f (j - 1 + 1 + 2 * (t : Coordinate k)) =
      f j * ∏ t ∈ range k, f (j + 1 + 1 + 2 * (t : Coordinate k)) := by
  have h1 : ∏ t ∈ range (k + 1), f (j + 2 * (t : Coordinate k)) =
      (∏ t ∈ range k, f (j - 1 + 1 + 2 * (t : Coordinate k))) * f (j - 1) := by
    rw [prod_range_succ]
    congr 1
    · refine prod_congr rfl fun t _ => ?_
      congr 1
      ring
    · congr 1
      linear_combination two_mul_add_one_eq_zero k
  have h2 : ∏ t ∈ range (k + 1), f (j + 2 * (t : Coordinate k)) =
      (∏ t ∈ range k, f (j + 1 + 1 + 2 * (t : Coordinate k))) * f j := by
    rw [prod_range_succ']
    congr 1
    · refine prod_congr rfl fun t _ => ?_
      congr 1
      push_cast
      ring
    · simp
  rw [mul_comm, ← h1, h2, mul_comm]

theorem prod_range_odd_even {R : Type*} [CommMonoid R] (g : ℕ → R) (k : ℕ) :
    g 0 * (∏ t ∈ range k, g (2 * t + 1)) * ∏ t ∈ range k, g (2 * t + 1 + 1) =
      ∏ s ∈ range (2 * k + 1), g s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring,
      prod_range_succ (fun t => g (2 * t + 1)) k, prod_range_succ (fun t => g (2 * t + 1 + 1)) k,
      prod_range_succ g (2 * k + 1 + 1), prod_range_succ g (2 * k + 1), ← ih]
    ac_rfl

theorem prod_range_add_eq_prod (k : ℕ) {R : Type*} [CommMonoid R] (f : Coordinate k → R)
    (i : Coordinate k) : ∏ s ∈ range (2 * k + 1), f (i + (s : Coordinate k)) = ∏ j, f j := by
  rw [prod_range]
  refine Fintype.prod_bijective (fun s : Fin (2 * k + 1) => i + ((s : ℕ) : Coordinate k)) ?_ _ _
    fun _ => rfl
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun s s' h => Fin.ext (natCast_inj_of_lt k _ _ s.2 s'.2 (add_left_cancel h)), ?_⟩
  simp [ZMod.card]

theorem prod_cycle {R : Type*} [CommMonoid R] (k : ℕ) (f : Coordinate k → R) (i : Coordinate k) :
    f i * (∏ t ∈ range k, f (i + 1 + 2 * (t : Coordinate k))) *
        ∏ t ∈ range k, f (i + 1 + 1 + 2 * (t : Coordinate k)) = ∏ j, f j := by
  rw [← prod_range_add_eq_prod k f i, ← prod_range_odd_even (fun s => f (i + (s : Coordinate k)))]
  congr 1
  · congr 1
    · simp
    · refine prod_congr rfl fun t _ => ?_
      congr 1
      push_cast
      ring
  · refine prod_congr rfl fun t _ => ?_
    congr 1
    push_cast
    ring

theorem coordinate_even_or_odd (k : ℕ) (j : Coordinate k) :
    (∃ s : Fin (k + 1), j = 2 * ((s : ℕ) : Coordinate k)) ∨
      ∃ t ∈ range k, j = 1 + 2 * (t : Coordinate k) := by
  have hj : j = ((j.val : ℕ) : Coordinate k) := (ZMod.natCast_zmod_val j).symm
  have hlt : j.val < 2 * k + 1 := ZMod.val_lt j
  rcases Nat.even_or_odd' j.val with ⟨s, hs | hs⟩
  · left
    have hs' : s < k + 1 := by omega
    refine ⟨⟨s, hs'⟩, ?_⟩
    conv_lhs => rw [hj, hs]
    simp
  · right
    refine ⟨s, mem_range.2 (by omega), ?_⟩
    rw [hj, hs]
    push_cast
    ring

end B0107
