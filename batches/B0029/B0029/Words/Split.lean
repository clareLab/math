module

public import B0029.Words.Two
public import B0029.Words.Periodic

@[expose] public section

namespace B0029
open Finset

private def insertBoth (n : ℕ) (p : Finset ℕ × Finset ℕ) := (insert n p.1, insert n p.2)

variable {n d q r : ℕ}

theorem hasPartition_succ (absent : HasPartition n (d + 1) q) (present : HasPartition n d r)
    (hle : q ≤ r + 1) : HasPartition (n + 1) (d + 1) q := by
  classical
  obtain ⟨P, valid, cover⟩ := absent
  obtain ⟨R, valid_low, cover_low⟩ := present
  have bound (X : Finset ℕ) (sub : X ⊆ range n) : n ∉ X :=
    fun h => (mem_range.mp (sub h)).false
  refine ⟨P ∪ R.image (insertBoth n), ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with a|a
    · obtain ⟨l, m, h, u⟩ := valid p a
      exact ⟨l, m, h.trans (range_mono (Nat.le_succ n)), u⟩
    obtain ⟨p, member, rfl⟩ := mem_image.mp a
    obtain ⟨l, m, h, u⟩ := valid_low p member
    simp only [insertBoth, card_insert_of_notMem (bound _ h),
      card_insert_of_notMem (bound _ (m.trans h))]
    exact ⟨by omega, insert_subset_insert n m,
      insert_subset (mem_range.mpr (Nat.lt_succ_self _)) (h.trans (range_mono (Nat.le_succ n))),
      by omega⟩
  intro X inside enough
  by_cases hit : n ∈ X
  · have sub : X.erase n ⊆ range n := by
      intro i hi
      obtain ⟨ne, mem⟩ := mem_erase.mp hi
      have := mem_range.mp (inside mem)
      exact mem_range.mpr (by omega)
    have size : d ≤ (X.erase n).card := by rw [card_erase_of_mem hit]; omega
    obtain ⟨p, ⟨hp, l, u⟩, only⟩ := cover_low _ sub size
    refine ⟨insertBoth n p, ⟨mem_union_right _ (mem_image_of_mem _ hp), ?_, ?_⟩, ?_⟩
    · exact insert_subset hit (l.trans (erase_subset ..))
    · rw [← insert_erase hit]
      exact insert_subset_insert n u
    rintro z ⟨hz, lo, hi⟩
    rcases mem_union.mp hz with h|h
    · exact (bound _ (valid z h).2.2.1 (hi hit)).elim
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    apply congrArg (insertBoth n)
    apply only
    refine ⟨ht, ?_, ?_⟩
    · intro i mem
      obtain ⟨_, m, h, _⟩ := valid_low _ ht
      exact mem_erase.mpr ⟨fun eq => bound _ (m.trans h) (eq ▸ mem),
        lo (mem_insert_of_mem mem)⟩
    intro i mem
    obtain ⟨ne, yes⟩ := mem_erase.mp mem
    exact (mem_insert.mp (hi yes)).resolve_left ne
  have sub : X ⊆ range n := by
    intro i hi
    have ne : i ≠ n := fun h => hit (h ▸ hi)
    have := mem_range.mp (inside hi)
    exact mem_range.mpr (by omega)
  obtain ⟨p, ⟨hp, l, u⟩, only⟩ := cover X sub enough
  refine ⟨p, ⟨mem_union_left _ hp, l, u⟩, ?_⟩
  rintro z ⟨hz, lo, hi⟩
  rcases mem_union.mp hz with h|h
  · exact only z ⟨h, lo, hi⟩
  obtain ⟨t, _, rfl⟩ := mem_image.mp h
  exact (hit (lo (mem_insert_self ..))).elim

theorem hasPartition_succ_degree (lower : ∀ m, d ≤ m → HasPartition m d (optimalQ m d))
    (critical : ∀ m, d + 1 ≤ m → m % (d + 2) = d + 1 → HasPartition m (d + 1) (optimalQ m (d + 1)))
    (n : ℕ) (size : d + 1 ≤ n) : HasPartition n (d + 1) (optimalQ n (d + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases tight : (d + 2) ∣ (n - d)
    · apply critical _ size
      obtain ⟨k, eq⟩ := tight
      rw [show n + 1 = d + 1 + (d + 2) * k by omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have large : d + 1 ≤ n := by
      by_contra! h
      exact tight (by rw [show n - d = 0 by omega]; exact ⟨0, by simp⟩)
    have same_target : optimalQ (n + 1) (d + 1) = optimalQ n (d + 1) := by
      have nd : n - d = (n - (d + 1)) + 1 := by omega
      rw [nd] at tight
      unfold optimalQ
      rw [Nat.add_sub_add_right, nd, Nat.succ_div, ite_eq_right tight]
      omega
    have hle : optimalQ (n + 1) (d + 1) ≤ optimalQ n d + 1 := by
      unfold optimalQ
      rw [Nat.add_sub_add_right]
      have := Nat.div_le_div_left (show d + 1 ≤ d + 1 + 1 by omega) (by omega) (a := n - d)
      omega
    rw [same_target] at hle ⊢
    exact hasPartition_succ (ih large) (lower n (by omega)) hle

theorem hasPartition_three_of_residue
    (critical : ∀ m, 3 ≤ m → m % 4 = 3 → HasPartition m 3 (optimalQ m 3))
    (n : ℕ) (size : 3 ≤ n) :
    HasPartition n 3 (optimalQ n 3) :=
  hasPartition_succ_degree (d := 2) (fun m h => Words.Two.hasPartition_two m h) critical n size

end B0029
