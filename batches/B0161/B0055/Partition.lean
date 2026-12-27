module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace B0055

open Finset

variable {d : ℕ}

structure IsPartition (J : Finset (Fin d)) (P : Finset (Finset (Fin d))) : Prop where
  nonempty : ∀ B ∈ P, B.Nonempty
  disjoint : ∀ B ∈ P, ∀ B' ∈ P, B ≠ B' → Disjoint B B'
  mem_iff : ∀ i, i ∈ J ↔ ∃ B ∈ P, i ∈ B

def weight (P : Finset (Finset (Fin d))) : ℕ := ∑ B ∈ P, (d + 1) ^ B.card

namespace IsPartition

variable {J : Finset (Fin d)} {P : Finset (Finset (Fin d))}

theorem subset (hP : IsPartition J P) {B : Finset (Fin d)} (hB : B ∈ P) : B ⊆ J :=
  fun i hi => (hP.mem_iff i).2 ⟨B, hB, hi⟩

theorem eq_of_mem (hP : IsPartition J P) {B B' : Finset (Fin d)} (hB : B ∈ P) (hB' : B' ∈ P)
    {i : Fin d} (hi : i ∈ B) (hi' : i ∈ B') : B = B' := by
  by_contra hne
  exact Finset.disjoint_left.1 (hP.disjoint B hB B' hB' hne) hi hi'

theorem empty_notMem (hP : IsPartition J P) : ∅ ∉ P := fun h =>
  Finset.not_nonempty_empty (hP.nonempty ∅ h)

theorem sum_card (hP : IsPartition J P) : ∑ B ∈ P, B.card = J.card := by
  have hJ : J = P.biUnion id := by
    ext i; rw [hP.mem_iff, Finset.mem_biUnion]; simp
  rw [hJ, Finset.card_biUnion]
  · rfl
  · intro B hB B' hB' hne; exact hP.disjoint B hB B' hB' hne

theorem card_le (hP : IsPartition J P) : P.card ≤ J.card := by
  rw [← hP.sum_card, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun B hB => (hP.nonempty B hB).card_pos

theorem card_le_d (hP : IsPartition J P) : P.card ≤ d :=
  hP.card_le.trans ((Finset.card_le_univ J).trans (by simp))

theorem erase (hP : IsPartition J P) {I : Finset (Fin d)} (hI : I ∈ P) :
    IsPartition (J \ I) (P.erase I) where
  nonempty B hB := hP.nonempty B (Finset.mem_of_mem_erase hB)
  disjoint B hB B' hB' :=
    hP.disjoint B (Finset.mem_of_mem_erase hB) B' (Finset.mem_of_mem_erase hB')
  mem_iff i := by
    rw [Finset.mem_sdiff, hP.mem_iff]
    constructor
    · rintro ⟨⟨B, hB, hiB⟩, hiI⟩
      refine ⟨B, Finset.mem_erase.2 ⟨?_, hB⟩, hiB⟩
      rintro rfl; exact hiI hiB
    · rintro ⟨B, hB, hiB⟩
      obtain ⟨hBI, hB⟩ := Finset.mem_erase.1 hB
      refine ⟨⟨B, hB, hiB⟩, fun hiI => hBI (hP.eq_of_mem hB hI hiB hiI)⟩

theorem disjoint_of_mem_erase (hP : IsPartition J P) {I B : Finset (Fin d)} (hI : I ∈ P)
    (hB : B ∈ P.erase I) : Disjoint B I :=
  hP.disjoint B (Finset.mem_of_mem_erase hB) I hI (Finset.ne_of_mem_erase hB)

theorem disjoint_parts_of_subset (hP : IsPartition J P) {I : Finset (Fin d)} (hI : I ∈ P)
    {ρ : Finset (Finset (Fin d))} (hρ : ∀ C ∈ ρ, C.Nonempty ∧ C ⊆ I) : Disjoint (P.erase I) ρ := by
  rw [Finset.disjoint_left]
  intro B hB hBρ
  obtain ⟨hne, hsub⟩ := hρ B hBρ
  obtain ⟨i, hi⟩ := hne
  exact Finset.disjoint_left.1 (hP.disjoint_of_mem_erase hI hB) hi (hsub hi)

theorem replace (hP : IsPartition J P) {I : Finset (Fin d)} (hI : I ∈ P)
    {ρ : Finset (Finset (Fin d))} (hρ : IsPartition I ρ) : IsPartition J (P.erase I ∪ ρ) where
  nonempty B hB := by
    rcases Finset.mem_union.1 hB with hB | hB
    · exact hP.nonempty B (Finset.mem_of_mem_erase hB)
    · exact hρ.nonempty B hB
  disjoint B hB B' hB' hne := by
    rcases Finset.mem_union.1 hB with hB | hB <;> rcases Finset.mem_union.1 hB' with hB' | hB'
    · exact hP.disjoint B (Finset.mem_of_mem_erase hB) B' (Finset.mem_of_mem_erase hB') hne
    · exact (hP.disjoint_of_mem_erase hI hB).mono_right (hρ.subset hB')
    · exact ((hP.disjoint_of_mem_erase hI hB').mono_right (hρ.subset hB)).symm
    · exact hρ.disjoint B hB B' hB' hne
  mem_iff i := by
    rw [hP.mem_iff]
    constructor
    · rintro ⟨B, hB, hiB⟩
      by_cases hBI : B = I
      · subst hBI
        obtain ⟨C, hC, hiC⟩ := (hρ.mem_iff i).1 hiB
        exact ⟨C, Finset.mem_union_right _ hC, hiC⟩
      · exact ⟨B, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hBI, hB⟩), hiB⟩
    · rintro ⟨B, hB, hiB⟩
      rcases Finset.mem_union.1 hB with hB | hB
      · exact ⟨B, Finset.mem_of_mem_erase hB, hiB⟩
      · exact ⟨I, hI, hρ.subset hB hiB⟩

theorem singleton {I : Finset (Fin d)} (hI : I.Nonempty) : IsPartition I {I} where
  nonempty B hB := by rw [Finset.mem_singleton.1 hB]; exact hI
  disjoint B hB B' hB' hne := by
    rw [Finset.mem_singleton.1 hB, Finset.mem_singleton.1 hB'] at hne; exact absurd rfl hne
  mem_iff i := by simp

theorem eq_empty_of_empty (hP : IsPartition ∅ P) : P = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro B hB
  obtain ⟨i, hi⟩ := hP.nonempty B hB
  simpa using hP.subset hB hi

theorem ssubset_of_two_le (hP : IsPartition J P) (h2 : 2 ≤ P.card) {B : Finset (Fin d)}
    (hB : B ∈ P) : B ⊂ J := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨hP.subset hB, ?_⟩
  rintro rfl
  obtain ⟨B', hB', hne⟩ := Finset.exists_mem_ne h2 B
  obtain ⟨i, hi⟩ := hP.nonempty B' hB'
  exact hne (hP.eq_of_mem hB' hB hi (hP.subset hB' hi))

theorem image_map (hP : IsPartition J P) (σ : Equiv.Perm (Fin d)) :
    IsPartition (J.map σ.toEmbedding) (P.image fun B => B.map σ.toEmbedding) where
  nonempty B hB := by
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.1 hB
    exact (hP.nonempty B₀ hB₀).map
  disjoint B hB B' hB' hne := by
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨B₀', hB₀', rfl⟩ := Finset.mem_image.1 hB'
    rw [Finset.disjoint_map]
    exact hP.disjoint B₀ hB₀ B₀' hB₀' fun h => hne (by rw [h])
  mem_iff i := by
    simp only [Finset.mem_map_equiv, Finset.mem_image, exists_exists_and_eq_and]
    rw [hP.mem_iff]

end IsPartition

theorem weight_image_map (P : Finset (Finset (Fin d))) (σ : Equiv.Perm (Fin d)) :
    weight (P.image fun B => B.map σ.toEmbedding) = weight P := by
  unfold weight
  rw [Finset.sum_image]
  · simp
  · intro B _ B' _ h; exact Finset.map_injective _ h

theorem weight_erase {P : Finset (Finset (Fin d))} {I : Finset (Fin d)} (hI : I ∈ P) :
    weight (P.erase I) + (d + 1) ^ I.card = weight P := by
  unfold weight; rw [Finset.sum_erase_add _ _ hI]

theorem weight_union {P Q : Finset (Finset (Fin d))} (h : Disjoint P Q) :
    weight (P ∪ Q) = weight P + weight Q := by
  unfold weight; rw [Finset.sum_union h]

theorem card_le_of_fin (B : Finset (Fin d)) : B.card ≤ d :=
  (Finset.card_le_univ B).trans (by simp)

theorem weight_le_of_card_le {P : Finset (Finset (Fin d))} {s : ℕ} (hs : ∀ B ∈ P, B.card ≤ s) :
    weight P ≤ P.card * (d + 1) ^ s := by
  unfold weight
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun B hB => ?_
  rw [one_mul]
  exact Nat.pow_le_pow_right (by omega) (hs B hB)

theorem weight_lt_of_two_le {I : Finset (Fin d)} {ρ : Finset (Finset (Fin d))}
    (hρ : IsPartition I ρ) (h2 : 2 ≤ ρ.card) : weight ρ < (d + 1) ^ I.card := by
  have hI : 0 < I.card := by
    obtain ⟨B, hB, -⟩ := Finset.exists_mem_ne h2 ∅
    exact (hρ.nonempty B hB).mono (hρ.subset hB) |>.card_pos
  have hs : ∀ B ∈ ρ, B.card ≤ I.card - 1 := fun B hB => by
    have := Finset.card_lt_card (hρ.ssubset_of_two_le h2 hB); omega
  calc weight ρ ≤ ρ.card * (d + 1) ^ (I.card - 1) := weight_le_of_card_le hs
    _ ≤ I.card * (d + 1) ^ (I.card - 1) := Nat.mul_le_mul_right _ hρ.card_le
    _ < (d + 1) * (d + 1) ^ (I.card - 1) :=
        Nat.mul_lt_mul_of_pos_right (by have := card_le_of_fin I; omega) (by positivity)
    _ = (d + 1) ^ I.card := by rw [← pow_succ']; congr 1; omega

theorem weight_replace_lt {J : Finset (Fin d)} {P : Finset (Finset (Fin d))}
    (hP : IsPartition J P) {I : Finset (Fin d)} (hI : I ∈ P) {ρ : Finset (Finset (Fin d))}
    (hρ : IsPartition I ρ) (h2 : 2 ≤ ρ.card) : weight (P.erase I ∪ ρ) < weight P := by
  rw [weight_union (hP.disjoint_parts_of_subset hI fun C hC => ⟨hρ.nonempty C hC, hρ.subset hC⟩),
    ← weight_erase hI]
  have := weight_lt_of_two_le hρ h2
  omega

theorem weight_lt_of_large_block {J : Finset (Fin d)} {P Q : Finset (Finset (Fin d))}
    (hP : IsPartition J P) {s : ℕ} (hs : ∀ B ∈ P, B.card ≤ s) {B : Finset (Fin d)} (hB : B ∈ Q)
    (hBs : s < B.card) : weight P < weight Q := by
  calc weight P ≤ P.card * (d + 1) ^ s := weight_le_of_card_le hs
    _ ≤ d * (d + 1) ^ s := Nat.mul_le_mul_right _ hP.card_le_d
    _ < (d + 1) * (d + 1) ^ s := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (d + 1) ^ (s + 1) := by rw [pow_succ']
    _ ≤ (d + 1) ^ B.card := Nat.pow_le_pow_right (by omega) hBs
    _ ≤ weight Q := by
        unfold weight
        exact Finset.single_le_sum (f := fun B : Finset (Fin d) => (d + 1) ^ B.card)
          (fun _ _ => Nat.zero_le _) hB

theorem weight_le {J : Finset (Fin d)} {P : Finset (Finset (Fin d))} (hP : IsPartition J P) :
    weight P ≤ d * (d + 1) ^ d :=
  (weight_le_of_card_le fun B _ => card_le_of_fin B).trans (Nat.mul_le_mul_right _ hP.card_le_d)

end B0055
