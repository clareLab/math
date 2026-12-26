module

public import B0057.CubeExpansion

@[expose] public section

namespace B0057

open Finset

variable {A : Type*} [AddCommGroup A]

theorem neg_one_pow_sub {s m : ℕ} (h : m ≤ s) : (-1 : ℤ) ^ (s - m) = (-1) ^ s * (-1) ^ m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have h2 : ((-1 : ℤ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [Nat.add_sub_cancel_left, pow_add]
  linear_combination (-((-1 : ℤ) ^ t)) * h2

theorem sum_powerset_sign_smul_eq_zero {ι : Type*} [DecidableEq ι] {J : Finset ι} {i : ι}
    (hi : i ∈ J) (F : Finset ι → A) (hF : ∀ L, i ∉ L → F (insert i L) = F L) :
    ∑ L ∈ J.powerset, ((-1 : ℤ) ^ (J.card - L.card)) • F L = 0 := by
  have hJ : J.powerset = (insert i (J.erase i)).powerset := by rw [insert_erase hi]
  rw [hJ, sum_powerset_insert (notMem_erase i J), ← sum_add_distrib]
  refine sum_eq_zero fun L hL => ?_
  have hLs := mem_powerset.1 hL
  have hiL : i ∉ L := fun h => notMem_erase i J (hLs h)
  have hcard : L.card + 1 ≤ J.card := by
    have h1 := card_le_card hLs
    have h2 := card_erase_of_mem hi
    have h3 := card_pos.2 ⟨i, hi⟩
    omega
  rw [hF L hiL, card_insert_of_notMem hiL,
    show J.card - L.card = (J.card - (L.card + 1)) + 1 by omega, pow_succ, mul_neg_one,
    neg_smul, neg_add_cancel]

theorem eq_sum_powerset_mobius {s : ℕ} (H : Finset (Fin s) → A) (S : Finset (Fin s)) :
    H S = ∑ K ∈ S.powerset, ∑ L ∈ K.powerset, ((-1 : ℤ) ^ (K.card - L.card)) • H L := by
  let P : (Fin s → ℤ) → A := fun y => H (univ.filter fun i => y i = 1)
  have hP : ∀ T : Finset (Fin s), P (0 + ∑ i ∈ T, Pi.single i (1 : ℤ)) = H T := by
    intro T
    simp only [P, zero_add]
    congr 1
    ext j
    simp
  have key := add_sum_eq_sum_mixedDiff P (fun i => Pi.single i (1 : ℤ)) S 0
  simp only [mixedDiff, hP] at key
  exact key

theorem sum_superset_smul {s : ℕ} (T : Finset (Fin s)) (a : A) :
    ∑ S : Finset (Fin s), ((-1 : ℤ) ^ (s - S.card)) • (if T ⊆ S then a else 0) =
      if T = univ then a else 0 := by
  have h := sum_neg_one_pow_superset T
  simp only [smul_ite, smul_zero]
  rw [← sum_filter, ← sum_smul, h]
  split_ifs <;> simp

theorem sum_sum_sdiff {s : ℕ} (G : Finset (Fin s) → Finset (Fin s) → A) :
    ∑ η : Finset (Fin s), ((-1 : ℤ) ^ η.card) •
        ∑ S : Finset (Fin s), ((-1 : ℤ) ^ (s - S.card)) • G (η \ S) S =
      ∑ η : Finset (Fin s), ((-1 : ℤ) ^ (s - η.card)) • G η ∅ := by
  simp only [smul_sum]
  rw [sum_comm, sum_eq_single (∅ : Finset (Fin s))]
  · refine sum_congr rfl fun η _ => ?_
    have hη : η.card ≤ s := by simpa using card_le_univ η
    rw [smul_smul, sdiff_empty, card_empty, Nat.sub_zero, neg_one_pow_sub hη]
    congr 1
    ring
  · intro S _ hS
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hS
    have h := sum_powerset_sign_smul_eq_zero (mem_univ i)
      (fun η => ((-1 : ℤ) ^ (s - S.card)) • G (η \ S) S) fun η _ => by
        simp only [insert_sdiff_of_mem _ hi]
    simp only [powerset_univ, card_univ, Fintype.card_fin] at h
    have e : ∀ η : Finset (Fin s), ((-1 : ℤ) ^ η.card) = (-1) ^ s * (-1) ^ (s - η.card) := by
      intro η
      have hη : η.card ≤ s := by simpa using card_le_univ η
      rw [neg_one_pow_sub hη, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_mul]
    simp only [e, mul_smul, ← smul_sum, h, smul_zero]
  · intro h
    exact absurd (mem_univ _) h

end B0057
