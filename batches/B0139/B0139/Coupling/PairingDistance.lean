module

public import B0034.Comb.Main

@[expose] public section

namespace B0139

open Finset B0034
open scoped symmDiff

structure PairingDistance (n : ℕ) where
  d : Finset (Fin n) → Finset (Fin n) → ℝ
  abs_card_sub_le : ∀ I J, |(I.card : ℝ) - J.card| ≤ d I J
  empty : d ∅ ∅ = 0
  inter_add_union : ∀ I I' J J', d (I ∩ I') (J ∩ J') + d (I ∪ I') (J ∪ J') ≤ d I J + d I' J'
  le_add_card : ∀ I J J', d I J' ≤ d I J + (J ∆ J').card
  card_le_add : ∀ I J J', ((J ∆ J').card : ℝ) ≤ d I J + d I J'
  card_le_add_add : ∀ I I' J J', ((I ∆ I').card : ℝ) ≤ d I J + (J ∆ J').card + d I' J'

namespace PairingDistance

variable {n : ℕ} (D : PairingDistance n)

theorem nonneg (I J : Finset (Fin n)) : 0 ≤ D.d I J :=
  le_trans (abs_nonneg _) (D.abs_card_sub_le I J)

theorem exists_nearest (I : Finset (Fin n)) : ∃ J, ∀ J', D.d I J ≤ D.d I J' := by
  obtain ⟨J, -, hJ⟩ := exists_min_image univ (D.d I) univ_nonempty
  exact ⟨J, fun J' => hJ J' (mem_univ _)⟩

noncomputable def nearest (I : Finset (Fin n)) : Finset (Fin n) := (D.exists_nearest I).choose

theorem nearest_le (I J : Finset (Fin n)) : D.d I (D.nearest I) ≤ D.d I J :=
  (D.exists_nearest I).choose_spec J

noncomputable def minDist (I : Finset (Fin n)) : ℝ := D.d I (D.nearest I)

theorem minDist_eq_inf' (I : Finset (Fin n)) : D.minDist I = univ.inf' univ_nonempty (D.d I) :=
  le_antisymm (le_inf' _ _ fun J _ => D.nearest_le I J) (inf'_le _ (mem_univ _))

theorem compl_symmDiff_eq (X Y : Finset (Fin n)) : Xᶜ ∆ Y = (X ∆ Y)ᶜ := by
  ext x
  simp only [mem_symmDiff, mem_compl]
  tauto

theorem card_compl_symmDiff_le (I : Finset (Fin n)) :
    (((D.nearest I)ᶜ ∆ D.nearest Iᶜ).card : ℝ) ≤ D.minDist I + D.minDist Iᶜ := by
  have h := D.card_le_add_add I Iᶜ (D.nearest I) (D.nearest Iᶜ)
  rw [symmDiff_compl_self, top_eq_univ, card_univ, Fintype.card_fin] at h
  rw [compl_symmDiff_eq, card_compl, Fintype.card_fin]
  have hle := card_finset_fin_le (D.nearest I ∆ D.nearest Iᶜ)
  unfold minDist
  push_cast [hle]
  linarith

theorem d_compl_le (I : Finset (Fin n)) :
    D.d Iᶜ (D.nearest I)ᶜ ≤ D.minDist I + 2 * D.minDist Iᶜ := by
  have h1 := D.le_add_card Iᶜ (D.nearest Iᶜ) (D.nearest I)ᶜ
  have h2 := D.card_compl_symmDiff_le I
  rw [symmDiff_comm] at h1
  unfold minDist at h2 ⊢
  linarith

theorem symmDiff_eq_union_inter (X Y : Finset (Fin n)) : X ∆ Y = X ∩ Yᶜ ∪ Xᶜ ∩ Y := by
  ext x
  simp only [mem_symmDiff, mem_union, mem_inter, mem_compl]
  tauto

theorem d_symmDiff_le (I J : Finset (Fin n)) :
    D.d (I ∆ J) (D.nearest I ∆ D.nearest J) ≤
      2 * (D.minDist I + D.minDist Iᶜ + D.minDist J + D.minDist Jᶜ) := by
  have h1 := D.inter_add_union I Jᶜ (D.nearest I) (D.nearest J)ᶜ
  have h1' := D.nonneg (I ∪ Jᶜ) (D.nearest I ∪ (D.nearest J)ᶜ)
  have h2 := D.inter_add_union Iᶜ J (D.nearest I)ᶜ (D.nearest J)
  have h2' := D.nonneg (Iᶜ ∪ J) ((D.nearest I)ᶜ ∪ D.nearest J)
  have h3 := D.inter_add_union (I ∩ Jᶜ) (Iᶜ ∩ J) (D.nearest I ∩ (D.nearest J)ᶜ)
    ((D.nearest I)ᶜ ∩ D.nearest J)
  have hJ := D.d_compl_le J
  have hI := D.d_compl_le I
  have e0 : ∀ X Y : Finset (Fin n), X ∩ Yᶜ ∩ (Xᶜ ∩ Y) = ∅ := fun X Y => by
    ext x
    simp only [mem_inter, mem_compl, notMem_empty, iff_false]
    tauto
  rw [e0, e0, D.empty, ← symmDiff_eq_union_inter, ← symmDiff_eq_union_inter] at h3
  unfold minDist at hI hJ ⊢
  linarith

theorem sum_minDist_compl : ∑ I, D.minDist Iᶜ = ∑ I, D.minDist I :=
  sum_compl_eq fun I => D.minDist I

theorem sum_minDist_symmDiff (K : Finset (Fin n)) : ∑ I, D.minDist (I ∆ K) = ∑ I, D.minDist I :=
  sum_symmDiff_eq (fun I => D.minDist I) K

theorem sum_minDist_symmDiff_compl (K : Finset (Fin n)) :
    ∑ I, D.minDist (I ∆ K)ᶜ = ∑ I, D.minDist I := by
  have h : ∑ I, D.minDist (I ∆ K)ᶜ = ∑ I, D.minDist Iᶜ := sum_symmDiff_eq (fun I => D.minDist Iᶜ) K
  rw [h, D.sum_minDist_compl]

theorem sum_d_translate_le (K : Finset (Fin n)) :
    ∑ I, D.d K (D.nearest I ∆ D.nearest (I ∆ K)) ≤ 8 * ∑ I, D.minDist I := by
  have h : ∀ I, D.d K (D.nearest I ∆ D.nearest (I ∆ K)) ≤
      2 * (D.minDist I + D.minDist Iᶜ + D.minDist (I ∆ K) + D.minDist (I ∆ K)ᶜ) := by
    intro I
    have := D.d_symmDiff_le I (I ∆ K)
    rwa [symmDiff_symmDiff_cancel_left] at this
  have hsum : ∑ I, 2 * (D.minDist I + D.minDist Iᶜ + D.minDist (I ∆ K) + D.minDist (I ∆ K)ᶜ) =
      2 * (∑ I, D.minDist I + ∑ I, D.minDist Iᶜ + ∑ I, D.minDist (I ∆ K) +
        ∑ I, D.minDist (I ∆ K)ᶜ) := by
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have hle := sum_le_sum fun I (_ : I ∈ univ) => h I
  rw [hsum, D.sum_minDist_compl, D.sum_minDist_symmDiff, D.sum_minDist_symmDiff_compl] at hle
  linarith

theorem sum_defect_le :
    (∑ I, ∑ J, ((D.nearest (I ∆ J) ∆ (D.nearest I ∆ D.nearest J)).card : ℝ)) ≤
      2 ^ n * (9 * ∑ I, D.minDist I) := by
  have h : ∀ I J, ((D.nearest (I ∆ J) ∆ (D.nearest I ∆ D.nearest J)).card : ℝ) ≤
      D.minDist (I ∆ J) +
        (2 * D.minDist I + 2 * D.minDist Iᶜ + 2 * D.minDist J + 2 * D.minDist Jᶜ) := by
    intro I J
    have h1 := D.card_le_add (I ∆ J) (D.nearest (I ∆ J)) (D.nearest I ∆ D.nearest J)
    have h2 := D.d_symmDiff_le I J
    unfold minDist at h2 ⊢
    linarith
  have hsd : ∑ I, ∑ J, D.minDist (I ∆ J) = 2 ^ n * ∑ I, D.minDist I := by
    rw [sum_comm]
    have h' : ∀ J, ∑ I, D.minDist (I ∆ J) = ∑ I, D.minDist I := fun J => D.sum_minDist_symmDiff J
    rw [sum_congr rfl fun J _ => h' J, sum_const_finset]
  have hrow : ∀ g : Finset (Fin n) → ℝ, ∑ _I : Finset (Fin n), ∑ J, g J = 2 ^ n * ∑ J, g J :=
    fun g => sum_const_finset _
  have hcol : ∀ g : Finset (Fin n) → ℝ, ∑ I, ∑ _J : Finset (Fin n), g I = 2 ^ n * ∑ I, g I := by
    intro g
    rw [← hrow g, sum_comm]
  have hsplit : ∑ I, ∑ J, (D.minDist (I ∆ J) + (2 * D.minDist I + 2 * D.minDist Iᶜ +
      2 * D.minDist J + 2 * D.minDist Jᶜ)) =∑ I, ∑ J, D.minDist (I ∆ J) +
        (2 * ∑ I, ∑ _J : Finset (Fin n), D.minDist I +
        2 * ∑ I, ∑ _J : Finset (Fin n), D.minDist Iᶜ +
        2 * ∑ _I : Finset (Fin n), ∑ J, D.minDist J +
        2 * ∑ _I : Finset (Fin n), ∑ J, D.minDist Jᶜ) := by
    simp only [sum_add_distrib, ← mul_sum]
  have hle := sum_le_sum fun I (_ : I ∈ univ) => sum_le_sum fun J (_ : J ∈ univ) => h I J
  rw [hsplit, hsd, hcol, hcol, hrow, hrow, D.sum_minDist_compl] at hle
  linarith

theorem exists_parityMap_close : ∃ S : Fin n → Finset (Fin n),
    (∑ I, ((D.nearest I ∆ parityMap S I).card : ℝ)) ≤ 9 * ∑ I, D.minDist I := by
  classical
  have hS : ∀ ℓ : Fin n, ∃ S : Finset (Fin n),
      (2 ^ n : ℝ) * (#{X | decide (ℓ ∈ D.nearest X) ≠ decide (Odd (S ∩ X).card)} : ℕ) ≤
        (#{p : Finset (Fin n) × Finset (Fin n) | decide (ℓ ∈ D.nearest (p.1 ∆ p.2)) ≠
          xor (decide (ℓ ∈ D.nearest p.1)) (decide (ℓ ∈ D.nearest p.2))} : ℕ) :=
    fun ℓ => exists_parity_approx fun X => decide (ℓ ∈ D.nearest X)
  choose S hS using hS
  refine ⟨S, ?_⟩
  have h1 : ∑ I, ((D.nearest I ∆ parityMap S I).card : ℝ) =
      ∑ ℓ, ((#{X | decide (ℓ ∈ D.nearest X) ≠ decide (Odd (S ℓ ∩ X).card)} : ℕ) : ℝ) := by
    rw [sum_card_eq_sum_card_filter]
    refine sum_congr rfl fun ℓ _ => ?_
    congr 2
    ext X
    simp only [mem_filter, mem_univ, true_and, mem_symmDiff, mem_parityMap, ne_eq,
      decide_eq_decide]
    tauto
  have h2 : ∑ I, ∑ J, ((D.nearest (I ∆ J) ∆ (D.nearest I ∆ D.nearest J)).card : ℝ) =
      ∑ ℓ, ((#{p : Finset (Fin n) × Finset (Fin n) | decide (ℓ ∈ D.nearest (p.1 ∆ p.2)) ≠
        xor (decide (ℓ ∈ D.nearest p.1)) (decide (ℓ ∈ D.nearest p.2))} : ℕ) : ℝ) := by
    rw [← Fintype.sum_prod_type'
        (fun I J => ((D.nearest (I ∆ J) ∆ (D.nearest I ∆ D.nearest J)).card : ℝ)),
      sum_card_eq_sum_card_filter (fun p : Finset (Fin n) × Finset (Fin n) =>
        D.nearest (p.1 ∆ p.2) ∆ (D.nearest p.1 ∆ D.nearest p.2))]
    refine sum_congr rfl fun ℓ _ => ?_
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and]
    exact mem_symmDiff_symmDiff_iff ℓ _ _ _
  have h3 : (2 ^ n : ℝ) * ∑ I, ((D.nearest I ∆ parityMap S I).card : ℝ) ≤
      2 ^ n * (9 * ∑ I, D.minDist I) := by
    rw [h1, mul_sum]
    calc ∑ ℓ, (2 ^ n : ℝ) *
          ((#{X | decide (ℓ ∈ D.nearest X) ≠ decide (Odd (S ℓ ∩ X).card)} : ℕ) : ℝ)
        ≤ ∑ ℓ, ((#{p : Finset (Fin n) × Finset (Fin n) | decide (ℓ ∈ D.nearest (p.1 ∆ p.2)) ≠
          xor (decide (ℓ ∈ D.nearest p.1)) (decide (ℓ ∈ D.nearest p.2))} : ℕ) : ℝ) :=
          sum_le_sum fun ℓ _ => hS ℓ
      _ = ∑ I, ∑ J, ((D.nearest (I ∆ J) ∆ (D.nearest I ∆ D.nearest J)).card : ℝ) := h2.symm
      _ ≤ 2 ^ n * (9 * ∑ I, D.minDist I) := D.sum_defect_le
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem d_parityMap_le {S : Fin n → Finset (Fin n)}
    (hS : (∑ I, ((D.nearest I ∆ parityMap S I).card : ℝ)) ≤ 9 * ∑ I, D.minDist I)
    (K : Finset (Fin n)) : 2 ^ n * D.d K (parityMap S K) ≤ 26 * ∑ I, D.minDist I := by
  have hI : ∀ I, D.d K (parityMap S K) ≤ D.d K (D.nearest I ∆ D.nearest (I ∆ K)) +
      ((D.nearest I ∆ parityMap S I).card : ℝ) +
        ((D.nearest (I ∆ K) ∆ parityMap S (I ∆ K)).card : ℝ) := by
    intro I
    have h1 := D.le_add_card K (D.nearest I ∆ D.nearest (I ∆ K)) (parityMap S K)
    have hL : parityMap S K = parityMap S I ∆ parityMap S (I ∆ K) := by
      rw [← parityMap_symmDiff, symmDiff_symmDiff_cancel_left]
    have h2 : ((D.nearest I ∆ D.nearest (I ∆ K)) ∆ parityMap S K).card ≤
        (D.nearest I ∆ parityMap S I).card + (D.nearest (I ∆ K) ∆ parityMap S (I ∆ K)).card := by
      rw [hL, symmDiff_symmDiff_symmDiff_comm]
      exact card_symmDiff_le _ _
    have h3 : (((D.nearest I ∆ D.nearest (I ∆ K)) ∆ parityMap S K).card : ℝ) ≤
        ((D.nearest I ∆ parityMap S I).card : ℝ) +
          ((D.nearest (I ∆ K) ∆ parityMap S (I ∆ K)).card : ℝ) := by
      exact_mod_cast h2
    linarith
  have hsum := sum_le_sum fun I (_ : I ∈ (univ : Finset (Finset (Fin n)))) => hI I
  rw [sum_const_finset, sum_add_distrib, sum_add_distrib] at hsum
  have ht := D.sum_d_translate_le K
  have hshift : ∑ I, ((D.nearest (I ∆ K) ∆ parityMap S (I ∆ K)).card : ℝ) =
      ∑ I, ((D.nearest I ∆ parityMap S I).card : ℝ) :=
    sum_symmDiff_eq (fun I => ((D.nearest I ∆ parityMap S I).card : ℝ)) K
  rw [hshift] at hsum
  linarith

theorem exists_perm : ∃ π : Equiv.Perm (Fin n), ∀ K : Finset (Fin n),
    D.d K (K.map π.toEmbedding) ≤ 312 * ((∑ I, D.minDist I) / 2 ^ n) := by
  obtain ⟨S, hS⟩ := D.exists_parityMap_close
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hd : ∀ K, D.d K (parityMap S K) ≤ 26 * ((∑ I, D.minDist I) / 2 ^ n) := by
    intro K
    have h := D.d_parityMap_le hS K
    rw [mul_div_assoc', le_div_iff₀ h2n]
    linarith
  have hc : ∀ K, |((parityMap S K).card : ℝ) - K.card| ≤ 26 * ((∑ I, D.minDist I) / 2 ^ n) := by
    intro K
    have h1 := D.abs_card_sub_le K (parityMap S K)
    rw [abs_sub_comm]
    linarith [hd K]
  obtain ⟨π, hπ⟩ := exists_perm_near_parityMap S _ hc
  refine ⟨π, fun K => ?_⟩
  have h1 := D.le_add_card K (parityMap S K) (K.map π.toEmbedding)
  linarith [hπ K, hd K]

end PairingDistance

end B0139
