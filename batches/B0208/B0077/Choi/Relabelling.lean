module

public import B0077.Choi.Parity

@[expose] public section

namespace B0077

open Finset
open scoped symmDiff

structure EntropyFunction (n : ℕ) where
  entropy : Finset (Fin n) → Finset (Fin n) → ℝ
  entropy_nonneg : ∀ I J, 0 ≤ entropy I J
  entropy_empty : entropy ∅ ∅ = 0
  entropy_inter_add_entropy_union : ∀ I I' J J',
    entropy (I ∩ I') (J ∩ J') + entropy (I ∪ I') (J ∪ J') ≤ entropy I J + entropy I' J'
  abs_card_sub_le_entropy : ∀ I J, |(I.card : ℝ) - J.card| ≤ entropy I J
  entropy_le_entropy_add_card : ∀ I J J', entropy I J' ≤ entropy I J + (J ∆ J').card
  card_le_entropy_add_entropy : ∀ I J J', ((J ∆ J').card : ℝ) ≤ entropy I J + entropy I J'
  card_le_entropy_add_card_add_entropy :
    ∀ I I' J J', ((I ∆ I').card : ℝ) ≤ entropy I J + (J ∆ J').card + entropy I' J'

theorem four_pow_eq_two_pow_mul_two_pow (m : ℕ) : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by
  rw [← mul_pow]
  norm_num

namespace EntropyFunction

variable {n : ℕ} (T : EntropyFunction n)

noncomputable def minimizer (I : Finset (Fin n)) : Finset (Fin n) :=
  Classical.choose (exists_min_image univ (T.entropy I) univ_nonempty)

theorem entropy_minimizer_le (I J : Finset (Fin n)) : T.entropy I (T.minimizer I) ≤ T.entropy I J :=
  (Classical.choose_spec (exists_min_image univ (T.entropy I) univ_nonempty)).2 J (mem_univ J)

noncomputable def minimum (I : Finset (Fin n)) : ℝ := T.entropy I (T.minimizer I)

noncomputable def halfMean : ℝ := (∑ I, T.minimum I) / 2 ^ n / 2

theorem sum_minimum_le : (∑ I, T.minimum I) ≤ 2 ^ n * (2 * T.halfMean) := by
  have h : (2 : ℝ) ^ n ≠ 0 := by positivity
  have e : 2 ^ n * (2 * T.halfMean) = ∑ I, T.minimum I := by
    rw [halfMean]
    field_simp
  exact e.ge

theorem compl_symmDiff_eq (X Y : Finset (Fin n)) : Xᶜ ∆ Y = (X ∆ Y)ᶜ := by
  ext x
  simp only [mem_symmDiff, mem_compl]
  tauto

theorem card_compl_symmDiff_le (I : Finset (Fin n)) :
    (((T.minimizer I)ᶜ ∆ T.minimizer Iᶜ).card : ℝ) ≤ T.minimum I + T.minimum Iᶜ := by
  have h := T.card_le_entropy_add_card_add_entropy I Iᶜ (T.minimizer I) (T.minimizer Iᶜ)
  rw [symmDiff_compl_self, top_eq_univ, card_univ, Fintype.card_fin] at h
  rw [compl_symmDiff_eq, card_compl, Fintype.card_fin]
  have hle := card_finset_fin_le (T.minimizer I ∆ T.minimizer Iᶜ)
  unfold minimum
  push_cast [hle]
  linarith

theorem entropy_compl_le (I : Finset (Fin n)) :
    T.entropy Iᶜ (T.minimizer I)ᶜ ≤ T.minimum I + 2 * T.minimum Iᶜ := by
  have h1 := T.entropy_le_entropy_add_card Iᶜ (T.minimizer Iᶜ) (T.minimizer I)ᶜ
  have h2 := T.card_compl_symmDiff_le I
  rw [symmDiff_comm] at h1
  unfold minimum at h2 ⊢
  linarith

theorem symmDiff_eq_union_inter (X Y : Finset (Fin n)) : X ∆ Y = X ∩ Yᶜ ∪ Xᶜ ∩ Y := by
  ext x
  simp only [mem_symmDiff, mem_union, mem_inter, mem_compl]
  tauto

theorem entropy_symmDiff_le (I J : Finset (Fin n)) :
    T.entropy (I ∆ J) (T.minimizer I ∆ T.minimizer J) ≤
      2 * (T.minimum I + T.minimum Iᶜ + T.minimum J + T.minimum Jᶜ) := by
  have h1 := T.entropy_inter_add_entropy_union I Jᶜ (T.minimizer I) (T.minimizer J)ᶜ
  have h1' := T.entropy_nonneg (I ∪ Jᶜ) (T.minimizer I ∪ (T.minimizer J)ᶜ)
  have h2 := T.entropy_inter_add_entropy_union Iᶜ J (T.minimizer I)ᶜ (T.minimizer J)
  have h2' := T.entropy_nonneg (Iᶜ ∪ J) ((T.minimizer I)ᶜ ∪ T.minimizer J)
  have h3 := T.entropy_inter_add_entropy_union (I ∩ Jᶜ) (Iᶜ ∩ J) (T.minimizer I ∩ (T.minimizer J)ᶜ)
    ((T.minimizer I)ᶜ ∩ T.minimizer J)
  have hJ := T.entropy_compl_le J
  have hI := T.entropy_compl_le I
  have e0 : ∀ X Y : Finset (Fin n), X ∩ Yᶜ ∩ (Xᶜ ∩ Y) = ∅ := fun X Y => by
    ext x
    simp only [mem_inter, mem_compl, notMem_empty, iff_false]
    tauto
  rw [e0, e0, T.entropy_empty, ← symmDiff_eq_union_inter, ← symmDiff_eq_union_inter] at h3
  unfold minimum at hI hJ ⊢
  linarith

theorem sum_minimum_compl : ∑ I, T.minimum Iᶜ = ∑ I, T.minimum I :=
  sum_compl_eq fun I => T.minimum I

theorem sum_minimum_symmDiff (K : Finset (Fin n)) : ∑ I, T.minimum (I ∆ K) = ∑ I, T.minimum I :=
  sum_symmDiff_eq (fun I => T.minimum I) K

theorem sum_minimum_symmDiff_compl (K : Finset (Fin n)) :
    ∑ I, T.minimum (I ∆ K)ᶜ = ∑ I, T.minimum I := by
  have h : ∑ I, T.minimum (I ∆ K)ᶜ = ∑ I, T.minimum Iᶜ :=
    sum_symmDiff_eq (fun I => T.minimum Iᶜ) K
  rw [h, T.sum_minimum_compl]

theorem sum_entropy_translate_le (K : Finset (Fin n)) :
    (∑ I, T.entropy K (T.minimizer I ∆ T.minimizer (I ∆ K))) ≤ 2 ^ n * (16 * T.halfMean) := by
  have h : ∀ I, T.entropy K (T.minimizer I ∆ T.minimizer (I ∆ K)) ≤
      2 * (T.minimum I + T.minimum Iᶜ + T.minimum (I ∆ K) + T.minimum (I ∆ K)ᶜ) := by
    intro I
    have := T.entropy_symmDiff_le I (I ∆ K)
    rwa [symmDiff_symmDiff_cancel_left] at this
  have hs := T.sum_minimum_le
  have hsum : ∑ I, 2 * (T.minimum I + T.minimum Iᶜ + T.minimum (I ∆ K) + T.minimum (I ∆ K)ᶜ) =
      2 * (∑ I, T.minimum I + ∑ I, T.minimum Iᶜ + ∑ I, T.minimum (I ∆ K) +
        ∑ I, T.minimum (I ∆ K)ᶜ) := by
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have hle := sum_le_sum fun I (_ : I ∈ univ) => h I
  rw [hsum, T.sum_minimum_compl, T.sum_minimum_symmDiff, T.sum_minimum_symmDiff_compl] at hle
  linarith

theorem sum_symmDiffDefect_le :
    (∑ I, ∑ J, ((T.minimizer (I ∆ J) ∆ (T.minimizer I ∆ T.minimizer J)).card : ℝ)) ≤
      4 ^ n * (18 * T.halfMean) := by
  have h : ∀ I J, ((T.minimizer (I ∆ J) ∆ (T.minimizer I ∆ T.minimizer J)).card : ℝ) ≤
      T.minimum (I ∆ J) +
        (2 * T.minimum I + 2 * T.minimum Iᶜ + 2 * T.minimum J + 2 * T.minimum Jᶜ) := by
    intro I J
    have h1 := T.card_le_entropy_add_entropy (I ∆ J) (T.minimizer (I ∆ J))
      (T.minimizer I ∆ T.minimizer J)
    have h2 := T.entropy_symmDiff_le I J
    have h3 := T.entropy_minimizer_le (I ∆ J) (T.minimizer I ∆ T.minimizer J)
    unfold minimum at h2 ⊢
    linarith
  have hs := T.sum_minimum_le
  have hsd : ∑ I, ∑ J, T.minimum (I ∆ J) = 2 ^ n * ∑ I, T.minimum I := by
    rw [sum_comm]
    have h' : ∀ J, ∑ I, T.minimum (I ∆ J) = ∑ I, T.minimum I :=
      fun J => T.sum_minimum_symmDiff J
    rw [sum_congr rfl fun J _ => h' J, sum_const_finset]
  have hrow : ∀ g : Finset (Fin n) → ℝ, ∑ _I : Finset (Fin n), ∑ J, g J = 2 ^ n * ∑ J, g J :=
    fun g => sum_const_finset _
  have hcol : ∀ g : Finset (Fin n) → ℝ, ∑ I, ∑ _J : Finset (Fin n), g I = 2 ^ n * ∑ I, g I := by
    intro g
    rw [← hrow g, sum_comm]
  have hsplit : ∑ I, ∑ J, (T.minimum (I ∆ J) +
      (2 * T.minimum I + 2 * T.minimum Iᶜ + 2 * T.minimum J + 2 * T.minimum Jᶜ)) =
      ∑ I, ∑ J, T.minimum (I ∆ J) +
        (2 * ∑ I, ∑ _J : Finset (Fin n), T.minimum I +
        2 * ∑ I, ∑ _J : Finset (Fin n), T.minimum Iᶜ +
        2 * ∑ _I : Finset (Fin n), ∑ J, T.minimum J +
        2 * ∑ _I : Finset (Fin n), ∑ J, T.minimum Jᶜ) := by
    simp only [sum_add_distrib, ← mul_sum]
  have hle := sum_le_sum fun I (_ : I ∈ univ) => sum_le_sum fun J (_ : J ∈ univ) => h I J
  rw [hsplit, hsd, hcol, hcol, hrow, hrow, T.sum_minimum_compl] at hle
  have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
  rw [four_pow_eq_two_pow_mul_two_pow]
  have := mul_le_mul_of_nonneg_left hs h2n
  linarith

theorem sum_card_eq_sum_card_filter {ι : Type*} [Fintype ι] (A : ι → Finset (Fin n)) :
    ∑ x, ((A x).card : ℝ) = ∑ ℓ, ((univ.filter fun x => ℓ ∈ A x).card : ℝ) := by
  have h : ∀ x, ((A x).card : ℝ) = ∑ ℓ, (if ℓ ∈ A x then 1 else 0) := fun x => by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  rw [sum_congr rfl fun x _ => h x, sum_comm]
  exact sum_congr rfl fun ℓ _ => sum_boole _ _

theorem mem_symmDiff_symmDiff_iff (ℓ : Fin n) (X Y Z : Finset (Fin n)) :
    ℓ ∈ X ∆ (Y ∆ Z) ↔ decide (ℓ ∈ X) ≠ xor (decide (ℓ ∈ Y)) (decide (ℓ ∈ Z)) := by
  by_cases hX : ℓ ∈ X <;> by_cases hY : ℓ ∈ Y <;> by_cases hZ : ℓ ∈ Z <;>
    simp [mem_symmDiff, hX, hY, hZ]

theorem exists_parityMap_close : ∃ S : Fin n → Finset (Fin n),
    (∑ I, ((T.minimizer I ∆ parityMap S I).card : ℝ)) ≤ 2 ^ n * (18 * T.halfMean) := by
  classical
  have hS : ∀ ℓ : Fin n, ∃ S : Finset (Fin n),
      (2 ^ n : ℝ) * (#{X | decide (ℓ ∈ T.minimizer X) ≠ decide (Odd (S ∩ X).card)} : ℕ) ≤
        (#{p : Finset (Fin n) × Finset (Fin n) | decide (ℓ ∈ T.minimizer (p.1 ∆ p.2)) ≠
          xor (decide (ℓ ∈ T.minimizer p.1)) (decide (ℓ ∈ T.minimizer p.2))} : ℕ) :=
    fun ℓ => exists_parity_close fun X => decide (ℓ ∈ T.minimizer X)
  choose S hS using hS
  refine ⟨S, ?_⟩
  have h1 : ∑ I, ((T.minimizer I ∆ parityMap S I).card : ℝ) =
      ∑ ℓ, ((#{X | decide (ℓ ∈ T.minimizer X) ≠ decide (Odd (S ℓ ∩ X).card)} : ℕ) : ℝ) := by
    rw [sum_card_eq_sum_card_filter]
    refine sum_congr rfl fun ℓ _ => ?_
    congr 2
    ext X
    simp only [mem_filter, mem_univ, true_and, mem_symmDiff, mem_parityMap, ne_eq,
      decide_eq_decide]
    tauto
  have h2 : ∑ I, ∑ J, ((T.minimizer (I ∆ J) ∆ (T.minimizer I ∆ T.minimizer J)).card : ℝ) =
      ∑ ℓ, ((#{p : Finset (Fin n) × Finset (Fin n) | decide (ℓ ∈ T.minimizer (p.1 ∆ p.2)) ≠
        xor (decide (ℓ ∈ T.minimizer p.1)) (decide (ℓ ∈ T.minimizer p.2))} : ℕ) : ℝ) := by
    rw [← Fintype.sum_prod_type'
        (fun I J => ((T.minimizer (I ∆ J) ∆ (T.minimizer I ∆ T.minimizer J)).card : ℝ)),
      sum_card_eq_sum_card_filter (fun p : Finset (Fin n) × Finset (Fin n) =>
        T.minimizer (p.1 ∆ p.2) ∆ (T.minimizer p.1 ∆ T.minimizer p.2))]
    refine sum_congr rfl fun ℓ _ => ?_
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and]
    exact mem_symmDiff_symmDiff_iff ℓ _ _ _
  have h3 : (2 ^ n : ℝ) * ∑ I, ((T.minimizer I ∆ parityMap S I).card : ℝ) ≤
      2 ^ n * (2 ^ n * (18 * T.halfMean)) := by
    rw [h1, mul_sum]
    calc ∑ ℓ, (2 ^ n : ℝ) *
          ((#{X | decide (ℓ ∈ T.minimizer X) ≠ decide (Odd (S ℓ ∩ X).card)} : ℕ) : ℝ)
        ≤ ∑ ℓ, ((#{p : Finset (Fin n) × Finset (Fin n) | decide (ℓ ∈ T.minimizer (p.1 ∆ p.2)) ≠
          xor (decide (ℓ ∈ T.minimizer p.1)) (decide (ℓ ∈ T.minimizer p.2))} : ℕ) : ℝ) :=
          sum_le_sum fun ℓ _ => hS ℓ
      _ = ∑ I, ∑ J, ((T.minimizer (I ∆ J) ∆ (T.minimizer I ∆ T.minimizer J)).card : ℝ) := h2.symm
      _ ≤ 4 ^ n * (18 * T.halfMean) := T.sum_symmDiffDefect_le
      _ = 2 ^ n * (2 ^ n * (18 * T.halfMean)) := by
        rw [four_pow_eq_two_pow_mul_two_pow]
        ring
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem entropy_parityMap_le {S : Fin n → Finset (Fin n)}
    (hS : (∑ I, ((T.minimizer I ∆ parityMap S I).card : ℝ)) ≤ 2 ^ n * (18 * T.halfMean))
    (K : Finset (Fin n)) : T.entropy K (parityMap S K) ≤ 52 * T.halfMean := by
  have hI : ∀ I, T.entropy K (parityMap S K) ≤
      T.entropy K (T.minimizer I ∆ T.minimizer (I ∆ K)) +
        ((T.minimizer I ∆ parityMap S I).card : ℝ) +
        ((T.minimizer (I ∆ K) ∆ parityMap S (I ∆ K)).card : ℝ) := by
    intro I
    have h1 :=
      T.entropy_le_entropy_add_card K (T.minimizer I ∆ T.minimizer (I ∆ K)) (parityMap S K)
    have hL : parityMap S K = parityMap S I ∆ parityMap S (I ∆ K) := by
      rw [← parityMap_symmDiff, symmDiff_symmDiff_cancel_left]
    have h2 : ((T.minimizer I ∆ T.minimizer (I ∆ K)) ∆ parityMap S K).card ≤
        (T.minimizer I ∆ parityMap S I).card +
          (T.minimizer (I ∆ K) ∆ parityMap S (I ∆ K)).card := by
      rw [hL, symmDiff_symmDiff_symmDiff_comm]
      exact card_symmDiff_le _ _
    have h3 : (((T.minimizer I ∆ T.minimizer (I ∆ K)) ∆ parityMap S K).card : ℝ) ≤
        ((T.minimizer I ∆ parityMap S I).card : ℝ) +
          ((T.minimizer (I ∆ K) ∆ parityMap S (I ∆ K)).card : ℝ) := by
      exact_mod_cast h2
    linarith
  have hsum := sum_le_sum fun I (_ : I ∈ (univ : Finset (Finset (Fin n)))) => hI I
  rw [sum_const_finset, sum_add_distrib, sum_add_distrib] at hsum
  have ht := T.sum_entropy_translate_le K
  have hshift : ∑ I, ((T.minimizer (I ∆ K) ∆ parityMap S (I ∆ K)).card : ℝ) =
      ∑ I, ((T.minimizer I ∆ parityMap S I).card : ℝ) :=
    sum_symmDiff_eq (fun I => ((T.minimizer I ∆ parityMap S I).card : ℝ)) K
  rw [hshift] at hsum
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have : (2 : ℝ) ^ n * T.entropy K (parityMap S K) ≤ 2 ^ n * (52 * T.halfMean) := by linarith
  exact le_of_mul_le_mul_left this h2n

theorem exists_perm_entropy_le : ∃ σ : Equiv.Perm (Fin n), ∀ K : Finset (Fin n),
    T.entropy K (K.map σ.toEmbedding) ≤ 312 * ((∑ I, T.minimum I) / 2 ^ n) := by
  obtain ⟨S, hS⟩ := T.exists_parityMap_close
  have hc : ∀ K, |((parityMap S K).card : ℝ) - K.card| ≤ 52 * T.halfMean := by
    intro K
    have h1 := T.abs_card_sub_le_entropy K (parityMap S K)
    have h2 := T.entropy_parityMap_le hS K
    rw [abs_sub_comm]
    linarith
  obtain ⟨σ, hσ⟩ := exists_perm_near_parityMap S (52 * T.halfMean) hc
  refine ⟨σ, fun K => ?_⟩
  have h1 := T.entropy_le_entropy_add_card K (parityMap S K) (K.map σ.toEmbedding)
  have h2 := hσ K
  have h3 := T.entropy_parityMap_le hS K
  have h4 : 312 * ((∑ I, T.minimum I) / 2 ^ n) = 624 * T.halfMean := by
    rw [halfMean]
    ring
  rw [h4]
  linarith

end EntropyFunction

end B0077
