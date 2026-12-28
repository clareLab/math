module

public import B0034.Comb.Symm
public import B0034.Comb.Parity

@[expose] public section

namespace B0034

open Finset
open scoped symmDiff

theorem sum_card_eq_sum_card_filter {n : ℕ} {ι : Type*} [Fintype ι] (A : ι → Finset (Fin n)) :
    ∑ x, ((A x).card : ℝ) = ∑ ℓ, ((univ.filter fun x => ℓ ∈ A x).card : ℝ) := by
  have h : ∀ x, ((A x).card : ℝ) = ∑ ℓ, (if ℓ ∈ A x then 1 else 0) := fun x => by
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
  rw [sum_congr rfl fun x _ => h x, sum_comm]
  exact sum_congr rfl fun ℓ _ => sum_boole _ _

theorem mem_symmDiff_symmDiff_iff {n : ℕ} (ℓ : Fin n) (X Y Z : Finset (Fin n)) :
    ℓ ∈ X ∆ (Y ∆ Z) ↔ decide (ℓ ∈ X) ≠ xor (decide (ℓ ∈ Y)) (decide (ℓ ∈ Z)) := by
  by_cases hX : ℓ ∈ X <;> by_cases hY : ℓ ∈ Y <;> by_cases hZ : ℓ ∈ Z <;>
    simp [mem_symmDiff, hX, hY, hZ]

namespace TwoBases

variable {n : ℕ} (T : TwoBases n)

theorem exists_parityMap_close : ∃ S : Fin n → Finset (Fin n),
    (∑ I, ((T.exchange I ∆ parityMap S I).card : ℝ)) ≤ 2 ^ n * (18 * T.s) := by
  classical
  have hS : ∀ ℓ : Fin n, ∃ S : Finset (Fin n),
      (2 ^ n : ℝ) * (#{X | decide (ℓ ∈ T.exchange X) ≠ decide (Odd (S ∩ X).card)} : ℕ) ≤
        (#{p : Finset (Fin n) × Finset (Fin n) | decide (ℓ ∈ T.exchange (p.1 ∆ p.2)) ≠
          xor (decide (ℓ ∈ T.exchange p.1)) (decide (ℓ ∈ T.exchange p.2))} : ℕ) :=
    fun ℓ => exists_parity_approx fun X => decide (ℓ ∈ T.exchange X)
  choose S hS using hS
  refine ⟨S, ?_⟩
  have h1 : ∑ I, ((T.exchange I ∆ parityMap S I).card : ℝ) =
      ∑ ℓ, ((#{X | decide (ℓ ∈ T.exchange X) ≠ decide (Odd (S ℓ ∩ X).card)} : ℕ) : ℝ) := by
    rw [sum_card_eq_sum_card_filter]
    refine sum_congr rfl fun ℓ _ => ?_
    congr 2
    ext X
    simp only [mem_filter, mem_univ, true_and, mem_symmDiff, mem_parityMap, ne_eq,
      decide_eq_decide]
    tauto
  have h2 : ∑ I, ∑ J, ((T.exchange (I ∆ J) ∆ (T.exchange I ∆ T.exchange J)).card : ℝ) =
      ∑ ℓ, ((#{p : Finset (Fin n) × Finset (Fin n) | decide (ℓ ∈ T.exchange (p.1 ∆ p.2)) ≠
        xor (decide (ℓ ∈ T.exchange p.1)) (decide (ℓ ∈ T.exchange p.2))} : ℕ) : ℝ) := by
    rw [← Fintype.sum_prod_type'
        (fun I J => ((T.exchange (I ∆ J) ∆ (T.exchange I ∆ T.exchange J)).card : ℝ)),
      sum_card_eq_sum_card_filter (fun p : Finset (Fin n) × Finset (Fin n) =>
        T.exchange (p.1 ∆ p.2) ∆ (T.exchange p.1 ∆ T.exchange p.2))]
    refine sum_congr rfl fun ℓ _ => ?_
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and]
    exact mem_symmDiff_symmDiff_iff ℓ _ _ _
  have h3 : (2 ^ n : ℝ) * ∑ I, ((T.exchange I ∆ parityMap S I).card : ℝ) ≤
      2 ^ n * (2 ^ n * (18 * T.s)) := by
    rw [h1, mul_sum]
    calc ∑ ℓ, (2 ^ n : ℝ) *
          ((#{X | decide (ℓ ∈ T.exchange X) ≠ decide (Odd (S ℓ ∩ X).card)} : ℕ) : ℝ)
        ≤ ∑ ℓ, ((#{p : Finset (Fin n) × Finset (Fin n) | decide (ℓ ∈ T.exchange (p.1 ∆ p.2)) ≠
          xor (decide (ℓ ∈ T.exchange p.1)) (decide (ℓ ∈ T.exchange p.2))} : ℕ) : ℝ) :=
          sum_le_sum fun ℓ _ => hS ℓ
      _ = ∑ I, ∑ J, ((T.exchange (I ∆ J) ∆ (T.exchange I ∆ T.exchange J)).card : ℝ) := h2.symm
      _ ≤ 4 ^ n * (18 * T.s) := T.sum_defect_le
      _ = 2 ^ n * (2 ^ n * (18 * T.s)) := by
        have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
          rw [← mul_pow]
          norm_num
        rw [h4]
        ring
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem d_parityMap_le {S : Fin n → Finset (Fin n)}
    (hS : (∑ I, ((T.exchange I ∆ parityMap S I).card : ℝ)) ≤ 2 ^ n * (18 * T.s))
    (K : Finset (Fin n)) : (T.d K (parityMap S K) : ℝ) ≤ 52 * T.s := by
  have hI : ∀ I, (T.d K (parityMap S K) : ℝ) ≤ T.d K (T.exchange I ∆ T.exchange (I ∆ K)) +
      ((T.exchange I ∆ parityMap S I).card : ℝ) +
        ((T.exchange (I ∆ K) ∆ parityMap S (I ∆ K)).card : ℝ) := by
    intro I
    have h1 := T.d_le_d_add_card K (T.exchange I ∆ T.exchange (I ∆ K)) (parityMap S K)
    have hL : parityMap S K = parityMap S I ∆ parityMap S (I ∆ K) := by
      rw [← parityMap_symmDiff, symmDiff_symmDiff_cancel_left]
    have h2 : ((T.exchange I ∆ T.exchange (I ∆ K)) ∆ parityMap S K).card ≤
        (T.exchange I ∆ parityMap S I).card + (T.exchange (I ∆ K) ∆ parityMap S (I ∆ K)).card := by
      rw [hL, symmDiff_symmDiff_symmDiff_comm]
      exact card_symmDiff_le _ _
    have h3 : (((T.exchange I ∆ T.exchange (I ∆ K)) ∆ parityMap S K).card : ℤ) ≤
        ((T.exchange I ∆ parityMap S I).card : ℤ) +
          ((T.exchange (I ∆ K) ∆ parityMap S (I ∆ K)).card : ℤ) := by
      exact_mod_cast h2
    have h4 : T.d K (parityMap S K) ≤ T.d K (T.exchange I ∆ T.exchange (I ∆ K)) +
        ((T.exchange I ∆ parityMap S I).card : ℤ) +
          ((T.exchange (I ∆ K) ∆ parityMap S (I ∆ K)).card : ℤ) := by
      linarith
    exact_mod_cast h4
  have hsum := sum_le_sum fun I (_ : I ∈ (univ : Finset (Finset (Fin n)))) => hI I
  rw [sum_const_finset, sum_add_distrib, sum_add_distrib] at hsum
  have ht := T.sum_d_translate_le K
  have hshift : ∑ I, ((T.exchange (I ∆ K) ∆ parityMap S (I ∆ K)).card : ℝ) =
      ∑ I, ((T.exchange I ∆ parityMap S I).card : ℝ) :=
    sum_symmDiff_eq (fun I => ((T.exchange I ∆ parityMap S I).card : ℝ)) K
  rw [hshift] at hsum
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have : (2 : ℝ) ^ n * (T.d K (parityMap S K) : ℝ) ≤ 2 ^ n * (52 * T.s) := by linarith
  exact le_of_mul_le_mul_left this h2n

theorem exists_perm : 2 ^ n ≤ T.numBases ∧
    ∃ σ : Equiv.Perm (Fin n), ∀ I : Finset (Fin n),
      (T.ρ I (I.map σ.toEmbedding) : ℝ) ≤ I.card + 312 * T.s := by
  refine ⟨T.two_pow_le_numBases, ?_⟩
  obtain ⟨S, hS⟩ := T.exists_parityMap_close
  have hc : ∀ K, |((parityMap S K).card : ℝ) - K.card| ≤ 52 * T.s := by
    intro K
    have h1 := T.abs_card_sub_le_d K (parityMap S K)
    have h2 := T.d_parityMap_le hS K
    have h3 : |((K.card : ℝ) - (parityMap S K).card)| ≤ (T.d K (parityMap S K) : ℝ) := by
      exact_mod_cast h1
    rw [abs_sub_comm]
    linarith
  obtain ⟨σ, hσ⟩ := exists_perm_near_parityMap S (52 * T.s) hc
  refine ⟨σ, fun I => ?_⟩
  have h1 := T.d_le_d_add_card I (parityMap S I) (I.map σ.toEmbedding)
  have h2 := hσ I
  have h3 := T.d_parityMap_le hS I
  have h4 : ((T.d I (I.map σ.toEmbedding) : ℤ) : ℝ) ≤ 624 * T.s := by
    have : ((T.d I (I.map σ.toEmbedding) : ℤ) : ℝ) ≤ (T.d I (parityMap S I) : ℝ) +
        ((parityMap S I ∆ I.map σ.toEmbedding).card : ℝ) := by
      exact_mod_cast h1
    linarith
  unfold d at h4
  rw [card_map] at h4
  push_cast at h4
  linarith

end TwoBases

end B0034
