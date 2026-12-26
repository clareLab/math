module

public import B0034.Comb.TwoBases
public import B0034.Comb.Sums

@[expose] public section

namespace B0034

open Finset
open scoped symmDiff

namespace TwoBases

variable {n : ℕ} (T : TwoBases n)

theorem compl_symmDiff_eq (X Y : Finset (Fin n)) : Xᶜ ∆ Y = (X ∆ Y)ᶜ := by
  ext x
  simp only [mem_symmDiff, mem_compl]
  tauto

theorem card_compl_symmDiff_le (I : Finset (Fin n)) :
    (((T.exchange I)ᶜ ∆ T.exchange Iᶜ).card : ℤ) ≤ T.e I + T.e Iᶜ := by
  have h := T.card_le_d_add_card_add_d I Iᶜ (T.exchange I) (T.exchange Iᶜ)
  rw [symmDiff_compl_self, top_eq_univ, card_univ, Fintype.card_fin] at h
  rw [compl_symmDiff_eq, card_compl, Fintype.card_fin]
  have hle := card_finset_fin_le (T.exchange I ∆ T.exchange Iᶜ)
  unfold e
  push_cast [hle]
  linarith

theorem d_compl_le (I : Finset (Fin n)) : T.d Iᶜ (T.exchange I)ᶜ ≤ T.e I + 2 * T.e Iᶜ := by
  have h1 := T.d_le_d_add_card Iᶜ (T.exchange Iᶜ) (T.exchange I)ᶜ
  have h2 := T.card_compl_symmDiff_le I
  rw [symmDiff_comm] at h1
  unfold e at h2 ⊢
  linarith

theorem symmDiff_eq_union_inter (X Y : Finset (Fin n)) : X ∆ Y = X ∩ Yᶜ ∪ Xᶜ ∩ Y := by
  ext x
  simp only [mem_symmDiff, mem_union, mem_inter, mem_compl]
  tauto

theorem d_symmDiff_le (I J : Finset (Fin n)) :
    T.d (I ∆ J) (T.exchange I ∆ T.exchange J) ≤ 2 * (T.e I + T.e Iᶜ + T.e J + T.e Jᶜ) := by
  have h1 := T.d_inter_add_d_union I Jᶜ (T.exchange I) (T.exchange J)ᶜ
  have h1' := T.d_nonneg (I ∪ Jᶜ) (T.exchange I ∪ (T.exchange J)ᶜ)
  have h2 := T.d_inter_add_d_union Iᶜ J (T.exchange I)ᶜ (T.exchange J)
  have h2' := T.d_nonneg (Iᶜ ∪ J) ((T.exchange I)ᶜ ∪ T.exchange J)
  have h3 := T.d_inter_add_d_union (I ∩ Jᶜ) (Iᶜ ∩ J) (T.exchange I ∩ (T.exchange J)ᶜ)
    ((T.exchange I)ᶜ ∩ T.exchange J)
  have hJ := T.d_compl_le J
  have hI := T.d_compl_le I
  have e0 : ∀ X Y : Finset (Fin n), X ∩ Yᶜ ∩ (Xᶜ ∩ Y) = ∅ := fun X Y => by
    ext x
    simp only [mem_inter, mem_compl, notMem_empty, iff_false]
    tauto
  rw [e0, e0, T.d_empty, ← symmDiff_eq_union_inter, ← symmDiff_eq_union_inter] at h3
  unfold e at hI hJ ⊢
  linarith

theorem sum_e_compl : ∑ I, (T.e Iᶜ : ℝ) = ∑ I, (T.e I : ℝ) := sum_compl_eq fun I => (T.e I : ℝ)

theorem sum_e_symmDiff (K : Finset (Fin n)) : ∑ I, (T.e (I ∆ K) : ℝ) = ∑ I, (T.e I : ℝ) :=
  sum_symmDiff_eq (fun I => (T.e I : ℝ)) K

theorem sum_e_symmDiff_compl (K : Finset (Fin n)) :
    ∑ I, (T.e (I ∆ K)ᶜ : ℝ) = ∑ I, (T.e I : ℝ) := by
  have h : ∑ I, (T.e (I ∆ K)ᶜ : ℝ) = ∑ I, (T.e Iᶜ : ℝ) := sum_symmDiff_eq (fun I => (T.e Iᶜ : ℝ)) K
  rw [h, T.sum_e_compl]

theorem sum_d_translate_le (K : Finset (Fin n)) :
    (∑ I, (T.d K (T.exchange I ∆ T.exchange (I ∆ K)) : ℝ)) ≤ 2 ^ n * (16 * T.s) := by
  have h : ∀ I, (T.d K (T.exchange I ∆ T.exchange (I ∆ K)) : ℝ) ≤
      2 * ((T.e I : ℝ) + T.e Iᶜ + T.e (I ∆ K) + T.e (I ∆ K)ᶜ) := by
    intro I
    have := T.d_symmDiff_le I (I ∆ K)
    rw [symmDiff_symmDiff_cancel_left] at this
    exact_mod_cast this
  have hs := T.sum_e_le
  have hsum : ∑ I, 2 * ((T.e I : ℝ) + T.e Iᶜ + T.e (I ∆ K) + T.e (I ∆ K)ᶜ) =
      2 * (∑ I, (T.e I : ℝ) + ∑ I, (T.e Iᶜ : ℝ) + ∑ I, (T.e (I ∆ K) : ℝ) +
        ∑ I, (T.e (I ∆ K)ᶜ : ℝ)) := by
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have hle := sum_le_sum fun I (_ : I ∈ univ) => h I
  rw [hsum, T.sum_e_compl, T.sum_e_symmDiff, T.sum_e_symmDiff_compl] at hle
  linarith

theorem sum_defect_le :
    (∑ I, ∑ J, ((T.exchange (I ∆ J) ∆ (T.exchange I ∆ T.exchange J)).card : ℝ)) ≤
      4 ^ n * (18 * T.s) := by
  have h : ∀ I J, ((T.exchange (I ∆ J) ∆ (T.exchange I ∆ T.exchange J)).card : ℝ) ≤
      T.e (I ∆ J) + (2 * T.e I + 2 * T.e Iᶜ + 2 * T.e J + 2 * T.e Jᶜ) := by
    intro I J
    have h1 := T.card_le_d_add_d (I ∆ J) (T.exchange (I ∆ J)) (T.exchange I ∆ T.exchange J)
    have h2 := T.d_symmDiff_le I J
    unfold e at h2 ⊢
    have h3 : ((T.exchange (I ∆ J) ∆ (T.exchange I ∆ T.exchange J)).card : ℤ) ≤
        T.d (I ∆ J) (T.exchange (I ∆ J)) + (2 * T.d I (T.exchange I) + 2 * T.d Iᶜ (T.exchange Iᶜ) +
          2 * T.d J (T.exchange J) + 2 * T.d Jᶜ (T.exchange Jᶜ)) := by linarith
    exact_mod_cast h3
  have hs := T.sum_e_le
  have hsd : ∑ I, ∑ J, (T.e (I ∆ J) : ℝ) = 2 ^ n * ∑ I, (T.e I : ℝ) := by
    rw [sum_comm]
    have h' : ∀ J, ∑ I, (T.e (I ∆ J) : ℝ) = ∑ I, (T.e I : ℝ) := fun J => T.sum_e_symmDiff J
    rw [sum_congr rfl fun J _ => h' J, sum_const_finset]
  have hrow : ∀ g : Finset (Fin n) → ℝ, ∑ _I : Finset (Fin n), ∑ J, g J = 2 ^ n * ∑ J, g J :=
    fun g => sum_const_finset _
  have hcol : ∀ g : Finset (Fin n) → ℝ, ∑ I, ∑ _J : Finset (Fin n), g I = 2 ^ n * ∑ I, g I := by
    intro g
    rw [← hrow g, sum_comm]
  have hsplit : ∑ I, ∑ J, ((T.e (I ∆ J) : ℝ) + (2 * T.e I + 2 * T.e Iᶜ + 2 * T.e J +
      2 * T.e Jᶜ)) = ∑ I, ∑ J, (T.e (I ∆ J) : ℝ) +
        (2 * ∑ I, ∑ _J : Finset (Fin n), (T.e I : ℝ) +
        2 * ∑ I, ∑ _J : Finset (Fin n), (T.e Iᶜ : ℝ) +
        2 * ∑ _I : Finset (Fin n), ∑ J, (T.e J : ℝ) +
        2 * ∑ _I : Finset (Fin n), ∑ J, (T.e Jᶜ : ℝ)) := by
    simp only [sum_add_distrib, ← mul_sum]
  have hle := sum_le_sum fun I (_ : I ∈ univ) => sum_le_sum fun J (_ : J ∈ univ) => h I J
  rw [hsplit, hsd, hcol, hcol, hrow, hrow, T.sum_e_compl] at hle
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
    rw [← mul_pow]
    norm_num
  have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
  rw [h4]
  have := mul_le_mul_of_nonneg_left hs h2n
  linarith

end TwoBases

end B0034
