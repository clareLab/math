module

public import B0199.Moment.Algebra.Conditions
public import B0199.Moment.Algebra.Subsets
import Mathlib.Tactic.Ring

public section

namespace B0199.Moment.Algebra

open Finset

variable {S R M : Type} [DecidableEq S] [CommRing R] [AddCommGroup M] [Module R M]

theorem sqAct_eq [Fintype S] (ρ : M → M) (η : S → R) (X : Finset S → M) (T : Finset S) :
    sqAct ρ η X T = ∑ A, (if A ⊆ T then ∏ i ∈ T \ A, η i else 0) • ρ (X A) := by
  rw [sqAct, sum_powerset_compl, sum_powerset_eq_sum_ite]
  refine sum_congr rfl fun A _ => ?_
  split_ifs with h
  · rw [Finset.sdiff_sdiff_eq_self h]
  · rw [zero_smul]

theorem neg_one_pow_compl [Fintype S] (J : Finset S) :
    (-1 : R) ^ J.card = (-1) ^ Fintype.card S * (-1) ^ (univ \ J).card := by
  have h : J.card + (univ \ J).card = Fintype.card S := by
    rw [card_sdiff_of_subset (subset_univ J), card_univ]
    have := card_le_univ J
    omega
  rw [← h, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

set_option linter.deprecated false in
theorem inner_weight [Fintype S] (η : S → R) (A B : Finset S) :
    ∑ T : Finset S, ((-1 : ℤ) ^ (univ \ T).card) •
      ((if A ⊆ T then ∏ i ∈ T \ A, η i else 0) *
        (if B ⊆ univ \ T then ∏ i ∈ (univ \ T) \ B, η i else 0)) =
      if B = univ \ A then (-1 : R) ^ (univ \ A).card else 0 := by
  by_cases hd : Disjoint A B
  · have hA : A ⊆ univ \ B := by
      intro x hx
      simp only [mem_sdiff, mem_univ, true_and]
      exact fun hb => disjoint_left.mp hd hx hb
    have step : ∀ T : Finset S, ((-1 : ℤ) ^ (univ \ T).card) •
        ((if A ⊆ T then ∏ i ∈ T \ A, η i else 0) *
          (if B ⊆ univ \ T then ∏ i ∈ (univ \ T) \ B, η i else 0)) =
        (∏ i ∈ univ \ (A ∪ B), η i) * ((-1 : R) ^ B.card *
          if T ∈ (univ \ B).powerset.filter (A ⊆ ·) then
            (-1 : R) ^ ((univ \ B) \ T).card else 0) := by
      intro T
      simp only [mem_filter, mem_powerset]
      by_cases h1 : A ⊆ T
      · by_cases h2 : B ⊆ univ \ T
        · have h3 : T ⊆ univ \ B := by
            intro x hx
            simp only [mem_sdiff, mem_univ, true_and]
            intro hb
            have := h2 hb
            simp only [mem_sdiff, mem_univ, true_and] at this
            exact this hx
          rw [if_pos h1, if_pos h2, if_pos ⟨h3, h1⟩]
          have hu : (T \ A) ∪ ((univ \ T) \ B) = univ \ (A ∪ B) := by
            ext x
            simp only [mem_union, mem_sdiff, mem_univ, true_and, not_or]
            constructor
            · rintro (⟨ht, ha⟩ | ⟨ht, hb⟩)
              · exact ⟨ha, fun hb => by
                  have := h3 ht
                  simp only [mem_sdiff, mem_univ, true_and] at this
                  exact this hb⟩
              · exact ⟨fun ha => ht (h1 ha), hb⟩
            · rintro ⟨ha, hb⟩
              by_cases ht : x ∈ T
              · exact Or.inl ⟨ht, ha⟩
              · exact Or.inr ⟨ht, hb⟩
          have hdu : Disjoint (T \ A) ((univ \ T) \ B) := by
            rw [disjoint_left]
            intro x hx hy
            simp only [mem_sdiff, mem_univ, true_and] at hx hy
            exact hy.1 hx.1
          rw [← prod_union hdu, hu]
          have hc : (univ \ T).card = B.card + ((univ \ B) \ T).card := by
            rw [← card_union_of_disjoint]
            · congr 1
              ext x
              simp only [mem_sdiff, mem_univ, true_and, mem_union]
              constructor
              · intro hx
                by_cases hb : x ∈ B
                · exact Or.inl hb
                · exact Or.inr ⟨hb, hx⟩
              · rintro (hb | ⟨_, hx⟩)
                · have := h2 hb
                  simpa using this
                · exact hx
            · rw [disjoint_left]
              intro x hb hx
              simp only [mem_sdiff, mem_univ, true_and] at hx
              exact hx.1 hb
          rw [hc, zsmul_eq_mul]
          push_cast
          ring
        · rw [if_neg h2, mul_zero, smul_zero]
          have : ¬ (T ⊆ univ \ B ∧ A ⊆ T) := by
            rintro ⟨h3, _⟩
            apply h2
            intro x hb
            simp only [mem_sdiff, mem_univ, true_and]
            intro ht
            have := h3 ht
            simp only [mem_sdiff, mem_univ, true_and] at this
            exact this hb
          rw [if_neg this, mul_zero, mul_zero]
      · rw [if_neg h1, zero_mul, smul_zero]
        rw [if_neg (fun h => h1 h.2), mul_zero, mul_zero]
    rw [sum_congr rfl fun T _ => step T, ← mul_sum, ← mul_sum, sum_ite_mem, univ_inter,
      sum_superset_neg_one hA]
    by_cases he : A = univ \ B
    · have hb : B = univ \ A := by
        rw [he]
        ext x
        simp
      rw [if_pos he, if_pos hb]
      have : univ \ (A ∪ B) = ∅ := by
        rw [he]
        ext x
        simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or, notMem_empty, iff_false]
        tauto
      rw [this, prod_empty, one_mul, mul_one, hb]
    · rw [if_neg he, mul_zero, mul_zero]
      rw [if_neg]
      intro hb
      apply he
      rw [hb]
      ext x
      simp
  · have z : ∀ T : Finset S, ((-1 : ℤ) ^ (univ \ T).card) •
        ((if A ⊆ T then ∏ i ∈ T \ A, η i else 0) *
          (if B ⊆ univ \ T then ∏ i ∈ (univ \ T) \ B, η i else 0)) = 0 := by
      intro T
      by_cases h1 : A ⊆ T
      · by_cases h2 : B ⊆ univ \ T
        · exfalso
          apply hd
          rw [disjoint_left]
          intro x ha hb
          have := h2 hb
          simp only [mem_sdiff, mem_univ, true_and] at this
          exact this (h1 ha)
        · rw [if_neg h2, mul_zero, smul_zero]
      · rw [if_neg h1, zero_mul, smul_zero]
    rw [sum_congr rfl fun T _ => z T, sum_const_zero, if_neg]
    intro hb
    apply hd
    rw [hb]
    exact disjoint_sdiff

set_option linter.deprecated false in
theorem squareZeroForm : SquareZeroForm := by
  intro R _ M _ _ P _ _ b ρ κ σ η hρ hσ X Y
  constructor
  · have hT : ∀ T : Finset P, ((-1 : ℤ) ^ (univ \ T).card) •
        b (sqAct ρ η X T) (sqAct ρ η Y (univ \ T)) =
        ∑ A, ∑ B, ((-1 : ℤ) ^ (univ \ T).card) •
          ((if A ⊆ T then ∏ i ∈ T \ A, η i else 0) *
            (if B ⊆ univ \ T then ∏ i ∈ (univ \ T) \ B, η i else 0)) *
            (κ * b (X A) (Y B)) := by
      intro T
      rw [sqAct_eq, sqAct_eq]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hρ,
        mul_sum, smul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
      rw [zsmul_eq_mul, zsmul_eq_mul]
      ring
    simp only [betaR, sqPair, hT]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_comm]
    simp_rw [← sum_mul]
    simp_rw [inner_weight, ite_mul, zero_mul]
    rw [sum_ite_eq', if_pos (mem_univ _), zsmul_eq_mul]
    push_cast
    ring
  · simp only [betaR, sqPair]
    rw [sum_univ_compl]
    rw [mul_sum]
    refine sum_congr rfl fun J _ => ?_
    rw [Finset.sdiff_sdiff_eq_self (subset_univ J), hσ, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [neg_one_pow_compl (R := R) J]
    ring

end B0199.Moment.Algebra
