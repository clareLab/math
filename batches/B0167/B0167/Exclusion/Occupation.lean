module

public import B0167.Exclusion.FieldLaw
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n s : ℕ}

theorem exists_perm_image_subset :
    ∀ (m : ℕ) (T T' : Finset (Fin n)), (T \ T').card = m → T.card = T'.card →
      ∃ p : Equiv.Perm (Fin n), (∀ x ∈ T, p x ∈ T') ∧ p.support ⊆ T ∪ T'
  | 0, T, T', hm, _ => by
    refine ⟨1, fun x hx => ?_, by rw [Equiv.Perm.support_one]; exact Finset.empty_subset _⟩
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hm
    exact hm hx
  | m + 1, T, T', hm, hc => by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < (T \ T').card)
    have h1 := Finset.card_sdiff_add_card_inter T T'
    have h2 := Finset.card_sdiff_add_card_inter T' T
    rw [Finset.inter_comm] at h2
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega : 0 < (T' \ T).card)
    rw [Finset.mem_sdiff] at hx hy
    have hxy : x ≠ y := fun e => hy.2 (e ▸ hx.1)
    set T₁ := insert y (T.erase x) with hT₁
    have hc₁ : T₁.card = T'.card := by
      rw [hT₁, Finset.card_insert_of_notMem (fun h => hy.2 (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hx.1]
      have : 1 ≤ T.card := Finset.card_pos.2 ⟨x, hx.1⟩
      omega
    have hm₁ : (T₁ \ T').card = m := by
      have e : T₁ \ T' = (T \ T').erase x := by
        ext z
        simp only [hT₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨h | ⟨h1, h2⟩, h3⟩
          · exact absurd (h ▸ hy.1) h3
          · exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
      rw [e, Finset.card_erase_of_mem (Finset.mem_sdiff.2 hx), hm]
      rfl
    obtain ⟨p₁, hp₁, hs₁⟩ := exists_perm_image_subset m T₁ T' hm₁ hc₁
    refine ⟨p₁ * Equiv.swap x y, fun z hz => ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply]
      by_cases hzx : z = x
      · rw [hzx, Equiv.swap_apply_left]
        exact hp₁ y (Finset.mem_insert_self y _)
      · have hzy : z ≠ y := fun e => hy.2 (e ▸ hz)
        rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
        exact hp₁ z (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hzx, hz⟩))
    · refine (Equiv.Perm.support_mul_le _ _).trans (Finset.union_subset ?_ ?_)
      · refine hs₁.trans (Finset.union_subset ?_ Finset.subset_union_right)
        intro z hz
        rw [hT₁, Finset.mem_insert] at hz
        rcases hz with h | h
        · exact Finset.mem_union_right _ (h ▸ hy.1)
        · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h)
      · rw [Equiv.Perm.support_swap hxy]
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · exact Finset.mem_union_left _ (h ▸ hx.1)
        · exact Finset.mem_union_right _ (h ▸ hy.1)

theorem descFactorial_mul_pow_le {k m : ℕ} (hkm : k ≤ m) :
    ∀ t : ℕ, k.descFactorial t * m ^ t ≤ m.descFactorial t * k ^ t
  | 0 => by simp
  | t + 1 => by
    have h1 : (k - t) * m ≤ (m - t) * k := by
      rcases le_or_gt t k with h | h
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hkm
        rw [Nat.add_sub_cancel_left, show t + a + b - t = a + b by omega]
        nlinarith
      · rw [Nat.sub_eq_zero_of_le h.le, zero_mul]
        exact Nat.zero_le _
    calc k.descFactorial (t + 1) * m ^ (t + 1)
        = ((k - t) * m) * (k.descFactorial t * m ^ t) := by
          rw [Nat.descFactorial_succ, pow_succ]
          ring
      _ ≤ ((m - t) * k) * (m.descFactorial t * k ^ t) :=
          Nat.mul_le_mul h1 (descFactorial_mul_pow_le hkm t)
      _ = m.descFactorial (t + 1) * k ^ (t + 1) := by
          rw [Nat.descFactorial_succ, pow_succ]
          ring

theorem choose_div_choose_le {k m t : ℕ} (hkm : k ≤ m) (htm : t ≤ m) :
    ((k.choose t : ℝ) / m.choose t) ≤ ((k : ℝ) / m) ^ t := by
  have hmpos : 0 < m.choose t := Nat.choose_pos htm
  have h := descFactorial_mul_pow_le hkm t
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at h
  have h' := Nat.le_of_mul_le_mul_left h (Nat.factorial_pos t)
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    have : t = 0 := by omega
    subst this
    simp
  have hm : (0 : ℝ) < m := by exact_mod_cast hm0
  rw [div_pow, div_le_div_iff₀ (by exact_mod_cast hmpos) (pow_pos hm t), mul_comm ((k : ℝ) ^ t)]
  exact_mod_cast h'

theorem sum_powersetCard_subset_eq {σ : Fin n → Fin s} {a : Fin s} (t : ℕ) :
    ∑ T ∈ powersetCard t (univ : Finset (Fin n)), (if ∀ x ∈ T, σ x = a then (1 : ℝ) else 0) =
      ((univ.filter fun x => σ x = a).card.choose t : ℕ) := by
  rw [Finset.sum_boole, ← Finset.card_powersetCard]
  norm_cast
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, h2 x hx⟩, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun x hx => (Finset.mem_filter.1 (h1 hx)).2⟩

theorem prob_subset_le {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hk : ∑ a, k a = n) (a : Fin s) (T : Finset (Fin n)) :
    ∑ σ, (if ∀ x ∈ T, σ x = a then fieldLaw k A σ else 0) ≤
      (K ^ 2 * k a / n) ^ T.card := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  set t := T.card with ht
  set P : Finset (Fin n) → ℝ := fun T' =>
    ∑ σ, (if ∀ x ∈ T', σ x = a then fieldLaw k A σ else 0) with hP
  have htn : t ≤ n := by
    have := Finset.card_le_univ T
    rwa [Fintype.card_fin] at this
  have hkn : k a ≤ n := by
    rw [← hk]
    exact Finset.single_le_sum (fun b _ => Nat.zero_le (k b)) (Finset.mem_univ a)
  have hcomp : ∀ T' ∈ powersetCard t (univ : Finset (Fin n)), P T ≤ K ^ (2 * t) * P T' := by
    intro T' hT'
    rw [Finset.mem_powersetCard] at hT'
    obtain ⟨p, hp, hsupp⟩ := exists_perm_image_subset _ T T' rfl hT'.2.symm
    have h1 := sum_fieldLaw_le_comp (k := k) hA (fun σ => ∀ x ∈ T, σ x = a) p
    have h2 : p.support.card ≤ 2 * t :=
      (Finset.card_le_card hsupp).trans ((Finset.card_union_le _ _).trans (by omega))
    have h3 : K ^ p.support.card ≤ K ^ (2 * t) := pow_le_pow_right₀ hK h2
    have himg : T.image p = T' := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        exact hp z hz
      · rw [Finset.card_image_of_injective _ p.injective]
        omega
    have h4 : ∑ σ, (if ∀ x ∈ T, (σ ∘ p) x = a then fieldLaw k A σ else 0) ≤ P T' := by
      refine Finset.sum_le_sum fun σ _ => ?_
      by_cases hS' : ∀ x ∈ T, (σ ∘ p) x = a
      · have hS : ∀ x ∈ T', σ x = a := fun x hx => by
          rw [← himg] at hx
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
          exact hS' z hz
        rw [ite_eq_left hS', ite_eq_left hS]
      · rw [ite_eq_right hS']
        split_ifs
        · exact fieldLaw_nonneg hA0 σ
        · exact le_rfl
    have hP0 : 0 ≤ P T' := Finset.sum_nonneg fun σ _ => by
      split_ifs
      · exact fieldLaw_nonneg hA0 σ
      · exact le_rfl
    calc P T ≤ K ^ p.support.card *
          ∑ σ, (if ∀ x ∈ T, (σ ∘ p) x = a then fieldLaw k A σ else 0) := h1
      _ ≤ K ^ (2 * t) * P T' := by
          refine mul_le_mul h3 h4 (Finset.sum_nonneg fun σ _ => ?_)
            (pow_nonneg (zero_le_one.trans hK) _)
          split_ifs
          · exact fieldLaw_nonneg hA0 σ
          · exact le_rfl
  have hsum : ∑ T' ∈ powersetCard t (univ : Finset (Fin n)), P T' = (k a).choose t := by
    simp only [hP]
    rw [Finset.sum_comm]
    have e : ∀ σ : Fin n → Fin s,
        ∑ T' ∈ powersetCard t (univ : Finset (Fin n)),
          (if ∀ x ∈ T', σ x = a then fieldLaw k A σ else 0) =
        fieldLaw k A σ * (k a).choose t := by
      intro σ
      by_cases hσ : σ ∈ colourings k
      · have := sum_powersetCard_subset_eq (σ := σ) (a := a) t
        rw [card_filter_eq_of_mem_colourings hσ a] at this
        rw [← this, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T' _ => ?_
        split_ifs <;> simp
      · rw [fieldLaw_eq_zero hσ, zero_mul]
        exact Finset.sum_eq_zero fun T' _ => by split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun σ _ => e σ, ← Finset.sum_mul, sum_fieldLaw hA0 hk, one_mul]
  have hcard : ((powersetCard t (univ : Finset (Fin n))).card : ℝ) = n.choose t := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have htot : (n.choose t : ℝ) * P T ≤ K ^ (2 * t) * (k a).choose t := by
    calc (n.choose t : ℝ) * P T = ∑ T' ∈ powersetCard t (univ : Finset (Fin n)), P T := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ T' ∈ powersetCard t (univ : Finset (Fin n)), K ^ (2 * t) * P T' :=
          Finset.sum_le_sum hcomp
      _ = K ^ (2 * t) * (k a).choose t := by rw [← Finset.mul_sum, hsum]
  have hpos : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos htn
  have hch := choose_div_choose_le hkn htn
  calc P T ≤ K ^ (2 * t) * ((k a).choose t / n.choose t) := by
        rw [mul_div_assoc', le_div_iff₀ hpos, mul_comm]
        exact htot
    _ ≤ K ^ (2 * t) * ((k a : ℝ) / n) ^ t :=
        mul_le_mul_of_nonneg_left hch (pow_nonneg (zero_le_one.trans hK) _)
    _ = (K ^ 2 * k a / n) ^ t := by
        rw [pow_mul, ← mul_pow, mul_div_assoc]

theorem exists_perm_apply_pair {x y x' y' : Fin n} (hxy : x ≠ y) (hxy' : x' ≠ y') :
    ∃ p : Equiv.Perm (Fin n), p x' = x ∧ p y' = y ∧ p.support.card ≤ 4 := by
  refine ⟨Equiv.swap y (Equiv.swap x x' y') * Equiv.swap x x', ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    have h : x ≠ Equiv.swap x x' y' := fun h => hxy' (by
      rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
      exact h.symm)
    exact Equiv.swap_apply_of_ne_of_ne hxy h
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  · have h1 := card_support_swap_le y (Equiv.swap x x' y')
    have h2 := card_support_swap_le x x'
    exact (card_support_mul_le _ _).trans (by omega)

theorem prob_mem_not_mem_ge {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hk : ∑ a, k a = n) (a : Fin s) {x y : Fin n}
    (hxy : x ≠ y) :
    (k a : ℝ) * (n - k a) ≤
      (n : ℝ) ^ 2 * K ^ 4 * ∑ σ, (if σ x = a ∧ σ y ≠ a then fieldLaw k A σ else 0) := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  set P : Fin n → Fin n → ℝ := fun x' y' =>
    ∑ σ, (if σ x' = a ∧ σ y' ≠ a then fieldLaw k A σ else 0) with hP
  have hP0 : ∀ x' y', 0 ≤ P x' y' := fun x' y' => Finset.sum_nonneg fun σ _ => by
    split_ifs
    · exact fieldLaw_nonneg hA0 σ
    · exact le_rfl
  have hcomp : ∀ x' y', P x' y' ≤ K ^ 4 * P x y := by
    intro x' y'
    by_cases h : x' = y'
    · have : P x' y' = 0 := Finset.sum_eq_zero fun σ _ => by
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩
        exact h2 (h ▸ h1)
      rw [this]
      exact mul_nonneg (pow_nonneg (zero_le_one.trans hK) _) (hP0 x y)
    · obtain ⟨p, h1, h2, h3⟩ := exists_perm_apply_pair hxy h
      have := sum_fieldLaw_le_comp (k := k) hA (fun σ => σ x' = a ∧ σ y' ≠ a) p
      simp only [Function.comp_apply, h1, h2] at this
      calc P x' y' ≤ K ^ p.support.card * P x y := this
        _ ≤ K ^ 4 * P x y := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK h3) (hP0 x y)
  have hsum : ∑ x', ∑ y', P x' y' = (k a : ℝ) * (n - k a) := by
    simp only [hP]
    have e : ∀ x' y', (∑ σ, if σ x' = a ∧ σ y' ≠ a then fieldLaw k A σ else 0) =
        ∑ σ, fieldLaw k A σ * ((if σ x' = a then 1 else 0) * (if σ y' = a then 0 else 1)) :=
      fun x' y' => Finset.sum_congr rfl fun σ _ => by
        by_cases h1 : σ x' = a <;> by_cases h2 : σ y' = a <;> simp [h1, h2]
    simp only [e]
    rw [Finset.sum_congr rfl fun x' _ => Finset.sum_comm, Finset.sum_comm]
    have e2 : ∀ σ, ∑ x', ∑ y', fieldLaw k A σ *
        ((if σ x' = a then 1 else 0) * (if σ y' = a then 0 else 1)) =
        fieldLaw k A σ * ((k a : ℝ) * (n - k a)) := by
      intro σ
      by_cases hσ : σ ∈ colourings k
      · have hI : ∑ x', (if σ x' = a then (1 : ℝ) else 0) = k a := by
          rw [Finset.sum_boole, card_filter_eq_of_mem_colourings hσ a]
        have hJ : ∑ y', (if σ y' = a then (0 : ℝ) else 1) = n - k a := by
          have : ∀ y', (if σ y' = a then (0 : ℝ) else 1) = 1 - (if σ y' = a then 1 else 0) :=
            fun y' => by split_ifs <;> ring
          rw [Finset.sum_congr rfl fun y' _ => this y', Finset.sum_sub_distrib, hI,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [← hJ, ← hI, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.mul_sum]
      · rw [fieldLaw_eq_zero hσ]
        simp
    rw [Finset.sum_congr rfl fun σ _ => e2 σ, ← Finset.sum_mul, sum_fieldLaw hA0 hk, one_mul]
  calc (k a : ℝ) * (n - k a) = ∑ x', ∑ y', P x' y' := hsum.symm
    _ ≤ ∑ x' : Fin n, ∑ y' : Fin n, K ^ 4 * P x y :=
        Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun y' _ => hcomp x' y'
    _ = (n : ℝ) ^ 2 * K ^ 4 * P x y := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          nsmul_eq_mul]
        ring

end

end B0167
