module

public import B0077.Choi.Walsh
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace B0077

open Finset
open scoped symmDiff

variable {n : ℕ}

def parityMap (S : Fin n → Finset (Fin n)) (X : Finset (Fin n)) : Finset (Fin n) :=
  {ℓ | Odd (S ℓ ∩ X).card}

theorem mem_parityMap {S : Fin n → Finset (Fin n)} {X : Finset (Fin n)} {ℓ : Fin n} :
    ℓ ∈ parityMap S X ↔ Odd (S ℓ ∩ X).card := by
  simp [parityMap]

theorem even_card_symmDiff_iff (P Q : Finset (Fin n)) :
    Even (P ∆ Q).card ↔ (Even P.card ↔ Even Q.card) := by
  have h := card_symmDiff_add_two_mul P Q
  have h2 : Even ((P ∆ Q).card + 2 * (P ∩ Q).card) ↔ Even (P ∆ Q).card := by
    rw [Nat.even_add]
    simp
  rw [← h2, h, Nat.even_add]

theorem parityMap_symmDiff (S : Fin n → Finset (Fin n)) (X Y : Finset (Fin n)) :
    parityMap S (X ∆ Y) = parityMap S X ∆ parityMap S Y := by
  ext ℓ
  simp only [mem_symmDiff, mem_parityMap, inter_symmDiff_eq, ← Nat.not_even_iff_odd,
    even_card_symmDiff_iff]
  tauto

theorem odd_card_singleton_inter (i : Fin n) (K : Finset (Fin n)) :
    Odd ({i} ∩ K).card ↔ i ∈ K := by
  by_cases h : i ∈ K
  · rw [singleton_inter_of_mem h, card_singleton]
    simp [h]
  · rw [singleton_inter_of_notMem h, card_empty]
    simp [h]

noncomputable def bernoulliWeight (K : Finset (Fin n)) : ℝ :=
  (1 / 4) ^ K.card * (3 / 4) ^ (n - K.card)

theorem bernoulliWeight_pos (K : Finset (Fin n)) : 0 < bernoulliWeight K := by
  unfold bernoulliWeight
  positivity

theorem sum_bernoulliWeight_walsh (U : Finset (Fin n)) :
    ∑ K, bernoulliWeight K * walsh U K = (1 / 2) ^ U.card := by
  have hterm : ∀ K : Finset (Fin n), bernoulliWeight K * walsh U K =
      (∏ i ∈ K, (1 / 4 * if i ∈ U then (-1 : ℝ) else 1)) * ∏ i ∈ Kᶜ, (3 / 4 : ℝ) := by
    intro K
    rw [prod_mul_distrib, prod_ite_mem, prod_const, prod_const, prod_const, card_compl,
      Fintype.card_fin, bernoulliWeight, walsh, inter_comm K U]
    ring
  have hprod : ∏ i : Fin n, ((1 / 4 * if i ∈ U then (-1 : ℝ) else 1) + 3 / 4) =
      (1 / 2) ^ U.card := by
    have : ∀ i : Fin n, ((1 / 4 * if i ∈ U then (-1 : ℝ) else 1) + 3 / 4) =
        if i ∈ U then 1 / 2 else 1 := by
      intro i
      split_ifs <;> norm_num
    rw [prod_congr rfl fun i _ => this i, prod_ite_mem, univ_inter, prod_const]
  rw [sum_congr rfl fun K _ => hterm K, ← hprod, Fintype.prod_add]

theorem sum_bernoulliWeight : ∑ K : Finset (Fin n), bernoulliWeight K = 1 := by
  have h := sum_bernoulliWeight_walsh (n := n) ∅
  simp only [walsh_empty, mul_one, card_empty, pow_zero] at h
  exact h

theorem ite_odd_eq (k : ℕ) : (if Odd k then (1 : ℝ) else 0) = (1 - (-1) ^ k) / 2 := by
  rcases Nat.even_or_odd k with h | h
  · have h' : ¬ Odd k := Nat.not_odd_iff_even.mpr h
    rw [h.neg_one_pow]
    norm_num [h']
  · rw [h.neg_one_pow]
    norm_num [h]

theorem sum_bernoulliWeight_odd (U : Finset (Fin n)) :
    ∑ K, bernoulliWeight K * (if Odd (U ∩ K).card then 1 else 0) = (1 - (1 / 2) ^ U.card) / 2 := by
  have h : ∀ K, bernoulliWeight K * (if Odd (U ∩ K).card then 1 else 0) =
      (bernoulliWeight K - bernoulliWeight K * walsh U K) / 2 := fun K => by
    rw [ite_odd_eq]
    unfold walsh
    ring
  rw [sum_congr rfl fun K _ => h K, ← sum_div, sum_sub_distrib, sum_bernoulliWeight,
    sum_bernoulliWeight_walsh]

theorem sum_bernoulliWeight_mul_card :
    ∑ K : Finset (Fin n), bernoulliWeight K * K.card = n / 4 := by
  have h : ∀ K : Finset (Fin n), bernoulliWeight K * K.card =
      ∑ i : Fin n, bernoulliWeight K * (if Odd ({i} ∩ K).card then 1 else 0) := by
    intro K
    rw [← mul_sum]
    congr 1
    simp only [odd_card_singleton_inter]
    rw [sum_boole]
    congr 2
    ext i
    simp
  rw [sum_congr rfl fun K _ => h K, sum_comm]
  simp only [sum_bernoulliWeight_odd, card_singleton]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem exists_perm_near_parityMap (S : Fin n → Finset (Fin n)) (c : ℝ)
    (h : ∀ K, |((parityMap S K).card : ℝ) - K.card| ≤ c) :
    ∃ σ : Equiv.Perm (Fin n), ∀ K, ((parityMap S K ∆ K.map σ.toEmbedding).card : ℝ) ≤ 11 * c := by
  classical
  set m0 : ℕ := #{ℓ | (S ℓ).card = 0} with hm0
  set n2 : ℕ := #{ℓ | 2 ≤ (S ℓ).card} with hn2
  have ha : (m0 : ℝ) ≤ c := by
    have hsub : parityMap S univ ⊆ ({ℓ | ¬ (S ℓ).card = 0} : Finset (Fin n)) := by
      intro ℓ hℓ
      rw [mem_parityMap, inter_univ] at hℓ
      rw [mem_filter]
      refine ⟨mem_univ _, fun h0 => ?_⟩
      rw [h0] at hℓ
      exact Nat.not_odd_zero hℓ
    have h1 := card_le_card hsub
    have h2 := card_filter_add_card_filter_not (s := univ) (fun ℓ => (S ℓ).card = 0)
    rw [card_univ, Fintype.card_fin] at h2
    have h3 := (abs_le.mp (h univ)).1
    rw [card_univ, Fintype.card_fin] at h3
    have h4 : ((parityMap S univ).card : ℝ) + m0 ≤ n := by
      rw [hm0]
      exact_mod_cast (Nat.add_le_add_right h1 _).trans_eq (by rw [add_comm]; exact h2)
    linarith
  have hcard : ∀ K, ((parityMap S K).card : ℝ) = ∑ ℓ, (if Odd (S ℓ ∩ K).card then 1 else 0) :=
    fun K => by rw [sum_boole]; rfl
  have hlow : ∀ k : ℕ, (1 / 4 : ℝ) + 1 / 8 * (if 2 ≤ k then 1 else 0) -
      1 / 4 * (if k = 0 then 1 else 0) ≤ (1 - (1 / 2) ^ k) / 2 := by
    intro k
    rcases k with _ | _ | k
    · norm_num
    · norm_num
    · have hp : ((1 : ℝ) / 2) ^ (k + 1 + 1) ≤ 1 / 4 := by
        rw [pow_succ, pow_succ]
        have : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      simp only [show 2 ≤ k + 1 + 1 by omega, ↓reduceIte, show k + 1 + 1 ≠ 0 by omega]
      linarith
  have hc : (n2 : ℝ) ≤ 2 * m0 + 8 * c := by
    have e1 : ∑ K, bernoulliWeight K * ((parityMap S K).card : ℝ) =
        ∑ ℓ, (1 - (1 / 2) ^ (S ℓ).card) / 2 := by
      simp only [hcard, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun ℓ _ => sum_bernoulliWeight_odd (S ℓ)
    have e2 : ∑ K, bernoulliWeight K * ((parityMap S K).card : ℝ) ≤ n / 4 + c := by
      calc ∑ K, bernoulliWeight K * ((parityMap S K).card : ℝ)
          ≤ ∑ K, bernoulliWeight K * ((K.card : ℝ) + c) :=
            sum_le_sum fun K _ => mul_le_mul_of_nonneg_left
              (by linarith [(abs_le.mp (h K)).2]) (bernoulliWeight_pos K).le
        _ = n / 4 + c := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, sum_bernoulliWeight_mul_card,
            sum_bernoulliWeight, one_mul]
    have e3 : ∑ ℓ : Fin n, ((1 / 4 : ℝ) + 1 / 8 * (if 2 ≤ (S ℓ).card then 1 else 0) -
        1 / 4 * (if (S ℓ).card = 0 then 1 else 0)) = n / 4 + n2 / 8 - m0 / 4 := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, hm0, hn2]
      ring
    have e4 := sum_le_sum fun ℓ (_ : ℓ ∈ (univ : Finset (Fin n))) => hlow (S ℓ).card
    rw [e3, ← e1] at e4
    linarith
  set K₀ : Finset (Fin n) := {i | ∀ ℓ, S ℓ ≠ {i}} with hK₀
  have hd : (K₀.card : ℝ) ≤ 11 * c := by
    have hsub : parityMap S K₀ ⊆ ({ℓ | 2 ≤ (S ℓ).card} : Finset (Fin n)) := by
      intro ℓ hℓ
      rw [mem_parityMap] at hℓ
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      by_contra hlt
      have hk : (S ℓ).card = 0 ∨ (S ℓ).card = 1 := by omega
      rcases hk with hk | hk
      · rw [card_eq_zero] at hk
        rw [hk, empty_inter, card_empty] at hℓ
        exact Nat.not_odd_zero hℓ
      · obtain ⟨i, hi⟩ := card_eq_one.mp hk
        rw [hi, odd_card_singleton_inter, hK₀, mem_filter] at hℓ
        exact hℓ.2 ℓ hi
    have h1 : ((parityMap S K₀).card : ℝ) ≤ n2 := by
      rw [hn2]
      exact_mod_cast card_le_card hsub
    have h2 := (abs_le.mp (h K₀)).1
    linarith
  have hex : ∀ i : {i : Fin n // i ∉ K₀}, ∃ ℓ, S ℓ = {i.1} := by
    rintro ⟨j, hj⟩
    show ∃ ℓ, S ℓ = {j}
    rw [hK₀, mem_filter] at hj
    push Not at hj
    exact hj (mem_univ _)
  choose lam hlam using hex
  have hinj : Function.Injective lam := by
    intro i j hij
    have h1 := hlam i
    rw [hij, hlam j, singleton_inj] at h1
    exact Subtype.ext h1.symm
  let σ : Equiv.Perm (Fin n) := (Equiv.ofInjective lam hinj).extendSubtype
  have hσ : ∀ i (hi : i ∉ K₀), σ i = lam ⟨i, hi⟩ := fun i hi =>
    Equiv.extendSubtype_apply_of_mem _ i hi
  refine ⟨σ, fun K => ?_⟩
  have hsub : parityMap S K ∆ K.map σ.toEmbedding ⊆ K₀.map σ.toEmbedding := by
    intro ℓ hℓ
    rw [mem_map_equiv]
    by_contra hi
    have h1 : σ (σ.symm ℓ) = lam ⟨σ.symm ℓ, hi⟩ := hσ _ hi
    rw [Equiv.apply_symm_apply] at h1
    have h2 : S ℓ = {σ.symm ℓ} := by
      have := hlam ⟨σ.symm ℓ, hi⟩
      rwa [← h1] at this
    rw [mem_symmDiff, mem_parityMap, mem_map_equiv, h2, odd_card_singleton_inter] at hℓ
    tauto
  have h1 := card_le_card hsub
  rw [card_map] at h1
  calc ((parityMap S K ∆ K.map σ.toEmbedding).card : ℝ) ≤ K₀.card := by exact_mod_cast h1
    _ ≤ 11 * c := hd

end B0077
