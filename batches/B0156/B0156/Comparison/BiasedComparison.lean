module

public import B0156.Comparison.BaseComparison
public import B0156.Comparison.EliminationAverage
public import B0156.Comparison.ExchangeEnergy

@[expose] public section

namespace B0156

open Matrix Equiv Finset
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

def ComparisonBound (n : ℕ) (c C : ℝ) : Prop :=
  ∀ s : Fin n → ℝ, (∀ i, 1 ≤ s i ∧ s i ≤ c) → ∀ u w : Fin n → Fin n → ℝ, IsWeight u →
    IsWeight w → (∀ f, energy u f ≤ energy w f) → ∀ ψ : Config n → ℂ,
      ∑ x, ∑ y, u x y * exchangeEnergy s ψ x y ≤ C * ∑ x, ∑ y, w x y * exchangeEnergy s ψ x y

lemma comparisonBound_one : ComparisonBound n 1 146 := by
  intro s hs u w hu hw hE ψ
  have hs1 : s = fun _ => 1 := funext fun i => le_antisymm (hs i).2 (hs i).1
  subst hs1
  simp only [← transpositionEnergy_eq_exchangeEnergy]
  rw [← expectation_transpositionForm, ← expectation_transpositionForm]
  exact expectation_transpositionForm_le hu hw hE ψ

lemma comparisonBound_mono {c c' C : ℝ} (h : ComparisonBound n c C) (hc : c' ≤ c) :
    ComparisonBound n c' C := fun s hs =>
  h s fun i => ⟨(hs i).1, (hs i).2.trans hc⟩

section Restriction

variable (ψ : Config n → ℂ) (s t : Fin n → ℝ)

noncomputable def scaledRestriction (T : Finset (Fin n)) : Config n → ℂ :=
  fun V => if V ⊆ T then ψ V * ((∏ k ∈ V, t k : ℝ) : ℂ) else 0

noncomputable def pairEnergy (x y : Fin n) (U : Finset (Fin n)) : ℝ :=
  Complex.normSq (((s x * t x : ℝ) : ℂ) * ψ (insert x U) - ((s y * t y : ℝ) : ℂ) * ψ (insert y U))

lemma pairEnergy_nonneg (x y : Fin n) (U : Finset (Fin n)) : 0 ≤ pairEnergy ψ s t x y U :=
  Complex.normSq_nonneg _

lemma pairEnergy_comm (x y : Fin n) (U : Finset (Fin n)) :
    pairEnergy ψ s t x y U = pairEnergy ψ s t y x U := by
  unfold pairEnergy
  rw [← Complex.normSq_neg, neg_sub]

lemma pairEnergy_le {x y k : Fin n} (U : Finset (Fin n)) :
    pairEnergy ψ s t x y U ≤ 2 * (pairEnergy ψ s t x k U + pairEnergy ψ s t k y U) := by
  unfold pairEnergy
  set α := ((s x * t x : ℝ) : ℂ) * ψ (insert x U)
  set β := ((s y * t y : ℝ) : ℂ) * ψ (insert y U)
  set γ := ((s k * t k : ℝ) : ℂ) * ψ (insert k U)
  have e : α - β = (α - γ) + (γ - β) := by ring
  rw [e]
  have h := Complex.normSq_nonneg ((α - γ) - (γ - β))
  rw [Complex.normSq_sub] at h
  rw [Complex.normSq_add]
  linarith

lemma exchangeEnergy_eq_sum_pairEnergy (x y : Fin n) :
    exchangeEnergy (fun k => s k * t k) ψ x y =
      ∑ U : Config n, if x ∉ U ∧ y ∉ U then pairEnergy ψ s t x y U else 0 := by
  unfold exchangeEnergy pairEnergy
  refine sum_congr rfl fun U _ => ?_
  push_cast
  rfl

lemma exchangeEnergy_scaledRestriction {T : Finset (Fin n)} {x y : Fin n} (hx : x ∈ T)
    (hy : y ∈ T) :
    exchangeEnergy s (scaledRestriction ψ t T) x y =
      ∑ U : Config n, if x ∉ U ∧ y ∉ U ∧ U ⊆ T then
        (∏ k ∈ U, t k) ^ 2 * pairEnergy ψ s t x y U else 0 := by
  unfold exchangeEnergy
  refine sum_congr rfl fun U _ => ?_
  by_cases hxy : x ∉ U ∧ y ∉ U
  · by_cases hU : U ⊆ T
    · have h3 : x ∉ U ∧ y ∉ U ∧ U ⊆ T := ⟨hxy.1, hxy.2, hU⟩
      rw [ite_eq_left hxy, ite_eq_left h3]
      have hxU : insert x U ⊆ T := insert_subset hx hU
      have hyU : insert y U ⊆ T := insert_subset hy hU
      unfold scaledRestriction pairEnergy
      rw [ite_eq_left hxU, ite_eq_left hyU, prod_insert hxy.1, prod_insert hxy.2]
      have e : (s x : ℂ) * (ψ (insert x U) * ((t x * ∏ k ∈ U, t k : ℝ) : ℂ)) -
          (s y : ℂ) * (ψ (insert y U) * ((t y * ∏ k ∈ U, t k : ℝ) : ℂ)) =
          ((∏ k ∈ U, t k : ℝ) : ℂ) * (((s x * t x : ℝ) : ℂ) * ψ (insert x U) -
            ((s y * t y : ℝ) : ℂ) * ψ (insert y U)) := by
        push_cast
        ring
      rw [e, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    · have h3 : ¬ (x ∉ U ∧ y ∉ U ∧ U ⊆ T) := fun h => hU h.2.2
      rw [ite_eq_left hxy, ite_eq_right h3]
      have hxU : ¬ insert x U ⊆ T := fun h => hU ((subset_insert x U).trans h)
      have hyU : ¬ insert y U ⊆ T := fun h => hU ((subset_insert y U).trans h)
      unfold scaledRestriction
      rw [ite_eq_right hxU, ite_eq_right hyU, mul_zero, mul_zero, sub_zero,
        Complex.normSq_zero]
  · have h3 : ¬ (x ∉ U ∧ y ∉ U ∧ U ⊆ T) := fun h => hxy ⟨h.1, h.2.1⟩
    rw [ite_eq_right hxy, ite_eq_right h3]

end Restriction

section SubsetEnergy

variable (g : Fin n → Fin n → Finset (Fin n) → ℝ) (t p : Fin n → ℝ)

noncomputable def subsetEnergy (D L : Finset (Fin n)) (x y : Fin n) : ℝ :=
  ∑ U : Config n, if x ∉ U ∧ y ∉ U ∧ Disjoint U D then
    (∏ k ∈ U, t k) ^ 2 * (∏ k ∈ U ∩ L, p k) * g x y U else 0

variable {g t p}

lemma subsetEnergy_nonneg (hg : ∀ x y U, 0 ≤ g x y U) (hp : ∀ k, 0 ≤ p k)
    (D L : Finset (Fin n)) (x y : Fin n) : 0 ≤ subsetEnergy g t p D L x y :=
  sum_nonneg fun U _ => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (prod_nonneg fun k _ => hp k)) (hg x y U)
    · exact le_refl 0

lemma subsetEnergy_comm (hg : ∀ x y U, g x y U = g y x U) (D L : Finset (Fin n))
    (x y : Fin n) : subsetEnergy g t p D L x y = subsetEnergy g t p D L y x := by
  unfold subsetEnergy
  refine sum_congr rfl fun U _ => ?_
  have h : (x ∉ U ∧ y ∉ U ∧ Disjoint U D) ↔ (y ∉ U ∧ x ∉ U ∧ Disjoint U D) := by tauto
  simp only [h, hg x y U]

lemma subsetEnergy_insert_le (hg : ∀ x y U, 0 ≤ g x y U) (hp : ∀ k, 0 ≤ p k)
    (D L : Finset (Fin n)) (k x y : Fin n) :
    subsetEnergy g t p (insert k D) L x y ≤ subsetEnergy g t p D L x y := by
  unfold subsetEnergy
  refine sum_le_sum fun U _ => ?_
  by_cases h : x ∉ U ∧ y ∉ U ∧ Disjoint U (insert k D)
  · have h' : x ∉ U ∧ y ∉ U ∧ Disjoint U D :=
      ⟨h.1, h.2.1, Finset.disjoint_of_subset_right (subset_insert k D) h.2.2⟩
    rw [ite_eq_left h, ite_eq_left h']
  · rw [ite_eq_right h]
    split_ifs
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (prod_nonneg fun k _ => hp k)) (hg x y U)
    · exact le_refl 0

lemma subsetEnergy_insert_right {D L : Finset (Fin n)} {k : Fin n} (hkL : k ∉ L)
    (x y : Fin n) :
    subsetEnergy g t p D (insert k L) x y = subsetEnergy g t p (insert k D) L x y +
      p k * (subsetEnergy g t p D L x y - subsetEnergy g t p (insert k D) L x y) := by
  unfold subsetEnergy
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  have hdisj : Disjoint U (insert k D) ↔ k ∉ U ∧ Disjoint U D := by
    rw [Finset.disjoint_insert_right]
  by_cases hkU : k ∈ U
  · have hin : U ∩ insert k L = insert k (U ∩ L) := by
      rw [inter_insert_of_mem hkU]
    have hkUL : k ∉ U ∩ L := fun h => hkL (mem_inter.mp h).2
    have hno : ¬ (x ∉ U ∧ y ∉ U ∧ Disjoint U (insert k D)) := fun h =>
      (hdisj.mp h.2.2).1 hkU
    rw [hin, prod_insert hkUL, ite_eq_right hno]
    split_ifs <;> ring
  · have hin : U ∩ insert k L = U ∩ L := by
      rw [inter_insert_of_notMem hkU]
    have hiff : (x ∉ U ∧ y ∉ U ∧ Disjoint U (insert k D)) ↔ (x ∉ U ∧ y ∉ U ∧ Disjoint U D) := by
      rw [hdisj]
      tauto
    rw [hin]
    simp only [hiff]
    split_ifs <;> ring

lemma subsetEnergy_path (hg : ∀ x y U, 0 ≤ g x y U)
    (hpath : ∀ x y k U, g x y U ≤ 2 * (g x k U + g k y U)) (hp : ∀ k, 0 ≤ p k)
    (D L : Finset (Fin n)) {k x y : Fin n} :
    subsetEnergy g t p (insert k D) L x y ≤
      2 * (subsetEnergy g t p (insert k D) L x k + subsetEnergy g t p (insert k D) L k y) := by
  unfold subsetEnergy
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun U _ => ?_
  have hw : 0 ≤ (∏ k ∈ U, t k) ^ 2 * (∏ k ∈ U ∩ L, p k) :=
    mul_nonneg (sq_nonneg _) (prod_nonneg fun k _ => hp k)
  by_cases h : x ∉ U ∧ y ∉ U ∧ Disjoint U (insert k D)
  · have hkU : k ∉ U := fun hk => Finset.disjoint_left.mp h.2.2 hk (mem_insert_self k D)
    have h1 : x ∉ U ∧ k ∉ U ∧ Disjoint U (insert k D) := ⟨h.1, hkU, h.2.2⟩
    have h2 : k ∉ U ∧ y ∉ U ∧ Disjoint U (insert k D) := ⟨hkU, h.2.1, h.2.2⟩
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
    have := mul_le_mul_of_nonneg_left (hpath x y k U) hw
    linarith
  · rw [ite_eq_right h]
    have h1 : 0 ≤ if x ∉ U ∧ k ∉ U ∧ Disjoint U (insert k D) then
        (∏ k ∈ U, t k) ^ 2 * (∏ k ∈ U ∩ L, p k) * g x k U else 0 := by
      split_ifs
      · exact mul_nonneg hw (hg x k U)
      · exact le_refl 0
    have h2 : 0 ≤ if k ∉ U ∧ y ∉ U ∧ Disjoint U (insert k D) then
        (∏ k ∈ U, t k) ^ 2 * (∏ k ∈ U ∩ L, p k) * g k y U else 0 := by
      split_ifs
      · exact mul_nonneg hw (hg k y U)
      · exact le_refl 0
    linarith

end SubsetEnergy

section Step

variable (ψ : Config n → ℂ) {s t p : Fin n → ℝ}

lemma subsetEnergy_empty_univ (hpt : ∀ k, p k * t k ^ 2 = 1) (x y : Fin n) :
    subsetEnergy (pairEnergy ψ s t) t p ∅ univ x y =
      exchangeEnergy (fun k => s k * t k) ψ x y := by
  rw [exchangeEnergy_eq_sum_pairEnergy]
  unfold subsetEnergy
  refine sum_congr rfl fun U _ => ?_
  have h1 : (∏ k ∈ U, t k) ^ 2 * ∏ k ∈ U ∩ univ, p k = 1 := by
    rw [inter_univ, ← prod_pow, ← prod_mul_distrib]
    exact prod_eq_one fun k _ => by rw [mul_comm]; exact hpt k
  simp only [Finset.disjoint_empty_right, and_true, h1, one_mul]

lemma subsetEnergy_compl_empty {T : Finset (Fin n)} {x y : Fin n} (hx : x ∈ T) (hy : y ∈ T) :
    subsetEnergy (pairEnergy ψ s t) t p (univ \ T) ∅ x y =
      exchangeEnergy s (scaledRestriction ψ t T) x y := by
  rw [exchangeEnergy_scaledRestriction ψ s t hx hy]
  unfold subsetEnergy
  refine sum_congr rfl fun U _ => ?_
  have hd : Disjoint U (univ \ T) ↔ U ⊆ T := by
    rw [← Finset.subset_compl_iff_disjoint_right, compl_eq_univ_sdiff, sdiff_sdiff_right_self,
      univ_inter]
  simp only [hd, inter_empty, prod_empty, mul_one]

lemma sum_bernoulliWeight_exchangeEnergy (hpt : ∀ k, p k * t k ^ 2 = 1) {x y : Fin n}
    (hxy : x ≠ y) :
    ∑ T : Finset (Fin n), bernoulliWeight p univ T *
        (if x ∈ T ∧ y ∈ T then exchangeEnergy s (scaledRestriction ψ t T) x y else 0) =
      p x * p y * exchangeEnergy (fun k => s k * t k) ψ x y := by
  have e1 : ∀ T : Finset (Fin n), bernoulliWeight p univ T *
      (if x ∈ T ∧ y ∈ T then exchangeEnergy s (scaledRestriction ψ t T) x y else 0) =
      ∑ U : Config n, if x ∉ U ∧ y ∉ U then (∏ k ∈ U, t k) ^ 2 * pairEnergy ψ s t x y U *
        (bernoulliWeight p univ T * if insert x (insert y U) ⊆ T then 1 else 0) else 0 := by
    intro T
    by_cases hT : x ∈ T ∧ y ∈ T
    · rw [ite_eq_left hT, exchangeEnergy_scaledRestriction ψ s t hT.1 hT.2, mul_sum]
      refine sum_congr rfl fun U _ => ?_
      have hiff : insert x (insert y U) ⊆ T ↔ U ⊆ T := by
        rw [insert_subset_iff, insert_subset_iff]
        tauto
      by_cases hU : x ∉ U ∧ y ∉ U
      · rw [ite_eq_left hU]
        by_cases hUT : U ⊆ T
        · have h3 : x ∉ U ∧ y ∉ U ∧ U ⊆ T := ⟨hU.1, hU.2, hUT⟩
          rw [ite_eq_left h3, ite_eq_left (hiff.mpr hUT)]
          ring
        · have h3 : ¬ (x ∉ U ∧ y ∉ U ∧ U ⊆ T) := fun h => hUT h.2.2
          have h4 : ¬ insert x (insert y U) ⊆ T := fun h => hUT (hiff.mp h)
          rw [ite_eq_right h3, ite_eq_right h4]
          ring
      · have h3 : ¬ (x ∉ U ∧ y ∉ U ∧ U ⊆ T) := fun h => hU ⟨h.1, h.2.1⟩
        rw [ite_eq_right h3, ite_eq_right hU, mul_zero]
    · rw [ite_eq_right hT, mul_zero]
      refine (sum_eq_zero fun U _ => ?_).symm
      split_ifs with h1 h2
      · exact absurd ⟨insert_subset_iff.mp h2 |>.1,
          (insert_subset_iff.mp (insert_subset_iff.mp h2).2).1⟩ hT
      · ring
      · rfl
  rw [sum_congr rfl fun T _ => e1 T, sum_comm, exchangeEnergy_eq_sum_pairEnergy, mul_sum]
  refine sum_congr rfl fun U _ => ?_
  by_cases hU : x ∉ U ∧ y ∉ U
  · simp only [ite_eq_left hU]
    rw [← mul_sum]
    have hW := sum_bernoulliWeight_subset (p := p) univ (insert x (insert y U)) (subset_univ _)
    rw [powerset_univ] at hW
    rw [hW, prod_insert (by simp [hxy, hU.1]), prod_insert hU.2]
    have h1 : (∏ k ∈ U, t k) ^ 2 * ∏ k ∈ U, p k = 1 := by
      rw [← prod_pow, ← prod_mul_distrib]
      exact prod_eq_one fun k _ => by rw [mul_comm]; exact hpt k
    calc (∏ k ∈ U, t k) ^ 2 * pairEnergy ψ s t x y U * (p x * (p y * ∏ k ∈ U, p k)) =
        p x * p y * ((∏ k ∈ U, t k) ^ 2 * ∏ k ∈ U, p k) * pairEnergy ψ s t x y U := by ring
      _ = _ := by rw [h1, mul_one]
  · simp only [ite_eq_right hU, sum_const_zero, mul_zero]

end Step

section Iteration

lemma filter_not_mem_filter_finRange (T : Finset (Fin n)) :
    (univ.filter fun x => x ∉ (List.finRange n).filter fun k => k ∉ T) = T := by
  ext x
  simp

theorem comparisonBound_step {c C : ℝ} (hc : 1 ≤ c) (hC : 0 ≤ C) (h : ComparisonBound n c C) :
    ComparisonBound n (c * Real.sqrt (8 / 7)) (2 * (64 / 49) * C) := by
  intro s' hs' u w hu hw hE ψ
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = Real.sqrt (8 / 7) := ⟨_, rfl⟩
  rw [← hτ] at hs'
  have hτ2 : τ ^ 2 = 8 / 7 := by
    rw [hτ]
    exact Real.sq_sqrt (by norm_num)
  have hτ1 : 1 ≤ τ := by nlinarith [show 0 ≤ τ by rw [hτ]; exact Real.sqrt_nonneg _]
  obtain ⟨t, ht⟩ : ∃ t : Fin n → ℝ, t = fun k => min (s' k) τ := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s : Fin n → ℝ, s = fun k => s' k / t k := ⟨_, rfl⟩
  obtain ⟨p, hpd⟩ : ∃ p : Fin n → ℝ, p = fun k => 1 / t k ^ 2 := ⟨_, rfl⟩
  have htk : ∀ k, t k = min (s' k) τ := fun k => by rw [ht]
  have hsk : ∀ k, s k = s' k / t k := fun k => by rw [hsd]
  have hpk : ∀ k, p k = 1 / t k ^ 2 := fun k => by rw [hpd]
  have ht1 : ∀ k, 1 ≤ t k := fun k => by rw [htk]; exact le_min (hs' k).1 hτ1
  have htτ : ∀ k, t k ≤ τ := fun k => by rw [htk]; exact min_le_right _ _
  have ht0 : ∀ k, 0 < t k := fun k => lt_of_lt_of_le one_pos (ht1 k)
  have hst : ∀ k, s k * t k = s' k := fun k => by rw [hsk, div_mul_cancel₀ _ (ht0 k).ne']
  have hs : ∀ k, 1 ≤ s k ∧ s k ≤ c := by
    intro k
    have hts : t k ≤ s' k := by rw [htk]; exact min_le_left _ _
    refine ⟨?_, ?_⟩
    · rw [hsk, one_le_div (ht0 k)]
      exact hts
    · by_cases hk : s' k ≤ τ
      · have e : t k = s' k := by rw [htk]; exact min_eq_left hk
        rw [hsk, e, div_self (ne_of_gt (lt_of_lt_of_le one_pos (hs' k).1))]
        exact hc
      · have e : t k = τ := by rw [htk]; exact min_eq_right (le_of_lt (not_le.mp hk))
        rw [hsk, e, div_le_iff₀ (lt_of_lt_of_le one_pos hτ1)]
        exact (hs' k).2
  have hpt : ∀ k, p k * t k ^ 2 = 1 := fun k => by
    rw [hpk, one_div_mul_cancel (pow_ne_zero 2 (ht0 k).ne')]
  have hp0 : ∀ k, 0 ≤ p k := fun k => by rw [hpk]; positivity
  have hp1 : ∀ k, p k ≤ 1 := fun k => by
    rw [hpk, div_le_one (pow_pos (ht0 k) 2)]
    nlinarith [ht1 k]
  have hp78 : ∀ k, 7 / 8 ≤ p k := fun k => by
    rw [hpk, le_div_iff₀ (pow_pos (ht0 k) 2)]
    have := pow_le_pow_left₀ (ht0 k).le (htτ k) 2
    nlinarith
  have hs'eq : s' = fun k => s k * t k := funext fun k => (hst k).symm
  rw [hs'eq]
  have hG0 := subsetEnergy_nonneg (t := t) (pairEnergy_nonneg ψ s t) hp0
  have hlist : ((List.finRange n).toFinset : Finset (Fin n)) = univ := by
    ext x
    simp
  have havg := sum_bernoulliWeight_kronReduction_le
    (G := subsetEnergy (pairEnergy ψ s t) t p) hp0 hp1
    (fun k => by linarith [hp78 k]) hG0 (subsetEnergy_comm (pairEnergy_comm ψ s t))
    (fun D L k x y _ => subsetEnergy_insert_le (pairEnergy_nonneg ψ s t) hp0 D L k x y)
    (fun D L k x y _ hkL => subsetEnergy_insert_right hkL x y)
    (fun D L k x y _ _ _ => subsetEnergy_path (pairEnergy_nonneg ψ s t)
      (fun x y k U => pairEnergy_le ψ s t U) hp0 D L)
    (List.finRange n) (List.nodup_finRange n) w hw ∅ (Finset.disjoint_empty_left _)
  rw [hlist, powerset_univ] at havg
  simp only [empty_union] at havg
  have hfactor : ∀ x y : Fin n, edgeFactor (univ : Finset (Fin n)) x y = 2 := fun x y => by
    unfold edgeFactor
    simp only [mem_univ, ↓reduceIte]
    norm_num
  simp only [hfactor, subsetEnergy_empty_univ ψ hpt] at havg
  have hstep1 : ∑ x, ∑ y, u x y * exchangeEnergy (fun k => s k * t k) ψ x y ≤
      (64 / 49) * ∑ x, ∑ y, u x y * (p x * p y * exchangeEnergy (fun k => s k * t k) ψ x y) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have hpp : 49 / 64 ≤ p x * p y := by nlinarith [hp78 x, hp78 y]
    have he := mul_nonneg (hu.2.1 x y) (exchangeEnergy_nonneg (fun k => s k * t k) ψ x y)
    nlinarith
  have hstep2 : ∑ x, ∑ y, u x y * (p x * p y * exchangeEnergy (fun k => s k * t k) ψ x y) =
      ∑ T : Finset (Fin n), bernoulliWeight p univ T * ∑ x, ∑ y,
        restrictWeight u T x y * exchangeEnergy s (scaledRestriction ψ t T) x y := by
    have e : ∀ x y, u x y * (p x * p y * exchangeEnergy (fun k => s k * t k) ψ x y) =
        ∑ T : Finset (Fin n), bernoulliWeight p univ T *
          (restrictWeight u T x y * exchangeEnergy s (scaledRestriction ψ t T) x y) := by
      intro x y
      by_cases hxy : x = y
      · rw [hxy, hu.2.2, zero_mul]
        refine (sum_eq_zero fun T _ => ?_).symm
        unfold restrictWeight
        split_ifs <;> simp [hu.2.2]
      · rw [← sum_bernoulliWeight_exchangeEnergy ψ hpt hxy, mul_sum]
        refine sum_congr rfl fun T _ => ?_
        unfold restrictWeight
        split_ifs <;> ring
    simp only [e, mul_sum]
    exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
  have hstep3 : ∀ T : Finset (Fin n), ∑ x, ∑ y,
      restrictWeight u T x y * exchangeEnergy s (scaledRestriction ψ t T) x y ≤
        C * ∑ x, ∑ y, kronReduction w ((List.finRange n).filter fun k => k ∉ T) x y *
          subsetEnergy (pairEnergy ψ s t) t p (univ \ T) ∅ x y := by
    intro T
    have hE' : ∀ f, energy (restrictWeight u T) f ≤
        energy (kronReduction w ((List.finRange n).filter fun k => k ∉ T)) f := by
      intro f
      have := energy_restrictWeight_le_kronReduction hu hw hE
        ((List.finRange n).filter fun k => k ∉ T) f
      rwa [filter_not_mem_filter_finRange] at this
    have hcomp := h s hs (restrictWeight u T) _ (isWeight_restrictWeight hu T)
      (isWeight_kronReduction hw _) hE' (scaledRestriction ψ t T)
    refine hcomp.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : x ∈ T ∧ y ∈ T
    · rw [subsetEnergy_compl_empty ψ hxy.1 hxy.2]
    · have hz : kronReduction w ((List.finRange n).filter fun k => k ∉ T) x y = 0 := by
        refine kronReduction_eq_zero _ ?_
        by_cases hx : x ∈ T
        · exact Or.inr (by simpa using fun h => hxy ⟨hx, h⟩)
        · exact Or.inl (by simpa using hx)
      rw [hz, zero_mul, zero_mul]
  have hbw : ∀ T, 0 ≤ bernoulliWeight p univ T := bernoulliWeight_nonneg hp0 hp1 univ
  have hstep4 : ∑ T : Finset (Fin n), bernoulliWeight p univ T * ∑ x, ∑ y,
      restrictWeight u T x y * exchangeEnergy s (scaledRestriction ψ t T) x y ≤
        C * ∑ T : Finset (Fin n), bernoulliWeight p univ T * ∑ x, ∑ y,
          kronReduction w ((List.finRange n).filter fun k => k ∉ T) x y *
            subsetEnergy (pairEnergy ψ s t) t p (univ \ T) ∅ x y := by
    rw [mul_sum]
    refine sum_le_sum fun T _ => ?_
    have := mul_le_mul_of_nonneg_left (hstep3 T) (hbw T)
    linarith
  have hfin : ∑ T : Finset (Fin n), bernoulliWeight p univ T * ∑ x, ∑ y,
      kronReduction w ((List.finRange n).filter fun k => k ∉ T) x y *
        subsetEnergy (pairEnergy ψ s t) t p (univ \ T) ∅ x y ≤
        2 * ∑ x, ∑ y, w x y * exchangeEnergy (fun k => s k * t k) ψ x y := by
    refine havg.trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    ring
  rw [hstep2] at hstep1
  have h5 := mul_le_mul_of_nonneg_left hfin hC
  nlinarith

theorem comparisonBound_pow (m : ℕ) :
    ComparisonBound n (Real.sqrt (8 / 7) ^ m) (146 * (2 * (64 / 49)) ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero, mul_one]
    exact comparisonBound_one
  | succ m ih =>
    have hτ1 : 1 ≤ Real.sqrt (8 / 7) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h := comparisonBound_step (one_le_pow₀ hτ1) (by positivity) ih
    rw [← pow_succ] at h
    convert h using 1
    ring

end Iteration

end B0156
