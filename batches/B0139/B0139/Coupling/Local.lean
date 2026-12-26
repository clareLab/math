module

public import B0139.Coupling.Uniform

@[expose] public section

namespace B0139

open Finset Real Statements
open scoped symmDiff

section Submodular

variable {n : ℕ} (D : Finset (Fin n) → ℝ)
  (hsub : ∀ S S' : Finset (Fin n), D (S ∪ S') + D (S ∩ S') ≤ D S + D S')

include hsub in
theorem marginal_antitone {A B : Finset (Fin n)} (hAB : A ⊆ B) {i : Fin n} (hi : i ∉ B) :
    D (insert i B) - D B ≤ D (insert i A) - D A := by
  have h := hsub (insert i A) B
  have h1 : insert i A ∪ B = insert i B := by
    rw [insert_union, union_eq_right.mpr hAB]
  have h2 : insert i A ∩ B = A := by
    rw [insert_inter_of_notMem hi, inter_eq_left.mpr hAB]
  rw [h1, h2] at h
  linarith

include hsub in
theorem sum_marginal_le (h0 : D ∅ = 0) (S : Finset (Fin n)) :
    ∑ i ∈ S, (D S - D (S.erase i)) ≤ D S := by
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | insert a S ha ih =>
    rw [sum_insert ha, erase_insert ha]
    have h : ∀ i ∈ S, D (insert a S) - D ((insert a S).erase i) ≤ D S - D (S.erase i) := by
      intro i hi
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      have e1 : (insert a S).erase i = insert a (S.erase i) := erase_insert_of_ne hia.symm
      have e2 : insert i (insert a (S.erase i)) = insert a S := by
        rw [insert_comm, insert_erase hi]
      have hi' : i ∉ insert a (S.erase i) := by
        simp [hia]
      have := marginal_antitone D hsub (subset_insert a (S.erase i)) hi'
      rw [e2, insert_erase hi] at this
      rw [e1]
      exact this
    have := sum_le_sum h
    linarith

theorem sum_mem_eq_sum_notMem (g : Finset (Fin n) → Fin n → ℝ) :
    ∑ S, ∑ i ∈ S, (g S i - g (S.erase i) i) =
      ∑ S, ∑ i ∈ Sᶜ, (g (insert i S) i - g S i) := by
  have hl : ∀ S : Finset (Fin n), ∑ i ∈ S, (g S i - g (S.erase i) i) =
      ∑ i, if i ∈ S then g S i - g (S.erase i) i else 0 := fun S => by
    rw [← sum_filter]
    congr 1
    ext i
    simp
  have hr : ∀ S : Finset (Fin n), ∑ i ∈ Sᶜ, (g (insert i S) i - g S i) =
      ∑ i, if i ∉ S then g (insert i S) i - g S i else 0 := fun S => by
    rw [← sum_filter]
    congr 1
    ext i
    simp
  simp_rw [hl, hr]
  rw [sum_comm, sum_comm (f := fun S i => if i ∉ S then g (insert i S) i - g S i else 0)]
  refine sum_congr rfl fun i _ => ?_
  refine Eq.trans (B0034.sum_symmDiff_eq _ {i}).symm ?_
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : i ∈ S
  · have : i ∉ S ∆ {i} := by simp [mem_symmDiff, hS]
    simp [this, hS]
  · have h1 : i ∈ S ∆ {i} := by simp [mem_symmDiff, hS]
    have h2 : S ∆ {i} = insert i S := by
      ext x
      by_cases hx : x = i
      · subst hx
        simp [mem_symmDiff, hS]
      · simp [mem_symmDiff, hx]
    simp only [h1, hS, not_false_eq_true, ite_true]
    rw [h2, erase_insert hS]

include hsub in
theorem sum_sum_compl_le (h0 : D ∅ = 0) :
    ∑ S, ∑ i ∈ Sᶜ, (D (insert i S) - D S) ≤ ∑ S, D S := by
  have h := sum_mem_eq_sum_notMem (fun S _ => D S)
  rw [← h]
  exact sum_le_sum fun S _ => sum_marginal_le D hsub h0 S

end Submodular

section Conditional

variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq ι] [Fintype α] [DecidableEq α] {P : Ω → ℝ}
  (T : Ω → ι → α) (hP : IsLaw P)

include hP in
theorem setEntropy_biUnion_sub_le {κ : Type*} [DecidableEq κ] (B : Finset ι) (C : κ → Finset ι)
    (s : Finset κ) : setEntropy P T (B ∪ s.biUnion C) - setEntropy P T B ≤
      ∑ k ∈ s, (setEntropy P T (B ∪ C k) - setEntropy P T B) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, biUnion_insert]
    have h := setEntropy_union_add_inter T hP (B ∪ C a) (B ∪ s.biUnion C)
    have e : B ∪ C a ∪ (B ∪ s.biUnion C) = B ∪ (C a ∪ s.biUnion C) := by
      ext x
      simp only [mem_union]
      tauto
    rw [e] at h
    have hm := setEntropy_mono T hP.1 (show B ⊆ (B ∪ C a) ∩ (B ∪ s.biUnion C) from
      subset_inter subset_union_left subset_union_left)
    linarith

end Conditional

variable {n q : ℕ} {P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ}
  (hU : IsUniformCoupling q n P) (hq : 1 ≤ q) (σ : Equiv.Perm (Fin n))

noncomputable def blockEntropy (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n ⊕ Fin n)) : ℝ :=
  setEntropy P (coupledFamily σ) A

noncomputable def condEntropyExcess (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℝ :=
  blockEntropy P σ (S.disjSum S) - S.card * log q

noncomputable def coordinateTerm (P : (Fin n → Fin q) × (Fin n → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  2 * blockEntropy P σ ((insert i S).disjSum (insert i S)) -
    blockEntropy P σ ((insert i S).disjSum S) - blockEntropy P σ (S.disjSum (insert i S))

include hU hq in
theorem condEntropyExcess_nonneg (S : Finset (Fin n)) : 0 ≤ condEntropyExcess P σ S := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have h := setEntropy_mono (coupledFamily σ) hP.1
    (show S.disjSum ∅ ⊆ S.disjSum S from disjSum_mono subset_rfl (empty_subset _))
  rw [setEntropy_left hU hq] at h
  unfold condEntropyExcess blockEntropy
  linarith

include hU hq in
theorem condEntropyExcess_empty : condEntropyExcess P σ ∅ = 0 := by
  have hP := isLaw_of_isUniformCoupling hU hq
  unfold condEntropyExcess blockEntropy
  rw [disjSum_empty_empty, setEntropy_empty _ hP]
  simp

include hU hq in
theorem condEntropyExcess_submodular (S S' : Finset (Fin n)) :
    condEntropyExcess P σ (S ∪ S') + condEntropyExcess P σ (S ∩ S') ≤
      condEntropyExcess P σ S + condEntropyExcess P σ S' := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have h := setEntropy_union_add_inter (coupledFamily σ) hP (S.disjSum S) (S'.disjSum S')
  rw [disjSum_union_disjSum', disjSum_inter_disjSum'] at h
  have c := card_union_add_card_inter S S'
  have c'' : ((S ∪ S').card : ℝ) + (S ∩ S').card = S.card + S'.card := by exact_mod_cast c
  have c' : ((S ∪ S').card : ℝ) * log q + (S ∩ S').card * log q =
      S.card * log q + S'.card * log q := by
    rw [← add_mul, ← add_mul, c'']
  unfold condEntropyExcess blockEntropy
  linarith

include hU hq in
theorem sum_sum_insert_le :
    ∑ S, ∑ i ∈ Sᶜ, (blockEntropy P σ ((insert i S).disjSum (insert i S)) -
      blockEntropy P σ (S.disjSum S) - log q) ≤ ∑ S, condEntropyExcess P σ S := by
  have h := sum_sum_compl_le (condEntropyExcess P σ) (condEntropyExcess_submodular hU hq σ)
    (condEntropyExcess_empty hU hq σ)
  refine le_trans (le_of_eq (sum_congr rfl fun S _ => sum_congr rfl fun i hi => ?_)) h
  have hi' : i ∉ S := by simpa using hi
  unfold condEntropyExcess
  rw [card_insert_of_notMem hi']
  push_cast
  ring

include hU hq in
theorem sum_left_le (S : Finset (Fin n)) :
    ∑ i ∈ Sᶜ, (log q - (blockEntropy P σ ((insert i S).disjSum S) -
      blockEntropy P σ (S.disjSum S))) ≤ condEntropyExcess P σ S := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have h := setEntropy_biUnion_sub_le (coupledFamily σ) hP (S.disjSum S)
    (fun i => ({Sum.inl i} : Finset (Fin n ⊕ Fin n))) Sᶜ
  have e1 : S.disjSum S ∪ Sᶜ.biUnion (fun i => ({Sum.inl i} : Finset (Fin n ⊕ Fin n))) =
      univ.disjSum S := by
    ext x
    rcases x with a | b
    · by_cases ha : a ∈ S <;> simp [ha]
    · simp
  have e2 : ∀ i, S.disjSum S ∪ {Sum.inl i} = (insert i S).disjSum S := fun i => by
    ext x
    rcases x with a | b
    · by_cases ha : a = i <;> simp [ha]
    · simp
  rw [e1] at h
  simp_rw [e2] at h
  have hm := setEntropy_mono (coupledFamily σ) hP.1
    (show univ.disjSum ∅ ⊆ univ.disjSum S from disjSum_mono subset_rfl (empty_subset _))
  rw [setEntropy_left hU hq, card_univ, Fintype.card_fin] at hm
  have hc : ((Sᶜ).card : ℝ) = n - S.card := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ S)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc, sub_mul]
  unfold condEntropyExcess blockEntropy
  linarith

include hU hq in
theorem sum_right_le (S : Finset (Fin n)) :
    ∑ i ∈ Sᶜ, (log q - (blockEntropy P σ (S.disjSum (insert i S)) -
      blockEntropy P σ (S.disjSum S))) ≤ condEntropyExcess P σ S := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have h := setEntropy_biUnion_sub_le (coupledFamily σ) hP (S.disjSum S)
    (fun i => ({Sum.inr i} : Finset (Fin n ⊕ Fin n))) Sᶜ
  have e1 : S.disjSum S ∪ Sᶜ.biUnion (fun i => ({Sum.inr i} : Finset (Fin n ⊕ Fin n))) =
      S.disjSum univ := by
    ext x
    rcases x with a | b
    · simp
    · by_cases hb : b ∈ S <;> simp [hb]
  have e2 : ∀ i, S.disjSum S ∪ {Sum.inr i} = S.disjSum (insert i S) := fun i => by
    ext x
    rcases x with a | b
    · simp
    · by_cases hb : b = i <;> simp [hb]
  rw [e1] at h
  simp_rw [e2] at h
  have hm := setEntropy_mono (coupledFamily σ) hP.1
    (show (∅ : Finset (Fin n)).disjSum univ ⊆ S.disjSum univ from
      disjSum_mono (empty_subset _) subset_rfl)
  rw [setEntropy_right hU hq, card_univ, Fintype.card_fin] at hm
  have hc : ((Sᶜ).card : ℝ) = n - S.card := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ S)]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc, sub_mul]
  unfold condEntropyExcess blockEntropy
  linarith

include hU hq in
theorem sum_coordinateTerm_le :
    ∑ S, ∑ i ∈ Sᶜ, coordinateTerm P σ S i ≤ 4 * ∑ S, condEntropyExcess P σ S := by
  have ha := sum_sum_insert_le hU hq σ
  have hb : ∑ S, ∑ i ∈ Sᶜ, (log q - (blockEntropy P σ ((insert i S).disjSum S) -
      blockEntropy P σ (S.disjSum S))) ≤ ∑ S, condEntropyExcess P σ S :=
    sum_le_sum fun S _ => sum_left_le hU hq σ S
  have hc : ∑ S, ∑ i ∈ Sᶜ, (log q - (blockEntropy P σ (S.disjSum (insert i S)) -
      blockEntropy P σ (S.disjSum S))) ≤ ∑ S, condEntropyExcess P σ S :=
    sum_le_sum fun S _ => sum_right_le hU hq σ S
  have e : ∑ S, ∑ i ∈ Sᶜ, coordinateTerm P σ S i =
      2 * ∑ S, ∑ i ∈ Sᶜ, (blockEntropy P σ ((insert i S).disjSum (insert i S)) -
        blockEntropy P σ (S.disjSum S) - log q) +
      ∑ S, ∑ i ∈ Sᶜ, (log q - (blockEntropy P σ ((insert i S).disjSum S) -
        blockEntropy P σ (S.disjSum S))) +
      ∑ S, ∑ i ∈ Sᶜ, (log q - (blockEntropy P σ (S.disjSum (insert i S)) -
        blockEntropy P σ (S.disjSum S))) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold coordinateTerm
    ring
  rw [e]
  linarith

include hU hq in
theorem sum_mutualInformation_le :
    ∑ S : Finset (Fin n), (blockEntropy P σ (S.disjSum S) + blockEntropy P σ (Sᶜ.disjSum Sᶜ) -
      blockEntropy P σ (univ.disjSum univ)) ≤ 2 * ∑ S, condEntropyExcess P σ S := by
  have hP := isLaw_of_isUniformCoupling hU hq
  have hm := setEntropy_mono (coupledFamily σ) hP.1
    (show univ.disjSum ∅ ⊆ univ.disjSum univ from disjSum_mono subset_rfl (empty_subset _))
  rw [setEntropy_left hU hq, card_univ, Fintype.card_fin] at hm
  have h : ∀ S : Finset (Fin n), blockEntropy P σ (S.disjSum S) +
      blockEntropy P σ (Sᶜ.disjSum Sᶜ) - blockEntropy P σ (univ.disjSum univ) ≤
        condEntropyExcess P σ S + condEntropyExcess P σ Sᶜ := by
    intro S
    have hc : ((Sᶜ).card : ℝ) = n - S.card := by
      rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ S)]
    unfold condEntropyExcess blockEntropy
    rw [hc, sub_mul]
    linarith
  have h2 := sum_le_sum fun S (_ : S ∈ univ) => h S
  rw [sum_add_distrib, B0034.sum_compl_eq (fun S => condEntropyExcess P σ S)] at h2
  linarith

end B0139
