module

public import B0173.Qubit.BiasedPairOperator

@[expose] public section

namespace B0173

open Finset Matrix Function
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

def sideCount (A : Finset (Fin n)) (c : Fin n → Fin 2) : ℕ := (A.filter fun x => c x = 1).card

def lowering (A : Finset (Fin n)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun c c' => ∑ x ∈ A, if c x = 0 ∧ c' = update c x 1 then 1 else 0

def raising (A : Finset (Fin n)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun c c' => ∑ x ∈ A, if c x = 1 ∧ c' = update c x 0 then 1 else 0

def swapAction (i j : Fin n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun c c' => if c' = c ∘ Equiv.swap i j then 1 else 0

def swapSum (A : Finset (Fin n)) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ∑ i ∈ A, ∑ j ∈ A, if i < j then biasedPairOperator (fun _ => (1 : ℝ)) i j else 0

theorem sum_ite_eq_apply (c₀ : Fin n → Fin 2) (φ : (Fin n → Fin 2) → ℂ) :
    ∑ c', (if c' = c₀ then (1 : ℂ) else 0) * φ c' = φ c₀ := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem lowering_mulVec (A : Finset (Fin n)) (φ : (Fin n → Fin 2) → ℂ) (c : Fin n → Fin 2) :
    (lowering A *ᵥ φ) c = ∑ x ∈ A, if c x = 0 then φ (update c x 1) else 0 := by
  simp only [mulVec, dotProduct, lowering, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : c x = 0
  · simp only [h, true_and, ite_true]
    exact sum_ite_eq_apply _ φ
  · simp [h]

theorem raising_mulVec (A : Finset (Fin n)) (φ : (Fin n → Fin 2) → ℂ) (c : Fin n → Fin 2) :
    (raising A *ᵥ φ) c = ∑ x ∈ A, if c x = 1 then φ (update c x 0) else 0 := by
  simp only [mulVec, dotProduct, raising, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : c x = 1
  · simp only [h, true_and, ite_true]
    exact sum_ite_eq_apply _ φ
  · simp [h]

theorem swapAction_mulVec (i j : Fin n) (φ : (Fin n → Fin 2) → ℂ) (c : Fin n → Fin 2) :
    (swapAction i j *ᵥ φ) c = φ (c ∘ Equiv.swap i j) := by
  simp only [mulVec, dotProduct, swapAction]
  exact sum_ite_eq_apply _ φ

theorem fin_two_eq_one_of_ne_zero {a : Fin 2} (h : a ≠ 0) : a = 1 := by
  rcases fin_two_cases a with h' | h'
  · exact absurd h' h
  · exact h'

theorem raising_eq_conjTranspose (A : Finset (Fin n)) : raising A = (lowering A)ᴴ := by
  ext c c'
  rw [conjTranspose_apply]
  simp only [raising, lowering, star_sum]
  refine sum_congr rfl fun x _ => ?_
  have hiff : (c x = 1 ∧ c' = update c x 0) ↔ (c' x = 0 ∧ c = update c' x 1) := by
    constructor
    · rintro ⟨h1, rfl⟩
      refine ⟨update_self _ _ _, ?_⟩
      rw [update_idem, ← h1, update_eq_self]
    · rintro ⟨h1, rfl⟩
      refine ⟨update_self _ _ _, ?_⟩
      rw [update_idem, ← h1, update_eq_self]
  by_cases h : c x = 1 ∧ c' = update c x 0
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h), star_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h')), star_zero]

theorem pairUpdate_zero_one_of {c : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j)
    (h : c i = 0 ∧ c j = 1) : pairUpdate c i j 0 1 = c :=
  ((eq_pairUpdate_iff hij 0 1).2 ⟨h, fun _ _ _ => rfl⟩).symm

theorem pairUpdate_one_zero_of {c : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j)
    (h : c i = 0 ∧ c j = 1) : pairUpdate c i j 1 0 = c ∘ Equiv.swap i j := by
  funext k
  by_cases hki : k = i
  · subst hki
    rw [pairUpdate_apply_left _ hij, Function.comp_apply, Equiv.swap_apply_left, h.2]
  · by_cases hkj : k = j
    · subst hkj
      rw [pairUpdate_apply_right, Function.comp_apply, Equiv.swap_apply_right, h.1]
    · rw [pairUpdate_apply_of_ne c hki hkj, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem biasedPairOperator_one_mulVec {i j : Fin n} (hij : i ≠ j) (φ : (Fin n → Fin 2) → ℂ)
    (c : Fin n → Fin 2) :
    (biasedPairOperator (fun _ => (1 : ℝ)) i j *ᵥ φ) c = φ c - φ (c ∘ Equiv.swap i j) := by
  rw [biasedPairOperator, mulVec_pairOperator_apply _ hij]
  simp only [Fin.sum_univ_two, vecMulVec_apply, Pi.star_apply, biasedVector]
  rcases fin_two_cases (c i) with hi | hi <;> rcases fin_two_cases (c j) with hj | hj
  · rw [comp_swap_eq_self (hi.trans hj.symm)]
    simp [hi, hj]
  · have e1 := pairUpdate_zero_one_of hij ⟨hi, hj⟩
    have e2 := pairUpdate_one_zero_of hij ⟨hi, hj⟩
    simp only [hi, hj, e1, e2]
    simp
    ring
  · have e1 := pairUpdate_one_zero (c := c) ⟨hi, hj⟩
    have e2 := pairUpdate_zero_one hij ⟨hi, hj⟩
    simp only [hi, hj, e1, e2]
    simp
    ring
  · rw [comp_swap_eq_self (hi.trans hj.symm)]
    simp [hi, hj]

theorem comp_swap_self (c : Fin n → Fin 2) (i : Fin n) : c ∘ Equiv.swap i i = c := by
  funext x
  simp

theorem sum_ite_lt_mul_two (A : Finset (Fin n)) (h : Fin n → Fin n → ℂ)
    (hsym : ∀ i j, h i j = h j i) (hdiag : ∀ i, h i i = 0) :
    (∑ i ∈ A, ∑ j ∈ A, if i < j then h i j else 0) * 2 = ∑ i ∈ A, ∑ j ∈ A, h i j := by
  have e : ∀ i j, h i j = (if i < j then h i j else 0) + (if j < i then h j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [ite_eq_left hij, ite_eq_right (not_lt.2 hij.le), add_zero]
    · rw [ite_eq_right (lt_irrefl _), add_zero, hdiag]
    · rw [ite_eq_right (not_lt.2 hij.le), ite_eq_left hij, zero_add, hsym]
  have e2 : ∑ i ∈ A, ∑ j ∈ A, (if j < i then h j i else 0) =
      ∑ i ∈ A, ∑ j ∈ A, if i < j then h i j else 0 := sum_comm
  rw [mul_two]
  conv_rhs => rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j]
  simp only [sum_add_distrib]
  rw [e2]

theorem swapSum_mulVec (A : Finset (Fin n)) (φ : (Fin n → Fin 2) → ℂ) (c : Fin n → Fin 2) :
    (swapSum A *ᵥ φ) c =
      ∑ i ∈ A, ∑ j ∈ A, if c i = 1 ∧ c j = 0 then φ c - φ (c ∘ Equiv.swap i j) else 0 := by
  have h1 : (swapSum A *ᵥ φ) c =
      ∑ i ∈ A, ∑ j ∈ A, if i < j then φ c - φ (c ∘ Equiv.swap i j) else 0 := by
    simp only [swapSum, sum_mulVec, Finset.sum_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · exact biasedPairOperator_one_mulVec (ne_of_lt hij) φ c
    · simp
  have h2 := sum_ite_lt_mul_two A (fun i j => φ c - φ (c ∘ Equiv.swap i j))
    (fun i j => by rw [Equiv.swap_comm]) (fun i => by simp only [comp_swap_self, sub_self])
  have hsplit : ∀ i j, φ c - φ (c ∘ Equiv.swap i j) =
      (if c i = 1 ∧ c j = 0 then φ c - φ (c ∘ Equiv.swap i j) else 0) +
        (if c j = 1 ∧ c i = 0 then φ c - φ (c ∘ Equiv.swap j i) else 0) := by
    intro i j
    rcases fin_two_cases (c i) with hi | hi <;> rcases fin_two_cases (c j) with hj | hj
    · rw [comp_swap_eq_self (hi.trans hj.symm)]
      simp [hi, hj]
    · simp [hi, hj, Equiv.swap_comm]
    · simp [hi, hj]
    · rw [comp_swap_eq_self (hi.trans hj.symm)]
      simp [hi, hj]
  have h3 : ∑ i ∈ A, ∑ j ∈ A, (φ c - φ (c ∘ Equiv.swap i j)) =
      (∑ i ∈ A, ∑ j ∈ A, if c i = 1 ∧ c j = 0 then φ c - φ (c ∘ Equiv.swap i j) else 0) * 2 := by
    rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsplit i j]
    simp only [sum_add_distrib]
    rw [mul_two]
    congr 1
    exact sum_comm
  rw [h1]
  have h4 := h2.trans h3
  exact mul_right_cancel₀ two_ne_zero h4

theorem sum_filter_ite (A : Finset (Fin n)) (c : Fin n → Fin 2) (t : Fin 2) (z : ℂ) :
    ∑ x ∈ A, (if c x = t then z else 0) = ((A.filter fun x => c x = t).card : ℂ) * z := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem card_filter_zero (A : Finset (Fin n)) (c : Fin n → Fin 2) :
    (A.filter fun x => c x = 0).card = A.card - sideCount A c := by
  have h := card_filter_add_card_filter_not (s := A) (fun x => c x = 1)
  have h2 : (A.filter fun x => ¬ c x = 1) = A.filter fun x => c x = 0 := filter_congr fun x _ => by
    rcases fin_two_cases (c x) with h | h <;> simp [h]
  rw [h2] at h
  unfold sideCount
  omega

theorem sideCount_le (A : Finset (Fin n)) (c : Fin n → Fin 2) : sideCount A c ≤ A.card :=
  card_filter_le _ _

theorem update_update_of_ne {c : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j)
    (hi : c i = 1) (hj : c j = 0) : update (update c i 0) j 1 = c ∘ Equiv.swap i j := by
  funext k
  by_cases hkj : k = j
  · subst hkj
    rw [update_self, Function.comp_apply, Equiv.swap_apply_right, hi]
  · rw [update_of_ne hkj]
    by_cases hki : k = i
    · subst hki
      rw [update_self, Function.comp_apply, Equiv.swap_apply_left, hj]
    · rw [update_of_ne hki, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem raising_lowering_mulVec (A : Finset (Fin n)) (φ : (Fin n → Fin 2) → ℂ)
    (c : Fin n → Fin 2) :
    (raising A *ᵥ (lowering A *ᵥ φ)) c =
      ∑ i ∈ A, if c i = 1 then
        φ c + ∑ j ∈ A, (if c j = 0 then φ (c ∘ Equiv.swap i j) else 0) else 0 := by
  rw [raising_mulVec]
  refine sum_congr rfl fun i hi => ?_
  split_ifs with hci
  · have hc1 : update c i 1 = c := by rw [← hci, update_eq_self]
    rw [lowering_mulVec, ← add_sum_erase A _ hi, update_self, ite_eq_left rfl, update_idem, hc1,
      ← add_sum_erase A (fun j => if c j = 0 then φ (c ∘ Equiv.swap i j) else 0)
        hi, ite_eq_right (by rw [hci]; decide), zero_add]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := ne_of_mem_erase hj
    rw [update_of_ne hji]
    split_ifs with hcj
    · rw [update_update_of_ne (Ne.symm hji) hci hcj]
    · rfl
  · rfl

theorem lowering_raising_mulVec (A : Finset (Fin n)) (φ : (Fin n → Fin 2) → ℂ)
    (c : Fin n → Fin 2) :
    (lowering A *ᵥ (raising A *ᵥ φ)) c =
      ∑ j ∈ A, if c j = 0 then
        φ c + ∑ i ∈ A, (if c i = 1 then φ (c ∘ Equiv.swap i j) else 0) else 0 := by
  rw [lowering_mulVec]
  refine sum_congr rfl fun j hj => ?_
  split_ifs with hcj
  · have hc0 : update c j 0 = c := by rw [← hcj, update_eq_self]
    rw [raising_mulVec, ← add_sum_erase A _ hj, update_self, ite_eq_left rfl, update_idem, hc0,
      ← add_sum_erase A (fun i => if c i = 1 then φ (c ∘ Equiv.swap i j) else 0)
        hj, ite_eq_right (by rw [hcj]; decide), zero_add]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := ne_of_mem_erase hi
    rw [update_of_ne hij]
    split_ifs with hci
    · rw [show update (update c j 1) i 0 = c ∘ Equiv.swap i j by
        rw [Function.update_comm (Ne.symm hij)]
        exact update_update_of_ne hij hci hcj]
    · rfl
  · rfl

theorem raising_lowering_add_swapSum (A : Finset (Fin n)) (φ : (Fin n → Fin 2) → ℂ)
    (c : Fin n → Fin 2) :
    (raising A *ᵥ (lowering A *ᵥ φ)) c + (swapSum A *ᵥ φ) c =
      ((sideCount A c * (A.card - sideCount A c + 1) : ℕ) : ℂ) * φ c := by
  rw [raising_lowering_mulVec, swapSum_mulVec, ← sum_add_distrib]
  have h : ∀ i ∈ A, ((if c i = 1 then
      φ c + ∑ j ∈ A, (if c j = 0 then φ (c ∘ Equiv.swap i j) else 0) else 0) +
      ∑ j ∈ A, if c i = 1 ∧ c j = 0 then φ c - φ (c ∘ Equiv.swap i j) else 0) =
        if c i = 1 then ((A.card - sideCount A c + 1 : ℕ) : ℂ) * φ c else 0 := by
    intro i _
    split_ifs with hci
    · simp only [hci, true_and]
      rw [add_assoc, ← sum_add_distrib]
      have e : ∀ j ∈ A, ((if c j = 0 then φ (c ∘ Equiv.swap i j) else 0) +
          if c j = 0 then φ c - φ (c ∘ Equiv.swap i j) else 0) = if c j = 0 then φ c else 0 := by
        intro j _
        split_ifs <;> ring
      rw [sum_congr rfl e, sum_filter_ite, card_filter_zero]
      have hle := sideCount_le A c
      push_cast [Nat.sub_add_comm hle]
      ring
    · simp [hci]
  rw [sum_congr rfl h, sum_filter_ite]
  unfold sideCount
  push_cast
  ring

theorem lowering_raising_add_swapSum (A : Finset (Fin n)) (φ : (Fin n → Fin 2) → ℂ)
    (c : Fin n → Fin 2) :
    (lowering A *ᵥ (raising A *ᵥ φ)) c + (swapSum A *ᵥ φ) c =
      (((sideCount A c + 1) * (A.card - sideCount A c) : ℕ) : ℂ) * φ c := by
  rw [lowering_raising_mulVec, swapSum_mulVec, sum_comm (s := A) (t := A), ← sum_add_distrib]
  have h : ∀ j ∈ A, ((if c j = 0 then
      φ c + ∑ i ∈ A, (if c i = 1 then φ (c ∘ Equiv.swap i j) else 0) else 0) +
      ∑ i ∈ A, if c i = 1 ∧ c j = 0 then φ c - φ (c ∘ Equiv.swap i j) else 0) =
        if c j = 0 then ((sideCount A c + 1 : ℕ) : ℂ) * φ c else 0 := by
    intro j _
    split_ifs with hcj
    · simp only [hcj, and_true]
      rw [add_assoc, ← sum_add_distrib]
      have e : ∀ i ∈ A, ((if c i = 1 then φ (c ∘ Equiv.swap i j) else 0) +
          if c i = 1 then φ c - φ (c ∘ Equiv.swap i j) else 0) = if c i = 1 then φ c else 0 := by
        intro i _
        split_ifs <;> ring
      rw [sum_congr rfl e, sum_filter_ite]
      unfold sideCount
      push_cast
      ring
    · simp [hcj]
  rw [sum_congr rfl h, sum_filter_ite, card_filter_zero]
  have hle := sideCount_le A c
  push_cast [Nat.cast_sub hle]
  ring

end

end B0173
