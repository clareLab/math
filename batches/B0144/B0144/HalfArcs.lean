module

public import B0144.CyclicDistBounds

@[expose] public noncomputable section

open Finset

namespace B0144

open Statements

theorem runRotation_eq_selectiveShift {V : Type*} [Fintype V] (π : Equiv.Perm V) (z : V → Bool)
    (v : V) (h : z v = true ∨ z (π.symm v) = false) :
    runRotation π z v = selectiveShift π z v := by
  cases hv : z v
  · have hp : z (π.symm v) = false := by
      rcases h with h | h
      · rw [hv] at h; exact Bool.noConfusion h
      · exact h
    rw [runRotation_of_false π z v hv]
    have h0 : runLength π z v = 0 := by
      by_contra hne
      have := runLength_run π z v hv (t := 1) le_rfl (by omega)
      simp only [Function.iterate_one] at this
      rw [hp] at this
      exact Bool.noConfusion this
    rw [h0]
    simp [selectiveShift, hv]
  · rw [runRotation_of_true π z v hv]
    simp [selectiveShift, hv]

variable {ℓ : ℕ} [NeZero ℓ]

omit [NeZero ℓ] in
theorem addRight_one_symm_apply (v : ZMod ℓ) : (Equiv.addRight (1 : ZMod ℓ)).symm v = v - 1 := by
  rw [Equiv.symm_apply_eq]
  simp

theorem val_sub_one_of_pos {a : ZMod ℓ} (h : 1 ≤ a.val) : (a - 1).val = a.val - 1 := by
  have e : a - 1 = ((a.val - 1 : ℕ) : ZMod ℓ) := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [e, ZMod.val_cast_of_lt (by have := ZMod.val_lt a; omega)]

omit [NeZero ℓ] in
theorem cyclicDist_comm (i j : ZMod ℓ) : cyclicDist i j = cyclicDist j i := by
  unfold cyclicDist
  exact min_comm _ _

theorem two_mul_cyclicDist_le (i j : ZMod ℓ) : 2 * cyclicDist i j ≤ ℓ := by
  unfold cyclicDist
  rw [show i - j = -(j - i) by ring, ZMod.neg_val]
  have := ZMod.val_lt (j - i)
  split_ifs <;> omega

theorem card_filter_cut (i j : ZMod ℓ) :
    (univ.filter fun b : ZMod ℓ => (i - b).val < ℓ / 2 ∧ ℓ / 2 ≤ (j - b).val).card =
      cyclicDist i j := by
  have hΔl : (j - i).val < ℓ := ZMod.val_lt _
  have h1 : (univ.filter fun b : ZMod ℓ => (i - b).val < ℓ / 2 ∧ ℓ / 2 ≤ (j - b).val).card =
      ((range ℓ).filter fun x => x < ℓ / 2 ∧ ℓ / 2 ≤ ((j - i).val + x) % ℓ).card := by
    refine card_nbij' (fun b => (i - b).val) (fun x => i - (x : ZMod ℓ)) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      have e : j - b = (j - i) + (i - b) := by ring
      rw [e, ZMod.val_add] at hb
      exact ⟨ZMod.val_lt _, hb.1, hb.2⟩
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      have e1 : i - (i - (x : ZMod ℓ)) = x := by ring
      have e2 : j - (i - (x : ZMod ℓ)) = (j - i) + x := by ring
      rw [e1, e2, ZMod.val_add, ZMod.val_cast_of_lt hx.1]
      exact hx.2
    · intro b _
      simp only
      rw [ZMod.natCast_zmod_val, sub_sub_cancel]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
      simp only
      rw [sub_sub_cancel, ZMod.val_cast_of_lt hx.1]
  have h2 : (range ℓ).filter (fun x => x < ℓ / 2 ∧ ℓ / 2 ≤ ((j - i).val + x) % ℓ) =
      Ico (ℓ / 2 - (j - i).val) (min (ℓ / 2) (ℓ - (j - i).val)) := by
    ext x
    simp only [mem_filter, mem_range, mem_Ico, lt_min_iff]
    rcases lt_or_ge ((j - i).val + x) ℓ with h | h
    · rw [Nat.mod_eq_of_lt h]
      omega
    · constructor
      · intro hx
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hx
        omega
      · intro hx
        omega
  rw [h1, h2, Nat.card_Ico]
  unfold cyclicDist
  rw [show i - j = -(j - i) by ring, ZMod.neg_val]
  by_cases h0 : j - i = 0
  · rw [ite_eq_left h0]
    have : (j - i).val = 0 := (ZMod.val_eq_zero _).mpr h0
    omega
  · rw [ite_eq_right h0]
    have : (j - i).val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero _).mp h)
    omega

def arcIndicator (b i : ZMod ℓ) : Bool := decide ((i - b).val < ℓ / 2)

theorem arcIndicator_runRotation (hℓ : 2 ≤ ℓ) (b v : ZMod ℓ) (hv : v ≠ b + ((ℓ / 2 : ℕ) : ZMod ℓ)) :
    runRotation (Equiv.addRight 1) (arcIndicator b) v =
      selectiveShift (Equiv.addRight 1) (arcIndicator b) v := by
  refine runRotation_eq_selectiveShift _ _ v ?_
  rw [addRight_one_symm_apply]
  by_cases h1 : (v - b).val < ℓ / 2
  · left
    simp [arcIndicator, h1]
  · right
    have hpos : 1 ≤ (v - b).val := by omega
    have h2 : ¬ (v - 1 - b).val < ℓ / 2 := by
      rw [show v - 1 - b = (v - b) - 1 by ring, val_sub_one_of_pos hpos]
      intro h2
      have heq : (v - b).val = ℓ / 2 := by omega
      apply hv
      rw [← heq, ZMod.natCast_zmod_val]
      ring
    simp [arcIndicator, h2]

theorem arcIndicator_not_runRotation (b v : ZMod ℓ) (hv : v ≠ b) :
    runRotation (Equiv.addRight 1) (fun x => !arcIndicator b x) v =
      selectiveShift (Equiv.addRight 1) (fun x => !arcIndicator b x) v := by
  refine runRotation_eq_selectiveShift _ _ v ?_
  rw [addRight_one_symm_apply]
  by_cases h1 : (v - b).val < ℓ / 2
  · right
    have hpos : 1 ≤ (v - b).val := by
      by_contra h0
      apply hv
      have : (v - b).val = 0 := by omega
      rw [ZMod.val_eq_zero, sub_eq_zero] at this
      exact this
    have h2 : (v - 1 - b).val < ℓ / 2 := by
      rw [show v - 1 - b = (v - b) - 1 by ring, val_sub_one_of_pos hpos]
      omega
    simp [arcIndicator, h2]
  · left
    simp [arcIndicator, h1]

variable (A B : ZMod ℓ → ZMod ℓ → ℝ)

theorem rotationCost_le_of_eqOn (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B)
    (ρ : Equiv.Perm (ZMod ℓ)) (ν : ZMod ℓ → ZMod ℓ) (e : ZMod ℓ) (h : ∀ x, x ≠ e → ρ x = ν x) :
    rotationCost A B ρ ≤ rotationCost A B ν + 2 * ∑ w, |B (ν e) w - B (ρ e) w| := by
  have hp : ∀ i j, |A i j - B (ρ i) (ρ j)| ≤ |A i j - B (ν i) (ν j)| +
      (if i = e then |B (ν e) (ρ j) - B (ρ e) (ρ j)| else 0) +
      (if j = e then |B (ρ i) (ν e) - B (ρ i) (ρ e)| else 0) := by
    intro i j
    by_cases hi : i = e <;> by_cases hj : j = e
    · rw [hi, hj, hA.2.2 e, hB.2.2 (ρ e), sub_self, abs_zero]
      split_ifs <;> positivity
    · rw [hi, ite_eq_left rfl, ite_eq_right hj, h j hj]
      have := abs_sub_le (A e j) (B (ν e) (ν j)) (B (ρ e) (ν j))
      linarith
    · rw [hj, ite_eq_right hi, ite_eq_left rfl, h i hi]
      have := abs_sub_le (A i e) (B (ν i) (ν e)) (B (ν i) (ρ e))
      linarith
    · rw [ite_eq_right hi, ite_eq_right hj, h i hi, h j hj]
      linarith
  have hs := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hp i j
  simp only [sum_add_distrib] at hs
  have e1 : ∑ i, ∑ j, (if i = e then |B (ν e) (ρ j) - B (ρ e) (ρ j)| else 0) =
      ∑ w, |B (ν e) w - B (ρ e) w| := by
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true]
    exact Equiv.sum_comp ρ (fun w => |B (ν e) w - B (ρ e) w|)
  have e2 : ∑ i, ∑ j, (if j = e then |B (ρ i) (ν e) - B (ρ i) (ρ e)| else 0) =
      ∑ w, |B (ν e) w - B (ρ e) w| := by
    simp only [sum_ite_eq', mem_univ, ite_true]
    refine (Equiv.sum_comp ρ (fun w => |B w (ν e) - B w (ρ e)|)).trans ?_
    exact sum_congr rfl fun w _ => by rw [hB.2.1 w, hB.2.1 w]
  unfold rotationCost
  linarith

omit [NeZero ℓ] in
theorem selectiveShift_pair (z : ZMod ℓ → Bool) (i j : ZMod ℓ) :
    |A i j - B (selectiveShift (Equiv.addRight 1) z i) (selectiveShift (Equiv.addRight 1) z j)| +
      |A i j - B (selectiveShift (Equiv.addRight 1) (fun x => !z x) i)
        (selectiveShift (Equiv.addRight 1) (fun x => !z x) j)| =
      if z i = z j then |A i j - B i j| + |A i j - B (i + 1) (j + 1)|
      else |A i j - B i (j + 1)| + |A i j - B (i + 1) j| := by
  cases hi : z i <;> cases hj : z j <;> simp [selectiveShift, hi, hj] <;> ring

theorem sum_arc_pair (P Q : ℝ) (i j : ZMod ℓ) :
    ∑ b, (if arcIndicator b i = arcIndicator b j then P else Q) =
      ℓ * P - 2 * (cyclicDist i j : ℝ) * (P - Q) := by
  have hp : ∀ b : ZMod ℓ, (if arcIndicator b i = arcIndicator b j then P else Q) =
      P - (if (i - b).val < ℓ / 2 ∧ ℓ / 2 ≤ (j - b).val then 1 else 0) * (P - Q) -
        (if (j - b).val < ℓ / 2 ∧ ℓ / 2 ≤ (i - b).val then 1 else 0) * (P - Q) := by
    intro b
    by_cases h1 : (i - b).val < ℓ / 2 <;> by_cases h2 : (j - b).val < ℓ / 2
    · simp [arcIndicator, h1, h2, not_le.mpr h1, not_le.mpr h2]
    · simp [arcIndicator, h1, h2, not_le.mpr h1, le_of_not_gt h2]
    · simp [arcIndicator, h1, h2, le_of_not_gt h1, not_le.mpr h2]
    · simp [arcIndicator, h1, h2]
  simp only [hp, sum_sub_distrib, ← sum_mul, sum_boole, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, card_filter_cut, cyclicDist_comm j i]
  ring

theorem sum_arc_rotationCost (z : ZMod ℓ → ZMod ℓ → Bool) (hz : z = arcIndicator) :
    ∑ b, (rotationCost A B (selectiveShift (Equiv.addRight 1) (z b)) +
      rotationCost A B (selectiveShift (Equiv.addRight 1) (fun x => !z b x))) =
      ℓ * (shiftCost A B 0 0 + shiftCost A B 1 1) -
        2 * ∑ i, ∑ j, (cyclicDist i j : ℝ) * (|A i j - B i j| + |A i j - B (i + 1) (j + 1)|) +
        2 * ∑ i, ∑ j, (cyclicDist i j : ℝ) * (|A i j - B i (j + 1)| + |A i j - B (i + 1) j|) := by
  subst hz
  have e : ∀ b, rotationCost A B (selectiveShift (Equiv.addRight 1) (arcIndicator b)) +
      rotationCost A B (selectiveShift (Equiv.addRight 1) (fun x => !arcIndicator b x)) =
      ∑ i, ∑ j, (if arcIndicator b i = arcIndicator b j then
        |A i j - B i j| + |A i j - B (i + 1) (j + 1)|
        else |A i j - B i (j + 1)| + |A i j - B (i + 1) j|) := by
    intro b
    unfold rotationCost
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => selectiveShift_pair A B _ i j
  simp only [e]
  rw [sum_comm]
  have e2 : ∀ i, ∑ b, ∑ j, (if arcIndicator b i = arcIndicator b j then
      |A i j - B i j| + |A i j - B (i + 1) (j + 1)|
      else |A i j - B i (j + 1)| + |A i j - B (i + 1) j|) =
      ∑ j, (ℓ * (|A i j - B i j| + |A i j - B (i + 1) (j + 1)|) -
        2 * (cyclicDist i j : ℝ) * ((|A i j - B i j| + |A i j - B (i + 1) (j + 1)|) -
          (|A i j - B i (j + 1)| + |A i j - B (i + 1) j|))) := by
    intro i
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_arc_pair _ _ i j
  simp only [e2]
  simp only [shiftCost, add_zero, mul_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem meanRotationCost_arc_le (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B)
    (hℓ : 2 ≤ ℓ) (b : ZMod ℓ) :
    meanRotationCost A B (arcIndicator b) ≤
      (rotationCost A B (selectiveShift (Equiv.addRight 1) (arcIndicator b)) +
        rotationCost A B (selectiveShift (Equiv.addRight 1) (fun x => !arcIndicator b x))) / 2 +
      (shiftCost A B 0 1 + shiftCost A B 1 0) := by
  have h1 := rotationCost_le_of_eqOn A B hA hB
    (runRotationPerm (Equiv.addRight 1) (arcIndicator b))
    (selectiveShift (Equiv.addRight 1) (arcIndicator b)) (b + ((ℓ / 2 : ℕ) : ZMod ℓ))
    (fun x hx => arcIndicator_runRotation hℓ b x hx)
  have h2 := rotationCost_le_of_eqOn A B hA hB
    (runRotationPerm (Equiv.addRight 1) (fun x => !arcIndicator b x))
    (selectiveShift (Equiv.addRight 1) (fun x => !arcIndicator b x)) b
    (fun x hx => arcIndicator_not_runRotation b x hx)
  have r1 := sum_abs_sub_row_le A B hA hB
    (selectiveShift (Equiv.addRight 1) (arcIndicator b) (b + ((ℓ / 2 : ℕ) : ZMod ℓ)))
    (runRotationPerm (Equiv.addRight 1) (arcIndicator b) (b + ((ℓ / 2 : ℕ) : ZMod ℓ)))
  have r2 := sum_abs_sub_row_le A B hA hB
    (selectiveShift (Equiv.addRight 1) (fun x => !arcIndicator b x) b)
    (runRotationPerm (Equiv.addRight 1) (fun x => !arcIndicator b x) b)
  have c1 : rotationCost A B (runRotationPerm (Equiv.addRight 1) (arcIndicator b)) =
      rotationCost A B (runRotation (Equiv.addRight 1) (arcIndicator b)) := rfl
  have c2 : rotationCost A B (runRotationPerm (Equiv.addRight 1) (fun x => !arcIndicator b x)) =
      rotationCost A B (runRotation (Equiv.addRight 1) (fun x => !arcIndicator b x)) := rfl
  rw [c1] at h1
  rw [c2] at h2
  unfold meanRotationCost
  linarith

theorem sum_cyclicDist_mul_le (F : ZMod ℓ → ZMod ℓ → ℝ) (hF : ∀ i j, 0 ≤ F i j) :
    ∑ i, ∑ j, (cyclicDist i j : ℝ) * F i j ≤ ℓ / 2 * ∑ i, ∑ j, F i j := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hF i j)
  have : ((2 * cyclicDist i j : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast two_mul_cyclicDist_le i j
  push_cast at this
  linarith

theorem exists_arc_gap (hA : IsAdjacencyMatrix A) (hB : IsAdjacencyMatrix B) (hℓ : 2 ≤ ℓ)
    (hY : 0 < shiftCost A B 0 1 + shiftCost A B 1 0) :
    ∃ ζ : ZMod ℓ → Bool, meanRotationCost A B ζ ≤
      meanShiftCost A B - meanShiftCost A B ^ 2 / (ℓ * (shiftCost A B 0 1 + shiftCost A B 1 0)) +
        3 / 2 * (shiftCost A B 0 1 + shiftCost A B 1 0) := by
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  by_contra hcon
  push Not at hcon
  have hlt := sum_lt_sum_of_nonempty univ_nonempty fun b (_ : b ∈ univ) => hcon (arcIndicator b)
  have hle := sum_le_sum fun b (_ : b ∈ univ) => meanRotationCost_arc_le A B hA hB hℓ b
  have hsum := sum_arc_rotationCost A B arcIndicator rfl
  have hge := sum_mul_cyclicDist_shiftCost_ge A B hA hB hY
  have hcross := sum_cyclicDist_mul_le (fun i j => |A i j - B i (j + 1)| + |A i j - B (i + 1) j|)
    (fun i j => by positivity)
  have hYe : ∑ i, ∑ j, (|A i j - B i (j + 1)| + |A i j - B (i + 1) j|) =
      shiftCost A B 0 1 + shiftCost A B 1 0 := by
    simp only [shiftCost, add_zero, sum_add_distrib]
  have hX2 : shiftCost A B 0 0 + shiftCost A B 1 1 = 2 * meanShiftCost A B := by
    rw [meanShiftCost]
    ring
  rw [sum_add_distrib, ← sum_div] at hle
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hlt hle
  rw [hYe] at hcross
  rw [hsum, hX2] at hle
  rw [hX2] at hge
  set X := meanShiftCost A B
  set Y := shiftCost A B 0 1 + shiftCost A B 1 0
  have hY0 : Y ≠ 0 := hY.ne'
  have hℓ0 : (ℓ : ℝ) ≠ 0 := hℓr.ne'
  have hq : (2 * X) ^ 2 / (4 * Y) = ℓ * (X ^ 2 / (ℓ * Y)) := by
    field_simp
    ring
  rw [hq] at hge
  linarith

end B0144
