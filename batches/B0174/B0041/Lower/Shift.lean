module

public import B0041.Basic.Count
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

namespace B0041

open Finset Statements

variable {d k : ℕ}

abbrev Punct (d k : ℕ) := {x : Fin d → ZMod k // x ≠ 0}

abbrev uvec (i : Fin d) : Fin d → ZMod k := Pi.single i 1

theorem vec_ne_of_apply {u v : Fin d → ZMod k} (l : Fin d) (h : u l ≠ v l) : u ≠ v :=
  fun e => h (congrFun e l)

theorem skipShift_of_ne (i : Fin d) {x : Fin d → ZMod k} (h : x + uvec i ≠ 0) :
    skipShift i x = x + uvec i := ite_eq_right h

theorem skipShift_of_eq (i : Fin d) {x : Fin d → ZMod k} (h : x + uvec i = 0) :
    skipShift i x = uvec i := ite_eq_left h

def skipBack (i : Fin d) (y : Fin d → ZMod k) : Fin d → ZMod k :=
  if y = uvec i then -uvec i else y - uvec i

theorem skipBack_skipShift (i : Fin d) {x : Fin d → ZMod k} (hx : x ≠ 0) :
    skipBack i (skipShift i x) = x := by
  by_cases h : x + uvec i = 0
  · rw [skipShift_of_eq i h]
    unfold skipBack
    rw [ite_eq_left rfl]
    exact (eq_neg_of_add_eq_zero_left h).symm
  · rw [skipShift_of_ne i h]
    unfold skipBack
    rw [ite_eq_right]
    · exact add_sub_cancel_right x (uvec i)
    · intro h'
      apply hx
      have h'' : x + uvec i = 0 + uvec i := by rw [zero_add]; exact h'
      exact add_right_cancel h''

theorem skipShift_skipBack (i : Fin d) {y : Fin d → ZMod k} (hy : y ≠ 0) :
    skipShift i (skipBack i y) = y := by
  unfold skipBack
  split_ifs with h
  · rw [skipShift_of_eq i (neg_add_cancel (uvec i))]
    exact h.symm
  · have h1 : y - uvec i + uvec i ≠ 0 := by rw [sub_add_cancel]; exact hy
    rw [skipShift_of_ne i h1, sub_add_cancel]

section Shift

variable [Fact (1 < k)]

theorem uvec_ne_zero (i : Fin d) : (uvec i : Fin d → ZMod k) ≠ 0 :=
  vec_ne_of_apply i (by simp [uvec])

theorem skipShift_ne_zero (i : Fin d) (x : Fin d → ZMod k) : skipShift i x ≠ 0 := by
  by_cases h : x + uvec i = 0
  · rw [skipShift_of_eq i h]
    exact uvec_ne_zero i
  · rw [skipShift_of_ne i h]
    exact h

theorem skipBack_ne_zero (i : Fin d) {y : Fin d → ZMod k} (_hy : y ≠ 0) : skipBack i y ≠ 0 := by
  unfold skipBack
  split_ifs with h
  · exact neg_ne_zero.mpr (uvec_ne_zero i)
  · exact sub_ne_zero.mpr h

def shift (d k : ℕ) [Fact (1 < k)] (i : Fin d) : Equiv.Perm (Punct d k) where
  toFun x := ⟨skipShift i x.1, skipShift_ne_zero i x.1⟩
  invFun y := ⟨skipBack i y.1, skipBack_ne_zero i y.2⟩
  left_inv x := Subtype.ext (skipBack_skipShift i x.2)
  right_inv y := Subtype.ext (skipShift_skipBack i y.2)

@[simp] theorem shift_val (i : Fin d) (x : Punct d k) : (shift d k i x).1 = skipShift i x.1 :=
  rfl

theorem skipShift_comm_iff {i j : Fin d} (hij : i ≠ j) (x : Fin d → ZMod k) :
    skipShift i (skipShift j x) ≠ skipShift j (skipShift i x) ↔
      x = -uvec i ∨ x = -uvec j ∨ x = -uvec i - uvec j := by
  have e1 : (uvec i + uvec j : Fin d → ZMod k) ≠ 0 :=
    vec_ne_of_apply i (by simp [uvec, hij])
  have e2 : (uvec j + uvec i : Fin d → ZMod k) ≠ 0 :=
    vec_ne_of_apply i (by simp [uvec, hij])
  constructor
  · intro hne
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    apply hne
    have hj : x + uvec j ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
    have hi : x + uvec i ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
    have hji : x + uvec j + uvec i ≠ 0 := fun h =>
      h3 (eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left h))
    have hij' : x + uvec i + uvec j ≠ 0 := fun h => h3 (by
      have := eq_neg_of_add_eq_zero_left h
      rw [eq_sub_of_add_eq this]
      abel)
    rw [skipShift_of_ne j hj, skipShift_of_ne i hji, skipShift_of_ne i hi, skipShift_of_ne j hij']
    abel
  · rintro (h | h | h) <;> subst h
    · have a1 : (-uvec i + uvec j : Fin d → ZMod k) ≠ 0 :=
        vec_ne_of_apply i (by simp [uvec, hij])
      have a2 : (-uvec i + uvec j + uvec i : Fin d → ZMod k) ≠ 0 :=
        vec_ne_of_apply j (by simp [uvec, Ne.symm hij])
      rw [skipShift_of_ne j a1, skipShift_of_ne i a2, skipShift_of_eq i (neg_add_cancel (uvec i)),
        skipShift_of_ne j e1]
      exact vec_ne_of_apply i (by simp [uvec, hij])
    · have a1 : (-uvec j + uvec i : Fin d → ZMod k) ≠ 0 :=
        vec_ne_of_apply i (by simp [uvec, hij])
      have a2 : (-uvec j + uvec i + uvec j : Fin d → ZMod k) ≠ 0 :=
        vec_ne_of_apply i (by simp [uvec, hij])
      rw [skipShift_of_eq j (neg_add_cancel (uvec j)), skipShift_of_ne i e2,
        skipShift_of_ne i a1, skipShift_of_ne j a2]
      exact vec_ne_of_apply j (by simp [uvec, Ne.symm hij])
    · have a1 : (-uvec i - uvec j + uvec j : Fin d → ZMod k) ≠ 0 :=
        vec_ne_of_apply i (by simp [uvec, hij])
      have a2 : (-uvec i - uvec j + uvec i : Fin d → ZMod k) ≠ 0 :=
        vec_ne_of_apply j (by simp [uvec, Ne.symm hij])
      have z1 : (-uvec i - uvec j + uvec j + uvec i : Fin d → ZMod k) = 0 := by abel
      have z2 : (-uvec i - uvec j + uvec i + uvec j : Fin d → ZMod k) = 0 := by abel
      rw [skipShift_of_ne j a1, skipShift_of_eq i z1, skipShift_of_ne i a2, skipShift_of_eq j z2]
      exact vec_ne_of_apply i (by simp [uvec, hij])

variable [NeZero k]

theorem card_noncomm_shift {i j : Fin d} (hij : i ≠ j) :
    (univ.filter fun x : Punct d k =>
      shift d k i (shift d k j x) ≠ shift d k j (shift d k i x)).card = 3 := by
  have na : (-uvec i : Fin d → ZMod k) ≠ 0 := neg_ne_zero.mpr (uvec_ne_zero i)
  have nb : (-uvec j : Fin d → ZMod k) ≠ 0 := neg_ne_zero.mpr (uvec_ne_zero j)
  have nc : (-uvec i - uvec j : Fin d → ZMod k) ≠ 0 :=
    vec_ne_of_apply i (by simp [uvec, hij])
  rw [card_eq_three]
  refine ⟨⟨_, na⟩, ⟨_, nb⟩, ⟨_, nc⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    exact vec_ne_of_apply i (by simp [uvec, hij]) (congrArg Subtype.val h)
  · intro h
    exact vec_ne_of_apply j (by simp [uvec, Ne.symm hij])
      (congrArg Subtype.val h)
  · intro h
    exact vec_ne_of_apply i (by simp [uvec, hij]) (congrArg Subtype.val h)
  · ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ne_eq, Subtype.ext_iff,
      shift_val]
    exact skipShift_comm_iff hij x.1

theorem defect_shift : defectCount (shift d k) = 3 * d.choose 2 := by
  rw [defectCount_eq_sum, ← sum_lt_eq_choose d, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [ite_eq_left h, ite_eq_left h, card_noncomm_shift (ne_of_lt h), mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

end Shift

end B0041
