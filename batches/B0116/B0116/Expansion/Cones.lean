module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace B0116

open Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def horizontalShear : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun ξ := (ξ.1 + ξ.2, ξ.2)
  invFun ξ := (ξ.1 - ξ.2, ξ.2)
  left_inv ξ := by simp
  right_inv ξ := by simp

def verticalShear : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun ξ := (ξ.1, ξ.2 + ξ.1)
  invFun ξ := (ξ.1, ξ.2 - ξ.1)
  left_inv ξ := by simp
  right_inv ξ := by simp

open Classical in
def weight (m : ZMod p × ZMod p → ℝ) (P : ZMod p × ZMod p → Prop) : ℝ :=
  ∑ ξ, if P ξ then m ξ else 0

def InSquare (ξ : ZMod p × ZMod p) : Prop :=
  -(p : ℤ) < 4 * ξ.1.valMinAbs ∧ 4 * ξ.1.valMinAbs < p ∧
    -(p : ℤ) < 4 * ξ.2.valMinAbs ∧ 4 * ξ.2.valMinAbs < p

theorem weight_le_of_maps (m : ZMod p × ZMod p → ℝ) (hm : ∀ ξ, 0 ≤ m ξ)
    (T : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p)) (ε : ℝ) (hT : ∑ ξ, |m (T ξ) - m ξ| ≤ ε)
    (P Q : ZMod p × ZMod p → Prop) (hPQ : ∀ ξ, P ξ → Q (T ξ)) :
    weight m P ≤ weight m Q + ε := by
  classical
  have h1 : weight m P - ∑ ξ, (if P ξ then m (T ξ) else 0) ≤ ∑ ξ, |m (T ξ) - m ξ| := by
    unfold weight
    rw [← sum_sub_distrib]
    refine sum_le_sum fun ξ _ => ?_
    split_ifs
    · rw [abs_sub_comm]
      exact le_abs_self _
    · rw [sub_self]
      exact abs_nonneg _
  have h2 : (∑ ξ, if P ξ then m (T ξ) else 0) ≤ weight m Q := by
    unfold weight
    rw [← Fintype.sum_equiv T (fun ξ => if Q (T ξ) then m (T ξ) else 0)
      (fun η => if Q η then m η else 0) fun _ => rfl]
    refine sum_le_sum fun ξ _ => ?_
    by_cases hP : P ξ
    · rw [ite_eq_left hP, ite_eq_left (hPQ ξ hP)]
    · rw [ite_eq_right hP]
      split_ifs
      · exact hm _
      · exact le_rfl
  linarith

theorem weight_le_of_maps_symm (m : ZMod p × ZMod p → ℝ) (hm : ∀ ξ, 0 ≤ m ξ)
    (T : (ZMod p × ZMod p) ≃ (ZMod p × ZMod p)) (ε : ℝ) (hT : ∑ ξ, |m (T ξ) - m ξ| ≤ ε)
    (P Q : ZMod p × ZMod p → Prop) (hPQ : ∀ ξ, P ξ → Q (T.symm ξ)) :
    weight m P ≤ weight m Q + ε := by
  classical
  have h0 : weight m P = ∑ ξ, if P (T ξ) then m (T ξ) else 0 := by
    unfold weight
    exact (Fintype.sum_equiv T (fun ξ => if P (T ξ) then m (T ξ) else 0)
      (fun η => if P η then m η else 0) fun _ => rfl).symm
  have h1 : (∑ ξ, if P (T ξ) then m (T ξ) else 0) - ∑ ξ, (if P (T ξ) then m ξ else 0) ≤
      ∑ ξ, |m (T ξ) - m ξ| := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun ξ _ => ?_
    split_ifs
    · exact le_abs_self _
    · rw [sub_self]
      exact abs_nonneg _
  have h2 : (∑ ξ, if P (T ξ) then m ξ else 0) ≤ weight m Q := by
    unfold weight
    refine sum_le_sum fun ξ _ => ?_
    by_cases hP : P (T ξ)
    · have hQ := hPQ _ hP
      rw [Equiv.symm_apply_apply] at hQ
      rw [ite_eq_left hP, ite_eq_left hQ]
    · rw [ite_eq_right hP]
      split_ifs
      · exact hm _
      · exact le_rfl
  linarith

theorem weight_add_le_add_two_mul (m : ZMod p × ZMod p → ℝ) (hm : ∀ ξ, 0 ≤ m ξ)
    (A B C D : ZMod p × ZMod p → Prop)
    (h : ∀ ξ, A ξ → B ξ → False) (hA : ∀ ξ, A ξ → C ξ ∨ D ξ) (hB : ∀ ξ, B ξ → C ξ ∨ D ξ) :
    weight m A + weight m B ≤ weight m C + 2 * weight m D := by
  classical
  unfold weight
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ξ _ => ?_
  have h0 := hm ξ
  by_cases a : A ξ <;> by_cases b : B ξ <;> by_cases c : C ξ <;> by_cases d : D ξ <;>
    simp only [a, b, c, d, ↓reduceIte] <;>
    first
    | linarith
    | exact absurd (h ξ a b) id
    | exact absurd (hA ξ a) (by tauto)
    | exact absurd (hB ξ b) (by tauto)

theorem weight_le_five (m : ZMod p × ZMod p → ℝ) (hm : ∀ ξ, 0 ≤ m ξ)
    (A B C D E F : ZMod p × ZMod p → Prop)
    (h : ∀ ξ, A ξ → B ξ ∨ C ξ ∨ D ξ ∨ E ξ ∨ F ξ) :
    weight m A ≤ weight m B + weight m C + weight m D + weight m E + weight m F := by
  classical
  unfold weight
  simp only [← sum_add_distrib]
  refine sum_le_sum fun ξ _ => ?_
  have h0 := hm ξ
  by_cases a : A ξ
  · rcases h ξ a with b | c | d | e | f
    · rw [ite_eq_left a, ite_eq_left b]
      split_ifs <;> linarith
    · rw [ite_eq_left a, ite_eq_left c]
      split_ifs <;> linarith
    · rw [ite_eq_left a, ite_eq_left d]
      split_ifs <;> linarith
    · rw [ite_eq_left a, ite_eq_left e]
      split_ifs <;> linarith
    · rw [ite_eq_left a, ite_eq_left f]
      split_ifs <;> linarith
  · rw [ite_eq_right a]
    split_ifs <;> linarith

omit [Fact p.Prime] in
theorem valMinAbs_ne_zero_of_ne_zero (ξ : ZMod p × ZMod p) (h : ξ ≠ 0) :
    ξ.1.valMinAbs ≠ 0 ∨ ξ.2.valMinAbs ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not, ZMod.valMinAbs_eq_zero] at hc
  exact h (Prod.ext hc.1 hc.2)



theorem valMinAbs_add_of_small (a b : ZMod p) (ha : -(p : ℤ) < 4 * a.valMinAbs)
    (ha' : 4 * a.valMinAbs < p) (hb : -(p : ℤ) < 4 * b.valMinAbs) (hb' : 4 * b.valMinAbs < p) :
    (a + b).valMinAbs = a.valMinAbs + b.valMinAbs := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨by simp, Set.mem_Ioc.2 ⟨?_, ?_⟩⟩
  · omega
  · omega

theorem valMinAbs_sub_of_small (a b : ZMod p) (ha : -(p : ℤ) < 4 * a.valMinAbs)
    (ha' : 4 * a.valMinAbs < p) (hb : -(p : ℤ) < 4 * b.valMinAbs) (hb' : 4 * b.valMinAbs < p) :
    (a - b).valMinAbs = a.valMinAbs - b.valMinAbs := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨by simp, Set.mem_Ioc.2 ⟨?_, ?_⟩⟩
  · omega
  · omega

theorem weight_ne_zero_le (m : ZMod p × ZMod p → ℝ) (hm : ∀ ξ, 0 ≤ m ξ) (ε₁ ε₂ : ℝ)
    (h₁ : ∑ ξ, |m (verticalShear ξ) - m ξ| ≤ ε₁)
    (h₂ : ∑ ξ, |m (horizontalShear ξ) - m ξ| ≤ ε₂) :
    weight m (fun ξ => ξ ≠ 0) ≤ 9 * weight m (fun ξ => ¬ InSquare ξ) + 5 * (ε₁ + ε₂) := by
  have qa : weight m (fun ξ : ZMod p × ZMod p => InSquare ξ ∧
      ((0 < ξ.1.valMinAbs ∧ 0 < ξ.2.valMinAbs) ∨ (ξ.1.valMinAbs < 0 ∧ ξ.2.valMinAbs < 0))) ≤
      weight m (fun ξ : ZMod p × ZMod p =>
        (0 < ξ.2.valMinAbs ∧ ξ.2.valMinAbs < ξ.1.valMinAbs) ∨
          (ξ.1.valMinAbs < ξ.2.valMinAbs ∧ ξ.2.valMinAbs < 0)) + ε₂ := by
    refine weight_le_of_maps m hm horizontalShear ε₂ h₂ _ _ fun ξ ⟨hs, hq⟩ => ?_
    obtain ⟨s1, s2, s3, s4⟩ := hs
    show (0 < ξ.2.valMinAbs ∧ ξ.2.valMinAbs < (ξ.1 + ξ.2).valMinAbs) ∨
      ((ξ.1 + ξ.2).valMinAbs < ξ.2.valMinAbs ∧ ξ.2.valMinAbs < 0)
    rw [valMinAbs_add_of_small _ _ s1 s2 s3 s4]
    omega
  have qb : weight m (fun ξ : ZMod p × ZMod p => InSquare ξ ∧
      ((0 < ξ.1.valMinAbs ∧ 0 < ξ.2.valMinAbs) ∨ (ξ.1.valMinAbs < 0 ∧ ξ.2.valMinAbs < 0))) ≤
      weight m (fun ξ : ZMod p × ZMod p =>
        (0 < ξ.1.valMinAbs ∧ ξ.1.valMinAbs < ξ.2.valMinAbs) ∨
          (ξ.2.valMinAbs < ξ.1.valMinAbs ∧ ξ.1.valMinAbs < 0)) + ε₁ := by
    refine weight_le_of_maps m hm verticalShear ε₁ h₁ _ _ fun ξ ⟨hs, hq⟩ => ?_
    obtain ⟨s1, s2, s3, s4⟩ := hs
    show (0 < ξ.1.valMinAbs ∧ ξ.1.valMinAbs < (ξ.2 + ξ.1).valMinAbs) ∨
      ((ξ.2 + ξ.1).valMinAbs < ξ.1.valMinAbs ∧ ξ.1.valMinAbs < 0)
    rw [valMinAbs_add_of_small _ _ s3 s4 s1 s2]
    omega
  have qc : weight m (fun ξ : ZMod p × ZMod p => InSquare ξ ∧
      ((0 < ξ.1.valMinAbs ∧ ξ.2.valMinAbs < 0) ∨ (ξ.1.valMinAbs < 0 ∧ 0 < ξ.2.valMinAbs))) ≤
      weight m (fun ξ : ZMod p × ZMod p =>
        (0 < ξ.1.valMinAbs ∧ ξ.2.valMinAbs < 0 ∧ -ξ.2.valMinAbs < ξ.1.valMinAbs) ∨
          (ξ.1.valMinAbs < 0 ∧ 0 < ξ.2.valMinAbs ∧ ξ.2.valMinAbs < -ξ.1.valMinAbs)) + ε₂ := by
    refine weight_le_of_maps_symm m hm horizontalShear ε₂ h₂ _ _ fun ξ ⟨hs, hq⟩ => ?_
    obtain ⟨s1, s2, s3, s4⟩ := hs
    show (0 < (ξ.1 - ξ.2).valMinAbs ∧ ξ.2.valMinAbs < 0 ∧
        -ξ.2.valMinAbs < (ξ.1 - ξ.2).valMinAbs) ∨
      ((ξ.1 - ξ.2).valMinAbs < 0 ∧ 0 < ξ.2.valMinAbs ∧
        ξ.2.valMinAbs < -(ξ.1 - ξ.2).valMinAbs)
    rw [valMinAbs_sub_of_small _ _ s1 s2 s3 s4]
    omega
  have qd : weight m (fun ξ : ZMod p × ZMod p => InSquare ξ ∧
      ((0 < ξ.1.valMinAbs ∧ ξ.2.valMinAbs < 0) ∨ (ξ.1.valMinAbs < 0 ∧ 0 < ξ.2.valMinAbs))) ≤
      weight m (fun ξ : ZMod p × ZMod p =>
        (0 < ξ.1.valMinAbs ∧ ξ.2.valMinAbs < 0 ∧ ξ.1.valMinAbs < -ξ.2.valMinAbs) ∨
          (ξ.1.valMinAbs < 0 ∧ 0 < ξ.2.valMinAbs ∧ -ξ.1.valMinAbs < ξ.2.valMinAbs)) + ε₁ := by
    refine weight_le_of_maps_symm m hm verticalShear ε₁ h₁ _ _ fun ξ ⟨hs, hq⟩ => ?_
    obtain ⟨s1, s2, s3, s4⟩ := hs
    show (0 < ξ.1.valMinAbs ∧ (ξ.2 - ξ.1).valMinAbs < 0 ∧
        ξ.1.valMinAbs < -(ξ.2 - ξ.1).valMinAbs) ∨
      (ξ.1.valMinAbs < 0 ∧ 0 < (ξ.2 - ξ.1).valMinAbs ∧
        -ξ.1.valMinAbs < (ξ.2 - ξ.1).valMinAbs)
    rw [valMinAbs_sub_of_small _ _ s3 s4 s1 s2]
    omega
  have qe : weight m (fun ξ : ZMod p × ZMod p =>
      InSquare ξ ∧ ξ.2.valMinAbs = 0 ∧ ξ.1.valMinAbs ≠ 0) ≤
      weight m (fun ξ : ZMod p × ZMod p => InSquare ξ ∧
        ((0 < ξ.1.valMinAbs ∧ 0 < ξ.2.valMinAbs) ∨
          (ξ.1.valMinAbs < 0 ∧ ξ.2.valMinAbs < 0))) + ε₁ := by
    refine weight_le_of_maps m hm verticalShear ε₁ h₁ _ _ fun ξ ⟨hs, hq⟩ => ?_
    obtain ⟨s1, s2, s3, s4⟩ := hs
    show (-(p : ℤ) < 4 * ξ.1.valMinAbs ∧ 4 * ξ.1.valMinAbs < p ∧
        -(p : ℤ) < 4 * (ξ.2 + ξ.1).valMinAbs ∧ 4 * (ξ.2 + ξ.1).valMinAbs < p) ∧
      ((0 < ξ.1.valMinAbs ∧ 0 < (ξ.2 + ξ.1).valMinAbs) ∨
        (ξ.1.valMinAbs < 0 ∧ (ξ.2 + ξ.1).valMinAbs < 0))
    rw [valMinAbs_add_of_small _ _ s3 s4 s1 s2]
    omega
  have qf : weight m (fun ξ : ZMod p × ZMod p =>
      InSquare ξ ∧ ξ.1.valMinAbs = 0 ∧ ξ.2.valMinAbs ≠ 0) ≤
      weight m (fun ξ : ZMod p × ZMod p => InSquare ξ ∧
        ((0 < ξ.1.valMinAbs ∧ 0 < ξ.2.valMinAbs) ∨
          (ξ.1.valMinAbs < 0 ∧ ξ.2.valMinAbs < 0))) + ε₂ := by
    refine weight_le_of_maps m hm horizontalShear ε₂ h₂ _ _ fun ξ ⟨hs, hq⟩ => ?_
    obtain ⟨s1, s2, s3, s4⟩ := hs
    show (-(p : ℤ) < 4 * (ξ.1 + ξ.2).valMinAbs ∧ 4 * (ξ.1 + ξ.2).valMinAbs < p ∧
        -(p : ℤ) < 4 * ξ.2.valMinAbs ∧ 4 * ξ.2.valMinAbs < p) ∧
      ((0 < (ξ.1 + ξ.2).valMinAbs ∧ 0 < ξ.2.valMinAbs) ∨
        ((ξ.1 + ξ.2).valMinAbs < 0 ∧ ξ.2.valMinAbs < 0))
    rw [valMinAbs_add_of_small _ _ s1 s2 s3 s4]
    omega
  have pp := weight_add_le_add_two_mul m hm
    (fun ξ : ZMod p × ZMod p => (0 < ξ.2.valMinAbs ∧ ξ.2.valMinAbs < ξ.1.valMinAbs) ∨
      (ξ.1.valMinAbs < ξ.2.valMinAbs ∧ ξ.2.valMinAbs < 0))
    (fun ξ : ZMod p × ZMod p => (0 < ξ.1.valMinAbs ∧ ξ.1.valMinAbs < ξ.2.valMinAbs) ∨
      (ξ.2.valMinAbs < ξ.1.valMinAbs ∧ ξ.1.valMinAbs < 0))
    (fun ξ : ZMod p × ZMod p => InSquare ξ ∧
      ((0 < ξ.1.valMinAbs ∧ 0 < ξ.2.valMinAbs) ∨ (ξ.1.valMinAbs < 0 ∧ ξ.2.valMinAbs < 0)))
    (fun ξ => ¬ InSquare ξ) (fun ξ a b => by
      omega)
    (fun ξ a => by
      by_cases hs : InSquare ξ
      · exact Or.inl ⟨hs, by omega⟩
      · exact Or.inr hs)
    (fun ξ b => by
      by_cases hs : InSquare ξ
      · exact Or.inl ⟨hs, by omega⟩
      · exact Or.inr hs)
  have pm := weight_add_le_add_two_mul m hm
    (fun ξ : ZMod p × ZMod p =>
      (0 < ξ.1.valMinAbs ∧ ξ.2.valMinAbs < 0 ∧ -ξ.2.valMinAbs < ξ.1.valMinAbs) ∨
        (ξ.1.valMinAbs < 0 ∧ 0 < ξ.2.valMinAbs ∧ ξ.2.valMinAbs < -ξ.1.valMinAbs))
    (fun ξ : ZMod p × ZMod p =>
      (0 < ξ.1.valMinAbs ∧ ξ.2.valMinAbs < 0 ∧ ξ.1.valMinAbs < -ξ.2.valMinAbs) ∨
        (ξ.1.valMinAbs < 0 ∧ 0 < ξ.2.valMinAbs ∧ -ξ.1.valMinAbs < ξ.2.valMinAbs))
    (fun ξ : ZMod p × ZMod p => InSquare ξ ∧
      ((0 < ξ.1.valMinAbs ∧ ξ.2.valMinAbs < 0) ∨ (ξ.1.valMinAbs < 0 ∧ 0 < ξ.2.valMinAbs)))
    (fun ξ => ¬ InSquare ξ) (fun ξ a b => by
      omega)
    (fun ξ a => by
      by_cases hs : InSquare ξ
      · exact Or.inl ⟨hs, by omega⟩
      · exact Or.inr hs)
    (fun ξ b => by
      by_cases hs : InSquare ξ
      · exact Or.inl ⟨hs, by omega⟩
      · exact Or.inr hs)
  have pt := weight_le_five m hm (fun ξ => ξ ≠ 0)
    (fun ξ : ZMod p × ZMod p => InSquare ξ ∧
      ((0 < ξ.1.valMinAbs ∧ 0 < ξ.2.valMinAbs) ∨ (ξ.1.valMinAbs < 0 ∧ ξ.2.valMinAbs < 0)))
    (fun ξ : ZMod p × ZMod p => InSquare ξ ∧
      ((0 < ξ.1.valMinAbs ∧ ξ.2.valMinAbs < 0) ∨ (ξ.1.valMinAbs < 0 ∧ 0 < ξ.2.valMinAbs)))
    (fun ξ : ZMod p × ZMod p => InSquare ξ ∧ ξ.2.valMinAbs = 0 ∧ ξ.1.valMinAbs ≠ 0)
    (fun ξ : ZMod p × ZMod p => InSquare ξ ∧ ξ.1.valMinAbs = 0 ∧ ξ.2.valMinAbs ≠ 0)
    (fun ξ => ¬ InSquare ξ) (fun ξ h => by
      have h' := valMinAbs_ne_zero_of_ne_zero ξ h
      by_cases hs : InSquare ξ
      · rcases lt_trichotomy ξ.1.valMinAbs 0 with h1 | h1 | h1 <;>
          rcases lt_trichotomy ξ.2.valMinAbs 0 with h2 | h2 | h2
        all_goals first
          | exact Or.inl ⟨hs, by omega⟩
          | exact Or.inr (Or.inl ⟨hs, by omega⟩)
          | exact Or.inr (Or.inr (Or.inl ⟨hs, by omega⟩))
          | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hs))))
  linarith

end

end B0116
