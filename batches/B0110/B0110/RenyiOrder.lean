module

public import B0110.Typical
import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder ENNReal

noncomputable section

section PowerSums

variable {T : Type} [Fintype T]

theorem mul_rpow_sub_one {x γ : ℝ} (hx : 0 ≤ x) (hγ : γ ≠ 0) : x * x ^ (γ - 1) = x ^ γ := by
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, Real.zero_rpow hγ]
  · calc x * x ^ (γ - 1) = x ^ (1 : ℝ) * x ^ (γ - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (γ - 1)) := (Real.rpow_add hpos 1 (γ - 1)).symm
      _ = x ^ γ := by congr 1; ring

theorem sum_rpow_le_pow_of_interp {p : T → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    {γ γ' : ℝ} (hγ0 : γ ≠ 0) (hγ'0 : γ' ≠ 0) (hγ1 : γ ≠ 1) (hθ0 : 0 < (γ' - 1) / (γ - 1))
    (hθ1 : (γ' - 1) / (γ - 1) ≤ 1) :
    ∑ j, p j ^ γ' ≤ (∑ j, p j ^ γ) ^ ((γ' - 1) / (γ - 1)) := by
  have hγ'1 : γ' - 1 ≠ 0 := by
    intro h
    rw [h, zero_div] at hθ0
    exact lt_irrefl _ hθ0
  have hγ1' : γ - 1 ≠ 0 := sub_ne_zero.2 hγ1
  have hP : 1 ≤ ((γ' - 1) / (γ - 1))⁻¹ := (one_le_inv₀ hθ0).2 hθ1
  have h := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hP p (fun j => p j ^ (γ' - 1))
    hp0 (fun j => Real.rpow_nonneg (hp0 j) _)
  rw [hp1, Real.one_rpow, one_mul, inv_inv] at h
  have e2 : ∀ j, p j * (p j ^ (γ' - 1)) ^ ((γ' - 1) / (γ - 1))⁻¹ = p j ^ γ := fun j => by
    rw [← Real.rpow_mul (hp0 j)]
    have : (γ' - 1) * ((γ' - 1) / (γ - 1))⁻¹ = γ - 1 := by
      field_simp
    rw [this, mul_rpow_sub_one (hp0 j) hγ0]
  simp only [mul_rpow_sub_one (hp0 _) hγ'0, e2] at h
  exact h

theorem sum_rpow_le_of_le {p : T → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) {m γ' : ℝ}
    (hm : ∀ j, p j ≤ m) (hγ' : 1 ≤ γ') : ∑ j, p j ^ γ' ≤ m ^ (γ' - 1) := by
  calc ∑ j, p j ^ γ' = ∑ j, p j * p j ^ (γ' - 1) :=
        Finset.sum_congr rfl fun j _ => (mul_rpow_sub_one (hp0 j) (by linarith)).symm
    _ ≤ ∑ j, p j * m ^ (γ' - 1) := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hp0 j) (hm j) (by linarith)) (hp0 j)
    _ = m ^ (γ' - 1) := by rw [← Finset.sum_mul, hp1, one_mul]

theorem sum_rpow_le_card_support {p : T → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    {γ' : ℝ} (h0 : 0 < γ') (h1 : γ' ≤ 1) :
    ∑ j, p j ^ γ' ≤ ((Finset.univ.filter fun j => p j ≠ 0).card : ℝ) ^ (1 - γ') := by
  have hP : 1 ≤ γ'⁻¹ := (one_le_inv₀ h0).2 h1
  set w : T → ℝ := fun j => if p j ≠ 0 then 1 else 0 with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => by simp only [hw]; split_ifs <;> norm_num
  have h := Real.inner_le_weight_mul_Lp_of_nonneg Finset.univ hP w (fun j => p j ^ γ')
    hw0 (fun j => Real.rpow_nonneg (hp0 j) _)
  rw [inv_inv] at h
  have e1 : ∀ j, w j * p j ^ γ' = p j ^ γ' := fun j => by
    simp only [hw]
    split_ifs with hj
    · rw [one_mul]
    · rw [not_not.1 hj, Real.zero_rpow h0.ne', mul_zero]
  have e2 : ∀ j, w j * (p j ^ γ') ^ γ'⁻¹ = p j := fun j => by
    rw [← Real.rpow_mul (hp0 j), mul_inv_cancel₀ h0.ne', Real.rpow_one]
    simp only [hw]
    split_ifs with hj
    · rw [one_mul]
    · rw [not_not.1 hj, zero_mul]
  have e3 : ∑ j, w j = ((Finset.univ.filter fun j => p j ≠ 0).card : ℝ) := by
    simp only [hw]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [e1, e2, hp1, Real.one_rpow, mul_one] at h
  rw [← e3]
  exact h

end PowerSums

section PowerSumBounds

variable {T : Type} [Fintype T] [DecidableEq T]

theorem exists_eigenvalue_pos {A : Matrix T T ℂ} (hA : A.PosSemidef) (hA1 : A.trace = 1) :
    ∃ j, 0 < eigenvalues A j := by
  obtain ⟨j, hj⟩ := exists_eigenvalue_ne_zero hA.isHermitian hA1
  exact ⟨j, lt_of_le_of_ne (eigenvalues_nonneg_of_posSemidef hA j) (Ne.symm hj)⟩

theorem sum_rpow_le_of_renyi_ge {A : Matrix T T ℂ} (hA : A.PosSemidef) (hA1 : A.trace = 1)
    {α : ℝ≥0∞} (hα : 1 < α) {c γ' : ℝ} (hc : c ≤ renyiEntropy α A) (hγ'1 : 1 < γ')
    (hγ'α : α ≠ ⊤ → γ' ≤ α.toReal) :
    ∑ j, eigenvalues A j ^ γ' ≤ Real.exp (-((γ' - 1) * c)) := by
  have hp0 := eigenvalues_nonneg_of_posSemidef hA
  have hp1 := sum_eigenvalues_eq_one hA.isHermitian hA1
  obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_pos hA hA1
  have hα0 : α ≠ 0 := (lt_trans zero_lt_one hα).ne'
  by_cases htop : α = ⊤
  · rw [renyiEntropy, ite_eq_left htop] at hc
    have hbdd : BddAbove (Set.range (eigenvalues A)) := Set.finite_range _ |>.bddAbove
    have hm0 : 0 < ⨆ j, eigenvalues A j := lt_of_lt_of_le hj₀ (le_ciSup hbdd j₀)
    have hm : ⨆ j, eigenvalues A j ≤ Real.exp (-c) := by
      rw [← Real.log_le_iff_le_exp hm0]
      linarith
    calc ∑ j, eigenvalues A j ^ γ' ≤ Real.exp (-c) ^ (γ' - 1) :=
          sum_rpow_le_of_le hp0 hp1 (fun j => (le_ciSup hbdd j).trans hm) hγ'1.le
      _ = Real.exp (-((γ' - 1) * c)) := by
          rw [← Real.exp_mul]
          congr 1
          ring
  · rw [renyiEntropy, ite_eq_right htop, ite_eq_right hα0] at hc
    have ha : 1 < α.toReal := by
      have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 hα
      rwa [ENNReal.toReal_one] at h
    have hsum0 : 0 < ∑ j, eigenvalues A j ^ α.toReal :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hj₀ _)
        (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hp0 j) _) (Finset.mem_univ j₀))
    have hlog : Real.log (∑ j, eigenvalues A j ^ α.toReal) ≤ (1 - α.toReal) * c := by
      have h1 : 1 - α.toReal < 0 := by linarith
      rw [le_div_iff_of_neg h1] at hc
      linarith
    have hS : ∑ j, eigenvalues A j ^ α.toReal ≤ Real.exp ((1 - α.toReal) * c) :=
      (Real.log_le_iff_le_exp hsum0).1 hlog
    have hθ0 : 0 < (γ' - 1) / (α.toReal - 1) := div_pos (by linarith) (by linarith)
    have hθ1 : (γ' - 1) / (α.toReal - 1) ≤ 1 :=
      (div_le_one (by linarith)).2 (by linarith [hγ'α htop])
    calc ∑ j, eigenvalues A j ^ γ'
        ≤ (∑ j, eigenvalues A j ^ α.toReal) ^ ((γ' - 1) / (α.toReal - 1)) :=
          sum_rpow_le_pow_of_interp hp0 hp1 (by linarith) (by linarith) ha.ne' hθ0 hθ1
      _ ≤ Real.exp ((1 - α.toReal) * c) ^ ((γ' - 1) / (α.toReal - 1)) :=
          Real.rpow_le_rpow hsum0.le hS hθ0.le
      _ = Real.exp (-((γ' - 1) * c)) := by
          rw [← Real.exp_mul]
          congr 1
          field_simp
          ring

theorem sum_rpow_le_of_renyi_le {A : Matrix T T ℂ} (hA : A.PosSemidef) (hA1 : A.trace = 1)
    {α : ℝ≥0∞} (hα : α < 1) {c γ' : ℝ} (hc : renyiEntropy α A ≤ c) (hγ'1 : γ' < 1)
    (hγ'0 : 0 < γ') (hγ'α : α.toReal ≤ γ') :
    ∑ j, eigenvalues A j ^ γ' ≤ Real.exp ((1 - γ') * c) := by
  have hp0 := eigenvalues_nonneg_of_posSemidef hA
  have hp1 := sum_eigenvalues_eq_one hA.isHermitian hA1
  obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_pos hA hA1
  have htop : α ≠ ⊤ := ne_top_of_lt hα
  have ha1 : α.toReal < 1 := by
    have h := (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).2 hα
    rwa [ENNReal.toReal_one] at h
  by_cases h0 : α = 0
  · rw [renyiEntropy, ite_eq_right htop, ite_eq_left h0] at hc
    have hcard0 : (0 : ℝ) < (Finset.univ.filter fun j => eigenvalues A j ≠ 0).card := by
      exact_mod_cast Finset.card_pos.2 ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀.ne'⟩⟩
    have hcard : ((Finset.univ.filter fun j => eigenvalues A j ≠ 0).card : ℝ) ≤ Real.exp c :=
      (Real.log_le_iff_le_exp hcard0).1 hc
    calc ∑ j, eigenvalues A j ^ γ'
        ≤ ((Finset.univ.filter fun j => eigenvalues A j ≠ 0).card : ℝ) ^ (1 - γ') :=
          sum_rpow_le_card_support hp0 hp1 hγ'0 hγ'1.le
      _ ≤ Real.exp c ^ (1 - γ') := Real.rpow_le_rpow hcard0.le hcard (by linarith)
      _ = Real.exp ((1 - γ') * c) := by
          rw [← Real.exp_mul]
          congr 1
          ring
  · rw [renyiEntropy, ite_eq_right htop, ite_eq_right h0] at hc
    have ha0 : 0 < α.toReal := ENNReal.toReal_pos h0 htop
    have hsum0 : 0 < ∑ j, eigenvalues A j ^ α.toReal :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hj₀ _)
        (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hp0 j) _) (Finset.mem_univ j₀))
    have hlog : Real.log (∑ j, eigenvalues A j ^ α.toReal) ≤ (1 - α.toReal) * c := by
      have h1 : 0 < 1 - α.toReal := by linarith
      rw [div_le_iff₀ h1] at hc
      linarith
    have hS : ∑ j, eigenvalues A j ^ α.toReal ≤ Real.exp ((1 - α.toReal) * c) :=
      (Real.log_le_iff_le_exp hsum0).1 hlog
    have hθ0 : 0 < (γ' - 1) / (α.toReal - 1) := div_pos_of_neg_of_neg (by linarith) (by linarith)
    have hθ1 : (γ' - 1) / (α.toReal - 1) ≤ 1 :=
      (div_le_one_of_neg (by linarith)).2 (by linarith)
    calc ∑ j, eigenvalues A j ^ γ'
        ≤ (∑ j, eigenvalues A j ^ α.toReal) ^ ((γ' - 1) / (α.toReal - 1)) :=
          sum_rpow_le_pow_of_interp hp0 hp1 ha0.ne' hγ'0.ne' ha1.ne hθ0 hθ1
      _ ≤ Real.exp ((1 - α.toReal) * c) ^ ((γ' - 1) / (α.toReal - 1)) :=
          Real.rpow_le_rpow hsum0.le hS hθ0.le
      _ = Real.exp ((1 - γ') * c) := by
          have hne : α.toReal - 1 ≠ 0 := (by linarith : α.toReal - 1 < 0).ne
          rw [← Real.exp_mul]
          congr 1
          field_simp
          ring

end PowerSumBounds

end

end B0110
