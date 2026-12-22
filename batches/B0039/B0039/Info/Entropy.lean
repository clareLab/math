module

public import B0039.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0039

open Real

noncomputable section

def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ := ∑ a, negMulLog (p a) / log 2

theorem log_two_pos' : 0 < log 2 := Real.log_pos one_lt_two

theorem negMulLog_le_of_pos {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    negMulLog p ≤ p * -log q + (q - p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [negMulLog_zero, zero_mul, sub_zero, zero_add]
    exact hq.le
  · have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at h
    have e : p * (q / p - 1) = q - p := by field_simp [hp.ne']
    have h2 := mul_le_mul_of_nonneg_left h hp.le
    rw [e] at h2
    rw [negMulLog]
    nlinarith

theorem log_two_rpow_neg (ℓ : ℝ) : log ((2 : ℝ) ^ (-ℓ)) = -ℓ * log 2 :=
  Real.log_rpow two_pos (-ℓ)

theorem entropy_le_of_kraft {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsLaw p) (ℓ : α → ℝ)
    (hK : ∑ a, (2 : ℝ) ^ (-ℓ a) ≤ 1) : entropy p ≤ ∑ a, p a * ℓ a := by
  have h1 : ∀ a, negMulLog (p a) ≤ p a * (ℓ a * log 2) + ((2 : ℝ) ^ (-ℓ a) - p a) := by
    intro a
    have h := negMulLog_le_of_pos (hp.1 a) (Real.rpow_pos_of_pos two_pos (-ℓ a))
    rw [log_two_rpow_neg] at h
    linarith
  have h2 : ∑ a, negMulLog (p a) ≤ log 2 * ∑ a, p a * ℓ a := by
    have h3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h1 a
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2] at h3
    have e : ∑ a, p a * (ℓ a * log 2) = log 2 * ∑ a, p a * ℓ a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    linarith
  rw [entropy, ← Finset.sum_div, div_le_iff₀ log_two_pos']
  linarith

theorem entropy_eq_of_gibbs {α : Type*} [Fintype α] (ℓ : α → ℝ) (Z : ℝ)
    (hZ : Z = ∑ a, (2 : ℝ) ^ (-ℓ a)) (hZpos : 0 < Z) :
    entropy (fun a => (2 : ℝ) ^ (-ℓ a) / Z) =
      ∑ a, (2 : ℝ) ^ (-ℓ a) / Z * ℓ a + Real.logb 2 Z := by
  have hsum : ∑ a, (2 : ℝ) ^ (-ℓ a) / Z = 1 := by
    rw [← Finset.sum_div, ← hZ, div_self hZpos.ne']
  have h1 : ∀ a, negMulLog ((2 : ℝ) ^ (-ℓ a) / Z) / log 2 =
      (2 : ℝ) ^ (-ℓ a) / Z * ℓ a + (2 : ℝ) ^ (-ℓ a) / Z * Real.logb 2 Z := by
    intro a
    have hq : 0 < (2 : ℝ) ^ (-ℓ a) := Real.rpow_pos_of_pos two_pos _
    have hl := log_two_pos'.ne'
    have hZ' := hZpos.ne'
    rw [negMulLog, Real.log_div hq.ne' hZpos.ne', log_two_rpow_neg, Real.logb]
    field_simp
    ring
  simp only [entropy]
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, ← Finset.sum_mul, hsum,
    one_mul]

theorem entropy_le_logb_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ} (hp : IsLaw p) :
    entropy p ≤ Real.logb 2 (Fintype.card α) := by
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have h := entropy_le_of_kraft hp (fun _ => Real.logb 2 (Fintype.card α)) (by
    have e : (2 : ℝ) ^ (-Real.logb 2 (Fintype.card α)) = 1 / Fintype.card α := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) hc, one_div]
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_one_div_cancel hc.ne'])
  simp only [← Finset.sum_mul, hp.2, one_mul] at h
  exact h

def marg {V W : Type*} [Fintype W] (μ : V × W → ℝ) (x : V) : ℝ := ∑ y, μ (x, y)

def condLaw {V W : Type*} [Fintype W] (μ : V × W → ℝ) (x : V) (y : W) : ℝ := μ (x, y) / marg μ x

theorem condEntropy_eq {V : Type*} [Fintype V] (μ : V × V → ℝ) :
    condEntropy μ = ∑ x, marg μ x * entropy (condLaw μ x) := by
  unfold condEntropy entropy
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : marg μ x = 0
  · have h' : (∑ y', μ (x, y')) = 0 := h
    rw [h, zero_mul]
    exact Finset.sum_eq_zero fun y _ => ite_eq_left h'
  · have h' : (∑ y', μ (x, y')) ≠ 0 := h
    simp only [ite_eq_right h']
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by unfold condLaw marg; ring

theorem isLaw_condLaw {V W : Type*} [Fintype W] {μ : V × W → ℝ} (hμ : ∀ p, 0 ≤ μ p) (x : V)
    (hx : marg μ x ≠ 0) : IsLaw (condLaw μ x) := by
  refine ⟨fun y => div_nonneg (hμ _) (Finset.sum_nonneg fun _ _ => hμ _), ?_⟩
  unfold condLaw
  rw [← Finset.sum_div]
  exact div_self hx

theorem marg_nonneg {V W : Type*} [Fintype W] {μ : V × W → ℝ} (hμ : ∀ p, 0 ≤ μ p) (x : V) :
    0 ≤ marg μ x :=
  Finset.sum_nonneg fun _ _ => hμ _

theorem sum_marg {V W : Type*} [Fintype V] [Fintype W] (μ : V × W → ℝ) :
    ∑ x, marg μ x = ∑ p, μ p := by
  unfold marg
  rw [Fintype.sum_prod_type]

theorem entropy_nonneg_of_law {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsLaw p) :
    0 ≤ entropy p := by
  have hl := log_two_pos'
  refine Finset.sum_nonneg fun z _ => div_nonneg (Real.negMulLog_nonneg (hp.1 z) ?_) hl.le
  have := Finset.single_le_sum (fun z' (_ : z' ∈ Finset.univ) => hp.1 z') (Finset.mem_univ z)
  rw [hp.2] at this
  exact this

end

end B0039
