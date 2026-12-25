module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace B0121

open Finset
open scoped RealInnerProductSpace

variable {k : ℕ}

def subsetIndicator (A : Finset (Fin k)) (i : Fin k) : ℝ := if i ∈ A then 1 else 0

def pairCount (m : ℕ) (i j : Fin k) : ℝ :=
  ∑ A ∈ powersetCard m univ, subsetIndicator A i * subsetIndicator A j

theorem subsetIndicator_mul_self (A : Finset (Fin k)) (i : Fin k) :
    subsetIndicator A i * subsetIndicator A i = subsetIndicator A i := by
  unfold subsetIndicator
  split_ifs <;> norm_num

theorem sum_subsetIndicator (A : Finset (Fin k)) : ∑ i, subsetIndicator A i = A.card := by
  simp only [subsetIndicator]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem sum_subsetIndicator_smul {F : Type*} [AddCommGroup F] [Module ℝ F] (A : Finset (Fin k))
    (v : Fin k → F) : ∑ i, subsetIndicator A i • v i = ∑ i ∈ A, v i := by
  simp only [subsetIndicator, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem pairCount_perm (m : ℕ) (π : Equiv.Perm (Fin k)) (i j : Fin k) :
    pairCount m (π i) (π j) = pairCount m i j := by
  unfold pairCount
  symm
  refine Finset.sum_equiv π.finsetCongr (fun A ↦ ?_) (fun A _ ↦ ?_)
  · simp [mem_powersetCard, Equiv.finsetCongr_apply, card_map]
  · simp [subsetIndicator, Equiv.finsetCongr_apply]

theorem exists_perm_pair {i j i' j' : Fin k} (h : i ≠ j) (h' : i' ≠ j') :
    ∃ π : Equiv.Perm (Fin k), π i = i' ∧ π j = j' := by
  refine ⟨(Equiv.swap i i').trans (Equiv.swap (Equiv.swap i i' j) j'), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne (fun hc ↦ h ?_) h'
    exact (Equiv.swap i i').injective ((Equiv.swap_apply_left i i').trans hc)
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

theorem pairCount_eq_of_ne (m : ℕ) (hk : 2 ≤ k) {i j : Fin k} (h : i ≠ j) :
    pairCount m i j = pairCount m (⟨0, by omega⟩ : Fin k) (⟨1, by omega⟩ : Fin k) := by
  obtain ⟨π, h1, h2⟩ := exists_perm_pair h
    (show (⟨0, by omega⟩ : Fin k) ≠ (⟨1, by omega⟩ : Fin k) by simp [Fin.ext_iff])
  rw [← pairCount_perm m π, h1, h2]

theorem pairCount_self (m : ℕ) (hk : 0 < k) (i : Fin k) :
    pairCount m i i = pairCount m ⟨0, hk⟩ ⟨0, hk⟩ := by
  rw [← pairCount_perm m (Equiv.swap i ⟨0, hk⟩), Equiv.swap_apply_left]

theorem sum_pairCount_self (m : ℕ) :
    ∑ i : Fin k, pairCount m i i = ((powersetCard m (univ : Finset (Fin k))).card : ℝ) * m := by
  simp only [pairCount, subsetIndicator_mul_self]
  rw [Finset.sum_comm]
  have h : ∀ A ∈ powersetCard m (univ : Finset (Fin k)), ∑ i, subsetIndicator A i = m := by
    intro A hA
    rw [sum_subsetIndicator, (mem_powersetCard.1 hA).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

theorem sum_sum_pairCount (m : ℕ) :
    ∑ i : Fin k, ∑ j, pairCount m i j =
      ((powersetCard m (univ : Finset (Fin k))).card : ℝ) * m ^ 2 := by
  simp only [pairCount]
  have e : ∀ i : Fin k, ∑ j, ∑ A ∈ powersetCard m univ, subsetIndicator A i * subsetIndicator A j =
      ∑ A ∈ powersetCard m univ, ∑ j, subsetIndicator A i * subsetIndicator A j :=
    fun i ↦ Finset.sum_comm
  simp_rw [e]
  rw [Finset.sum_comm]
  have h : ∀ A ∈ powersetCard m (univ : Finset (Fin k)),
      ∑ i, ∑ j, subsetIndicator A i * subsetIndicator A j = (m : ℝ) ^ 2 := by
    intro A hA
    rw [← Finset.sum_mul_sum, sum_subsetIndicator, (mem_powersetCard.1 hA).2, sq]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem sum_norm_sq_subset (m : ℕ) (v : Fin k → F) :
    ∑ A ∈ powersetCard m univ, ‖∑ i ∈ A, v i‖ ^ 2 =
      ∑ i, ∑ j, pairCount m i j * ⟪v i, v j⟫ := by
  rw [Finset.sum_congr rfl fun A _ ↦
    congrArg (fun t ↦ ‖t‖ ^ 2) (sum_subsetIndicator_smul A v).symm]
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pairCount, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A _ ↦ by ring

theorem sum_inner_subset (m : ℕ) (v : Fin k → F) (V : F) :
    ∑ A ∈ powersetCard m univ, ⟪∑ i ∈ A, v i, V⟫ = ∑ i, pairCount m i i * ⟪v i, V⟫ := by
  rw [Finset.sum_congr rfl fun A _ ↦
    congrArg (fun t ↦ ⟪t, V⟫) (sum_subsetIndicator_smul A v).symm]
  simp_rw [sum_inner, real_inner_smul_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pairCount, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A _ ↦ by rw [subsetIndicator_mul_self]

theorem four_mul_le_sq (k : ℕ) :
    4 * (((k + 1) / 2 : ℕ) : ℝ) * ((k : ℝ) - ((k + 1) / 2 : ℕ)) ≤ (k : ℝ) ^ 2 ∧
      (k : ℝ) * ((k : ℝ) - 1) ≤ 4 * (((k + 1) / 2 : ℕ) : ℝ) * ((k : ℝ) - ((k + 1) / 2 : ℕ)) := by
  obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' k
  · have hm : (k + 1) / 2 = a := by omega
    rw [hm, ha]
    push_cast
    constructor <;> nlinarith
  · have hm : (k + 1) / 2 = a + 1 := by omega
    rw [hm, ha]
    push_cast
    constructor <;> nlinarith

theorem sum_norm_sq_le (hk : 2 ≤ k) (v : Fin k → F) :
    ∑ A ∈ powersetCard ((k + 1) / 2) univ, ‖(2 : ℝ) • (∑ i ∈ A, v i) - ∑ i, v i‖ ^ 2 ≤
      ((powersetCard ((k + 1) / 2) (univ : Finset (Fin k))).card : ℝ) * ((k : ℝ) / (k - 1)) *
        ∑ i, ‖v i‖ ^ 2 := by
  have hKpos : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set m := (k + 1) / 2
  set N := ((powersetCard m (univ : Finset (Fin k))).card : ℝ)
  set K := (k : ℝ)
  set f := pairCount m (⟨0, by omega⟩ : Fin k) ⟨0, by omega⟩
  set h := pairCount m (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩
  set V := ∑ i, v i with hVdef
  set S := ∑ i, ‖v i‖ ^ 2 with hSdef
  set Q := ‖V‖ ^ 2 with hQdef
  have hdiag : ∀ i : Fin k, pairCount m i i = f := fun i ↦ pairCount_self m (by omega) i
  have hpc : ∀ i j : Fin k, pairCount m i j = h + if i = j then f - h else 0 := by
    intro i j
    by_cases hij : i = j
    · rw [ite_eq_left hij, hij, hdiag j]
      ring
    · rw [ite_eq_right hij, add_zero, pairCount_eq_of_ne m hk hij]
  have hrow : ∀ i : Fin k, ∑ j, pairCount m i j = K * h + (f - h) := by
    intro i
    simp_rw [hpc]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hf : K * f = N * m := by
    have h1 := sum_pairCount_self (k := k) m
    rw [Finset.sum_congr rfl fun i _ ↦ hdiag i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have hh : K * f + (K ^ 2 - K) * h = N * m ^ 2 := by
    have h1 := sum_sum_pairCount (k := k) m
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    linear_combination h1
  have hQ : Q = ∑ i, ∑ j, ⟪v i, v j⟫ := by
    rw [hQdef, ← real_inner_self_eq_norm_sq, hVdef, sum_inner]
    simp_rw [inner_sum]
  have hS : ∑ A ∈ powersetCard m univ, ‖∑ i ∈ A, v i‖ ^ 2 = h * Q + (f - h) * S := by
    rw [sum_norm_sq_subset, hQ, hSdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hpc, add_mul, ite_mul, zero_mul]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
      Finset.mul_sum, real_inner_self_eq_norm_sq]
  have hI : ∑ A ∈ powersetCard m univ, ⟪∑ i ∈ A, v i, V⟫ = f * Q := by
    rw [sum_inner_subset, Finset.sum_congr rfl fun i _ ↦ congrArg (· * ⟪v i, V⟫) (hdiag i),
      ← Finset.mul_sum, ← sum_inner, ← hVdef, real_inner_self_eq_norm_sq]
  have hT : ∑ A ∈ powersetCard m univ, ‖(2 : ℝ) • (∑ i ∈ A, v i) - V‖ ^ 2 =
      4 * (f - h) * S + (4 * h - 4 * f + N) * Q := by
    have e : ∀ A : Finset (Fin k), ‖(2 : ℝ) • (∑ i ∈ A, v i) - V‖ ^ 2 =
        4 * ‖∑ i ∈ A, v i‖ ^ 2 - 4 * ⟪∑ i ∈ A, v i, V⟫ + Q := by
      intro A
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs, abs_two]
      ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS,
      hI, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hT]
  obtain ⟨hb1, hb2⟩ := four_mul_le_sq k
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hQ0 : 0 ≤ Q := sq_nonneg _
  have key : K * (K - 1) * (4 * (f - h) * S + (4 * h - 4 * f + N) * Q) =
      4 * N * m * (K - m) * S + N * (K * (K - 1) - 4 * m * (K - m)) * Q := by
    linear_combination (4 * K * (S - Q)) * hf - 4 * (S - Q) * hh
  have b1 : 4 * N * m * (K - m) * S ≤ N * K ^ 2 * S := by
    have := mul_le_mul_of_nonneg_left hb1 (mul_nonneg hN hS0)
    linarith
  have b2 : N * (K * (K - 1) - 4 * m * (K - m)) * Q ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hN (by linarith)) hQ0
  have hpos : 0 < K * (K - 1) := by nlinarith
  have e2 : N * (K / (K - 1)) * S = N * K ^ 2 * S / (K * (K - 1)) := by
    have : K - 1 ≠ 0 := by linarith
    field_simp
  rw [e2, le_div_iff₀ hpos, mul_comm, key]
  linarith

theorem sum_norm_le (hk : 2 ≤ k) (v : Fin k → F) :
    ∑ A ∈ powersetCard ((k + 1) / 2) univ, ‖(2 : ℝ) • (∑ i ∈ A, v i) - ∑ i, v i‖ ≤
      ((powersetCard ((k + 1) / 2) (univ : Finset (Fin k))).card : ℝ) *
        (√((k : ℝ) / (k - 1)) * √(∑ i, ‖v i‖ ^ 2)) := by
  set N := ((powersetCard ((k + 1) / 2) (univ : Finset (Fin k))).card : ℝ)
  have hK : 0 ≤ (k : ℝ) / (k - 1) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg (by linarith) (by linarith)
  have hS0 : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h1 := sq_sum_le_card_mul_sum_sq (s := powersetCard ((k + 1) / 2) (univ : Finset (Fin k)))
    (f := fun A ↦ ‖(2 : ℝ) • (∑ i ∈ A, v i) - ∑ i, v i‖)
  have h2 := sum_norm_sq_le hk v
  have h3 : (∑ A ∈ powersetCard ((k + 1) / 2) univ, ‖(2 : ℝ) • (∑ i ∈ A, v i) - ∑ i, v i‖) ^ 2 ≤
      (N * (√((k : ℝ) / (k - 1)) * √(∑ i, ‖v i‖ ^ 2))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hS0]
    calc _ ≤ N * ∑ A ∈ powersetCard ((k + 1) / 2) univ,
          ‖(2 : ℝ) • (∑ i ∈ A, v i) - ∑ i, v i‖ ^ 2 := h1
      _ ≤ N * (N * ((k : ℝ) / (k - 1)) * ∑ i, ‖v i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = N ^ 2 * ((k : ℝ) / (k - 1) * ∑ i, ‖v i‖ ^ 2) := by ring
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (by positivity) two_ne_zero).1 h3

end B0121
