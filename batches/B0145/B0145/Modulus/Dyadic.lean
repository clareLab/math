module

public import B0038.Seq.Split

@[expose] public section

namespace B0145.Modulus

open Module B0038

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem exists_small_layer [FiniteDimensional k V] (P : Module.End k V) (m : ℕ) (hm : 1 ≤ m) :
    ∃ i < m, m * finrank k ↥(LinearMap.ker (P ^ 2 ^ i) ⊓ LinearMap.range (P ^ 2 ^ i)) ≤
      finrank k V := by
  set u : ℕ → ℕ := fun i => finrank k (LinearMap.ker (P ^ 2 ^ i)) with hu
  have hmono : Monotone u := fun i j hij =>
    Submodule.finrank_mono (ker_pow_mono P (Nat.pow_le_pow_right (by norm_num) hij))
  have hd : ∀ i, finrank k ↥(LinearMap.ker (P ^ 2 ^ i) ⊓ LinearMap.range (P ^ 2 ^ i)) =
      u (i + 1) - u i := by
    intro i
    have h := finrank_ker_pow_inf_range_pow P (2 ^ i)
    have e : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; ring
    rw [e] at h
    simp only [hu]
    omega
  have hsum : ∑ i ∈ Finset.range m, (u (i + 1) - u i) ≤ finrank k V := by
    rw [Finset.sum_range_tsub hmono]
    exact (Nat.sub_le _ _).trans (Submodule.finrank_le _)
  by_contra hcon
  push Not at hcon
  have hlt : ∑ i ∈ Finset.range m, finrank k V <
      ∑ i ∈ Finset.range m, m * (u (i + 1) - u i) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by omega)⟩ fun i hi => ?_
    rw [← hd]
    exact hcon i (Finset.mem_range.1 hi)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at hlt
  have := Nat.mul_le_mul_left m hsum
  omega

theorem dyadic_split [FiniteDimensional k V] (P : Module.End k V) (m : ℕ) (hm : 1 ≤ m) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 ^ (m - 1) ∧ ∃ C : Submodule k V,
      Disjoint (fittingCompl P j) (LinearMap.ker (P ^ j)) ∧
      IsCompl (fittingCompl P j ⊔ LinearMap.ker (P ^ j)) C ∧
      m * finrank k C ≤ finrank k V ∧
      Disjoint (LinearMap.ker P) (fittingCompl P j) ∧
      (∀ F, defect F (fittingCompl P j) ≤ j * rk (comm P F) + finrank k C) ∧
      (∀ F, defect F (LinearMap.ker (P ^ j)) ≤ j * rk (comm P F)) := by
  obtain ⟨i, hi, hsmall⟩ := exists_small_layer P m hm
  refine ⟨2 ^ i, Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) (by omega), ?_⟩
  set j := 2 ^ i
  have hj : 1 ≤ j := Nat.one_le_two_pow
  have hdisj : Disjoint (fittingCompl P j) (LinearMap.ker (P ^ j)) :=
    (disjoint_ker_fittingCompl P le_rfl).symm
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (fittingCompl P j ⊔ LinearMap.ker (P ^ j))
  have hdimC : finrank k C =
      finrank k ↥(LinearMap.ker (P ^ j) ⊓ LinearMap.range (P ^ j)) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (fittingCompl P j)
      (LinearMap.ker (P ^ j))
    rw [disjoint_iff.1 hdisj, finrank_bot, add_zero] at h2
    have h3 := finrank_eq_fittingCompl P j
    omega
  refine ⟨C, hdisj, hC, by rw [hdimC]; exact hsmall, ?_, fun F => ?_, fun F => ?_⟩
  · have h := disjoint_ker_fittingCompl P (J := 1) (j := j) hj
    rwa [pow_one] at h
  · rw [hdimC]
    exact defect_fittingCompl_le F P j
  · exact (defect_ker_le F (P ^ j)).trans (rk_comm_pow_left_le P F j)

end

end B0145.Modulus
