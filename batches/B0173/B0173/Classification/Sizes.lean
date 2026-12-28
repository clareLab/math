module

public import B0173.Classification.ExactProductSize
public import B0173.Classification.EntangledRange
public import B0173.Statements.Main

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder Kronecker

theorem exactSizes : Statements.ExactSizes := by
  intro n ε hε hε1
  refine ⟨fun _ hM h0 hs => div_two_le_nonRedundancyNumber hM h0 hs,
    fun _ _ hP hr hQ hq => le_nonRedundancyNumber_bipartite hP hr hQ hq, ?_, ?_⟩
  · intro M P B hP hB hM hf
    rw [sparsificationNumber_eq_of_kronecker hM]
    exact sparsificationNumber_kronecker_le hP hB hε hε1 hf
  intro hn
  refine ⟨fun M hM => ?_, ?_, ?_⟩
  · exact ⟨nonRedundancyNumber_posDef hM hn,
      fun hf => ⟨sparsificationNumber_eq_one_of_threshold_le hM hε hε1 hf hn,
        fun _ hw _ _ hij h => isSparsifier_singleWeight_of_threshold_le hM hε hε1 hf hw hij h⟩,
      fun hf => ceil_le_sparsificationNumber_posDef hM hε hf⟩
  · intro P Q hP hr hQ hq
    have h := le_nonRedundancyNumber_bipartite (n := n) hP hr hQ hq
    refine lt_of_le_of_lt (sparsificationNumber_le_mul_pred _ n ε) ?_
    rw [Nat.mul_sub, mul_one, ← sq]
    by_cases h4 : 4 ≤ n
    · have hsq : 4 ≤ n ^ 2 := by nlinarith
      omega
    · interval_cases n <;> norm_num at h ⊢ <;> omega
  intro M P B hP hr hB hM
  have hN : nonRedundancyNumber M n = n := by
    rcases hM with rfl | rfl
    · exact nonRedundancyNumber_kronecker_posDef hP hr hB hn
    · rw [nonRedundancyNumber_kronecker_comm]
      exact nonRedundancyNumber_kronecker_posDef hP hr hB hn
  have hp : M.PosSemidef := by
    rcases hM with rfl | rfl
    · exact hP.kronecker hB.posSemidef
    · exact hB.posSemidef.kronecker hP
  have hS := nonRedundancyNumber_le_sparsificationNumber hp hε hε1 n
  rw [hN] at hS
  refine ⟨hN, hS, fun hf => ?_, fun hf => ?_⟩
  · exact sparsificationNumber_eq_of_rankOneProduct hP hr hB hM hn hε hε1
      ((threshold_le_iff (minEigenvalue_pos hB)).2 hf)
  · rw [sparsificationNumber_eq_of_kronecker hM]
    exact mul_ceil_le_sparsificationNumber_kronecker hP hr hB.posSemidef
      (ne_zero_of_posDef hB) hε hf

theorem posSemidef_weighted_difference {M : TwoQubitMatrix} (hM : M.PosSemidef)
    {n : ℕ} {a b : ℝ} {w v : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, i ≠ j → b * w i j ≤ a * v i j) :
    ((a : ℂ) • hamiltonian M v - (b : ℂ) • hamiltonian M w).PosSemidef := by
  unfold hamiltonian
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun i _ => posSemidef_sum _ fun j _ => ?_
  by_cases hij : i = j
  · simp only [hij, ne_eq, not_true_eq_false, ↓reduceIte, smul_zero, sub_zero]
    exact PosSemidef.zero
  rw [ite_eq_left hij, ite_eq_left hij, smul_smul, smul_smul, ← sub_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  exact (posSemidef_pairOperator hM i j).smul
    (Complex.zero_le_real.mpr (sub_nonneg.mpr (h i j hij)))

theorem weightedSparsification : Statements.WeightedSparsification := by
  refine ⟨fun M hM n ε => ⟨?_, fun hε h1 =>
    nonRedundancyNumber_le_sparsificationNumber hM hε h1 n⟩,
    fun M hM h0 ε hε h1 =>
      ⟨(sparsificationVersusNonRedundancy M hM h0 ε hε h1).2.1,
        exists_separation_coefficient hε h1⟩⟩
  intro E hE w v hv hwE hvE
  refine ⟨fun h i j he => weight_bounds_of_isNonRedundant hM hE hwE h he, fun h => ?_⟩
  have hb : ∀ i j, i ≠ j → (1 - ε) * w i j ≤ v i j ∧ v i j ≤ (1 + ε) * w i j := by
    intro i j hij
    by_cases he : (i, j) ∈ E
    · exact h i j he
    · simp [hwE i j hij he, hvE i j hij he]
  refine ⟨hv, fun i j hij hw => ?_, ?_, ?_⟩
  · exact le_antisymm (by simpa [hw] using (hb i j hij).2) (hv i j)
  · simpa only [Complex.ofReal_one, one_smul] using
      posSemidef_weighted_difference hM (a := 1) (b := 1 - ε) (w := w) (v := v)
        (fun i j hij => by simpa only [one_mul] using (hb i j hij).1)
  · simpa only [Complex.ofReal_one, one_smul] using
      posSemidef_weighted_difference hM (a := 1 + ε) (b := 1) (w := v) (v := w)
        (fun i j hij => by simpa only [one_mul] using (hb i j hij).2)

end B0173
