module

public import B0191.Hyperlinear.OperatorLimits

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology Statements

variable {ι : Type} [Fintype ι] {d : ℕ}

omit [Fintype ι] in
theorem applyToFamily_one (X : ι → ComplexMatrix d) : applyToFamily 1 X = X := by
  rw [applyToFamily, Matrix.one_mul, columnFamily_familyColumns]

theorem applyToFamily_unitary (u : UnitaryMatrix (d * d)) (X : ι → ComplexMatrix d) :
    ‖familyVector (applyToFamily u.val X)‖ = ‖familyVector X‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_hilbertSchmidtSq,
    familyVector_hilbertSchmidtSq, applyToFamily, familyColumns_columnFamily,
    Spectral.hilbertSchmidtSq_unitary_mul u.property]

namespace MaximizingFamily

variable {G : Type} [Group G] {U : UnitaryModel G} {H : Subgroup G}
  (M : MaximizingFamily U H)

def conjugation (U : UnitaryModel G) (g : G) : UnitarySequence (operatorSize U) :=
  fun n => ⟨conjugationMatrix (U.unitary n g), conjugationMatrix_unitary _⟩

theorem null_displacement {a : G} (ha : a ∈ H) :
    M.IsNull (fun n => ((conjugation U a n).val - 1) * (1 - M.R n)) := by
  have ht := (M.invariant a ha).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  have hn n : 0 ≤ M.c n * U.size n := mul_nonneg (M.positive n).le (Nat.cast_nonneg _)
  refine squeeze_zero (fun n => div_nonneg (Spectral.hilbertSchmidtSq_nonneg _) (hn n))
    (fun n => ?_) ht
  let T := (conjugation U a n).val - 1
  have he := family_norm_split (M.X n) (M.positive n) T
  have hh : ‖familyVector (applyToFamily T (M.X n))‖ =
      familyDisplacement (M.X n) (U.unitary n a) := by
    change ‖familyVector (applyToFamily (conjugationMatrix (U.unitary n a) - 1) (M.X n))‖ = _
    rw [applyToFamily_sub_left, applyToFamily_conjugationMatrix, applyToFamily_one, map_sub]
    rfl
  change Spectral.hilbertSchmidtSq (T * (1 - M.R n)) / _ ≤ _
  rw [← hh, he]
  exact (le_mul_of_one_le_left
    (div_nonneg (Spectral.hilbertSchmidtSq_nonneg _) (hn n)) (by norm_num : (1 : ℝ) ≤ 4)).trans
      (le_add_of_nonneg_right (sq_nonneg _))

variable {M} {u : UnitarySequence (operatorSize U)}

theorem Commutes.null_displacement (hu : M.Commutes u) {a : G} (ha : a ∈ H) :
    M.IsNull (fun n => ((conjugation U a n).val - 1) * (u n).val * (1 - M.R n)) := by
  have ht := (hu.complement.left (conjugation U a)).add hu.complement.neg
  refine (((M.null_displacement ha).right u).add ht).congr fun n => ?_
  simp only [sub_mul, one_mul, mul_sub, mul_one, mul_assoc]
  abel

theorem Commutes.preservesFamily (hu : M.Commutes u) (hH : IsInfranormal H)
    (hg : U.HasMatrixGap) :
    U.PreservesFamily H (fun n => applyToFamily (u n).val (M.X n)) := by
  intro a ha
  have ht := hu.null_displacement ha
  unfold IsNull at ht
  have hr := ((M.remainder_tendsto hH hg).const_mul 2).pow 2
  have hh := ((ht.const_mul 4).add hr).sqrt
  rw [mul_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_zero] at hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le ?_) hh
  let v := conjugation U a n
  let T := (v.val - 1) * (u n).val
  have he (X : Fin (operatorSize U n) → ComplexMatrix (U.size n)) :
      familyVector (applyToFamily T X) =
        familyVector (conjugateFamily (U.unitary n a) (applyToFamily (u n).val X)) -
          familyVector (applyToFamily (u n).val X) := by
    unfold T
    rw [applyToFamily_comp, applyToFamily_sub_left, applyToFamily_one, map_sub]
    exact congrArg (fun Y => familyVector Y - familyVector (applyToFamily (u n).val X))
      (applyToFamily_conjugationMatrix _ _)
  rw [familyDisplacement, ← he, family_norm_split (M.X n) (M.positive n)]
  refine add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) _
  change ‖familyVector (applyToFamily T (M.remainder n))‖ ≤ 2 * ‖familyVector (M.remainder n)‖
  rw [he, two_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [familyVector_conjugate_norm, applyToFamily_unitary]

end MaximizingFamily

end

end B0191
