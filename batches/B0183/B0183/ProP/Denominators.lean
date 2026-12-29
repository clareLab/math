module

public import B0183.Statements.Auxiliary

@[expose] public section

open B0176

noncomputable section

namespace B0183

open scoped TensorProduct

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {R : Type u} [CommRing R] [IsDomain R]

theorem exists_smul_eq_toLocalization (t : LocalizedGroupAlgebra G R) :
    ∃ d : R, d ≠ 0 ∧ ∃ x : completedGroupAlgebra G R, d • t = toLocalization G R x := by
  induction t using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) c
    refine ⟨s, nonZeroDivisors.coe_ne_zero s, a • x, ?_⟩
    have hc : (s : R) • IsLocalization.mk' (FractionRing R) a s =
        (a : R) • (1 : FractionRing R) := by
      rw [Algebra.smul_def, IsLocalization.mk'_spec', Algebra.smul_def, mul_one]
    rw [TensorProduct.smul_tmul', hc, TensorProduct.smul_tmul]
    rfl
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨d₁, hd₁, x₁, hx₁⟩ := h₁
    obtain ⟨d₂, hd₂, x₂, hx₂⟩ := h₂
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, d₂ • x₁ + d₁ • x₂, ?_⟩
    rw [map_add, map_smul, map_smul, ← hx₁, ← hx₂, smul_add, smul_smul, smul_smul, mul_comm d₂ d₁]

theorem exists_smul_matrix_eq {a b : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b) :
    ∃ d : R, d ≠ 0 ∧ ∃ A' : Mat (completedGroupAlgebra G R) a b,
      d • A = A'.map (toLocalization G R) := by
  classical
  choose d hd x hx using fun (p : Fin a × Fin b) => exists_smul_eq_toLocalization (A p.1 p.2)
  refine ⟨∏ p, d p, Finset.prod_ne_zero_iff.mpr fun p _ => hd p,
    Matrix.of fun i j => (∏ p ∈ Finset.univ.erase (i, j), d p) • x (i, j), ?_⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, map_smul, ← hx (i, j), smul_smul,
    Finset.prod_erase_mul _ _ (Finset.mem_univ _)]

variable [IsTopologicalGroup G] [CompactSpace G]

omit [IsDomain R] [IsTopologicalGroup G] [CompactSpace G] in
theorem quotientMatrix_smul {a b : ℕ} (d : R) (A : Mat (LocalizedGroupAlgebra G R) a b)
    (U : OpenNormalSubgroup G) :
    quotientMatrix (d • A) U = algebraMap R (FractionRing R) d • quotientMatrix A U := by
  ext i j
  simp only [quotientMatrix, Matrix.of_apply, Matrix.smul_apply]
  rw [← algebraMap_smul (FractionRing R) d (A i.1 j.1), map_smul, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul]

theorem quotientRank_smul {a b : ℕ} {d : R} (hd : d ≠ 0)
    (A : Mat (LocalizedGroupAlgebra G R) a b) (U : OpenNormalSubgroup G) :
    quotientRank (d • A) U = quotientRank A U := by
  have hd' : algebraMap R (FractionRing R) d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hd)
  unfold quotientRank
  let _ := finite_groupQuotient U
  let _ := Fintype.ofFinite (GroupQuotient U)
  simp only [quotientMatrix_smul]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd')

theorem normalizedRank_smul {a b : ℕ} {d : R} (hd : d ≠ 0)
    (A : Mat (LocalizedGroupAlgebra G R) a b) (U : OpenNormalSubgroup G) :
    normalizedRank (d • A) U = normalizedRank A U := by
  unfold normalizedRank
  rw [quotientRank_smul hd]

theorem rankLimit_smul_iff {a b : ℕ} {d : R} (hd : d ≠ 0)
    (A : Mat (LocalizedGroupAlgebra G R) a b) (r : ℝ) : RankLimit (d • A) r ↔ RankLimit A r := by
  simp only [RankLimit, normalizedRank_smul hd]

theorem quotientRankLimit_smul_iff {a b : ℕ} {d : R} (hd : d ≠ 0)
    (A : Mat (LocalizedGroupAlgebra G R) a b) (r : ℝ) :
    QuotientRankLimit (d • A) r ↔ QuotientRankLimit A r := by
  have he : normalizedRank (d • A) = normalizedRank A := funext (normalizedRank_smul hd A)
  unfold QuotientRankLimit
  rw [he]

theorem quotientRankBound_smul_iff {a b : ℕ} {d : R} (hd : d ≠ 0)
    (A : Mat (LocalizedGroupAlgebra G R) a b) (r : ℝ) :
    QuotientRankBound (d • A) r ↔ QuotientRankBound A r := by
  simp only [QuotientRankBound, normalizedRank_smul hd]

theorem exists_integral_of_rank {a b : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b)
    (P : ℝ → Prop) (hP : ∀ (A' : Mat (completedGroupAlgebra G R) a b),
      ∃ r, P r ∧ RankLimit (A'.map (toLocalization G R)) r ∧
        QuotientRankBound (A'.map (toLocalization G R)) r) :
    ∃ r, P r ∧ RankLimit A r ∧ QuotientRankBound A r := by
  obtain ⟨d, hd, A', hA'⟩ := exists_smul_matrix_eq A
  obtain ⟨r, hr, h1, h2⟩ := hP A'
  rw [← hA', rankLimit_smul_iff hd] at h1
  rw [← hA', quotientRankBound_smul_iff hd] at h2
  exact ⟨r, hr, h1, h2⟩

theorem exists_rankLimit_of_integral {a b : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b)
    (P : ℝ → Prop) (hP : ∀ (A' : Mat (completedGroupAlgebra G R) a b),
      ∃ r, P r ∧ RankLimit (A'.map (toLocalization G R)) r) :
    ∃ r, P r ∧ RankLimit A r := by
  obtain ⟨d, hd, A', hA'⟩ := exists_smul_matrix_eq A
  obtain ⟨r, hr, h1⟩ := hP A'
  rw [← hA', rankLimit_smul_iff hd] at h1
  exact ⟨r, hr, h1⟩

end B0183
