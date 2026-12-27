module

public import B0169.GenericRank

@[expose] public section

namespace B0169

open MvPolynomial Finset Matrix

variable {E : Type*} [Field E] {m n : Type*} [Fintype m] [Fintype n] {k : ℕ}

noncomputable def genericRectMatrix (D : Fin k → Matrix m n E) :
    Matrix m n (MvPolynomial (Fin k) E) :=
  Matrix.of fun i j => ∑ l, X l * C (D l i j)

def HasNonzeroMinor (D : Fin k → Matrix m n E) (t : ℕ) : Prop :=
  ∃ (r : Fin t → m) (c : Fin t → n), ((genericRectMatrix D).submatrix r c).det ≠ 0

noncomputable def genericRank (D : Fin k → Matrix m n E) : ℕ :=
  sSup {t | HasNonzeroMinor D t}

omit [Fintype m] [Fintype n] in
theorem hasNonzeroMinor_zero (D : Fin k → Matrix m n E) : HasNonzeroMinor D 0 :=
  ⟨Fin.elim0, Fin.elim0, by simp⟩

omit [Fintype n] in
theorem HasNonzeroMinor.le_card {D : Fin k → Matrix m n E} {t : ℕ} (h : HasNonzeroMinor D t) :
    t ≤ Fintype.card m := by
  classical
  obtain ⟨r, c, h⟩ := h
  by_contra hlt
  obtain ⟨i, j, hij, hr⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt r (by rw [Fintype.card_fin]; omega)
  exact h (Matrix.det_zero_of_row_eq hij (funext fun l => by simp [hr]))

omit [Fintype n] in
theorem bddAbove_hasNonzeroMinor (D : Fin k → Matrix m n E) :
    BddAbove {t | HasNonzeroMinor D t} :=
  ⟨Fintype.card m, fun _ ht => HasNonzeroMinor.le_card ht⟩

omit [Fintype n] in
theorem hasNonzeroMinor_genericRank (D : Fin k → Matrix m n E) :
    HasNonzeroMinor D (genericRank D) :=
  Nat.sSup_mem ⟨0, hasNonzeroMinor_zero D⟩ (bddAbove_hasNonzeroMinor D)

omit [Fintype n] in
theorem le_genericRank (D : Fin k → Matrix m n E) {t : ℕ} (h : HasNonzeroMinor D t) :
    t ≤ genericRank D :=
  le_csSup (bddAbove_hasNonzeroMinor D) h

variable {E' : Type*} [Field E'] [Algebra E E']

noncomputable def specialise (D : Fin k → Matrix m n E) (a : Fin k → E') : Matrix m n E' :=
  ∑ l, a l • (D l).map (algebraMap E E')

omit [Fintype m] [Fintype n] in
theorem map_aeval_genericRectMatrix (D : Fin k → Matrix m n E) (a : Fin k → E') :
    (genericRectMatrix D).map (aeval a) = specialise D a := by
  ext i j
  simp only [Matrix.map_apply, genericRectMatrix, Matrix.of_apply,
    specialise, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, aeval_X,
    aeval_C]

theorem rank_specialise_le (D : Fin k → Matrix m n E) (a : Fin k → E') :
    (specialise D a).rank ≤ genericRank D := by
  classical
  obtain ⟨r, c, h⟩ := exists_submatrix_det_ne_zero (specialise D a)
  refine le_genericRank D ⟨r, c, fun h0 => h ?_⟩
  have e : (specialise D a).submatrix r c =
      (aeval a).mapMatrix ((genericRectMatrix D).submatrix r c) := by
    ext i j
    exact (congrFun (congrFun (map_aeval_genericRectMatrix D a) (r i)) (c j)).symm
  rw [e, ← AlgHom.map_det, h0, map_zero]

theorem exists_card_mul_sub_rank_specialise_le [Fintype E'] (D : Fin k → Matrix m n E) :
    ∃ a : Fin k → E', Fintype.card E' * (genericRank D - (specialise D a).rank) ≤
      genericRank D := by
  classical
  set g := genericRank D
  obtain ⟨r, c, h⟩ := hasNonzeroMinor_genericRank D
  set D' : Fin k → Matrix (Fin g) (Fin g) E' :=
    fun l => ((D l).submatrix r c).map (algebraMap E E')
  have hD' : (genericMatrix D').det ≠ 0 := by
    have e : genericMatrix D' = (MvPolynomial.map (algebraMap E E')).mapMatrix
        ((genericRectMatrix D).submatrix r c) := by
      ext i j
      simp only [D', genericMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.submatrix_apply, genericRectMatrix, Matrix.of_apply, map_sum, map_mul,
        MvPolynomial.map_X, MvPolynomial.map_C]
    rw [e, ← RingHom.map_det]
    intro h0
    exact h (MvPolynomial.map_injective _ (algebraMap E E').injective
      (h0.trans (map_zero _).symm))
  obtain ⟨a, ha⟩ := exists_card_mul_sub_rank_le D' hD'
  refine ⟨a, le_trans (Nat.mul_le_mul_left _ ?_) ha⟩
  have e2 : ∑ l, a l • D' l = (specialise D a).submatrix r c := by
    ext i j
    simp only [D', specialise, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.submatrix_apply]
  rw [e2]
  exact Nat.sub_le_sub_left (Matrix.rank_submatrix_le _ r c) g

end B0169
