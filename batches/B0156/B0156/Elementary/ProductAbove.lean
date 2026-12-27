module

public import B0156.Basic.Bounds
public import B0156.Elementary.PairFamily
public import B0156.Elementary.ProductUpper

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

def perpVector (p : Fin 2 → ℂ) : Fin 2 → ℂ := ![star (p 1), -star (p 0)]

lemma vecMulVec_mulVec_perpVector (p : Fin 2 → ℂ) :
    vecMulVec p (star p) *ᵥ perpVector p = 0 := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Fin.sum_univ_two, perpVector, Pi.star_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
  ring

lemma perpVector_ne_zero {p : Fin 2 → ℂ} (hp : p ≠ 0) : perpVector p ≠ 0 := by
  intro h
  apply hp
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [perpVector, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
    neg_eq_zero, star_eq_zero] at h0 h1
  ext i
  fin_cases i
  · exact h1
  · exact h0

def kronVector (x y : Fin 2 → ℂ) : Fin 2 × Fin 2 → ℂ := fun z => x z.1 * y z.2

lemma kronecker_mulVec_kronVector (A B : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ) :
    (A ⊗ₖ B) *ᵥ kronVector x y = kronVector (A *ᵥ x) (B *ᵥ y) := by
  ext ⟨c, d⟩
  simp only [mulVec, dotProduct, kronVector, Fintype.sum_prod_type, kronecker_apply, sum_mul_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  ring

lemma kronVector_ne_zero {x y : Fin 2 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : kronVector x y ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hx
  obtain ⟨d, hd⟩ := Function.ne_iff.mp hy
  have := congrFun h (c, d)
  simp only [kronVector, Pi.zero_apply] at this hc hd
  exact mul_ne_zero hc hd this

lemma vecMulVec_ne_zero {p : Fin 2 → ℂ} (hp : p ≠ 0) : vecMulVec p (star p) ≠ 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hp
  intro h
  have := congrFun (congrFun h c) c
  simp only [vecMulVec_apply, Pi.star_apply, Matrix.zero_apply] at this
  simp only [Pi.zero_apply] at hc
  exact mul_ne_zero hc (star_ne_zero.mpr hc) this

lemma kronecker_ne_zero {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ≠ 0) (hB : B ≠ 0) :
    A ⊗ₖ B ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext h)
  obtain ⟨k, l, hkl⟩ : ∃ k l, B k l ≠ 0 := by
    by_contra h
    push Not at h
    exact hB (Matrix.ext h)
  intro h
  have := congrFun (congrFun h (i, k)) (j, l)
  rw [kronecker_apply, Matrix.zero_apply] at this
  exact mul_ne_zero hij hkl this

lemma posDef_ne_zero {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.PosDef) : B ≠ 0 := by
  intro h
  have := hB.diag_pos (i := 0)
  rw [h, Matrix.zero_apply] at this
  exact lt_irrefl _ this

lemma product_singular_lower {p : Fin 2 → ℂ} (hp : p ≠ 0) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B.PosSemidef) (hB0 : B ≠ 0) {ε : ℝ} (hε : ε < 1) :
    ∀ M ∈ ({vecMulVec p (star p) ⊗ₖ B, B ⊗ₖ vecMulVec p (star p)} : Set TwoQubitMatrix),
      ∃ H : Finset (Fin n × Fin n), DistinctPairs H ∧
        ∀ w, IsSparsifier M H 1 w ε → n / 2 ≤ supportCard H w := by
  intro M hM
  have hP := posSemidef_vecMulVec_self_star p
  have e0 : (Pi.single 0 1 : Fin 2 → ℂ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with rfl | rfl
  · refine singular_lower_bound (hP.kronecker hB) (kronecker_ne_zero (vecMulVec_ne_zero hp) hB0)
      (kronVector_ne_zero (perpVector_ne_zero hp) e0) ?_ hε
    rw [kronecker_mulVec_kronVector, vecMulVec_mulVec_perpVector]
    ext z
    simp [kronVector]
  · refine singular_lower_bound (hB.kronecker hP) (kronecker_ne_zero hB0 (vecMulVec_ne_zero hp))
      (kronVector_ne_zero e0 (perpVector_ne_zero hp)) ?_ hε
    rw [kronecker_mulVec_kronVector, vecMulVec_mulVec_perpVector]
    ext z
    simp [kronVector]

theorem productAboveThreshold : ProductAboveThreshold := by
  intro p B a b ε hp hB hab hε0 hε1 hT n hn M hM
  obtain ⟨ha, -, hb⟩ := eigen_data hB hab
  obtain ⟨ha1, hb1, -, -⟩ := hab
  have hP := posSemidef_vecMulVec_self_star p
  refine ⟨?_, product_singular_lower hp hB.posSemidef (posDef_ne_zero hB) hε1 M hM⟩
  intro H hH w₀ hw₀
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with rfl | rfl
  · refine grouped_sparsifier hw₀ Prod.fst (fun k => siteOperator (vecMulVec p (star p)) k)
      ha hb hε0 hε1 hT ?_ ?_
    · intro T hTH
      rw [← localTerm_kronecker_one _ (hH T hTH)]
      exact Matrix.nonneg_iff_posSemidef.mpr
        (posSemidef_localTerm (hP.kronecker PosSemidef.one) (hH T hTH))
    · intro T hTH
      rw [← localTerm_kronecker_one _ (hH T hTH), ← localTerm_smul, ← localTerm_smul,
        ← kronecker_smul_one, ← kronecker_smul_one]
      exact ⟨localTerm_mono (kronecker_mono_right hP ha1) (hH T hTH),
        localTerm_mono (kronecker_mono_right hP hb1) (hH T hTH)⟩
  · refine grouped_sparsifier hw₀ Prod.snd (fun k => siteOperator (vecMulVec p (star p)) k)
      ha hb hε0 hε1 hT ?_ ?_
    · intro T hTH
      rw [← one_kronecker_localTerm _ (hH T hTH)]
      exact Matrix.nonneg_iff_posSemidef.mpr
        (posSemidef_localTerm (PosSemidef.one.kronecker hP) (hH T hTH))
    · intro T hTH
      rw [← one_kronecker_localTerm _ (hH T hTH), ← localTerm_smul, ← localTerm_smul,
        ← smul_one_kronecker, ← smul_one_kronecker]
      exact ⟨localTerm_mono (kronecker_mono_left hP ha1) (hH T hTH),
        localTerm_mono (kronecker_mono_left hP hb1) (hH T hTH)⟩

end B0156
