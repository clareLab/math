module

public import B0174.Rational.Spectral
public import B0174.Block.Main

@[expose] public section

namespace B0174

open Matrix Finset Statements

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem permMat_eq_planeBasis (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :
    permMat (Ω := ProjPlane p) g = planeBasis p * planeRep g * (planeBasis p)ᴴ +
      ((Fintype.card (ProjPlane p) : ℂ)⁻¹) • allOnes (ProjPlane p) := by
  calc permMat (Ω := ProjPlane p) g
      = permMat (Ω := ProjPlane p) g * (planeBasis p * (planeBasis p)ᴴ +
          ((Fintype.card (ProjPlane p) : ℂ)⁻¹) • allOnes (ProjPlane p)) := by
        rw [planeBasis_mul_add, Matrix.mul_one]
    _ = _ := by
        rw [Matrix.mul_add, Matrix.mul_smul, permMat_mul_allOnes, ← Matrix.mul_assoc,
          permMat_mul_planeBasis]

theorem smul_eq_of_planeRep_eq {g h : Matrix.SpecialLinearGroup (Fin 3) (ZMod p)}
    (e : planeRep g = planeRep h) (x : ProjPlane p) : g • x = h • x := by
  have hP : permMat (Ω := ProjPlane p) g = permMat h := by
    rw [permMat_eq_planeBasis, permMat_eq_planeBasis, e]
  have := congrFun (congrFun hP (g • x)) x
  simp only [permMat, Matrix.of_apply] at this
  rw [ite_eq_left trivial] at this
  by_contra hne
  rw [ite_eq_right hne] at this
  exact one_ne_zero this

theorem smul_affinePoint (k : ZMod p) (x : ZMod p × ZMod p) :
    elementarySL 0 1 k • affinePoint x = affinePoint (x.1 + k, x.2) := by
  unfold affinePoint
  rw [smul_mk_eq]
  congr 1
  exact transvection_mulVec_affine k x

def basePoint (p : ℕ) [Fact p.Prime] : ProjPlane p :=
  Projectivization.mk (ZMod p) ![1, 0, 0] (fun h => by
    have := congrFun h 0
    simp at this)

theorem elemA_smul_basePoint : elemA p • basePoint p = basePoint p := by
  unfold basePoint
  rw [smul_mk_eq]
  congr 1
  ext i
  fin_cases i <;> simp [elemA, Matrix.transvection, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.single_apply]

theorem cycB_smul_basePoint_ne : cycB p • basePoint p ≠ basePoint p := by
  unfold basePoint
  rw [smul_mk_eq, Ne, Projectivization.mk_eq_mk_iff]
  rintro ⟨a, ha⟩
  have h0 := congrFun ha 0
  simp [cycB, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Units.smul_def] at h0

theorem planeRep_elemA_ne_cycB : planeRep (elemA p) ≠ planeRep (cycB p) := by
  intro e
  have := smul_eq_of_planeRep_eq e (basePoint p)
  rw [elemA_smul_basePoint] at this
  exact cycB_smul_basePoint_ne this.symm

theorem planeRep_elementarySL_ne (k k' : ZMod p) (hk : k ≠ k') :
    planeRep (elementarySL 0 1 k) ≠ planeRep (elementarySL 0 1 k') := by
  intro e
  have := smul_eq_of_planeRep_eq e (affinePoint (0, 0))
  rw [smul_affinePoint, smul_affinePoint] at this
  have h := affinePoint_injective this
  simp only [Prod.mk.injEq, zero_add, and_true] at h
  exact hk h

theorem blockOf_blockDiag_self {s n : ℕ} (M : Fin s → Matrix (Fin n) (Fin n) ℂ) (i : Fin s) :
    blockOf (blockDiag M) i i = M i := by
  ext k l
  simp [blockOf, blockDiag]

theorem planeBlockReps_distinct {s : ℕ} (hs : 2 ≤ s) :
    planeBlockRep s (elemA p) ∉ ({planeBlockRep s (cycB p), powerBlockRep s} :
        Finset (Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ)) ∧
      planeBlockRep s (cycB p) ∉ ({powerBlockRep s} :
        Finset (Matrix (Fin s × Fin (planeDim p)) (Fin s × Fin (planeDim p)) ℂ)) := by
  have hk : (((0 : ℕ) + 1 : ℕ) : ZMod p) = 1 := by norm_num
  have hA : elemA p = elementarySL 0 1 1 := elemA_eq
  refine ⟨?_, ?_⟩
  · rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e)
    · have := congrArg (fun X => blockOf X ⟨0, by omega⟩ ⟨0, by omega⟩) e
      simp only [planeBlockRep, blockOf_blockDiag_self] at this
      exact planeRep_elemA_ne_cycB this
    · have := congrArg (fun X => blockOf X ⟨1, by omega⟩ ⟨1, by omega⟩) e
      simp only [planeBlockRep, powerBlockRep, blockOf_blockDiag_self] at this
      rw [hA] at this
      refine planeRep_elementarySL_ne 1 (((1 : ℕ) + 1 : ℕ) : ZMod p) ?_ this
      intro h
      have h2 : (1 : ZMod p) = 2 := by simpa using h
      exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination -h2)
  · rw [Finset.mem_singleton]
    intro e
    have := congrArg (fun X => blockOf X ⟨0, by omega⟩ ⟨0, by omega⟩) e
    simp only [planeBlockRep, powerBlockRep, blockOf_blockDiag_self] at this
    rw [hk, ← hA] at this
    exact planeRep_elemA_ne_cycB this.symm

end

end B0174
