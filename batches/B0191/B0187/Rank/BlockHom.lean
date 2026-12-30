module

public import B0187.Rank.Flatten
public import B0187.Rank.Centre

@[expose] public section

namespace B0187

noncomputable section

open Statements Matrix

variable {k : Type*} [Field k] {n : ℕ → ℕ} {ω : Ultrafilter ℕ} {a : ℕ}

theorem blockProjection_add (X Y : ExpandedSequence k n a a) :
    blockProjection ω (X + Y) = blockProjection ω X + blockProjection ω Y := by
  ext s t
  exact map_add (projection k n ω)
    (fun i => Matrix.of fun x y => X i (s, x) (t, y))
    (fun i => Matrix.of fun x y => Y i (s, x) (t, y))

variable [NeZero a]

def blockHom (k : Type*) [Field k] (n : ℕ → ℕ) (ω : Ultrafilter ℕ) (a : ℕ) [NeZero a] :
    Matrix (Fin a) (Fin a) (RankUltraproduct k n ω) →+*
      RankUltraproduct k (fun i => a * n i) ω where
  toFun X := projection k _ ω (flattenMatrix (expandMatrix representative X))
  map_zero' := by
    rw [projection_eq_zero_iff, negligible_flattenMatrix_iff, blockProjection_expandMatrix]
  map_one' := by
    rw [← map_one (projection k (fun i => a * n i) ω), ← flattenMatrix_one,
      projection_flattenMatrix_eq, blockProjection_one, blockProjection_expandMatrix]
  map_add' X Y := by
    rw [← map_add]
    refine projection_flattenMatrix_eq (Y := expandMatrix representative X +
      expandMatrix representative Y) |>.mpr ?_
    rw [blockProjection_add, blockProjection_expandMatrix, blockProjection_expandMatrix,
      blockProjection_expandMatrix]
  map_mul' X Y := by
    rw [← map_mul, ← flattenMatrix_mul, projection_flattenMatrix_eq,
      blockProjection_expandMatrix]
    have he := blockProjection_mul (ω := ω) (expandMatrix representative X)
      (expandMatrix representative Y)
    rw [blockProjection_expandMatrix, blockProjection_expandMatrix] at he
    exact he.symm

theorem blockHom_apply (X : ExpandedSequence k n a a) :
    blockHom k n ω a (blockProjection ω X) = projection k _ ω (flattenMatrix X) :=
  projection_flattenMatrix_eq.mpr (blockProjection_expandMatrix _)

theorem blockHom_injective : Function.Injective (blockHom k n ω a) := by
  intro X Y h
  have he := (projection_flattenMatrix_eq (ω := ω) (X := expandMatrix representative X)
    (Y := expandMatrix representative Y)).mp h
  rwa [blockProjection_expandMatrix, blockProjection_expandMatrix] at he

theorem blockHom_scalar (z : RankUltraproduct k n ω) (hz : z ∈ Set.center _) :
    blockHom k n ω a (Matrix.scalar (Fin a) z) ∈ Set.center _ := by
  obtain ⟨c, rfl⟩ := (mem_center_rankUltraproduct_iff z).mp hz
  let X : ExpandedSequence k n a a := fun i => c i • 1
  have he : blockProjection ω X =
      Matrix.scalar (Fin a) (projection k n ω (scalarSequence n c)) := by
    ext s t
    have hh : (fun i => Matrix.of fun (x y : Fin (n i)) => X i (s, x) (t, y)) =
        if s = t then scalarSequence n c else 0 := by
      funext i
      ext x y
      by_cases h : s = t <;> simp [X, scalarSequence, Matrix.one_apply, h]
    simp only [blockProjection, Matrix.of_apply, hh, Matrix.scalar_apply, Matrix.diagonal_apply]
    split <;> simp
  have hflat : flattenMatrix X = scalarSequence (fun i => a * n i) c := by
    funext i
    ext x y
    simp [flattenMatrix, X, scalarSequence, Matrix.one_apply,
      -finProdFinEquiv_symm_apply, finProdFinEquiv.symm.injective.eq_iff]
  rw [← he, blockHom_apply, hflat]
  exact (mem_center_rankUltraproduct_iff _).mpr ⟨c, rfl⟩

end

end B0187
