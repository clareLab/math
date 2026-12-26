module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

namespace B0136

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem map_transvection_intCast (i j : ι) (c : ℤ) :
    (transvection i j c).map (Int.castRingHom (ZMod 2)) = transvection i j (c : ZMod 2) := by
  ext a b
  simp only [transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  split_ifs <;> simp

theorem exists_int_lift_of_isUnit (M : Matrix ι ι (ZMod 2)) (hM : IsUnit M) :
    ∃ N : Matrix ι ι ℤ, N.det = 1 ∧ N.map (Int.castRingHom (ZMod 2)) = M := by
  obtain ⟨L, L', D, hD⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hD1 : diagonal D = 1 := by
    have hdet : M.det = (diagonal D).det := by
      rw [hD, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod,
        TransvectionStruct.det_toMatrix_prod, one_mul, mul_one]
    have hne : (diagonal D).det ≠ 0 := by
      rw [← hdet]
      exact ((isUnit_iff_isUnit_det M).1 hM).ne_zero
    rw [det_diagonal] at hne
    ext a b
    have hDa : D a = 1 := by
      have : D a ≠ 0 := fun h => hne (Finset.prod_eq_zero (Finset.mem_univ a) h)
      generalize D a = x at this ⊢
      revert x
      decide
    by_cases hab : a = b
    · subst hab
      simp [hDa]
    · simp [diagonal_apply_ne _ hab, one_apply_ne hab]
  let lift : TransvectionStruct ι (ZMod 2) → TransvectionStruct ι ℤ :=
    fun t => ⟨t.i, t.j, t.hij, (t.c.val : ℤ)⟩
  have hlift : ∀ t, (lift t).toMatrix.map (Int.castRingHom (ZMod 2)) = t.toMatrix := by
    intro t
    simp only [lift, TransvectionStruct.toMatrix_mk]
    rw [map_transvection_intCast]
    simp [TransvectionStruct.toMatrix]
  have hprod : ∀ l : List (TransvectionStruct ι (ZMod 2)),
      ((l.map lift).map TransvectionStruct.toMatrix).prod.map (Int.castRingHom (ZMod 2)) =
        (l.map TransvectionStruct.toMatrix).prod := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Matrix.map_mul, hlift, ih]
  refine ⟨((L.map lift).map TransvectionStruct.toMatrix).prod *
    ((L'.map lift).map TransvectionStruct.toMatrix).prod, ?_, ?_⟩
  · rw [det_mul, TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod,
      one_mul]
  · rw [Matrix.map_mul, hprod, hprod, hD, hD1, Matrix.mul_one]

noncomputable def intLift (M : Matrix ι ι (ZMod 2)) : Matrix ι ι ℤ :=
  if h : IsUnit M then Classical.choose (exists_int_lift_of_isUnit M h) else 0

theorem intLift_det {M : Matrix ι ι (ZMod 2)} (hM : IsUnit M) : (intLift M).det = 1 := by
  rw [intLift, dite_eq_left hM]
  exact (Classical.choose_spec (exists_int_lift_of_isUnit M hM)).1

theorem intLift_map {M : Matrix ι ι (ZMod 2)} (hM : IsUnit M) :
    (intLift M).map (Int.castRingHom (ZMod 2)) = M := by
  rw [intLift, dite_eq_left hM]
  exact (Classical.choose_spec (exists_int_lift_of_isUnit M hM)).2

end B0136
