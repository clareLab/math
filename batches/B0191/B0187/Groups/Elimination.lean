module

public import B0187.Groups.Kernel
public import B0187.Rank.Relations

@[expose] public section

namespace B0187

noncomputable section

open GroupApproximation Statements
open Matrix (single)

variable {R S : Type*} [Ring R] [Group S] [IsSimpleRing R]

theorem trivial_of_relations (φ : ElementaryGroup 5 R →* S) (g : ElementaryGroup 5 R)
    (hg : φ g = 1) (i l j h k : Fin 5) (hil : i ≠ l) (hij : i ≠ j) (hih : i ≠ h)
    (hik : i ≠ k) (hlj : l ≠ j) (hlh : l ≠ h) (hlk : l ≠ k) (hjh : j ≠ h)
    (hjk : j ≠ k) (hhk : h ≠ k) (p x z y w : R)
    (hx : x * elementaryMatrix g i i * p + z * elementaryMatrix g l i * p = 0)
    (hy : p * elementaryMatrix g⁻¹ j h * y + p * elementaryMatrix g⁻¹ j k * w = 0)
    (hne : y * (x * p) ≠ 0) (u : ElementaryGroup 5 R) : φ u = 1 := by
  let X := single j i x + single j l z
  let Y := single h j y + single k j w
  let a := transvection j i hij.symm x * transvection j l hlj.symm z
  let b := transvection h j hjh.symm y * transvection k j hjk.symm w
  have ha : elementaryMatrix a = 1 + X :=
    elementaryMatrix_product _ _ (elementaryMatrix_transvection _ _ _ _)
      (elementaryMatrix_transvection _ _ _ _) (by simp [hij])
  have hb : elementaryMatrix b = 1 + Y :=
    elementaryMatrix_product _ _ (elementaryMatrix_transvection _ _ _ _)
      (elementaryMatrix_transvection _ _ _ _) (by simp [hjk])
  refine trivial_of_commutators φ g a b (transvection i j hij p) hg ha hb
    (elementaryMatrix_transvection _ _ _ _) ?_ ?_ (single_mul_self_eq_zero _ _ hij p)
    ?_ ?_ ?_ ?_ k j h hjk.symm hhk.symm hjh _ (w * (x * p)) hne ?_ u
  · simp [X, add_mul, mul_add, hij, hlj]
  · simp [Y, add_mul, mul_add, hjh, hjk]
  · simp [X, Y, add_mul, mul_add, hih, hik, hlh, hlk]
  · simp [Y, mul_add, hjh, hjk]
  · simp only [X, add_mul, Matrix.single_mul_mul_single]
    rw [← Matrix.single_add, hx, Matrix.single_zero]
  · simp only [Y, mul_add, Matrix.single_mul_mul_single]
    rw [← Matrix.single_add, hy, Matrix.single_zero]
  · rw [mul_assoc]
    simp [X, Y, add_mul, hil.symm]

end

end B0187
