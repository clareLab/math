module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.LinearMap

@[expose] public section

namespace B0187

noncomputable section

open LinearMap Module

universe u

variable {k : Type u} [Field k]
  {E F G H : Type u} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup H]
  [Module k E] [Module k F] [Module k G] [Module k H]

theorem exists_generalized_inverse (f : E →ₗ[k] F) :
    ∃ g : F →ₗ[k] E, f.comp (g.comp f) = f := by
  obtain ⟨p, hp⟩ := (range f).subtype.exists_leftInverse_of_injective (range f).ker_subtype
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨s.comp p, ?_⟩
  ext x
  have he : p (f x) = f.rangeRestrict x := DFunLike.congr_fun hp (f.rangeRestrict x)
  simp only [comp_apply, he]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict x))

theorem exists_factorization_of_finrank_lt [FiniteDimensional k E] [FiniteDimensional k G]
    (f : E →ₗ[k] F) (g : G →ₗ[k] H) (h : finrank k (range f) < finrank k (range g)) :
    ∃ (p : H →ₗ[k] F) (q : E →ₗ[k] G), (p.comp g).comp q = f := by
  have hr : Module.rank k (range f) < Module.rank k (range g) := by
    rw [← finrank_eq_rank, ← finrank_eq_rank]
    exact_mod_cast h
  obtain ⟨i, hi⟩ := Module.Free.exists_linearMap_injective_of_rank_lt hr
  obtain ⟨p, hp⟩ := ((range g).subtype.comp i).exists_leftInverse_of_injective
    (ker_eq_bot.mpr (Subtype.val_injective.comp hi))
  obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  refine ⟨(range f).subtype.comp p, s.comp (i.comp f.rangeRestrict), ?_⟩
  ext x
  have he : g (s (i (f.rangeRestrict x))) = (i (f.rangeRestrict x)).val :=
    congrArg Subtype.val (DFunLike.congr_fun hs (i (f.rangeRestrict x)))
  simp only [comp_apply, he]
  exact congrArg Subtype.val (DFunLike.congr_fun hp (f.rangeRestrict x))

variable {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d]

theorem exists_matrix_generalized_inverse (X : Matrix a b k) :
    ∃ Y : Matrix b a k, X * Y * X = X := by
  classical
  obtain ⟨g, hg⟩ := exists_generalized_inverse (Matrix.toLin' X)
  refine ⟨LinearMap.toMatrix' g, Matrix.toLin'.injective ?_⟩
  rw [Matrix.mul_assoc, Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hg]

omit [Fintype a] in
theorem exists_matrix_factorization (X : Matrix a b k) (Y : Matrix c d k) (h : X.rank < Y.rank) :
    ∃ (P : Matrix a c k) (Q : Matrix d b k), P * Y * Q = X := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_factorization_of_finrank_lt (Matrix.toLin' X) (Matrix.toLin' Y) h
  refine ⟨LinearMap.toMatrix' p, LinearMap.toMatrix' q, Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', hpq]

end

end B0187
