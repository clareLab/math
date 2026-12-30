module

public import B0192.CrossedProduct.Realization
public import B0192.CrossedProduct.HomogeneousUnits
public import Mathlib.Algebra.MonoidAlgebra.Basic

public section

namespace B0192.CrossedProduct

open MonoidAlgebra

universe u

variable {K G H : Type u} [DivisionRing K] [Group G] [Group H] (X : CrossedProduct K G)

theorem exists_pullback (p : H →* G) :
    ∃ (Y : CrossedProduct K H) (j : Y.R →+* MonoidAlgebra X.R H), Function.Injective j ∧
      (∀ a, j (Y.coeff a) = single 1 (X.coeff a)) ∧
      ∀ h, j (Y.unit h) = single h (X.unit (p h) : X.R) := by
  classical
  let _ := X.nontrivial
  let q : K →+* MonoidAlgebra X.R H := singleOneRingHom.comp X.coeff
  let v (h : H) : (MonoidAlgebra X.R H)ˣ :=
    ⟨single h (X.unit (p h) : X.R), single h⁻¹ ((X.unit (p h))⁻¹ : X.Rˣ).val,
      by rw [single_mul_single, mul_inv_cancel, Units.mul_inv]; rfl,
      by rw [single_mul_single, inv_mul_cancel, Units.inv_mul]; rfl⟩
  have hc (h : H) (a : K) : ∃ b, (v h).val * q a = q b * (v h).val := by
    obtain ⟨b, hb⟩ := X.conj (p h) a
    refine ⟨b, ?_⟩
    change single h (X.unit (p h) : X.R) * single 1 (X.coeff a) =
      single 1 (X.coeff b) * single h (X.unit (p h) : X.R)
    rw [single_mul_single, single_mul_single, mul_one, one_mul, hb]
  have hm (h k : H) : ∃ b, (v h).val * (v k).val = q b * (v (h * k)).val := by
    obtain ⟨b, hb⟩ := X.mul (p h) (p k)
    refine ⟨b, ?_⟩
    change single h (X.unit (p h) : X.R) * single k (X.unit (p k) : X.R) =
      single 1 (X.coeff b) * single (h * k) (X.unit (p (h * k)) : X.R)
    rw [single_mul_single, single_mul_single, one_mul, map_mul, hb]
  let t (f : H →₀ K) := f.sum fun h a => q a * (v h).val
  have he (f : H →₀ K) (h : H) : (t f).coeff h = X.coeff (f h) * X.unit (p h) := by
    change (∑ k ∈ f.support, single 1 (X.coeff (f k)) *
      single k (X.unit (p k) : X.R)).coeff h = _
    simp only [single_mul_single, one_mul, coeff_sum, Finsupp.finsetSum_apply, coeff_single]
    rw [Finset.sum_eq_single h]
    · exact Finsupp.single_eq_same
    · intro k _ hne
      exact Finsupp.single_eq_of_ne' hne
    · intro hn
      simp [Finsupp.notMem_support_iff.mp hn]
  have hi : Function.Injective t := by
    intro f g h
    ext x
    have hh := he f x
    rw [h, he, Units.mul_left_inj] at hh
    exact X.coeff.injective hh.symm
  exact exists_of_independent_units q v hc hm hi

end B0192.CrossedProduct
