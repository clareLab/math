module

public import B0176.Series.DegreewiseKernel
public import B0176.Series.PrincipalDimension

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u w

variable {B : Type u} [CommRing B] {X : Type w} {l b : ℕ}

theorem includeMatrix_one :
    includeMatrix (1 : Mat (degreewiseFinite B X) l l) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem exists_mul_eq_of_constant_one (M : Mat (degreewiseFinite B X) l l)
    (hM : coeffMatrix (includeMatrix M) [] = 1) (D : Mat (degreewiseFinite B X) l b) :
    ∃ E : Mat (degreewiseFinite B X) l b, M * E = D := by
  let U := includeMatrix M
  have hs : ∀ e : Fin l → B, ∃ d, coeffMatrix U [] *ᵥ d = e :=
    fun e => ⟨e, by rw [hM, one_mulVec]⟩
  have hi : ∀ d, coeffMatrix U [] *ᵥ d = 0 → d = 0 := by
    intro d hd
    rwa [hM, one_mulVec] at hd
  choose f hf using fun t => exists_eq_mulVec_of_surjective U hs (fun i => includeMatrix D i t)
  have hfin : ∀ j t, f t j ∈ degreewiseFinite B X := fun j t =>
    (detectsConstants_singleton U hi).mem_degreewiseFinite (fun i k => (M i k).property)
      (f := f t) (fun i => by rw [← hf]; exact (D i t).property) j
  refine ⟨Matrix.of fun j t => ⟨f t j, hfin j t⟩, includeMatrix_injective ?_⟩
  rw [includeMatrix_mul]
  exact Matrix.ext fun i t => (congrFun (hf t) i).symm

theorem eq_zero_of_constant_one (M : Mat (degreewiseFinite B X) l l)
    (hM : coeffMatrix (includeMatrix M) [] = 1) {D : Mat (degreewiseFinite B X) l b}
    (hD : M * D = 0) : D = 0 := by
  have he := congrArg includeMatrix hD
  rw [includeMatrix_mul, includeMatrix_zero] at he
  apply includeMatrix_injective
  rw [includeMatrix_zero]
  refine Matrix.ext fun i t => ?_
  have hi : ∀ d, coeffMatrix (includeMatrix M) [] *ᵥ d = 0 → d = 0 := by
    intro d hd
    rwa [hM, one_mulVec] at hd
  exact congrFun (eq_zero_of_mulVec_eq_zero _ hi (f := fun j => includeMatrix D j t)
    (funext fun k => congrFun (congrFun he k) t)) i

variable {K : Type u} [Field K]

theorem exists_left_inverse_degreewise (U : Mat (degreewiseFinite K X) b l)
    (hU : ∀ d, coeffMatrix (includeMatrix U) [] *ᵥ d = 0 → d = 0) :
    ∃ E : Mat (degreewiseFinite K X) l b, E * U = 1 := by
  let U₀ := coeffMatrix (includeMatrix U) []
  obtain ⟨g, hg⟩ := exists_comp_eq_of_ker_le (Matrix.toLin' U₀) (LinearMap.id (M := Fin l → K))
    (fun d hd => hU d hd)
  let D₀ := LinearMap.toMatrix' g
  have hD₀ : D₀ * U₀ = 1 := by
    apply Matrix.toLin'.injective
    unfold D₀
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact hg
  let D : Mat (degreewiseFinite K X) l b :=
    Matrix.of fun i j => ⟨C (D₀ i j), C_mem_degreewiseFinite _⟩
  have hM : coeffMatrix (includeMatrix (D * U)) [] = 1 := by
    rw [includeMatrix_mul, ← hD₀]
    refine Matrix.ext fun i j => ?_
    change ((includeMatrix D * includeMatrix U) i j).coeff [] = _
    rw [Matrix.mul_apply, coeff_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => coeff_C_mul (D₀ i k) _ []
  obtain ⟨E, hE⟩ := exists_mul_eq_of_constant_one _ hM D
  refine ⟨E, sub_eq_zero.mp (eq_zero_of_constant_one _ hM ?_)⟩
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, hE, Matrix.mul_one, sub_self]

theorem weakDimensionLEOne_degreewiseFinite :
    WeakDimensionLEOne (degreewiseFinite K X) := by
  intro a b A m n Z R hZR
  obtain ⟨l, U, ⟨hAU, hspan⟩, hU⟩ := degreewise_kernel A
  obtain ⟨E, hE⟩ := exists_left_inverse_degreewise U hU
  let Y := 1 - U * E
  have hAY : A * Y = A := by
    unfold Y
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAU, Matrix.zero_mul, sub_zero]
  have hYU : Y * U = 0 := by
    unfold Y
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hE, Matrix.mul_one, sub_self]
  refine ⟨b, 1, Y * Z, by rw [Matrix.mul_one, ← Matrix.mul_assoc, hAY], ?_⟩
  refine Matrix.ext fun i t => ?_
  let y : Mat (degreewiseFinite K X) b 1 := Matrix.of fun k _ => (Z * R) k t
  have hy : A * y = 0 := by
    rw [Matrix.mul_assoc] at hZR
    exact Matrix.ext fun k _ => congrFun (congrFun hZR k) t
  obtain ⟨d, hd⟩ := hspan y hy
  have he : Y * y = 0 := by rw [hd, ← Matrix.mul_assoc, hYU, Matrix.zero_mul]
  rw [Matrix.mul_assoc]
  exact congrFun (congrFun he i) 0

end B0176.Series
