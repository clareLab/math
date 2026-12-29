module

public import B0176.Series.FieldKernel
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

namespace B0176

open Matrix

universe u v w

section Transport

variable {S : Type u} {T : Type v} [Ring S] [Ring T]

theorem WeakDimensionLEZero.of_ringEquiv (e : S ≃+* T) (h : WeakDimensionLEZero S) :
    WeakDimensionLEZero T := by
  intro a b A
  obtain ⟨D, hD⟩ := h (A.map e.symm)
  refine ⟨D.map e, ?_⟩
  rw [← map_symm_map e A, ← Matrix.map_mul, ← Matrix.map_mul, hD]

theorem WeakDimensionLEOne.of_ringEquiv (e : S ≃+* T) (h : WeakDimensionLEOne S) :
    WeakDimensionLEOne T := by
  intro a b A m n Z R hZR
  obtain ⟨l, U, D, h1, h2⟩ := h (A.map e.symm) m n (Z.map e.symm) (R.map e.symm) (by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hZR, Matrix.map_zero _ (map_zero e.symm)])
  refine ⟨l, U.map e, D.map e, ?_, ?_⟩
  · calc A * Z = ((A.map e.symm) * (Z.map e.symm)).map e := by
          rw [Matrix.map_mul, map_symm_map, map_symm_map]
      _ = ((A.map e.symm) * U * D).map e := by rw [h1]
      _ = A * U.map e * D.map e := by rw [Matrix.map_mul, Matrix.map_mul, map_symm_map]
  · rw [← map_symm_map e R, ← Matrix.map_mul, h2, Matrix.map_zero _ (map_zero e)]

end Transport

theorem weakDimensionLEZero_field (K : Type u) [Field K] : WeakDimensionLEZero K := by
  intro a b A
  let f := Matrix.toLin' A
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨G, hG⟩ := LinearMap.exists_extend g
  refine ⟨LinearMap.toMatrix' G, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply]
  have h1 : G (f x) = g ⟨f x, LinearMap.mem_range_self f x⟩ := by
    rw [← hG]
    rfl
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hg ⟨f x, LinearMap.mem_range_self f x⟩)
  show f (G (f x)) = f x
  rw [h1]
  simpa using h2

theorem weakDimensionLEOne_principal (B : Type u) [CommRing B] [IsDomain B]
    [IsPrincipalIdealRing B] : WeakDimensionLEOne B := by
  intro a b A m n Z R hZR
  obtain ⟨k, e⟩ := Submodule.basisOfPid (Pi.basisFun B (Fin a))
    (LinearMap.range (Matrix.mulVecLin A))
  have hu : ∀ j, ∃ y, A *ᵥ y = (e j : Fin a → B) := fun j => LinearMap.mem_range.mp (e j).2
  choose y hy using hu
  let E : Mat B a k := Matrix.of fun i j => (e j : Fin a → B) i
  let U₀ : Mat B b k := Matrix.of fun i j => y j i
  have hAU : A * U₀ = E := Matrix.ext fun i j => by
    have := congrFun (hy j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, U₀, E] using this
  have hmem : ∀ t : Fin b, A *ᵥ Pi.single t 1 ∈ LinearMap.range (Matrix.mulVecLin A) :=
    fun t => LinearMap.mem_range_self (Matrix.mulVecLin A) _
  let G : Mat B k b := Matrix.of fun j t => e.repr ⟨_, hmem t⟩ j
  have hEG : A = E * G := by
    refine Matrix.ext fun i t => ?_
    have h := congrArg Subtype.val (e.sum_repr ⟨_, hmem t⟩)
    rw [Submodule.coe_sum] at h
    have h' := congrFun h i
    simp only [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h'
    have hA1 : (A *ᵥ Pi.single t 1) i = A i t := by
      rw [Matrix.mulVec_single_one]
      rfl
    rw [Matrix.mul_apply]
    exact ((h'.trans hA1).symm.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _))
  have hEinj : ∀ g : Fin k → B, E *ᵥ g = 0 → g = 0 := by
    intro g hg
    have h : ∑ j, g j • e j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      rw [Series.mulVec_eq_sum_smul] at hg
      simpa [E] using hg
    exact funext fun j => Fintype.linearIndependent_iff.mp e.linearIndependent g h j
  refine ⟨k, U₀, G * Z, ?_, ?_⟩
  · rw [hAU]
    conv_lhs => rw [hEG]
    rw [Matrix.mul_assoc]
  · have e1 : E * (G * Z * R) = 0 := by
      rw [← hZR]
      conv_rhs => rw [hEG]
      simp only [Matrix.mul_assoc]
    refine Matrix.ext fun j s => ?_
    have h1 := hEinj (fun j => (G * Z * R) j s) (funext fun i => by
      have := congrFun (congrFun e1 i) s
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this)
    exact congrFun h1 j

namespace Series

variable {B : Type u} {X : Type w}

def constantRingEquiv [Ring B] [IsEmpty X] : Series B X ≃+* B :=
  RingEquiv.ofBijective constantCoeff ⟨fun f g h => by
    ext w
    have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons x _ => exact isEmptyElim x
    subst hw
    exact h, fun b => ⟨C b, constantCoeff_C b⟩⟩

theorem not_weakDimensionLEZero_of_not_isUnit [CommRing B] {a : B} (ha : a ≠ 0)
    (hu : ¬ IsUnit a) [IsDomain B] : ¬ WeakDimensionLEZero (Series B X) := by
  intro h
  obtain ⟨D, hD⟩ := h (Matrix.of fun (_ _ : Fin 1) => (C a : Series B X))
  have h1 := congrFun (congrFun hD 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.of_apply] at h1
  have h2 := congrArg constantCoeff h1
  rw [map_mul, map_mul, constantCoeff_C] at h2
  apply hu
  have h3 : a * (constantCoeff (D 0 0) * a - 1) = 0 := by
    rw [mul_sub, ← mul_assoc, h2, mul_one, sub_self]
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 ha
  · have h5 : a * constantCoeff (D 0 0) = 1 := by rw [mul_comm]; exact sub_eq_zero.mp h4
    exact ⟨⟨a, _, h5, by rw [mul_comm]; exact h5⟩, rfl⟩

theorem exists_ne_zero_not_isUnit [CommRing B] [IsDomain B] (h : ¬ IsField B) :
    ∃ a : B, a ≠ 0 ∧ ¬ IsUnit a := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  exact h ⟨exists_pair_ne B, mul_comm, fun ha => by
    obtain ⟨v, hv⟩ := hc _ ha
    exact ⟨↑v⁻¹, by rw [← hv, Units.mul_inv]⟩⟩

open scoped Classical in
theorem hasWeakGlobalDimension_principal (B : Type u) [CommRing B] [IsDomain B]
    [IsPrincipalIdealRing B] (X : Type w) :
    HasWeakGlobalDimension (Series B X)
      ((if IsField B then 0 else 1) + (if Nonempty X then 1 else 0)) := by
  by_cases hB : IsField B <;> by_cases hX : Nonempty X
  · simp only [hB, hX, ↓reduceIte]
    let _ : Field B := hB.toField
    obtain ⟨x⟩ := hX
    exact Or.inr (Or.inl ⟨rfl, weakDimensionLEOne, not_weakDimensionLEZero_of_letter x⟩)
  · simp only [hB, hX, ↓reduceIte]
    have : IsEmpty X := not_nonempty_iff.mp hX
    let _ : Field B := hB.toField
    exact Or.inl ⟨rfl, WeakDimensionLEZero.of_ringEquiv constantRingEquiv.symm
      (weakDimensionLEZero_field B)⟩
  · simp only [hB, hX, ↓reduceIte]
    obtain ⟨x⟩ := hX
    obtain ⟨a, ha, hu⟩ := exists_ne_zero_not_isUnit hB
    exact Or.inr (Or.inr ⟨rfl, weakDimensionLETwo_of_hasFreeRightKernels hasFreeRightKernels,
      not_weakDimensionLEOne x ha hu⟩)
  · simp only [hB, hX, ↓reduceIte]
    have : IsEmpty X := not_nonempty_iff.mp hX
    obtain ⟨a, ha, hu⟩ := exists_ne_zero_not_isUnit hB
    exact Or.inr (Or.inl ⟨rfl, WeakDimensionLEOne.of_ringEquiv constantRingEquiv.symm
      (weakDimensionLEOne_principal B), not_weakDimensionLEZero_of_not_isUnit ha hu⟩)

end Series

end B0176
