module

public import B0176.Series.DegreewiseSplitting

@[expose] public section

noncomputable section

namespace B0176.Series

universe u w

variable {B : Type u} [CommRing B] {X : Type w}

theorem letter_mem_degreewiseFinite (x : X) : letter x ∈ degreewiseFinite B X := by
  intro n
  refine (Set.finite_singleton [x]).subset fun w hw => ?_
  by_contra hn
  have h : w ≠ [x] := hn
  exact hw.2 (by simp [letter, h])

theorem not_regular_degreewise_letter [Nontrivial B] (x : X) :
    ¬ WeakDimensionLEZero (degreewiseFinite B X) := by
  intro h
  let L : degreewiseFinite B X := ⟨letter x, letter_mem_degreewiseFinite _⟩
  obtain ⟨D, hD⟩ := h (Matrix.of fun (_ _ : Fin 1) => L)
  have he := congrArg includeMatrix hD
  rw [includeMatrix_mul, includeMatrix_mul] at he
  have h1 := congrFun (congrFun he 0) 0
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1
  change letter x * (includeMatrix D 0 0) * letter x = letter x at h1
  have h2 := congrArg (fun f : Series B X => f.coeff [x]) h1
  simp only [coeff_mul_letter_singleton, coeff_letter_mul_nil] at h2
  have h3 : (letter (B := B) x).coeff [x] = 1 := by simp [letter]
  rw [h3] at h2
  exact zero_ne_one h2

theorem not_weakDimensionLEOne_degreewise [IsDomain B] (x : X) {a : B}
    (ha : a ≠ 0) (hu : ¬ IsUnit a) : ¬ WeakDimensionLEOne (degreewiseFinite B X) := by
  intro h
  let L : degreewiseFinite B X := ⟨letter x, letter_mem_degreewiseFinite _⟩
  let c : degreewiseFinite B X := ⟨C a, C_mem_degreewiseFinite _⟩
  let A' : Mat (degreewiseFinite B X) 1 2 := !![c, L]
  let R' : Mat (degreewiseFinite B X) 2 1 := !![L; -c]
  let A : Mat (Series B X) 1 2 := !![C a, letter x]
  let R : Mat (Series B X) 2 1 := !![letter x; -C a]
  have hA : includeMatrix A' = A := by
    refine Matrix.ext fun i j => ?_
    fin_cases i
    fin_cases j <;> rfl
  have hR : includeMatrix R' = R := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> rfl
  have hAR : A' * (1 : Mat (degreewiseFinite B X) 2 2) * R' = 0 := by
    apply includeMatrix_injective
    rw [Matrix.mul_one, includeMatrix_mul, includeMatrix_zero, hA, hR]
    refine Matrix.ext fun i k => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim k 0, Matrix.mul_apply, Fin.sum_univ_two]
    show C a * letter x + letter x * -C a = 0
    rw [mul_neg, C_mul_comm, add_neg_cancel]
  obtain ⟨l, U', D', h1, h2⟩ := h A' 2 1 1 R' hAR
  let U := includeMatrix U'
  let D := includeMatrix D'
  have he1 : A * (1 : Mat (Series B X) 2 2) = A * U * D := by
    have := congrArg includeMatrix h1
    rw [includeMatrix_mul, includeMatrix_one, includeMatrix_mul, includeMatrix_mul, hA] at this
    exact this
  have he2 : D * R = 0 := by
    have := congrArg includeMatrix h2
    rw [includeMatrix_mul, hR, includeMatrix_zero] at this
    exact this
  have hD : ∀ k, (D k 0).coeff [] = (D k 1).coeff [x] * a := by
    intro k
    have h1 : (D * R) k 0 = 0 := by rw [he2, Matrix.zero_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
    have h1' : D k 0 * letter x + D k 1 * -C a = 0 := h1
    rw [mul_neg, add_neg_eq_zero] at h1'
    have h3 : (D k 0 * letter x).coeff [x] = (D k 1 * C a).coeff [x] := by rw [h1']
    rw [coeff_mul_letter_singleton, coeff_mul_C] at h3
    exact h3
  have hy : ∀ k, ((A * U) 0 k).coeff [] = a * (U 0 k).coeff [] := by
    intro k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    show (C a * U 0 k + letter x * U 1 k).coeff [] = a * (U 0 k).coeff []
    rw [coeff_add, coeff_C_mul, coeff_letter_mul_nil, add_zero]
  have h00 : C a = ∑ k, (A * U) 0 k * D k 0 := by
    have := congrFun (congrFun he1 0) 0
    rw [Matrix.mul_one, Matrix.mul_apply] at this
    exact this
  have hc := congrArg constantCoeff h00
  rw [constantCoeff_C, map_sum] at hc
  simp only [map_mul, constantCoeff_apply, hy, hD] at hc
  have hsum : ∑ k, a * (U 0 k).coeff [] * ((D k 1).coeff [x] * a) =
      a * (a * ∑ k, (U 0 k).coeff [] * (D k 1).coeff [x]) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum] at hc
  have h1 : a * ∑ k, (U 0 k).coeff [] * (D k 1).coeff [x] = 1 := by
    have h2 : a * 1 = a * (a * ∑ k, (U 0 k).coeff [] * (D k 1).coeff [x]) := by
      rw [mul_one]
      exact hc
    exact (mul_left_cancel₀ ha h2).symm
  exact hu ⟨⟨a, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

def finiteEquiv [IsEmpty X] : degreewiseFinite B X ≃+* Series B X :=
  RingEquiv.ofBijective (degreewiseFinite B X).subtype ⟨Subtype.val_injective, fun f => by
    have he : f = C (f.coeff []) := constantRingEquiv.injective
      (constantCoeff_C (X := X) (f.coeff [])).symm
    exact ⟨⟨f, by rw [he]; exact C_mem_degreewiseFinite _⟩, rfl⟩⟩

open scoped Classical in
theorem hasWeakGlobalDimension_degreewiseFinite (B : Type u) [CommRing B] [IsDomain B]
    [IsPrincipalIdealRing B] (X : Type w) :
    HasWeakGlobalDimension (degreewiseFinite B X)
      ((if IsField B then 0 else 1) + (if Nonempty X then 1 else 0)) := by
  by_cases hB : IsField B <;> by_cases hX : Nonempty X
  · simp only [hB, hX, ↓reduceIte]
    let _ : Field B := hB.toField
    obtain ⟨x⟩ := hX
    exact Or.inr (Or.inl ⟨rfl, weakDimensionLEOne_degreewiseFinite,
      not_regular_degreewise_letter x⟩)
  · simp only [hB, hX, ↓reduceIte]
    have : IsEmpty X := not_nonempty_iff.mp hX
    let _ : Field B := hB.toField
    exact Or.inl ⟨rfl, WeakDimensionLEZero.of_ringEquiv (finiteEquiv.trans constantRingEquiv).symm
      (weakDimensionLEZero_field B)⟩
  · simp only [hB, hX, ↓reduceIte]
    obtain ⟨x⟩ := hX
    obtain ⟨a, ha, hu⟩ := exists_ne_zero_not_isUnit hB
    exact Or.inr (Or.inr ⟨rfl, weakDimensionLETwo_of_hasFreeRightKernels
      hasFreeRightKernels_degreewiseFinite,
      not_weakDimensionLEOne_degreewise x ha hu⟩)
  · simp only [hB, hX, ↓reduceIte]
    have : IsEmpty X := not_nonempty_iff.mp hX
    obtain ⟨a, ha, hu⟩ := exists_ne_zero_not_isUnit hB
    exact Or.inr (Or.inl ⟨rfl, WeakDimensionLEOne.of_ringEquiv
      (finiteEquiv.trans constantRingEquiv).symm
      (weakDimensionLEOne_principal B), fun h =>
        not_weakDimensionLEZero_of_not_isUnit (X := X) ha hu
          (WeakDimensionLEZero.of_ringEquiv finiteEquiv h)⟩)

end B0176.Series
