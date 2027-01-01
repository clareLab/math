module

public import B0202.ThresholdIntegral
public import B0202.SingleTuple

@[expose] public section

namespace B0202

noncomputable section

open B0191 Statements Matrix SoficGroups
open scoped InnerProductSpace ComplexOrder

abbrev CyclicTwo := Multiplicative (ZMod 2)

def generatorTwo : CyclicTwo := Multiplicative.ofAdd 1

theorem cyclicTwo_cases (g : CyclicTwo) : g = 1 ∨ g = generatorTwo := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (Multiplicative.toAdd g) with h0 | h1
  · left
    rw [← ofAdd_toAdd g, h0, ofAdd_zero]
  · right
    rw [← ofAdd_toAdd g, h1]
    rfl

theorem generatorTwo_mul_self : generatorTwo * generatorTwo = 1 := by decide

theorem generatorTwo_ne_one : generatorTwo ≠ 1 := by decide

theorem univ_cyclicTwo : (Finset.univ : Finset CyclicTwo) = {1, generatorTwo} := by decide

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem generator_apply_twice (π : UnitaryRepresentation CyclicTwo H) (ξ : H) :
    π generatorTwo (π generatorTwo ξ) = ξ := by
  have h := congrArg (fun e : H ≃ₗᵢ[ℂ] H => e ξ) (map_mul π generatorTwo generatorTwo)
  simp only [generatorTwo_mul_self, map_one, LinearIsometryEquiv.coe_mul,
    LinearIsometryEquiv.coe_one, Function.comp_apply, id] at h
  exact h.symm

theorem fixed_add_generator (π : UnitaryRepresentation CyclicTwo H) (ξ : H) (g : CyclicTwo) :
    π g (ξ + π generatorTwo ξ) = ξ + π generatorTwo ξ := by
  rcases cyclicTwo_cases g with rfl | rfl
  · simp
  · rw [map_add, generator_apply_twice, add_comm]

def kazhdanPairTwo : KazhdanPair.{0,0} CyclicTwo where
  generators := {generatorTwo}
  kazhdanConstant := 2
  positive := two_pos
  invariant := by
    intro H _ _ _ π ξ hξ hs
    refine ⟨ξ + π generatorTwo ξ, ?_, fixed_add_generator π ξ⟩
    intro h0
    have h1 : π generatorTwo ξ - ξ = -(2 : ℂ) • ξ := by
      rw [eq_neg_of_add_eq_zero_right h0]
      module
    have h2 := hs generatorTwo (Finset.mem_singleton_self _)
    rw [h1, norm_smul, hξ, norm_neg] at h2
    norm_num at h2

def signMatrix : UnitaryMatrix 2 :=
  ⟨!![1, 0; 0, -1], by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem signMatrix_mul_self : signMatrix * signMatrix = 1 := by
  apply Subtype.ext
  change !![(1 : ℂ), 0; 0, -1] * !![(1 : ℂ), 0; 0, -1] = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def signRepresentation : CyclicTwo →* UnitaryMatrix 2 where
  toFun g := if g = 1 then 1 else signMatrix
  map_one' := by simp
  map_mul' g h := by
    rcases cyclicTwo_cases g with rfl | rfl <;> rcases cyclicTwo_cases h with rfl | rfl <;>
      simp [generatorTwo_ne_one, generatorTwo_mul_self, signMatrix_mul_self]

theorem signRepresentation_generator : signRepresentation generatorTwo = signMatrix := by
  simp [signRepresentation, generatorTwo_ne_one]

def diagonalProjection : ComplexMatrix 2 := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

theorem commutatorEnergy_sign (X : ComplexMatrix 2) :
    Spectral.commutatorEnergy (fun s : (Finset.univ : Finset CyclicTwo) =>
      (signRepresentation s).val) X =
        (Complex.normSq (X 0 1) + Complex.normSq (X 1 0)) / 4 := by
  unfold Spectral.commutatorEnergy
  rw [Finset.sum_coe_sort Finset.univ (fun g => Spectral.hilbertSchmidtSq
    ((signRepresentation g).val * X - X * (signRepresentation g).val)), univ_cyclicTwo,
    Finset.sum_pair generatorTwo_ne_one.symm, map_one, signRepresentation_generator]
  simp only [Fintype.card_coe, Fintype.card_fin]
  change (Spectral.hilbertSchmidtSq (1 * X - X * 1) + Spectral.hilbertSchmidtSq
    (!![(1 : ℂ), 0; 0, -1] * X - X * !![(1 : ℂ), 0; 0, -1])) / (4 * Fintype.card CyclicTwo * 2) = _
  rw [show Fintype.card CyclicTwo = 2 from rfl]
  simp only [Spectral.hilbertSchmidtSq, Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply,
    one_mul, mul_one, sub_self]
  simp
  ring_nf
  simp only [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofNat]
  ring

theorem hermitian_entry {f : ComplexMatrix 2} (hf : star f = f) : f 1 0 = star (f 0 1) := by
  have h := congrFun (congrFun hf 1) 0
  rw [star_apply] at h
  exact h.symm

theorem commutatorEnergy_sign_hermitian {f : ComplexMatrix 2} (hf : star f = f) :
    Spectral.commutatorEnergy (fun s : (Finset.univ : Finset CyclicTwo) =>
      (signRepresentation s).val) f = Complex.normSq (f 0 1) / 2 := by
  rw [commutatorEnergy_sign, hermitian_entry hf, Complex.star_def, Complex.normSq_conj]
  ring

theorem diagonalProjection_projection :
    star diagonalProjection = diagonalProjection ∧
      diagonalProjection * diagonalProjection = diagonalProjection := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [diagonalProjection, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem norm_diagonalProjection : ‖matrixVector diagonalProjection‖ ^ 2 = 1 / 2 := by
  rw [matrixVector_norm_sq]
  simp [diagonalProjection, Fin.sum_univ_two]
  norm_num

theorem commutatorEnergy_diagonalProjection :
    Spectral.commutatorEnergy (fun s : (Finset.univ : Finset CyclicTwo) =>
      (signRepresentation s).val) diagonalProjection = 1 / 8 := by
  rw [commutatorEnergy_sign_hermitian diagonalProjection_projection.1]
  simp [diagonalProjection]
  norm_num

theorem dist_diagonalProjection {f : ComplexMatrix 2} (hf : star f = f) (hf' : f * f = f) :
    ‖matrixVector (f - diagonalProjection)‖ ^ 2 = 1 / 2 - (f 0 1).re := by
  rw [projection_sub_sq hf, matrixVector_projection_sq hf hf', norm_diagonalProjection]
  have h10 := hermitian_entry hf
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, diagonalProjection]
  simp [h10]
  ring

theorem projection_two_eq_zero {q : ComplexMatrix 2} (hq : star q = q) (hq' : q * q = q)
    (h : ‖matrixVector q‖ ^ 2 < 1 / 2) : q = 0 := by
  have hH : q.IsHermitian := hq
  have ht := hH.trace_eq_sum_eigenvalues
  rw [Fin.sum_univ_two] at ht
  have hr := congrArg Complex.re ht
  simp only [Complex.add_re] at hr
  rw [matrixVector_projection_sq hq hq', hr] at h
  apply eq_zero_of_matrixVector_sq
  rw [matrixVector_projection_sq hq hq', hr]
  rcases Spectral.eigenvalues_eq_zero_or_one hH hq' 0 with h0 | h0 <;>
    rcases Spectral.eigenvalues_eq_zero_or_one hH hq' 1 with h1 | h1 <;>
    rw [h0, h1] at h ⊢
  · norm_num
  all_goals norm_num at h

def signCharacter : UnitaryRepresentation CyclicTwo ℂ where
  toFun g := if g = 1 then 1 else LinearIsometryEquiv.neg ℂ
  map_one' := by simp
  map_mul' g h := by
    rcases cyclicTwo_cases g with rfl | rfl <;> rcases cyclicTwo_cases h with rfl | rfl <;>
      simp [generatorTwo_ne_one, generatorTwo_mul_self]
    ext1 x
    simp [LinearIsometryEquiv.coe_neg]

theorem signCharacter_one : signCharacter 1 = 1 := map_one signCharacter

theorem signCharacter_generator (y : ℂ) : signCharacter generatorTwo y = -y := by
  simp [signCharacter, generatorTwo_ne_one, LinearIsometryEquiv.coe_neg]

theorem gapPair_univ : IsGapPair (Finset.univ : Finset CyclicTwo) (1 / 2) := by
  refine ⟨Finset.univ_nonempty, by norm_num, ?_⟩
  intro H _ _ _ π ξ hξ
  have hη := hξ (ξ + π generatorTwo ξ) (fixed_add_generator π ξ)
  rw [inner_add_left] at hη
  have hr := congrArg Complex.re hη
  rw [Complex.add_re, re_inner_self, Complex.zero_re] at hr
  have hs := norm_sub_sq (𝕜 := ℂ) (π generatorTwo ξ) ξ
  rw [LinearIsometryEquiv.norm_map, RCLike.re_to_complex] at hs
  rw [univ_cyclicTwo, Finset.sum_pair generatorTwo_ne_one.symm, map_one π,
    LinearIsometryEquiv.coe_one, id, sub_self, norm_zero, Finset.card_pair
    generatorTwo_ne_one.symm]
  norm_num
  nlinarith

theorem gapPair_univ_le {κ : ℝ} (h : IsGapPair (Finset.univ : Finset CyclicTwo) κ) :
    κ ≤ 1 / 2 := by
  have hi : ∀ y : ℂ, (∀ g, signCharacter g y = y) → ⟪y, (1 : ℂ)⟫_ℂ = 0 := by
    intro y hy
    have h1 := hy generatorTwo
    rw [signCharacter_generator] at h1
    have : y = 0 := by linear_combination -h1 / 2
    rw [this, inner_zero_left]
  have hg := h.2.2 ℂ signCharacter 1 hi
  rw [univ_cyclicTwo, Finset.sum_pair generatorTwo_ne_one.symm, signCharacter_one,
    LinearIsometryEquiv.coe_one, id, sub_self, norm_zero, Finset.card_pair
    generatorTwo_ne_one.symm, signCharacter_generator] at hg
  norm_num at hg
  linarith

theorem lower_bound_diagonalProjection {α : ℝ} {f : ComplexMatrix 2} (hf : star f = f)
    (hf' : f * f = f) (hE : Complex.normSq (f 0 1) / 2 ≤ α * (1 / 2)) :
    (2 - 4 * Real.sqrt α) * (1 / 8) ≤ 1 / 2 * ‖matrixVector (f - diagonalProjection)‖ ^ 2 := by
  rw [dist_diagonalProjection hf hf']
  have h1 : (f 0 1).re ≤ Real.sqrt α := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [sq]
    linarith [Complex.re_sq_le_normSq (f 0 1)]
  linarith

def OptimalConstant : Prop :=
  ∃ (Q : SoficGroups.KazhdanPair.{0,0} (Multiplicative (ZMod 2)))
    (U : Multiplicative (ZMod 2) →* UnitaryMatrix 2),
    Q.generators = {Multiplicative.ofAdd 1} ∧ Q.kazhdanConstant = 2 ∧
    (U (Multiplicative.ofAdd 1)).val = !![1, 0; 0, -1] ∧
    let S : Finset (Multiplicative (ZMod 2)) := Finset.univ
    let E := fun x : ComplexMatrix 2 => Spectral.commutatorEnergy (fun s : S => (U s).val) x
    let p : ComplexMatrix 2 := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
    IsGapPair S (1 / 2) ∧ (∀ κ : ℝ, IsGapPair S κ → κ ≤ 1 / 2) ∧
    star p = p ∧ p * p = p ∧ E p = 1 / 8 ∧ ‖matrixVector p‖ ^ 2 = 1 / 2 ∧
    (∀ α : ℝ, 0 < α → ∀ f : ComplexMatrix 2, star f = f → f * f = f →
      E f ≤ α * ‖matrixVector p‖ ^ 2 →
      (2 - 4 * Real.sqrt α) * E p ≤ 1 / 2 * ‖matrixVector (f - p)‖ ^ 2) ∧
    (∀ α : ℝ, 0 < α → α ≤ 1 / 4 → ∃ f : ComplexMatrix 2, star f = f ∧ f * f = f ∧
      E f = α * ‖matrixVector p‖ ^ 2 ∧
      1 / 2 * ‖matrixVector (f - p)‖ ^ 2 = (2 - 4 * Real.sqrt α) * E p) ∧
    (∀ f : ComplexMatrix 2, star f = f → f * f = f →
      (U (Multiplicative.ofAdd 1)).val * f = f * (U (Multiplicative.ofAdd 1)).val →
      1 / 2 * ‖matrixVector (f - p)‖ ^ 2 = 2 * E p) ∧
    ∀ ε C : ℝ, ε < 1 / 2 →
      (∀ α : ℝ, 0 < α → HasImprovement (fun s : S => U s) (1 / 2) α ε C) → 2 ≤ C

theorem optimalConstant : OptimalConstant := by
  refine ⟨kazhdanPairTwo, signRepresentation, rfl, rfl, ?_, ?_⟩
  · change (signRepresentation generatorTwo).val = _
    rw [signRepresentation_generator]
    rfl
  intro S E p
  have hEf (f : ComplexMatrix 2) (hf : star f = f) : E f = Complex.normSq (f 0 1) / 2 :=
    commutatorEnergy_sign_hermitian hf
  have hp : p = diagonalProjection := rfl
  have hEp : E p = 1 / 8 := commutatorEnergy_diagonalProjection
  have hτ : ‖matrixVector p‖ ^ 2 = 1 / 2 := norm_diagonalProjection
  refine ⟨gapPair_univ, fun κ h => gapPair_univ_le h, diagonalProjection_projection.1,
    diagonalProjection_projection.2, hEp, hτ, ?_, ?_, ?_, ?_⟩
  · intro α hα f hf hf' hE
    rw [hEf f hf, hτ] at hE
    rw [hEp, hp]
    exact lower_bound_diagonalProjection hf hf' hE
  · intro α hα hα4
    set s := Real.sqrt (1 - 4 * α)
    set b := Real.sqrt α
    have hs2 : (s : ℂ) * s = 1 - 4 * α := by
      have := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 1 - 4 * α)
      exact_mod_cast this
    have hb2 : (b : ℂ) * b = α := by
      have := Real.mul_self_sqrt hα.le
      exact_mod_cast this
    let f : ComplexMatrix 2 := !![(1 + (s : ℂ)) / 2, (b : ℂ); (b : ℂ), (1 - (s : ℂ)) / 2]
    have hf : star f = f := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f, Complex.conj_ofReal]
    have hf' : f * f = f := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [f, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
          | ring1
          | linear_combination (1 / 4 : ℂ) * hs2 + hb2
    have hf01 : f 0 1 = (b : ℂ) := rfl
    refine ⟨f, hf, hf', ?_, ?_⟩
    · rw [hEf f hf, hτ, hf01, Complex.normSq_ofReal, Real.mul_self_sqrt hα.le]
      ring
    · rw [hEp, hp, dist_diagonalProjection hf hf', hf01, Complex.ofReal_re]
      ring
  · intro f hf hf' hc
    have hc' : signMatrix.val * f = f * signMatrix.val := by
      rw [← signRepresentation_generator]
      exact hc
    have h01 : f 0 1 = 0 := by
      have h := congrFun (congrFun hc' 0) 1
      simp [signMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h
      linear_combination h / 2
    rw [hEp, hp, dist_diagonalProjection hf hf', h01]
    norm_num
  · intro ε C hε hC
    by_contra hlt
    push Not at hlt
    set α := ((2 - C) / 8) ^ 2 with hαdef
    have hα : 0 < α := pow_pos (by linarith) 2
    obtain ⟨r, hr, hr', hrb, hh⟩ := hC α hα
    have hr1 : r = 1 := by
      have hq := projection_two_eq_zero (q := 1 - r) (by rw [star_sub, star_one, hr])
        (by rw [sub_mul, one_mul, mul_sub, mul_one, hr', sub_self, sub_zero]) (hrb.trans_lt hε)
      exact (sub_eq_zero.mp hq).symm
    obtain ⟨f, hf, hf', -, hκ, hEf'⟩ := hh p diagonalProjection_projection.1
      diagonalProjection_projection.2 (by rw [hr1, one_mul])
    have hκ' : 1 / 2 * ‖matrixVector (f - diagonalProjection)‖ ^ 2 ≤ C * (1 / 8) := by
      rw [← hEp]
      exact hκ
    have hE' : Complex.normSq (f 0 1) / 2 ≤ α * (1 / 2) := by
      rw [← hEf f hf, ← hτ]
      exact hEf'
    have hlow := lower_bound_diagonalProjection hf hf' hE'
    have hsq : Real.sqrt α = (2 - C) / 8 := Real.sqrt_sq (by linarith)
    rw [hsq] at hlow
    linarith

end

end B0202
