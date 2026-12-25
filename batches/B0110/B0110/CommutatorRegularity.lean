module

public import B0110.LogarithmSeries
public import B0110.HermitianCoordinates

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Positivity

variable {T : Type} [Fintype T] [DecidableEq T]

theorem exists_posSemidef_sub_smul_one {A : Matrix T T ℂ} (hA : A.PosDef) :
    ∃ m : ℝ, 0 < m ∧ (A - (m : ℂ) • 1).PosSemidef := by
  rcases isEmpty_or_nonempty T with hT | hT
  · refine ⟨1, one_pos, ?_⟩
    have h0 : A - ((1 : ℝ) : ℂ) • 1 = 0 := by
      ext i
      exact isEmptyElim i
    rw [h0]
    exact PosSemidef.zero
  set m := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
  have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun j _ => hA.eigenvalues_pos j
  have hmj : ∀ j, m ≤ hA.isHermitian.eigenvalues j :=
    fun j => Finset.inf'_le _ (Finset.mem_univ j)
  refine ⟨m, hm, posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => ?_⟩⟩
  · refine hA.isHermitian.sub ?_
    unfold IsHermitian
    rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  · have hlow := re_star_dotProduct_mulVec_ge hA.isHermitian hmj x
    have hval : star x ⬝ᵥ ((A - (m : ℂ) • 1) *ᵥ x) =
        star x ⬝ᵥ (A *ᵥ x) - (m : ℂ) * (sqNorm x : ℂ) := by
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        star_dotProduct_self_eq]
    rw [hval]
    refine Complex.le_def.2 ⟨?_, ?_⟩
    · rw [Complex.zero_re, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
      linarith
    · rw [Complex.zero_im, Complex.sub_im, ← Complex.ofReal_mul, Complex.ofReal_im,
        im_star_dotProduct_mulVec_eq_zero hA.isHermitian, sub_zero]

omit [DecidableEq T] in
theorem posDef_add_of_posSemidef {R C : Matrix T T ℂ} (hR : R.PosSemidef) (hC : C.PosDef) :
    (R + C).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨hR.isHermitian.add hC.isHermitian, fun x hx => ?_⟩
  rw [add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos ((posSemidef_iff_dotProduct_mulVec.1 hR).2 x)
    (hC.dotProduct_mulVec_pos hx)

end Positivity

section Marginals

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem posDef_reducedMatrix (hd : ∀ i, 2 ≤ d i) (S : Finset κ) {ρ : Matrix (Idx d) (Idx d) ℂ}
    (hρ : ρ.PosDef) : (reducedMatrix S ρ).PosDef := by
  obtain ⟨m, hm, hpsd⟩ := exists_posSemidef_sub_smul_one hρ
  have hD : (∏ i : {i // i ∉ S}, (d i.1 : ℂ)) = ((outDim d S : ℝ) : ℂ) := by
    unfold outDim
    push_cast
    rfl
  have h : reducedMatrix S ρ =
      reducedMatrix S (ρ - (m : ℂ) • 1) + ((m * outDim d S : ℝ) : ℂ) • 1 := by
    conv_lhs => rw [← sub_add_cancel ρ ((m : ℂ) • 1)]
    rw [reducedMatrix_add, reducedMatrix_smul, reducedMatrix_one, hD, smul_smul]
    push_cast
    rfl
  rw [h]
  exact posDef_add_of_posSemidef (B0031.margOf_posSemidef (idxEquiv S) hpsd)
    (posDef_smul_one (mul_pos hm (outDim_pos hd S)))

def tensorOneLinearMap (S : Finset κ) :
    Matrix (IdxIn d S) (IdxIn d S) ℂ →ₗ[ℂ] Matrix (Idx d) (Idx d) ℂ where
  toFun := tensorOne S
  map_add' := tensorOne_add S
  map_smul' := tensorOne_smul S

def reducedMatrixLinearMap (S : Finset κ) :
    Matrix (Idx d) (Idx d) ℂ →ₗ[ℂ] Matrix (IdxIn d S) (IdxIn d S) ℂ where
  toFun := reducedMatrix S
  map_add' := reducedMatrix_add S
  map_smul' := reducedMatrix_smul S

def commutatorFormula (X Y : Finset κ) (aX aY : ℝ) (ρ : Matrix (Idx d) (Idx d) ℂ) : ℂ :=
  -Complex.I * ((tensorOne X (logSeries aX (reducedMatrix X ρ)) * ρ -
      ρ * tensorOne X (logSeries aX (reducedMatrix X ρ))) *
    tensorOne Y (logSeries aY (reducedMatrix Y ρ))).trace

end Marginals

section LocalFormula

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem differentiableOn_comp_linearMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →ₗ[ℂ] F)
    {g : ℂ → E} {s : Set ℂ} (hg : DifferentiableOn ℂ g s) :
    DifferentiableOn ℂ (fun z => f (g z)) s := by
  have h := (LinearMap.toContinuousLinearMap f).differentiable.comp_differentiableOn hg
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap'] using h

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem exists_formula_aux (hd : ∀ i, 2 ≤ d i) (X Y : Finset κ)
    {ρ₁ : Matrix (Idx d) (Idx d) ℂ} (hρ₁ : ρ₁.PosDef) :
    ∃ (N : Set (Matrix (Idx d) (Idx d) ℂ)) (G : Matrix (Idx d) (Idx d) ℂ → ℂ), IsOpen N ∧
      ρ₁ ∈ N ∧ ContinuousOn G N ∧
      (∀ ρ ∈ N, ρ.IsHermitian → mixedModularCommutator X Y ρ = G ρ) ∧
      ∀ M₀ H : Matrix (Idx d) (Idx d) ℂ,
        DifferentiableOn ℂ (fun s : ℂ => G (M₀ + s • H)) {s | M₀ + s • H ∈ N} := by
  obtain ⟨UX, aX, qX, h1X, h2X, haX, hq0X, hqX, hmX⟩ :=
    exists_logSeriesDomain (posDef_reducedMatrix hd X hρ₁)
  obtain ⟨UY, aY, qY, h1Y, h2Y, haY, hq0Y, hqY, hmY⟩ :=
    exists_logSeriesDomain (posDef_reducedMatrix hd Y hρ₁)
  have hcX := (reducedMatrixLinearMap (d := d) X).continuous_of_finiteDimensional
  have hcY := (reducedMatrixLinearMap (d := d) Y).continuous_of_finiteDimensional
  refine ⟨{ρ | reducedMatrix X ρ ∈ logSeriesDomain UX aX qX ∧
      reducedMatrix Y ρ ∈ logSeriesDomain UY aY qY}, commutatorFormula X Y aX aY,
    ((isOpen_logSeriesDomain UX aX qX).preimage hcX).inter
      ((isOpen_logSeriesDomain UY aY qY).preimage hcY), ⟨hmX, hmY⟩, ?_, ?_, ?_⟩
  · have hX : ContinuousOn (fun ρ : Matrix (Idx d) (Idx d) ℂ =>
        tensorOne X (logSeries aX (reducedMatrix X ρ))) {ρ | reducedMatrix X ρ ∈
          logSeriesDomain UX aX qX ∧ reducedMatrix Y ρ ∈ logSeriesDomain UY aY qY} :=
      (tensorOneLinearMap X).continuous_of_finiteDimensional.comp_continuousOn
        ((continuousOn_logSeries h1X h2X hq0X hqX).comp hcX.continuousOn fun ρ hρ => hρ.1)
    have hY : ContinuousOn (fun ρ : Matrix (Idx d) (Idx d) ℂ =>
        tensorOne Y (logSeries aY (reducedMatrix Y ρ))) {ρ | reducedMatrix X ρ ∈
          logSeriesDomain UX aX qX ∧ reducedMatrix Y ρ ∈ logSeriesDomain UY aY qY} :=
      (tensorOneLinearMap Y).continuous_of_finiteDimensional.comp_continuousOn
        ((continuousOn_logSeries h1Y h2Y hq0Y hqY).comp hcY.continuousOn fun ρ hρ => hρ.2)
    exact continuousOn_const.mul
      ((Matrix.traceLinearMap (Idx d) ℂ ℂ).continuous_of_finiteDimensional.comp_continuousOn
        (((hX.mul continuousOn_id).sub (continuousOn_id.mul hX)).mul hY))
  · intro ρ hρ hH
    unfold mixedModularCommutator commutatorFormula
    rw [matrixLog_eq_logSeries_of_mem h2X haX hqX.le (isHermitian_reducedMatrix' X hH) hρ.1,
      matrixLog_eq_logSeries_of_mem h2Y haY hqY.le (isHermitian_reducedMatrix' Y hH) hρ.2]
  · intro M₀ H
    have e : ∀ (S : Finset κ) (s : ℂ),
        reducedMatrix S (M₀ + s • H) = reducedMatrix S M₀ + s • reducedMatrix S H :=
      fun S s => by rw [reducedMatrix_add, reducedMatrix_smul]
    have hρ : DifferentiableOn ℂ (fun s : ℂ => M₀ + s • H)
        {s | M₀ + s • H ∈ {ρ | reducedMatrix X ρ ∈ logSeriesDomain UX aX qX ∧
          reducedMatrix Y ρ ∈ logSeriesDomain UY aY qY}} :=
      ((differentiable_const _).add (differentiable_id.smul_const H)).differentiableOn
    have hX : DifferentiableOn ℂ (fun s : ℂ =>
        tensorOne X (logSeries aX (reducedMatrix X (M₀ + s • H))))
        {s | M₀ + s • H ∈ {ρ | reducedMatrix X ρ ∈ logSeriesDomain UX aX qX ∧
          reducedMatrix Y ρ ∈ logSeriesDomain UY aY qY}} := by
      simp only [e]
      refine differentiableOn_comp_linearMap (tensorOneLinearMap X)
        ((differentiableOn_logSeries_line h1X h2X hq0X hqX _ _).mono fun s hs => ?_)
      have h := hs.1
      rw [e] at h
      exact h
    have hY : DifferentiableOn ℂ (fun s : ℂ =>
        tensorOne Y (logSeries aY (reducedMatrix Y (M₀ + s • H))))
        {s | M₀ + s • H ∈ {ρ | reducedMatrix X ρ ∈ logSeriesDomain UX aX qX ∧
          reducedMatrix Y ρ ∈ logSeriesDomain UY aY qY}} := by
      simp only [e]
      refine differentiableOn_comp_linearMap (tensorOneLinearMap Y)
        ((differentiableOn_logSeries_line h1Y h2Y hq0Y hqY _ _).mono fun s hs => ?_)
      have h := hs.2
      rw [e] at h
      exact h
    exact (differentiableOn_const _).mul (differentiableOn_comp_linearMap
      (Matrix.traceLinearMap (Idx d) ℂ ℂ) (((hX.mul hρ).sub (hρ.mul hX)).mul hY))

end LocalFormula

section Formula

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem exists_mixedModularCommutator_formula (hd : ∀ i, 2 ≤ d i) (X Y : Finset κ)
    {ρ₁ : Matrix (Idx d) (Idx d) ℂ} (hρ₁ : ρ₁.PosDef) :
    ∃ (N : Set (Matrix (Idx d) (Idx d) ℂ)) (G : Matrix (Idx d) (Idx d) ℂ → ℂ), IsOpen N ∧
      ρ₁ ∈ N ∧ ContinuousOn G N ∧
      (∀ ρ ∈ N, ρ.IsHermitian → mixedModularCommutator X Y ρ = G ρ) ∧
      ∀ M₀ H : Matrix (Idx d) (Idx d) ℂ,
        DifferentiableOn ℂ (fun s : ℂ => G (M₀ + s • H)) {s | M₀ + s • H ∈ N} :=
  exists_formula_aux hd X Y hρ₁

end Formula

end

end B0110
