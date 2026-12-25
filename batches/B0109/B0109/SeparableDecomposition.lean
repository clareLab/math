module

public import B0109.ChoiState
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0109

open Matrix B0059.Statements B0109.Statements
open scoped Kronecker ComplexOrder

def fourthRoot : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

def alternatingSign : Fin 4 → ℝ := ![1, -1, 1, -1]

theorem star_fourthRoot_mul (p : Fin 4) : star (fourthRoot p) * fourthRoot p = 1 := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  fin_cases p <;> simp [fourthRoot, hI]

theorem sum_alternatingSign_kronecker {X Y : Type} (a₁ a₂ : X → ℂ) (b₁ b₂ : Y → ℂ) :
    ∑ p, (alternatingSign p : ℂ) •
      (vecMulVec (a₁ + fourthRoot p • a₂) (star (a₁ + fourthRoot p • a₂)) ⊗ₖ
        vecMulVec (b₁ + fourthRoot p • b₂) (star (b₁ + fourthRoot p • b₂))) =
      (4 : ℂ) • (vecMulVec a₁ (star a₂) ⊗ₖ vecMulVec b₁ (star b₂) +
        vecMulVec a₂ (star a₁) ⊗ₖ vecMulVec b₂ (star b₁)) := by
  ext x y
  simp [Fin.sum_univ_four, alternatingSign, fourthRoot, kroneckerMap_apply, vecMulVec_apply]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four]
  ring

theorem star_dotProduct_add_smul {ι : Type} [Fintype ι] (a b : ι → ℂ) (ω : ℂ)
    (hω : star ω * ω = 1) (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1) (hab : star a ⬝ᵥ b = 0)
    (hba : star b ⬝ᵥ a = 0) : star (a + ω • b) ⬝ᵥ (a + ω • b) = 2 := by
  simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, ha, hb, hab, hba, smul_eq_mul]
  linear_combination hω

noncomputable def superpositionState {ι : Type} (e : Fin 4 → ι → ℂ)
    (t : Fin 4 × Fin 4 × Fin 4) :
    Matrix ι ι ℂ :=
  if t.1 = t.2.1 then vecMulVec (e t.1) (star (e t.1))
  else (1 / 2 : ℂ) • vecMulVec (e t.1 + fourthRoot t.2.2 • e t.2.1)
    (star (e t.1 + fourthRoot t.2.2 • e t.2.1))

theorem isDensityMatrix_superpositionState {ι : Type} [Fintype ι] (e : Fin 4 → ι → ℂ)
    (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0) (t : Fin 4 × Fin 4 × Fin 4) :
    IsDensityMatrix (superpositionState e t) := by
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.mpr (by norm_num)
  unfold superpositionState
  split_ifs with h
  · refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
    rw [trace_vecMulVec, dotProduct_comm, he, ite_eq_left rfl]
  · refine ⟨(posSemidef_vecMulVec_self_star _).smul hhalf, ?_⟩
    have hn := star_dotProduct_add_smul (e t.1) (e t.2.1) (fourthRoot t.2.2)
      (star_fourthRoot_mul _) (by rw [he, ite_eq_left rfl]) (by rw [he, ite_eq_left rfl])
      (by rw [he, ite_eq_right h]) (by rw [he, ite_eq_right (Ne.symm h)])
    rw [trace_smul, trace_vecMulVec, dotProduct_comm, hn, smul_eq_mul]
    norm_num

theorem isSeparable_sum {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] (p : ι → ℝ)
    (ρ : ι → Matrix X X ℂ) (τ : ι → Matrix Y Y ℂ) (hp : ∀ t, 0 ≤ p t) (hs : ∑ t, p t = 1)
    (hρ : ∀ t, IsDensityMatrix (ρ t)) (hτ : ∀ t, IsDensityMatrix (τ t)) :
    IsSeparable (∑ t, (p t : ℂ) • (ρ t ⊗ₖ τ t)) := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => p (e.symm k), fun k => ρ (e.symm k), fun k => τ (e.symm k),
    fun k => hp _, ?_, fun k => hρ _, fun k => hτ _, ?_⟩
  · rw [e.symm.sum_comp p]
    exact hs
  · exact (e.symm.sum_comp fun t => (p t : ℂ) • (ρ t ⊗ₖ τ t)).symm

noncomputable def positiveWeight (t : Fin 4 × Fin 4 × Fin 4) : ℝ :=
  if t.1 = t.2.1 then (if t.2.2 = 0 then 1 / 16 else 0)
  else (if t.2.2 = 0 ∨ t.2.2 = 2 then 1 / 32 else 0)

noncomputable def negativeWeight (t : Fin 4 × Fin 4 × Fin 4) : ℝ :=
  if t.1 = t.2.1 then 0 else (if t.2.2 = 1 ∨ t.2.2 = 3 then 1 / 24 else 0)

noncomputable def stateCoefficient (t : Fin 4 × Fin 4 × Fin 4) : ℝ :=
  if t.1 = t.2.1 then (if t.2.2 = 0 then 1 / 4 else 0) else alternatingSign t.2.2 / 8

theorem coefficient_eq (t : Fin 4 × Fin 4 × Fin 4) :
    4 * positiveWeight t - 3 * negativeWeight t = stateCoefficient t := by
  obtain ⟨j, k, p⟩ := t
  fin_cases p <;> by_cases h : j = k <;>
    norm_num [positiveWeight, negativeWeight, stateCoefficient, alternatingSign, h]

noncomputable def productState (t : Fin 4 × Fin 4 × Fin 4) :
    Matrix ((Fin 4 × Fin 4) × (Target × Target)) ((Fin 4 × Fin 4) × (Target × Target)) ℂ :=
  superpositionState diagonalBasisVector t ⊗ₖ superpositionState phaseVector t

noncomputable def positiveState :
    Matrix ((Fin 4 × Fin 4) × (Target × Target)) ((Fin 4 × Fin 4) × (Target × Target)) ℂ :=
  ∑ t, (positiveWeight t : ℂ) • productState t

noncomputable def negativeState :
    Matrix ((Fin 4 × Fin 4) × (Target × Target)) ((Fin 4 × Fin 4) × (Target × Target)) ℂ :=
  ∑ t, (negativeWeight t : ℂ) • productState t

theorem isSeparable_positiveState : IsSeparable positiveState := by
  unfold positiveState productState
  refine isSeparable_sum _ _ _ (fun t => ?_) ?_
    (isDensityMatrix_superpositionState _ star_dotProduct_diagonalBasisVector)
    (isDensityMatrix_superpositionState _ star_dotProduct_phaseVector)
  · unfold positiveWeight
    split_ifs <;> norm_num
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_four, positiveWeight]
    norm_num

theorem isSeparable_negativeState : IsSeparable negativeState := by
  unfold negativeState productState
  refine isSeparable_sum _ _ _ (fun t => ?_) ?_
    (isDensityMatrix_superpositionState _ star_dotProduct_diagonalBasisVector)
    (isDensityMatrix_superpositionState _ star_dotProduct_phaseVector)
  · unfold negativeWeight
    split_ifs <;> norm_num
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_four, negativeWeight]
    norm_num

theorem sum_stateCoefficient (j k : Fin 4) :
    ∑ p, (stateCoefficient (j, k, p) : ℂ) • productState (j, k, p) =
      (1 / 8 : ℂ) • (choiComponent j k + choiComponent k j) := by
  by_cases h : j = k
  · subst h
    simp [stateCoefficient, productState, superpositionState, choiComponent]
    module
  · simp only [stateCoefficient, productState, superpositionState, h, ite_false]
    rw [show (1 / 8 : ℂ) • (choiComponent j k + choiComponent k j) =
        (1 / 32 : ℂ) • ((4 : ℂ) • (choiComponent j k + choiComponent k j)) by module,
      choiComponent, choiComponent, ← sum_alternatingSign_kronecker, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_kronecker, kronecker_smul]
    push_cast
    module

theorem choiState_eq_sub :
    choiState controlledPhase = (4 : ℂ) • positiveState - (3 : ℂ) • negativeState := by
  have h1 : (4 : ℂ) • positiveState - (3 : ℂ) • negativeState =
      ∑ t, (stateCoefficient t : ℂ) • productState t := by
    rw [positiveState, negativeState, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← coefficient_eq t, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_ofNat]
    module
  have hs : ∑ j, ∑ k, (1 / 8 : ℂ) • choiComponent k j =
      ∑ j, ∑ k, (1 / 8 : ℂ) • choiComponent j k := Finset.sum_comm
  rw [h1, choiState_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, sum_stateCoefficient, smul_add, Finset.sum_add_distrib]
  rw [hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  module

theorem three_mem_robustness_set :
    (3 : ℝ) ∈ {s : ℝ | 0 ≤ s ∧ ∃ σ, IsSeparable σ ∧
      IsSeparable (((1 + s : ℝ) : ℂ)⁻¹ • (choiState controlledPhase + (s : ℂ) • σ))} := by
  rw [Set.mem_ofPred_eq]
  refine ⟨by norm_num, negativeState, isSeparable_negativeState, ?_⟩
  have h : (((1 + 3 : ℝ) : ℂ))⁻¹ • (choiState controlledPhase + ((3 : ℝ) : ℂ) • negativeState) =
      positiveState := by
    rw [choiState_eq_sub]
    push_cast
    module
  rw [h]
  exact isSeparable_positiveState

theorem robustness_le_three : robustness (choiState controlledPhase) ≤ 3 := by
  unfold robustness
  refine csInf_le ?_ three_mem_robustness_set
  exact ⟨0, fun s hs => hs.1⟩

end B0109
