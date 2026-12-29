module

public import B0182.HostKra.CornerIntegral
public import B0182.HostKra.LowerSetIntegral

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

theorem condExp_cornerMeasure_eq_zero {n : ℕ} (u : cubeCornerIndices n)
    {S : Set (Fin n → Bool)} (ho : (fun _ => false) ∈ S)
    {f : X → ℝ} (hf : Measurable f) (hi : Integrable f (μ : Measure X))
    (hz : let ν := (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
          ν[fun c => f (c u.val) | coordinateSigma S] =ᵐ[ν] 0)
    (z : cornerSupport Γ μ n) :
    let ρ := (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X))
    ρ[fun c => f (c u) | coordinateSigma (Subtype.val ⁻¹' S)] =ᵐ[ρ] 0 := by
  classical
  intro ρ
  let T : Set (cubeCornerIndices n) := Subtype.val ⁻¹' S
  have hp := measurePreserving_eval_cornerMeasure μ E hE hcover herg u z
  have hi' : Integrable (fun c => f (c u)) ρ := hp.integrable_comp_of_integrable hi
  refine (ae_eq_condExp_of_forall_setIntegral_eq (coordinateSigma_le T) hi'
    (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero).symm
  refine setIntegral_eq_of_isPiSystem (coordinateSigma_le T) (isPiSystem_coordinateSigma mX T)
    (coordinateSigma_eq_generateFrom mX T) (univ_mem_piiUnionInter _ _)
    (integrable_zero _ ℝ ρ) hi' ?_ s hs
  intro R hR
  have hRT : MeasurableSet[coordinateSigma T] R := by
    rw [coordinateSigma_eq_generateFrom mX T]
    exact measurableSet_generateFrom hR
  have hRS : MeasurableSet[coordinateSigma S]
      ((fun c : (Fin n → Bool) → X => c ∘ Subtype.val) ⁻¹' R) := by
    have hm : Measurable[coordinateSigma S, coordinateSigma T]
        (fun c : (Fin n → Bool) → X => c ∘ Subtype.val) := by
      rw [measurable_iff_comap_le, comap_coordinateSigma]
      exact coordinateSigma_mono (Set.image_preimage_subset _ _)
    exact hm hRT
  obtain ⟨t, V, -, hV, he⟩ := exists_eq_biInter_of_mem_piiUnionInter mX hR
  let W := fun i => if i ∈ t then V i else Set.univ
  have hW : ∀ i, MeasurableSet (W i) := fun i => by
    by_cases h : i ∈ t <;> simp [W, h, hV]
  have e : R = Set.univ.pi W := by
    rw [he]
    ext c
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ t <;> simp [W, hi, h]
    · intro h i hi
      simpa [W, hi] using h i
  simp only [Pi.zero_apply, integral_zero]
  symm
  refine cornerMeasure_of_ae μ E hE hcover herg
    (fun ν => ∫ c in R, f (c u) ∂ν = 0) ?_
    (setIntegral_cornerDistribution_eq_zero μ u ho hf hi hz (coordinateSigma_le T _ hRT) hRS) z
  rw [e]
  exact isClosed_eq (continuous_setIntegral_cornerMeasure μ E hE hcover herg u hf hi W hW)
    continuous_const

theorem condExp_cornerMeasure_eq_zero_of_isLowerSet {n d : ℕ} (u : cubeCornerIndices n)
    {S : Set (Fin n → Bool)} (hs : IsLowerSet S) (hu : u.val ∈ S)
    (hd : ∀ w ∈ S, u.val ≤ w → vertexWeight w ≤ d + 1)
    {f : X → ℝ} (hf : Measurable f) (hi : Integrable f (μ : Measure X))
    (h0 : (μ : Measure X)[f | fourierSigma Γ μ d] =ᵐ[(μ : Measure X)] 0)
    (z : cornerSupport Γ μ n) :
    let ρ := (cornerMeasure μ E hE hcover herg z : Measure (cubeCornerIndices n → X))
    ρ[fun c => f (c u) | coordinateSigma (Subtype.val ⁻¹' (S \ {u.val}))] =ᵐ[ρ] 0 := by
  have ho : (fun _ => false) ∈ S \ {u.val} :=
    ⟨hs bot_le hu, fun h => u.property (Eq.symm h)⟩
  refine condExp_cornerMeasure_eq_zero μ E hE hcover herg u ho hf hi ?_ z
  intro ν
  let B := @coordinateSigma _ X (fourierSigma Γ μ d) {u.val}
  let T := S \ {u.val}
  have hB : B ⊔ coordinateSigma T ≤ MeasurableSpace.pi :=
    sup_le (coordinateSigma_le_pi_of_le (fourierSigma_le Γ μ d) _) (coordinateSigma_le _)
  have he := condExp_eval_fourierSigma_of_isLowerSet μ E hE hcover hs hu hd hf hi
  have hz : ν[fun c => f (c u.val) | B ⊔ coordinateSigma T] =ᵐ[ν] 0 := by
    let : MeasurableSpace ((Fin n → Bool) → X) := MeasurableSpace.pi
    have hp : MeasurePreserving (fun c => c u.val) ν (μ : Measure X) :=
      ⟨measurable_pi_apply _, map_eval_cubeMeasure Γ μ _ _⟩
    exact he.trans (hp.quasiMeasurePreserving.ae h0)
  refine (condExp_condExp_of_le le_sup_right hB).symm.trans ?_
  refine (condExp_congr_ae hz).trans ?_
  simp

end B0182
