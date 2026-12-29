module

public import B0182.HostKra.InnerIntegral

@[expose] public section

namespace B0182

open MeasureTheory MeasurableSpace ProbabilityTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [AddAction Γ X] [MeasurableConstVAdd Γ X]
  (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
  (herg : Statements.IsErgodicAction Γ (μ : Measure X))

  {n : ℕ} (π : X → cornerSupport Γ μ n) (hπ : Measurable π)
  (he : ∀ᵐ x ∂(μ : Measure X), (π x).val = cornerCoordinates Γ μ n x)

local instance : BorelSpace (cornerSupport Γ μ n) := by
  unfold cornerSupport cornerCoordinateSpace
  infer_instance

local instance : SecondCountableTopology (cornerSupport Γ μ n) := by
  unfold cornerSupport cornerCoordinateSpace
  infer_instance

local instance : BorelSpace ((Fin n → Bool) → cornerSupport Γ μ n) := by infer_instance

theorem condExp_innerMeasure_eq_zero (u : innerIndices n)
    {S : Set (Fin (n + n) → Bool)} (ho : Set.range rightFace ⊆ S)
    {f : X → ℝ} (hf : Measurable f) (hi : Integrable f (μ : Measure X))
    (hz : let ν := (cubeMeasure Γ μ (n + n) : Measure ((Fin (n + n) → Bool) → X))
          ν[fun c => f (c u.val) | coordinateSigma S] =ᵐ[ν] 0)
    (z : innerSupport μ π) :
    let ρ := (innerMeasure μ E hE hcover herg π hπ z : Measure (innerIndices n → X))
    ρ[fun c => f (c u) | coordinateSigma (Subtype.val ⁻¹' S)] =ᵐ[ρ] 0 := by
  classical
  intro ρ
  let T : Set (innerIndices n) := Subtype.val ⁻¹' S
  have hp := measurePreserving_eval_innerMeasure μ E hE hcover herg π hπ u z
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
      ((fun c : (Fin (n + n) → Bool) → X => c ∘ Subtype.val) ⁻¹' R) := by
    have hm : Measurable[coordinateSigma S, coordinateSigma T]
        (fun c : (Fin (n + n) → Bool) → X => c ∘ Subtype.val) := by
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
  have hf' : Measurable (fun c : (Fin n → Bool) → X => π ∘ c) :=
    Measurable.of_eval fun i => hπ.comp (measurable_pi_apply i)
  refine holds_on_conditionalSupport _ _ _ hf'
    (fun z : innerSupport μ π => ∫ c in R, f (c u)
      ∂(innerMeasure μ E hE hcover herg π hπ z : Measure (innerIndices n → X)) = 0) ?_ ?_ z
  · rw [e]
    exact isClosed_eq (continuous_setIntegral_innerMeasure μ E hE hcover herg π hπ u hf hi W hW)
      continuous_const
  · have h := setIntegral_innerDistribution_eq_zero μ E hE hcover u ho hf hi hz
      (coordinateSigma_le T _ hRT) hRS
    filter_upwards [h] with y hy
    intro w hw
    have h₁ : (innerMeasure μ E hE hcover herg π hπ w : Measure (innerIndices n → X)) =
        innerDistribution Γ μ n y := conditionalMeasure_eq _ _ _ μ hf' _ w y hw
    rw [h₁]
    exact hy

theorem condExp_innerMeasure_eq_zero_of_isLowerSet {d : ℕ} (u : innerIndices n)
    {S : Set (Fin (n + n) → Bool)} (hs : IsLowerSet S) (hu : u.val ∈ S)
    (hr : Set.range rightFace ⊆ S)
    (hd : ∀ w ∈ S, u.val ≤ w → vertexWeight w ≤ d + 1)
    {f : X → ℝ} (hf : Measurable f) (hi : Integrable f (μ : Measure X))
    (h0 : (μ : Measure X)[f | fourierSigma Γ μ d] =ᵐ[(μ : Measure X)] 0)
    (z : innerSupport μ π) :
    let ρ := (innerMeasure μ E hE hcover herg π hπ z : Measure (innerIndices n → X))
    ρ[fun c => f (c u) | coordinateSigma (Subtype.val ⁻¹' (S \ {u.val}))] =ᵐ[ρ] 0 := by
  have ho : Set.range rightFace ⊆ S \ {u.val} :=
    fun v hv => ⟨hr hv, fun h => u.property ((show v = u.val from h) ▸ hv)⟩
  refine condExp_innerMeasure_eq_zero μ E hE hcover herg π hπ u ho hf hi ?_ z
  intro ν
  let B := @coordinateSigma _ X (fourierSigma Γ μ d) {u.val}
  let T := S \ {u.val}
  have hB : B ⊔ coordinateSigma T ≤ MeasurableSpace.pi :=
    sup_le (coordinateSigma_le_pi_of_le (fourierSigma_le Γ μ d) _) (coordinateSigma_le _)
  have he := condExp_eval_fourierSigma_of_isLowerSet μ E hE hcover hs hu hd hf hi
  have hz : ν[fun c => f (c u.val) | B ⊔ coordinateSigma T] =ᵐ[ν] 0 := by
    let : MeasurableSpace ((Fin (n + n) → Bool) → X) := MeasurableSpace.pi
    have hp : MeasurePreserving (fun c => c u.val) ν (μ : Measure X) :=
      ⟨measurable_pi_apply _, map_eval_cubeMeasure Γ μ _ _⟩
    exact he.trans (hp.quasiMeasurePreserving.ae h0)
  refine (condExp_condExp_of_le le_sup_right hB).symm.trans ?_
  refine (condExp_congr_ae hz).trans ?_
  simp

end B0182
