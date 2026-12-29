module

public import B0182.HostKra.RelativeProductSupport
public import B0182.Nilspace.DynamicalFaces

@[expose] public section

namespace B0182

open MeasureTheory

variable {Γ X Z : Type*}

def cubeImage (π : X → Z) {n : ℕ} (c : (Fin n → Bool) → X) (v : Fin n → Fin 2) : Z :=
  π (c fun i => decide (v i = 1))

theorem cubeImage_cubeJoin (π : X → Z) {n : ℕ}
    (q : ((Fin n → Bool) → X) × ((Fin n → Bool) → X)) :
    cubeImage π (cubeJoin q) = joinFaces (Prod.map (cubeImage π) (cubeImage π) q) := by
  funext v
  by_cases hv : v (Fin.last n) = 1 <;> simp [cubeImage, cubeJoin, joinFaces, hv, Fin.init] <;> rfl

variable [MeasurableSpace X] [MeasurableSpace Z] {π : X → Z}

theorem measurable_cubeImage (hπ : Measurable π) (n : ℕ) :
    Measurable (cubeImage π (n := n)) :=
  Measurable.of_eval fun _ => hπ.comp (measurable_pi_apply _)

variable [AddCommGroup Γ] [AddAction Γ X] [AddAction Γ Z] [StandardBorelSpace X]
  (μ : ProbabilityMeasure X)

omit [MeasurableSpace Z] in
theorem ae_cubeImage_vadd (he : ∀ γ : Γ, ∀ᵐ x ∂(μ : Measure X), π (γ +ᵥ x) = γ +ᵥ π x)
    (n : ℕ) (γ : Γ) :
    ∀ᵐ c ∂(cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)),
      cubeImage π (γ +ᵥ c) = γ +ᵥ cubeImage π c := by
  have ha (ω : Fin n → Bool) :
      ∀ᵐ c ∂(cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)), π (γ +ᵥ c ω) = γ +ᵥ π (c ω) := by
    have h := he γ
    rw [← map_eval_cubeMeasure Γ μ n ω] at h
    exact ae_of_ae_map (measurable_pi_apply ω).aemeasurable h
  filter_upwards [ae_all_iff.2 ha] with c hc
  exact funext fun _ => hc _

variable [TopologicalSpace Z] [BorelSpace Z] [CompactSpace Z] [T2Space Z]
  [SecondCountableTopology Z] [Countable Γ] [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ]

theorem support_map_cubeImage (hπ : Measurable π)
    (he : ∀ γ : Γ, ∀ᵐ x ∂(μ : Measure X), π (γ +ᵥ x) = γ +ᵥ π x)
    (hc : ∀ γ : Γ, Continuous fun z : Z => γ +ᵥ z)
    (hs : ((μ : Measure X).map π).support = Set.univ) (n : ℕ) :
    ((cubeMeasure Γ μ n : Measure _).map (cubeImage π)).support = dynamicalCubes Γ n := by
  induction n with
  | zero =>
    let C : Z → (Fin 0 → Fin 2) → Z := fun z _ => z
    have hC : Continuous C := continuous_pi fun _ => continuous_id
    have h : ((cubeMeasure Γ μ 0 : Measure _).map (cubeImage π)) =
        ((μ : Measure X).map π).map C := by
      change ((μ : Measure X).map (fun (x : X) (_ : Fin 0 → Bool) => x)).map _ = _
      have hm : Measurable fun (x : X) (_ : Fin 0 → Bool) => x :=
        Measurable.of_eval fun _ => measurable_id
      rw [Measure.map_map (measurable_cubeImage hπ 0) hm,
        Measure.map_map hC.measurable hπ]
      rfl
    rw [h, support_map_eq_image hC, hs]
    have hall (c : (Fin 0 → Fin 2) → Z) : C (c 0) = c :=
      funext fun v => congrArg c (Subsingleton.elim 0 v)
    refine Set.Subset.antisymm (fun c _ => subset_closure ⟨c 0, 0, 0, ?_⟩)
      fun c _ => ⟨c 0, Set.mem_univ _, hall c⟩
    simpa [B0058.parallelepiped, C] using (hall c).symm
  | succ n ih =>
    have hm := measurable_cubeImage hπ n
    have hj := continuous_joinFaces (Z := Z) (n := n)
    have hcomp : cubeImage π ∘ cubeJoin (n := n) =
        joinFaces ∘ Prod.map (cubeImage π) (cubeImage π) := funext (cubeImage_cubeJoin π)
    rw [coe_cubeMeasure_succ, Measure.map_map (measurable_cubeImage hπ _) measurable_cubeJoin,
      hcomp, ← Measure.map_map hj.measurable (hm.prodMap hm), support_map_eq_image hj,
      support_map_relativeProduct hm (ae_cubeImage_vadd μ he n)
        (fun γ => continuous_pi fun i => (hc γ).comp (continuous_apply i)),
      ih, dynamicalCubes_succ hc]

end B0182
