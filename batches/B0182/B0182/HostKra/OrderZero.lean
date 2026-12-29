module

public import B0182.HostKra.CornerEquivariance

@[expose] public section

namespace B0182

open MeasureTheory

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [AddAction Γ X]

theorem exists_ae_eq_const_of_order_zero [StandardBorelSpace X] [Nonempty X]
    [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X) [VAddInvariantMeasure Γ X μ]
    (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)
    (herg : Statements.IsErgodicAction Γ (μ : Measure X))
    (hord : Statements.IsOfOrderAtMost Γ (μ : Measure X) 0) :
    ∃ a : X, ∀ᵐ x ∂(μ : Measure X), x = a := by
  let v : cubeCornerIndices 1 := ⟨fun _ => true, fun h => by
    have e : (fun _ : Fin 1 => true) = fun _ => false := h
    exact (by decide : true ≠ false) (congrFun e 0)⟩
  have hv (w : cubeCornerIndices 1) : w = v := by
    apply Subtype.ext
    funext i
    change w.val i = true
    by_contra h
    apply w.property
    exact funext fun j => by rw [Subsingleton.elim j i]; exact Bool.eq_false_iff.mpr h
  let f : X → cubeCornerIndices 1 → X := fun x _ => x
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_id
  have hi : f ∘ (fun c : cubeCornerIndices 1 → X => c v) = id :=
    funext fun c => funext fun w => congrArg c (hv w).symm
  obtain ⟨r, _, hr⟩ := exists_measurable_leftInverse_cornerDistribution μ E hE hcover hord
  refine ⟨r ((μ : Measure X).map f), ?_⟩
  filter_upwards [hr, map_eval_cornerDistribution μ E hE hcover herg 1 v] with x hx hx'
  rw [← hx', Measure.map_map hf (measurable_pi_apply v), hi, Measure.map_id]
  exact hx.symm

theorem isAbramov_zero_of_isSystem {μ : Measure X} (hsys : Statements.IsSystem Γ μ)
    (herg : Statements.IsErgodicAction Γ μ) (hord : Statements.IsOfOrderAtMost Γ μ 0)
    (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) : Statements.IsAbramov Γ μ 0 := by
  have := hsys.standardBorelSpace
  have := hsys.isProbabilityMeasure
  have := hsys.measurableConstVAdd
  have : Nonempty X := ⟨(ae_of_all μ fun _ => trivial).exists.choose⟩
  let ν : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  have : VAddInvariantMeasure Γ X ν := hsys.vaddInvariantMeasure
  obtain ⟨a, ha⟩ := exists_ae_eq_const_of_order_zero ν E hE hcover herg hord
  intro f _ ε hε
  refine ⟨1, fun _ => f a, fun _ _ => 0, fun _ => ⟨measurable_const, fun _ =>
    ae_of_all _ fun _ => by simp⟩, ?_⟩
  refine lt_of_eq_of_lt ?_ (ENNReal.ofReal_pos.2 hε)
  rw [← eLpNorm_zero (ε := ℂ) (μ := μ) (p := 2)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ha] with x hx
  simp [hx]

end B0182
