module

public import B0182.HostKra.Monotone
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ]

omit [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] in
theorem cubeAverage_congr_fintype (H : AddSubgroup Γ) (i j : Fintype H) (s : ℕ) (f : X → ℂ) :
    @Statements.cubeAverage X _ Γ _ _ μ H i s f = @Statements.cubeAverage X _ Γ _ _ μ H j s f := by
  rw [Subsingleton.elim i j]

theorem bddBelow_cubeAverage [IsFiniteMeasure μ] (s : ℕ) {f : X → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) :
    BddBelow (Set.range fun H : {H : AddSubgroup Γ // Finite H} =>
      haveI : Fintype H.1 := @Fintype.ofFinite _ H.2
      Statements.cubeAverage μ H.1 (s + 1) f) := by
  classical
  refine ⟨0, ?_⟩
  rintro _ ⟨H, rfl⟩
  exact @cubeAverage_nonneg Γ X _ _ _ _ μ _ _ _ H.1 (@Fintype.ofFinite _ H.2) s f hf C hC

theorem ghkPow_nonneg [IsFiniteMeasure μ] (s : ℕ) {f : X → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) : 0 ≤ Statements.ghkPow (Γ := Γ) μ (s + 1) f := by
  classical
  refine Real.iInf_nonneg fun H => ?_
  exact @cubeAverage_nonneg Γ X _ _ _ _ μ _ _ _ H.1 (@Fintype.ofFinite _ H.2) s f hf C hC

theorem ghkPow_le_cubeAverage [IsFiniteMeasure μ] (H : AddSubgroup Γ) [Fintype H] (s : ℕ)
    {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Statements.ghkPow (Γ := Γ) μ (s + 1) f ≤ Statements.cubeAverage μ H (s + 1) f := by
  refine (ciInf_le (bddBelow_cubeAverage s hf hC) ⟨H, inferInstance⟩).trans_eq ?_
  exact cubeAverage_congr_fintype H _ _ _ _

theorem exists_le_of_finite_of_monotone (E : ℕ → AddSubgroup Γ) (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) (H : AddSubgroup Γ) [Finite H] : ∃ n, H ≤ E n := by
  classical
  have : Fintype H := Fintype.ofFinite H
  refine ⟨univ.sup fun h : H => Nat.find (hcover h), fun γ hγ => ?_⟩
  have hle : Nat.find (hcover γ) ≤ univ.sup fun h : H => Nat.find (hcover h) :=
    le_sup (f := fun h : H => Nat.find (hcover h)) (mem_univ ⟨γ, hγ⟩)
  exact hE hle (Nat.find_spec (hcover γ))

theorem tendsto_cubeAverage_ghkPow [IsFiniteMeasure μ] (E : ℕ → AddSubgroup Γ)
    [∀ n, Fintype (E n)] (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) (s : ℕ)
    {f : X → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun n => Statements.cubeAverage μ (E n) (s + 1) f) atTop
      (𝓝 (Statements.ghkPow (Γ := Γ) μ (s + 1) f)) := by
  classical
  have anti : Antitone fun n => Statements.cubeAverage μ (E n) (s + 1) f :=
    fun m n hmn => cubeAverage_anti (E m) (E n) (hE hmn) s hf hC
  have bdd : BddBelow (Set.range fun n => Statements.cubeAverage μ (E n) (s + 1) f) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact cubeAverage_nonneg (E n) s hf hC⟩
  convert tendsto_atTop_ciInf anti bdd using 2
  refine le_antisymm (le_ciInf fun n => ghkPow_le_cubeAverage (E n) s hf hC) ?_
  have : Nonempty {H : AddSubgroup Γ // Finite H} := ⟨⟨⊥, inferInstance⟩⟩
  refine le_ciInf fun H => ?_
  have : Finite H.1 := H.2
  have : Fintype H.1 := Fintype.ofFinite H.1
  obtain ⟨n, hn⟩ := exists_le_of_finite_of_monotone E hE hcover H.1
  calc ⨅ n, Statements.cubeAverage μ (E n) (s + 1) f
      ≤ Statements.cubeAverage μ (E n) (s + 1) f := ciInf_le bdd n
    _ ≤ Statements.cubeAverage μ H.1 (s + 1) f := cubeAverage_anti H.1 (E n) hn s hf hC
    _ = _ := cubeAverage_congr_fintype H.1 _ _ _ _

end B0182
