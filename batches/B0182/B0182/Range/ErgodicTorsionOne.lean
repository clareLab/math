module

public import B0182.Range.AbramovOne
public import B0182.Range.Necessity

@[expose] public section

namespace B0182

open MeasureTheory

theorem isAbramov_one_of_isCountablyGeneratedSystem (m : ℕ) [NeZero m] {X : Type*}
    [MeasurableSpace X] [AddAction (ℕ →₀ ZMod m) X] {μ : Measure X}
    (hsys : Statements.IsCountablyGeneratedSystem (ℕ →₀ ZMod m) μ)
    (herg : Statements.IsErgodicAction (ℕ →₀ ZMod m) μ)
    (hord : Statements.IsOfOrderAtMost (ℕ →₀ ZMod m) μ 1) :
    Statements.IsAbramov (ℕ →₀ ZMod m) μ 1 := by
  have := hsys.countablyGenerated
  have := hsys.isProbabilityMeasure
  have := hsys.measurableConstVAdd
  have := hsys.vaddInvariantMeasure
  let : ∀ n, Fintype (supportedBelow m n) := fun n =>
    @Fintype.ofFinite _ (finite_supportedBelow m n)
  exact isAbramov_one herg hord (supportedBelow m) (fun _ _ h => supportedBelow_mono h)
    exists_mem_supportedBelow

theorem isAbramov_one_of_isSystem (m : ℕ) [NeZero m] {X : Type*} [MeasurableSpace X]
    [AddAction (ℕ →₀ ZMod m) X] {μ : Measure X} (hsys : Statements.IsSystem (ℕ →₀ ZMod m) μ)
    (herg : Statements.IsErgodicAction (ℕ →₀ ZMod m) μ)
    (hord : Statements.IsOfOrderAtMost (ℕ →₀ ZMod m) μ 1) :
    Statements.IsAbramov (ℕ →₀ ZMod m) μ 1 :=
  isAbramov_one_of_isCountablyGeneratedSystem m hsys.isCountablyGeneratedSystem herg hord

end B0182
