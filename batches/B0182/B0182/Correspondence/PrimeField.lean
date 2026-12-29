module

public import B0182.Correspondence.InverseAbramov
public import B0182.Necessity.PrimeField

@[expose] public section

namespace B0182

open MeasureTheory Metric

attribute [local instance] shiftAction

theorem strongInversePrimeField_of_abramovPrimeField (h : Statements.AbramovPrimeField) :
    Statements.StrongInversePrimeField := by
  intro p _ k _
  refine ⟨le_of_strongInverse_primeField p k, fun hkp => ?_⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine strongInverse_of_isAbramov (fun n : ℕ => Fin n → ZMod p) (fun n g => ?_)
    fun μ hsys herg hord => h p k hkp ((ℕ →₀ ZMod p) → closedBall (0 : ℂ) 1) μ hsys herg hord
  funext i
  simp

end B0182
