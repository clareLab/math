module

public import B0182.Range.CountablyGenerated
public import B0182.Range.StrongInverseOne
public import B0182.Correspondence.PrimeField

@[expose] public section

namespace B0182

open MeasureTheory Metric

attribute [local instance] shiftAction measurableConstVAdd_closedBall

theorem abramovStrongInversePrimeRange_of_abramovPrimeField (h : Statements.AbramovPrimeField) :
    Statements.AbramovStrongInversePrimeRange := by
  intro p _ k hk
  refine ⟨⟨abramovPrimeField_necessary p k, fun hkp X _ _ μ hsys herg hord => ?_⟩,
    strongInversePrimeField_of_abramovPrimeField h p k hk⟩
  exact isAbramov_of_isCountablyGeneratedSystem hsys herg hord fun ν hs he ho =>
    h p k hkp ((ℕ →₀ ZMod p) → ℕ → ℝ) ν hs he ho

theorem strongInverseTorsion_of_abramovTorsion (h : Statements.AbramovTorsion) :
    Statements.StrongInverseTorsion := by
  intro m k _ hk
  refine ⟨strongInverseTorsion_necessary m k hk, fun hc => ?_⟩
  have hall := (h m k hk).2 hc
  exact strongInverse_of_forall_nat _ fun σ =>
    strongInverse_of_isAbramov (fun j => (σ j).carrier) (fun j => (σ j).torsion)
      fun μ hs he ho => hall _ μ hs he ho

end B0182
