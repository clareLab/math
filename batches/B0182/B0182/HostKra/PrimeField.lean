module

public import B0182.HostKra.SupportCompletion
public import B0182.Reduction.SupportUniqueness

@[expose] public section

namespace B0182

theorem cubeSupportUniqueness : CubeSupportUniqueness := by
  intro p hp k _ _ X _ _ _ _ _ μ _ herg _ π hπ he
  let : ∀ n, Fintype (supportedBelow p n) := fun n =>
    @Fintype.ofFinite _ (finite_supportedBelow p n)
  have hm : Monotone (supportedBelow p) := fun _ _ hle => supportedBelow_mono hle
  exact eq_of_mem_support_cubeImage μ _ hm exists_mem_supportedBelow herg π hπ he

theorem abramovPrimeField : Statements.AbramovPrimeField :=
  abramovPrimeField_of_cubeSupportUniqueness cubeSupportUniqueness

theorem strongInversePrimeField : Statements.StrongInversePrimeField :=
  strongInversePrimeField_of_cubeSupportUniqueness cubeSupportUniqueness

end B0182
