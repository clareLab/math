module

public import B0141.Arctangent
public import B0141.Statements.Main

@[expose] public section

namespace B0141

theorem primitiveDivisorDensity : Statements.PrimitiveDivisorDensity :=
  ⟨fun _ hb => ⟨fun _ hK => dyadicCount_newPrime_ge hb hK, primitive_divisor_density hb⟩,
    strong_density, irreducible_density⟩

end B0141
