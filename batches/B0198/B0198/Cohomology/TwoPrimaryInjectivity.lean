module

public import B0198.Cohomology.QuadraticHasseNorm
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.MathlibNormInterface

public section

namespace B0198.Cohomology

theorem twoPrimaryInjectivity : Statements.TwoPrimaryInjectivity := by
  change BrauerInjectivity
  by_contra hn
  obtain ⟨K, L, _, _, _, _, _, _, _, _, b, _, h, neg⟩ := cyclic_obstruction hn
  have he : ClassFieldTheory.IsEverywhereLocalNorm K L b := h
  obtain ⟨z, hz⟩ :=
    (GlobalClassFieldTheory.ClassFieldAxiom.cyclicHasseNormTheorem K L b).mpr he
  exact neg ⟨z, congrArg Units.val hz⟩

end B0198.Cohomology
