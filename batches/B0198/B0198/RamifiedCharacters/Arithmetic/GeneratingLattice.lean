module

public import B0198.RamifiedCharacters.Algebra.TwistedLattice
public import B0198.RamifiedCharacters.Defs
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField B0198.Twists

theorem generating_lattice : Statements.GeneratingLattice := by
  intro F L _ _ _ _ _ n ρ a cont semi u gen I _ w b σ Λ
  have : IsGalois F L := {}
  have : Nonempty I := ⟨b⟩
  obtain ⟨⟨e, he⟩, stable, points, vals⟩ :=
    twisted_lattice 2 n ρ (quadraticCharacter L a) cont semi u.1 u.2.1 u.2.2 gen w b
  exact ⟨⟨⟨e, he⟩, stable⟩, points, vals⟩

end B0198.RamifiedCharacters
