module

public import B0199.Moment.Main.LevelColumns
public import B0199.Moment.Main.NormalisedTame
public import B0199.Moment.Local.Conditions
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField WithZero
  IsDedekindDomain.HeightOneSpectrum

variable (D : Datum)

theorem zetaL_spec : IsPrimitiveRoot (zetaL D) D.p := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed D.F
  have : CharZero D.L := charZero_of_injective_algebraMap (algebraMap D.F D.L).injective
  have : NeZero (D.p : D.L) := ⟨Nat.cast_ne_zero.mpr (Fact.out : D.p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot D.L D.p
  have hu := hζ.isUnit (Fact.out : D.p.Prime).ne_zero
  exact Classical.epsilon_spec (p := fun ζ : D.Lˣ => IsPrimitiveRoot ζ D.p)
    ⟨hu.unit, IsPrimitiveRoot.coe_units_iff.mp (by rwa [IsUnit.unit_spec])⟩

theorem selTau_spec (q : PrimeIdeal D.F) (hq : q ∉ D.S) :
    IsNormalisedTame D.p D.F D.L (zetaL D) q (selTau D q) :=
  Classical.epsilon_spec (p := fun τ => IsNormalisedTame D.p D.F D.L (zetaL D) q τ)
    (exists_normalisedTame D.p (zetaL D) (zetaL_spec D) q fun h => hq (D.above q h))

theorem levelColumnsP : Main.LevelColumnsP :=
  levelColumnsP_of_tame fun D q hq => (selTau_spec D q hq).1

theorem tameGeneratorsExist : Local.TameGeneratorsExist := by
  intro p _ K L _ _ _ _ _ ζ hζ q hq
  obtain ⟨τ, hτ⟩ := exists_normalisedTame p ζ hζ q hq
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius K L q (primeAbove L q)
    over.1 over.2
  exact ⟨τ, φ, hτ, B0198.RamifiedCharacters.frobenius_mem_stabilizer q _ over.1 over.2 φ hφ, hφ⟩

end B0199.Moment
