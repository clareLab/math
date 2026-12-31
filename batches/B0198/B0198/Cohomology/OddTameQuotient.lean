module

public import B0198.Cohomology.WildInertia
public import B0198.Cohomology.SimultaneousLocalSplitting
public import Nyll.JannsenWingberg.Arithmetic.LocalNormalization
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.LocalField

public section

namespace B0198.Cohomology

open NumberField IsDedekindDomain
open scoped ValuativeRel

theorem oddTameQuotient : Statements.OddTameQuotient := by
  intro K _ _ p hp
  let L := p.adicCompletion K
  let ν : Valuation L (WithZero (Multiplicative ℤ)) := Valued.v
  let : ValuativeRel L := ClassFieldTheory.finitePlaceCompletionValuativeRel K p
  have : ν.Compatible := Valuation.Compatible.ofValuation ν
  have : IsNonarchimedeanLocalField L :=
    ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField K p
  have : CharZero L := completion_charZero p
  let : Fintype 𝓀[L] := Fintype.ofFinite _
  have : IsLocalRing (SchemeTheory.normalizationCommAlgCat 𝒪[L] (AlgebraicClosure L)).carrier :=
    JannsenWingberg.localNormalization_isLocalRing L (AlgebraicClosure L)
  apply tame_of_local_ring 𝒪[L] L
  have e : ν.integer = (ValuativeRel.valuation L).integer := by
    ext x
    rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff]
    simpa only [map_one] using ValuativeRel.isEquiv ν (ValuativeRel.valuation L) x 1
  let f := GlobalClassFieldTheory.ClassFieldAxiom.ringOfIntegersQuotientEquivAdicResidueField
    (K := K) p
  let g : (𝓞 K ⧸ p.asIdeal) ≃+* 𝓀[L] :=
    f.trans (IsLocalRing.ResidueField.mapEquiv (RingEquiv.subringCongr e))
  intro he
  have hz : (2 : 𝓀[L]) = 0 := by
    have h := CharP.cast_eq_zero 𝓀[L] (ringChar 𝓀[L])
    rwa [he, Nat.cast_ofNat] at h
  apply hp
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  apply g.injective
  rw [map_ofNat, map_ofNat, hz, map_zero]

end B0198.Cohomology
