module

public import B0198.RamifiedCharacters.Arithmetic.QuadraticNormForm
public import B0198.RamifiedCharacters.Arithmetic.AdicNormObstruction
public import B0198.RamifiedCharacters.Arithmetic.NonsquareResidues

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField WithZero

theorem square_root_character {K : Type} (L : Type) [Field K] [Field L] [Algebra K L]
    [IsAlgClosure K L] (a : K) (ha : a ≠ 0) :
    ∃ (u : Gal(L/K) → Binary) (r : L), IsLocallyConstant u ∧
      (∀ g h, u (g * h) = u g + u h) ∧ r ^ 2 = algebraMap K L a ∧
      ∀ g, g r = (-1 : L) ^ (u g).val * r := by
  let : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  obtain ⟨χ, r, hr, spec⟩ := character_of_root (L := L) (Units.mk0 a ha)
  refine ⟨χ.val, r, (IsLocallyConstant.of_discrete (id : Binary → Binary)).comp_continuous
    χ.property.1, χ.property.2.1, hr, fun g => ?_⟩
  rcases (by decide : ∀ i : Binary, i = 0 ∨ i = 1) (χ.val g) with e | e
  · rw [e, ZMod.val_zero, pow_zero, one_mul, (spec g).mpr e]
  rw [e, ZMod.val_one, pow_one, neg_one_mul]
  exact (root_sign hr g).resolve_left (mt (spec g).mp (e ▸ one_ne_zero))

theorem adic_nonsquare {F : Type} [Field F] [NumberField F] (p : PrimeIdeal F)
    (a : 𝓞 F) (ns : ¬ IsSquare (Ideal.Quotient.mk p.asIdeal a)) :
    ¬ IsSquare (algebraMap F (p.adicCompletion F) a.val) := by
  rintro ⟨x, e⟩
  apply ns
  apply adic_residue_square p a x
  rw [sq, ← e, sub_self, map_zero]
  exact zero_lt_one

theorem adic_quadratic_cup : Statements.AdicQuadraticCup := by
  classical
  intro F _ _ p odd K L _ _ _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨a, na, ns⟩ := nonsquare_residues {p} (by simpa)
  obtain ⟨π, hp⟩ := p.valuation_exists_uniformizer F
  have np : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hp
    exact exp_ne_zero hp.symm
  let i := algebraMap F K
  have nb := (map_ne_zero i).mpr np
  obtain ⟨u, r, cu, hu, hr, ur⟩ :=
    square_root_character L (i a.val) ((map_ne_zero i).mpr fun e => na (RingOfIntegers.ext e))
  obtain ⟨v, z, cv, hv, hz, vz⟩ := square_root_character L (i π) nb
  have h := ns p (Finset.mem_singleton_self _)
  refine ⟨u, v, cu, cv, hu, hv, ?_⟩
  rw [quadratic_norm_form K L _ _ (adic_nonsquare p a h) nb r z hr hz u v cu cv hu hv ur vz]
  rintro ⟨x, y, e⟩
  exact adic_norm_obstruction F p a π h hp x y e

end B0198.RamifiedCharacters
