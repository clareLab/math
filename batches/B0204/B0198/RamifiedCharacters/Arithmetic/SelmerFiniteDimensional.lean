module

public import B0198.RamifiedCharacters.Arithmetic.QuadraticTwistBound
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField

theorem selmer_finite_dimensional : Statements.SelmerFiniteDimensional := by
  classical
  intro F L _ _ _ _ _ n ρ S C hc hd hu a
  have over : ∀ p : PrimeIdeal F, (B0198.Twists.primeAbove L p).IsPrime ∧
      (B0198.Twists.primeAbove L p).LiesOver p.asIdeal := fun p => primeAbove_spec p
  obtain ⟨N, hN⟩ := quadratic_twist_bound F L n ρ S (B0198.Twists.primeAbove L)
    (Quotient.out a) (B0198.Twists.squareRoot L a) hc over hd
    (fun p hp g hg => hu p hp _ (over p).1 (over p).2 g hg) (B0198.Twists.squareRoot_sq L a)
  have bound : Module.rank ℚ_[2] (B0198.Twists.selmer L ρ S C a) ≤ N := by
    apply rank_le
    intro s hs
    let v : Fin s.card → B0198.Twists.selmer L ρ S C a := fun i =>
      (s.equivFin.symm i : B0198.Twists.selmer L ρ S C a)
    have hv : LinearIndependent ℚ_[2] v := hs.comp _ s.equivFin.symm.injective
    choose w hw using fun i => Submodule.Quotient.mk_surjective _ (v i).1
    apply hN s.card fun i => (w i).1
    · intro i
      refine ⟨(w i).2.1, fun g h => ?_, fun p hp => ?_⟩
      · have e := (w i).2.2 g h
        rwa [quadraticCharacter_smul] at e
      · have mem := (v i).2
        unfold B0198.Twists.selmer at mem
        rw [Submodule.mem_iInf] at mem
        have hp' := mem (.inl p)
        have nold : ¬ B0198.Twists.IsOld S (.inl p) := hp
        rw [Submodule.mem_comap, ite_eq_right_of_eq_false _ _ (eq_false nold), Submodule.mem_bot,
          ← hw i] at hp'
        unfold B0198.Twists.restrictionH1 at hp'
        rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hp'
        obtain ⟨x, hx⟩ := hp'
        refine ⟨x, fun g hg => ?_⟩
        have e := hx ⟨g, hg⟩
        show (w i).1 g = ((if g (B0198.Twists.squareRoot L a) = B0198.Twists.squareRoot L a
          then (1 : ℚ_[2]) else -1) • ρ g) x - x
        rw [← quadraticCharacter_smul]
        exact e
    · rintro c ⟨x, hx⟩
      have zero : ∑ i, c i • v i = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, Submodule.coe_zero]
        simp only [Submodule.coe_smul, ← hw, ← Submodule.Quotient.mk_smul]
        rw [show (∑ i, Submodule.Quotient.mk (c i • w i) : B0198.Twists.H1
            (B0198.Twists.twist ρ (B0198.Twists.quadraticCharacter L a))) =
          Submodule.Quotient.mk (∑ i, c i • w i) from (map_sum (Submodule.mkQ _) _ _).symm]
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨x, fun g => ?_⟩
        rw [quadraticCharacter_smul, ← hx g]
        simp [Finset.sum_apply]
      exact funext (Fintype.linearIndependent_iff.mp hv c zero)
  exact Module.rank_lt_aleph0_iff.mp (bound.trans_lt Cardinal.natCast_lt_aleph0)

end B0198.RamifiedCharacters
