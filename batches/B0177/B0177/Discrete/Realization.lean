module

public import B0177.Discrete.Tower

@[expose] public noncomputable section

namespace B0177

open RelationHom Discrete

universe u

namespace SylvesterRank

variable {R : Type u} [Ring R]

def HasDiscreteRealization (r : SylvesterRank R) : Prop :=
  ∃ (U : Type u) (_ : Ring U) (s : SylvesterRank U) (f : R →+* U),
    IsVonNeumannRegular U ∧ r.InducedBy f s ∧ ∀ d, r.HasDenominator d → s.HasDenominator d

theorem hasDiscreteRealization_of_algebra (K : Type u) [Field K] [Algebra K R]
    (r : SylvesterRank R) : r.HasDiscreteRealization := by
  let A : RankedAlgebra K := ⟨R, r⟩
  refine ⟨NullQuotient (limitRank A), inferInstance, nullRank (limitRank A),
    (nullCon (limitRank A)).mk'.comp (limitHom A).toRingHom, ?_,
    RankedAlgebra.inducedBy_comp (limitHom_inducedBy A) (nullRank_inducedBy _),
    fun _ h => HasDenominator.nullRank (limit_hasDenominator A h)⟩
  intro q
  obtain ⟨x, rfl⟩ := RingCon.mkₐ_surjective (α := K) (nullCon (limitRank A)) q
  obtain ⟨y, hy⟩ := limit_inner_inverse A x
  exact ⟨(nullCon (limitRank A)).mk' y, mk_inner_inverse _ hy⟩

theorem hasDiscreteRealization_of_field (K : Type) [Field K] [Algebra K R]
    (r : SylvesterRank R) : r.HasDiscreteRealization := by
  let e : ULift.{u} K ≃ K := Equiv.ulift
  let F : Field (ULift.{u} K) := e.field
  let f : ULift.{u} K →+* R :=
    { toFun := fun x => algebraMap K R (e x)
      map_one' := map_one (algebraMap K R)
      map_zero' := map_zero (algebraMap K R)
      map_mul' := fun x y => map_mul (algebraMap K R) (e x) (e y)
      map_add' := fun x y => map_add (algebraMap K R) (e x) (e y) }
  let alg : Algebra (ULift.{u} K) R :=
    RingHom.toAlgebra' f (fun x y => Algebra.commutes (e x) y)
  exact @hasDiscreteRealization_of_algebra R _ (ULift.{u} K) F alg r

theorem HasDiscreteRealization.of_inducedBy {S : Type u} [Ring S] {r : SylvesterRank R}
    {s : SylvesterRank S} {f : R →+* S} (hs : s.HasDiscreteRealization)
    (hf : r.InducedBy f s) (h : ∀ d, r.HasDenominator d → s.HasDenominator d) :
    r.HasDiscreteRealization := by
  obtain ⟨U, _, t, g, hU, hg, ht⟩ := hs
  exact ⟨U, inferInstance, t, g.comp f, hU, RankedAlgebra.inducedBy_comp hf hg,
    fun d hd => ht d (h d hd)⟩

variable (r : SylvesterRank R)

theorem hasDiscreteRealization_of_prime_zero {p : ℕ} (hp : p.Prime)
    (h : r.rankOf (p : R) = 0) :
    r.HasDiscreteRealization := by
  have h0 : (p : NullQuotient r) = 0 := by
    rw [← map_natCast (nullCon r).mk', ← map_zero (nullCon r).mk']
    apply Quotient.sound
    change r.rankOf ((p : R) - 0) = 0
    rwa [sub_zero]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := CharP.exists (NullQuotient r)
  let := ZMod.algebra' (NullQuotient r) m ((CharP.cast_eq_zero_iff _ m p).1 h0)
  exact HasDiscreteRealization.of_inducedBy ((nullRank r).hasDiscreteRealization_of_field (ZMod p))
    (nullRank_inducedBy r) (fun _ h => h.nullRank)

theorem hasDiscreteRealization_of_prime_one (h : ∀ p : ℕ, p.Prime → r.rankOf (p : R) = 1) :
    r.HasDiscreteRealization := by
  have hu : ∀ p : ℕ, p.Prime → IsUnit (p : EndRing r) := by
    intro p hp
    have he := (h p hp).trans r.rankOf_one.symm
    obtain ⟨w, hw, hw'⟩ := exists_inverse r (one_mul (1 : R)) (mul_one _) (one_mul _) he he
    rw [map_natCast, map_one] at hw hw'
    exact ⟨⟨_, w, hw', hw⟩, rfl⟩
  let := (algebraRat_of_isUnit_prime hu).some
  exact HasDiscreteRealization.of_inducedBy ((endRank r).hasDiscreteRealization_of_field ℚ)
    (endRank_inducedBy r) (fun _ h => h.endRank)

end SylvesterRank

end B0177
