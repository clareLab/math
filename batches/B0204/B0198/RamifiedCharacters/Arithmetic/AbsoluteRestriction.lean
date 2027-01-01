module

public import B0198.RamifiedCharacters.Arithmetic.ConjugatePrime
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteCharacters

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField
open scoped Pointwise

theorem continuous_restriction {F L : Type} [Field F] [Field L] [Algebra F L]
    (K : IntermediateField F L) [FiniteDimensional F K] :
    Continuous K.fixingSubgroupEquiv.symm := by
  let f : Gal(L/K) →* Gal(L/F) := AlgEquiv.restrictScalarsHom F
  have hc : Continuous f := by
    apply continuous_of_continuousAt_one f
    rw [ContinuousAt, map_one]
    intro V hv
    obtain ⟨M, fm, hm⟩ := (krullTopology_mem_nhds_one_iff F L V).mp hv
    let N := extendScalars (le_sup_left : K ≤ K ⊔ M)
    have : FiniteDimensional F N := inferInstanceAs (FiniteDimensional F ↥(K ⊔ M))
    have : FiniteDimensional K N := FiniteDimensional.right F K N
    refine (krullTopology_mem_nhds_one_iff K L _).mpr ⟨N, inferInstance, ?_⟩
    intro g hg
    apply hm
    exact (mem_fixingSubgroup_iff M _).mpr fun x hx =>
      (mem_fixingSubgroup_iff N _).mp hg x ((le_sup_right : M ≤ K ⊔ M) hx)
  exact hc.subtype_mk fun g => (K.fixingSubgroupEquiv.symm g).property

theorem absolute_restriction : Statements.AbsoluteRestriction := by
  classical
  intro F L _ _ _ _ _ _ _ K _ A P S T sub over above H
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  let p (q : PrimeIdeal K) : PrimeIdeal F := ⟨q.asIdeal.under (𝓞 F), inferInstance,
    Ideal.IsIntegral.under_ne_bot _ q.ne_bot⟩
  have hp (q : PrimeIdeal K) : q.asIdeal.LiesOver (p q).asIdeal := ⟨rfl⟩
  choose σ hσ using fun q => conjugate_prime F L K (p q) q (P (p q)) (hp q)
    (over _).1 (over _).2
  let Q (q : PrimeIdeal K) := σ q • P (p q)
  have hQ (q : PrimeIdeal K) : (Q q).IsPrime ∧ (Q q).LiesOver q.asIdeal :=
    ⟨(over _).1.smul (σ q), hσ q⟩
  let e := K.fixingSubgroupEquiv.symm
  have incl (g : Gal(L/K)) (hg : g ∈ absoluteInertia T Q) :
      (e g).val ∈ conjugates (absoluteInertia A P) := by
    obtain ⟨q, hq, hg⟩ := hg
    have ha : p q ∉ A := fun h => hq (above (p q) h q (hp q))
    have hi : (e g).val ∈ (σ q • P (p q)).inertia Gal(L/F) := hg
    rw [Ideal.inertia_smul] at hi
    obtain ⟨t, ht, he⟩ := hi
    exact ⟨σ q, t, ⟨p q, ha, ht⟩, he.symm⟩
  let f (χ : H) : binaryCharacters (absoluteInertia T Q) :=
    ⟨fun g => χ.val (e g), χ.property.1.comp (continuous_restriction K),
      fun g h => by simp only [map_mul, χ.property.2.1],
      fun g hg => χ.property.2.2 _ (incl g hg)⟩
  have inj : Function.Injective f := by
    intro χ ψ h
    apply Subtype.ext
    funext g
    obtain ⟨u, rfl⟩ := e.surjective g
    exact congrFun (congrArg Subtype.val h) u
  obtain ⟨fin, bound⟩ := absolute_character_bound K L S T Q sub hQ
  exact ⟨Finite.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans bound⟩

end B0198.RamifiedCharacters
