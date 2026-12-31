module

public import B0198.Criteria.Selmer.Corank
public import B0198.Corollaries

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Arithmetic B0198.Twists NumberField

theorem selmerCorankComparison (hG : B0198.Statements.GeneratingClasses) :
    SelmerCorankComparison := by
  intro 𝒜 w hE F L _ _ _ _ _ A hA hfin a
  have hc := hE.continuity F L A hA
  have hT : IsStableLattice A.rep (A.lattice : Set (Space (2 * A.dimension))) :=
    hE.torsion F L A hA
  have : FiniteDimensional ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a) := by
    by_cases hd : A.dimension = 0
    · have := subsingleton_space A hd
      have : Subsingleton (H1 (twist A.rep (quadraticCharacter L a))) := by
        refine ⟨fun c c' => ?_⟩
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        obtain ⟨u', rfl⟩ := Submodule.Quotient.mk_surjective _ c'
        rw [show u = u' from Subtype.ext (funext fun _ => Subsingleton.elim _ _)]
      infer_instance
    · have := selmer_finiteDimensional hG
        (cross_hypotheses A hE.toSemisimpleAbelianHypotheses hA hd) a
      exact (selmerRank_le_pair A.rep A.badPrimes A.localKummer a).1
  exact (corank_primarySelmer A a hc hT fun v => hfin a v).symm

end B0198.Criteria
