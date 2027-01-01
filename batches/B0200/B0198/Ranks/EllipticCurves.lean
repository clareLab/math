module

public import B0198.Ranks.FullSpan
public import B0198.Corollaries
public import B0198.Densities.Limits

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField Filter Topology

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {𝒜 : RealizationClass} {w : RootNumbers}

theorem finrank_endomorphisms_of_fullSpan (hE : LatticeTheorems 𝒜 w)
    {A : AbelianRealization F L} (hA : A ∈ 𝒜 F L) {E : WeierstrassCurve F} [E.IsElliptic]
    (hR : Realizes A E) (hfs : HasFullSpan L E) : Module.finrank ℚ A.Endomorphisms = 1 := by
  rcases (hE.ellipticEndomorphisms F L E A hA hR).1 with ⟨h, -⟩ | ⟨-, -, hcm⟩
  · exact h
  · exact absurd hcm (not_complexMultiplication hE hA hR hfs)

theorem ellipticMinimalRank (hG : Statements.GeneratingClasses) :
    EllipticMinimalRankOfFullSpan := by
  intro 𝒜 w hE F L _ _ _ _ _ E _ U hU
  have hS := hE.toSemisimpleRealizationHypotheses
  refine ⟨fun hfs => ⟨vanishes_of_density hU (vanishes_rank_sub_one hG hS E),
    fun A hA hR => vanishes_of_density hU (vanishes_selmerCorank A hG
      hS.toSemisimpleAbelianHypotheses hA (finrank_endomorphisms_of_fullSpan hE hA hR hfs))⟩,
    fun hcm => ⟨vanishes_of_density hU (vanishes_rank_of_complexMultiplication hG hS E hcm),
      fun hf A hA hR => vanishes_of_density hU
        (vanishes_selmerCorank_of_field hG hE.toExternalTheorems hA hR hf)⟩⟩

theorem selmerCoranks (hG : Statements.GeneratingClasses) : SelmerCoranks := by
  intro 𝒜 w hE F L _ _ _ _ _ E _ U hfs hU A hA hR
  have h := vanishes_of_density hU (vanishes_selmerCorank A hG
    hE.toSemisimpleAbelianHypotheses hA (finrank_endomorphisms_of_fullSpan hE hA hR hfs))
  refine ⟨?_, h⟩
  rw [mass_congr (P := fun a => A.selmerCorank a ≤ 1) (Q := fun a => A.selmerCorank a - 1 = 0)
    fun a => by omega]
  exact tendsto_mass_zero_of_vanishes hU h

end B0198.Twists
