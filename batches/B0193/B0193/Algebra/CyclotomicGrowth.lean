module

public import B0193.Algebra.NormImageComparison
public import B0193.Algebra.FiniteImage
public import B0193.Algebra.ProjectionKernel

public section

namespace B0193

open scoped MvPowerSeries.WithPiTopology
open Submodule LinearMap

theorem cyclotomic_growth : Statements.CyclotomicGrowth := by
  intro p n m a hp M Y _ _ _ _ _ _ _ _ _ _ _ J L f hJ hL hc hz S I t hf hi
  let U := I • (⊤ : Submodule S J)
  obtain ⟨hu, he⟩ := card_quotient_smul J I
  have : Module.Finite S J := .of_fg (IsNoetherian.noetherian _)
  have : CompactSpace L := isCompact_iff_compactSpace.mp hc.isCompact
  constructor
  · by_contra h
    obtain ⟨hn, hm⟩ := lt_min_iff.mp (lt_of_not_ge h)
    have hh : a + t < (p - 1) * p ^ m := by omega
    obtain ⟨_, _, _, hv, _⟩ := norm_image_comparison p n m a J L f hz hu hn hh
    let N := Ideal.span {normElement p m}
    let V := N • (⊤ : Submodule S L)
    let W := N • (⊤ : Submodule S Y)
    let g := W.mkQ.comp L.subtype
    have hker : V ≤ LinearMap.ker g := by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      apply (Submodule.Quotient.mk_eq_zero W).mpr
      exact smul_top_le_comap_smul_top N L.subtype hx
    have : Finite (LinearMap.range g) := finite_range_of_quotient g V hker
    have : Finite (LinearMap.range L.mkQ) :=
      inferInstanceAs (Finite {x // x ∈ LinearMap.range L.mkQ})
    have : Finite (LinearMap.range W.mkQ) := by
      apply finite_range_of_ker W.mkQ L.mkQ (LinearMap.range g)
      exact fun y hy => ⟨⟨y, (Submodule.Quotient.mk_eq_zero L).mp hy⟩, rfl⟩
    have : Finite (Y ⧸ W) := finite_of_range W.mkQ W.mkQ_surjective
    exact hi.false
  · have : Finite (J ⧸ (U ⊔ multiples p S J)) := finite_quotient_of_le le_sup_left
    change p ^ quotientRank p U * _ ≤ _
    rw [← card_reduction p U, ← he]
    exact Nat.mul_le_mul_right _ (index_le_of_le le_sup_left)

end B0193
