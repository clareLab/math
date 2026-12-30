module

public import B0192.Topology.BundleKernel
public import B0192.GraphRing.Relators.Theorems
public import B0192.GraphRing.IntegralCharacter
public import B0192.Descent.FreeProduct

public section

namespace B0192

open Bundle

universe u v

theorem bundleEmbedding : BundleEmbedding.{u, v} := by
  intro B _ _ q hq F _ E _ _ _ _ t a j
  obtain ⟨hi, he⟩ := fiber_exact_over_real_cover hq F E t a
  obtain ⟨φ, hφ⟩ := exists_injective_character_of_real_cover hq t
  let p := FundamentalGroup.map ⟨_, FiberBundle.continuous_proj F E⟩ (TotalSpace.mk' F (q t) a)
  let χ := φ.comp p
  have hk : j.range = χ.ker := by
    refine he.trans ?_
    ext g
    exact (map_eq_one_iff φ hφ).symm
  refine ⟨⟨hi, χ, hk⟩, isHereditarilyHughesFreeEmbeddable_of_injective j hi, fun h => ?_⟩
  apply isHereditarilyHughesFreeEmbeddable_of_character χ
  rw [← hk]
  exact isHereditarilyHughesFreeEmbeddable_of_mulEquiv (MonoidHom.ofInjective hi) h

theorem bundleOneRelatorDivision : BundleOneRelatorDivision.{u, v} := by
  intro B _ _ q hq F _ E _ _ _ _ t a G ht ι r he
  obtain ⟨e⟩ := he
  obtain ⟨⟨hi, _⟩, h⟩ := bundleEmbedding B q hq F E t a
  have hf := isTorsionFreeGroup_of_injective _ hi ht
  have hg := h.mpr (isHereditarilyHughesFreeEmbeddable_of_mulEquiv e.symm
    (oneRelatorEmbedding ι r (isTorsionFreeGroup_of_mulEquiv e hf)))
  exact ⟨hg, fun H K _ => (virtualIndicability_and_linnell_of_hughesFree K (hg H)).2⟩


end B0192
