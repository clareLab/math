module

public import B0194.Rank.OreCondition

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra

variable {H G E : Type*} [Group H] [Group G] [DivisionRing E]
  {f : H →* G} (hf : Function.Injective f)

theorem comapDomain_mul_mapDomain (x : MonoidAlgebra E G) (a : MonoidAlgebra E H) :
    comapDomain f hf (x * mapDomain f a) = comapDomain f hf x * a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, mul_add, comapDomain_add, ha, hb, mul_add]
  | single h c =>
    ext g
    simp [mapDomain_single]

include hf in
theorem LeftOre.of_injective (ho : LeftOre (MonoidAlgebra E G)) :
    LeftOre (MonoidAlgebra E H) := by
  intro a b hb
  have hn : mapDomain f b ≠ 0 :=
    fun h => hb (mapDomain_injective hf (h.trans (mapDomain_zero _).symm))
  obtain ⟨s, r, hs, he⟩ := ho (mapDomain f a) _ hn
  have hx : ∃ g, s.coeff g ≠ 0 := by
    by_contra! h
    exact hs (by ext g; exact h g)
  obtain ⟨g, hg⟩ := hx
  let c : MonoidAlgebra E G := single g⁻¹ 1
  refine ⟨comapDomain f hf (c * s), comapDomain f hf (c * r), ?_, ?_⟩
  · intro h
    have hh := congrArg (fun p : MonoidAlgebra E H => p.coeff 1) h
    simp [c, hg] at hh
  · rw [← comapDomain_mul_mapDomain, ← comapDomain_mul_mapDomain, mul_assoc, mul_assoc, he]

end B0194
