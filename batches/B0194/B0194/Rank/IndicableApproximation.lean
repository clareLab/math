module

public import B0194.Rank.HughesMaximality
public import B0194.Rank.MarkedApproximation
public import B0194.Rank.InvertibleMinor

@[expose] public noncomputable section

namespace B0194

variable {G : Type*} [Group G]

theorem VirtuallyLocallyIndicable.subgroup (h : VirtuallyLocallyIndicable G)
    (H : Subgroup G) : VirtuallyLocallyIndicable H := by
  obtain ⟨K, _, hk⟩ := h
  let f := (H.subtype.comp (K.subgroupOf H).subtype).codRestrict K fun x => x.property
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext
    (congrArg (fun t : K => t.val) he))
  exact ⟨K.subgroupOf H, inferInstance, locallyIndicable_of_injective f hi hk⟩

theorem VirtuallyLocallyIndicable.markedApproximation (h : VirtuallyLocallyIndicable G)
    {r : ℕ} (q : FreeGroup (Fin r) →* G) : MarkedApproximation q :=
  markedApproximation_of_maximal_range q ((h.subgroup q.range).isMaximalRank ⊤)

theorem IsHughesFree.rank_eq_of_full {E D : Type*} [DivisionRing E] [DivisionRing D]
    {φ : MonoidAlgebra E G →+* D} (hf : IsHughesFree E G D φ) (hl : LocallyIndicable G)
    (p : SylvesterRank (MonoidAlgebra E G))
    (hu : ∀ n (B : Mat (MonoidAlgebra E G) n n), IsUnit (B.map φ) → p.rank B = n)
    (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n) : p.rank A = rowRank (A.map φ) :=
  hf.isMaximalRank hl p (fun _ _ => le_rank_of_invertible φ p hu) m n A

end B0194
