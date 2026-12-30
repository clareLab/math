module

public import B0194.Rank.OreSylvester
public import B0194.Rank.ModelImage
public import B0194.Rank.AmenableKernel
public import B0194.Rank.FiniteCenter
public import B0194.Rank.Augmentation

@[expose] public noncomputable section

namespace B0194

variable {G D : Type*} [Group G] [DivisionRing D] {k : Subfield ℂ}

theorem IsAmenable.tau_eq_rowRank [UniqueProds G] (ha : IsAmenable G)
    (φ : MonoidAlgebra k G →+* D) (hi : Function.Injective φ)
    {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) : tau k A = rowRank (A.map φ) := by
  have ho : LeftOre (MonoidAlgebra k G) := ha.leftOre
  change (tauSylvester k G).rank A = _
  refine ho.rank_eq_of_scalar_of_injective φ hi (tauSylvester k G) ?_ A
  intro x hx
  have hn : toComplex k x ≠ 0 := by
    intro he
    apply hx
    ext g
    rw [← coeff_toComplex, he]
    rfl
  change vnRank (fun _ _ : Fin 1 => toComplex k x) = 1
  exact ha.scalar_rank hn

theorem IsAmenable.dominatesModelLimits (ha : IsAmenable G)
    (h : ∀ m n (A : Mat (MonoidAlgebra k G) m n), (augRank A : ℝ) ≤ tau k A) :
    DominatesModelLimits k G (tauFun k G) := by
  have : UniqueProds G := (locallyIndicable_of_augRank_le k h).uniqueProds
  have ho : LeftOre (MonoidAlgebra k G) := ha.leftOre
  obtain ⟨L, _, φ, hi, hg⟩ := ho.exists_generated
  have ht {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) := ha.tau_eq_rowRank φ hi A
  have hd := (ho.augmentation_iff φ hi hg).mp fun m n A =>
    (h m n A).trans_eq (ht A)
  intro I ω s σ hs m n A r hr
  exact (hd I ω s σ hs m n A r hr).trans_eq (ht A).symm

end B0194
