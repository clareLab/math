module

public import B0194.Rank.ScalarLimit
public import B0194.Rank.RankUltraproduct

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

universe u v

theorem isUnit_of_scalar_matrix {R : Type*} [Ring R] (x : R)
    (h : IsUnit (Matrix.of fun (_ _ : Fin 1) => x)) : IsUnit x := by
  obtain ⟨B, hl, hr⟩ := isUnit_iff_exists.mp h
  refine ⟨⟨x, B 0 0, ?_, ?_⟩, rfl⟩
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun M => M 0 0) hl
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun M => M 0 0) hr

namespace FiniteQuotientFamily

variable {G I : Type u} [Group G] (P : FiniteQuotientFamily G I) (ω : Ultrafilter I)
  (E : Type v) [DivisionRing E]

def regularEmbedding : MonoidAlgebra E G →+* RankUltraproduct ω E P.Q :=
  (RankUltraproduct.mk ω E P.Q).comp (RingHom.pi fun i =>
    (regularRepresentation E (P.Q i)).comp (mapDomainRingHom E (P.π i)))

theorem tendsto_regularEmbedding (m n : ℕ) (A : Mat (MonoidAlgebra E G) m n) :
    Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) ω
      (𝓝 ((RankUltraproduct.rank ω E P.Q).rank (A.map (P.regularEmbedding ω E)))) :=
  RankUltraproduct.tendsto_rank ω E P.Q
    (A.map (RingHom.pi fun i =>
      (regularRepresentation E (P.Q i)).comp (mapDomainRingHom E (P.π i))))

theorem isUnit_regularEmbedding (h : P.Growing ω) (x : MonoidAlgebra E G) (hx : x ≠ 0) :
    IsUnit (P.regularEmbedding ω E x) := by
  apply isUnit_of_scalar_matrix
  rw [RankUltraproduct.isUnit_iff, Nat.cast_one]
  exact tendsto_nhds_unique
    (P.tendsto_regularEmbedding ω E 1 1 (Matrix.of fun (_ _ : Fin 1) => x))
    (P.scalar_limit h x hx)

theorem regularEmbedding_injective (h : P.Growing ω) :
    Function.Injective (P.regularEmbedding ω E) := by
  have hn : Nontrivial (RankUltraproduct ω E P.Q) := by
    let r := RankUltraproduct.rank ω E P.Q
    refine ⟨0, 1, fun he => ?_⟩
    exact zero_ne_one (r.scalarRank_zero.symm.trans ((congrArg r.scalarRank he).trans
      r.scalarRank_one))
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  by_contra he
  exact (P.isUnit_regularEmbedding ω E h x he).ne_zero hx

end FiniteQuotientFamily

end B0194
