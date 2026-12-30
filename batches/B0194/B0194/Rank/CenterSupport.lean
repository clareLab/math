module

public import B0194.Rank.OrbitCenter

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix
open scoped InnerProductSpace Classical

variable {ι κ μ G V : Type*} [Group G] [MulAction G V] [Fintype ι] [Fintype κ] [Fintype μ]

theorem centerRank_reindex_rows (A : Matrix ι κ (MonoidAlgebra ℂ G)) (e : μ ≃ ι) :
    centerRank (A.submatrix e (Equiv.refl _)) = centerRank A := by
  let B := A.submatrix e (Equiv.refl _)
  have he (x : L2 (κ × G)) (i : μ) (g : G) :
      (convolveCLM B x : μ × G → ℂ) (i, g) =
        (convolveCLM A x : ι × G → ℂ) (e i, g) := by
    rw [convolveCLM_apply, convolveCLM_apply]
    rfl
  have hk : (convolveCLM B).ker = (convolveCLM A).ker := by
    ext x
    change convolveCLM B x = 0 ↔ convolveCLM A x = 0
    constructor
    · intro h
      refine lp.ext (funext fun ⟨i, g⟩ => ?_)
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [← he, h]
      rfl
    · intro h
      refine lp.ext (funext fun ⟨i, g⟩ => ?_)
      rw [he, h]
      rfl
  have ho : (convolveCLM B).kerᗮ = (convolveCLM A).kerᗮ :=
    congrArg Submodule.orthogonal hk
  unfold centerRank
  rw [centerDimension_range _ (convolveCLM_commutes _),
    centerDimension_range _ (convolveCLM_commutes _)]
  exact congrArg centerDimension (ContinuousLinearMap.ext (starProjection_eq_of_eq ho))

theorem CenterValuedAtiyah.centerRank_mem (h : CenterValuedAtiyah ⊤ G)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) : centerRank A ∈ centerTraceGroup ⊤ G := by
  rw [← centerRank_reindex_rows A (Fintype.equivFin ι).symm,
    ← centerRank_reindex _ (Fintype.equivFin κ).symm]
  generalize Matrix.submatrix _ _ _ = B
  obtain ⟨D, rfl⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective G) B
  exact (centerValuedAtiyah_iff ⊤).mp h _ _ D

def DiscreteCenterRanks (G : Type*) [Group G] : Prop :=
  CenterValuedAtiyah ⊤ G ∧ ∃ d : ℕ, 0 < d ∧ RankDenominator G d

theorem discreteCenterRanks_finite [Finite G] : DiscreteCenterRanks G := by
  let := Fintype.ofFinite G
  refine ⟨centerValuedAtiyah_finite (fun _ _ => trivial), Nat.card G, Nat.card_pos, ?_⟩
  intro m n A
  refine ⟨(regularMatrix A).rank, ?_⟩
  rw [Int.cast_natCast, Nat.card_eq_fintype_card, vnRank]
  exact card_mul_sum_norm_sq A

theorem DiscreteCenterRanks.centerDim_mem (h : DiscreteCenterRanks G)
    (X : InvariantSubspace ι G) (hx : HasDenseFiniteSupport X.1) :
    centerDim X.1 ∈ centerTraceGroup ⊤ G := by
  obtain ⟨d, hp, hd⟩ := h.2
  obtain ⟨J, _, A, he⟩ := hd.exists_dense_range hp X hx
  rw [← he, centerDim_closure]
  exact h.1.centerRank_mem A

theorem centerDim_mem_of_orbits (label : ι → V)
    (hd : ∀ i, DiscreteCenterRanks (MulAction.stabilizer G (label i)))
    (X : Submodule ℂ (L2 (ι × G))) (hc : IsClosed (X : Set (L2 (ι × G))))
    (hi : IsRightInvariant X) (hx : HasDenseFiniteSupport X)
    (hs : ∀ v, ∀ x ∈ X, l2Select {p : ι × G | p.2⁻¹ • label p.1 = v} x ∈ X) :
    centerDim X ∈ centerTraceGroup ⊤ G := by
  let C := OrbitCoordinates.ofLabel G label
  rw [C.centerDim_eq X hc hi hs]
  refine AddSubgroup.sum_mem _ fun a _ => induceCenter_mem _ ?_
  have hh : DiscreteCenterRanks (C.H a) := by
    obtain ⟨i, hi'⟩ := OrbitCoordinates.ofLabel_representative (G := G) label a
    unfold OrbitCoordinates.H
    rw [show C.r a = _ from hi']
    exact hd i
  let W : InvariantSubspace (C.J a) (C.H a) :=
    ⟨fibreSpace _ (orbitEmbedding_injective C.r C.e C.t a) X,
      isClosed_fibreSpace _ _ X hc,
      isRightInvariant_orbit_fibre _ _ _ label C.disjoint C.transport X hi hs a⟩
  refine hh.centerDim_mem W (hx.fibre _ (orbitEmbedding_injective C.r C.e C.t a) ?_)
  rw [range_orbitEmbedding C.r C.e C.t label C.disjoint C.transport]
  exact hs _

end B0194
