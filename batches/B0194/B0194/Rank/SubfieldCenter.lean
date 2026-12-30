module

public import B0194.Rank.SubfieldOrbits
public import B0194.Rank.CenterMinimum

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix MonoidAlgebra
open scoped InnerProductSpace Classical

universe u

variable {G : Type*} [Group G] {k : Subfield ℂ} {H K : Subgroup G}
  {ι ρ : Type u} [Fintype ι] [Fintype ρ]

theorem CenterValuedAtiyah.induce_centerRank (h : CenterValuedAtiyah k K) (hle : H ≤ K)
    (A : Matrix ρ ι (MonoidAlgebra k H)) :
    induceCenter H.subtype_injective (centerRank (A.map (toComplexHom k H))) ∈
      centerTraceGroup k G := by
  let f := Subgroup.inclusion hle
  let B := A.map (mapDomainRingHom k f)
  let N := B.map (toComplexHom k K)
  have hn : centerRank N ∈ centerTraceGroup k K := by
    rw [← centerRank_reindex_rows N (Fintype.equivFin ρ).symm,
      ← centerRank_reindex _ (Fintype.equivFin ι).symm]
    exact (centerValuedAtiyah_iff k).mp h _ _
      (B.submatrix (Fintype.equivFin ρ).symm (Fintype.equivFin ι).symm)
  have he (x : MonoidAlgebra ℂ H) :
      mapDomain K.subtype (mapDomain f x) = mapDomain H.subtype x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mapDomain_add, mapDomain_add, mapDomain_add, hx, hy]
    | single g c => rw [mapDomain_single, mapDomain_single, mapDomain_single]; rfl
  have hm : N.map (mapDomain K.subtype) = (A.map (toComplexHom k H)).map (mapDomain H.subtype) := by
    unfold N B
    rw [toComplexHom_mapDomain]
    exact Matrix.ext fun i j => he _
  have ht := induceCenter_mem K.subtype_injective hn
  rwa [← centerRank_map, hm, centerRank_map H.subtype_injective] at ht

theorem CenterValuedAtiyah.induce_centerDim (h : CenterValuedAtiyah k K) (hle : H ≤ K)
    {X : InvariantSubspace ι H} (hx : IsPPOver k X) :
    induceCenter H.subtype_injective (centerDim X.1) ∈ centerTraceGroup k G := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hx
  let Y := projectedKernel (A.map (toComplexHom k H)) (B.map (toComplexHom k H))
  let L := centerTraceGroup k G
  have ht := h.induce_centerRank hle (fromCols A B)
  rw [fromCols_map, centerRank_fromCols, map_add] at ht
  have hh : induceCenter H.subtype_injective (centerDim Y.1ᗮ) ∈ L := by
    have he := ContinuousLinearMap.ext (starProjection_eq_of_eq
      (Submodule.isClosed_orthogonal Y.1).submodule_topologicalClosure_eq)
    rw [centerDim, he]
    simpa only [add_sub_cancel_right] using L.sub_mem ht (h.induce_centerRank hle B)
  have he := congrArg (induceCenter H.subtype_injective) (centerDim_orthogonal Y.1 Y.2.1)
  let : DecidableEq H := Classical.typeDecidableEq H
  rw [map_add, map_nsmul, induceCenter_centerTrace, l2Extend_single, map_one] at he
  change induceCenter H.subtype_injective (centerDim Y.1) ∈ L
  rw [eq_sub_of_add_eq' he]
  exact L.sub_mem (L.nsmul_mem (centerTrace_one_mem k) _) hh

namespace OrbitCoordinates

variable {V V' : Type*} [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)

theorem centerDim_assemble_over (W : C.Family)
    (hc : ∀ a, ∃ K : Subgroup G, C.H a ≤ K ∧ CenterValuedAtiyah k K)
    (hw : ∀ a, IsPPOver k (W a)) : centerDim (C.assemble W).1 ∈ centerTraceGroup k G := by
  rw [C.centerDim_eq _ (C.assemble W).2.1 (C.assemble W).2.2 (C.select_mem W)]
  refine AddSubgroup.sum_mem _ fun a _ => ?_
  unfold assemble
  rw [fibreSpace_orbitSum _ _ _ W label C.disjoint C.transport]
  obtain ⟨K, hle, hK⟩ := hc a
  exact hK.induce_centerDim hle (hw a)

theorem centerRank_mem_of_selection {M : Matrix ρ ι (MonoidAlgebra ℂ G)}
    (hk : ∀ i j g, (M i j).coeff g ∈ k)
    (hs : ∀ a b u (hu : ∀ h : C.H a, u⁻¹ * (h : G) * u ∈ R.H b),
      C.block R (convolveCLM M) a b u ≠ 0 →
      ∀ (X : InvariantSubspace (C.J a) (C.H a)) (s : ℝ),
        PPSubspaceOver.selection k (induced (C.inclusion_injective a u hu) X) s =
          induced (C.inclusion_injective a u hu) (PPSubspaceOver.selection k X s))
    {d : ℕ} (hp : 0 < d) (hc : ∀ a, RankDenominator (C.H a) d)
    (hr : ∀ b, RankDenominator (R.H b) d)
    (hl : ∀ a, ∃ K : Subgroup G, C.H a ≤ K ∧ CenterValuedAtiyah k K)
    (hv : ∀ b, CenterValuedAtiyah k (R.H b))
    (hm : RespectsStabilizers label row (convolveCLM M))
    (ha : C.AttainsMinimum R (convolveCLM M)) : centerRank M ∈ centerTraceGroup k G := by
  obtain ⟨W, Y, h, he⟩ := ha
  obtain ⟨t, ht⟩ := C.exists_minimum_over R k hp hc hr W Y
  have hmap := C.mapsTo_selectOver R hk hs h t
  have hu := C.rank_le R _ (convolveCLM_commutes M) hm hmap
  have he' : vnDim (convolveCLM M).range =
      (Fintype.card ι : ℝ) - C.total (C.selectOver k W t) + R.total (R.selectOver k Y t) := by
    linarith
  rw [C.total_eq, R.total_eq] at he'
  have he'' := centerDim_of_minimum _ (convolveCLM_commutes M) _ _
    (C.assemble_mapsTo R _ (convolveCLM_commutes M) hm hmap) he'
  change centerDim (convolveCLM M).range ∈ centerTraceGroup k G
  rw [he'']
  let L := centerTraceGroup k G
  refine L.add_mem (L.sub_mem (L.nsmul_mem (centerTrace_one_mem k) _) ?_) ?_
  · exact C.centerDim_assemble_over _ hl fun a =>
      (PPSubspaceOver.selection_mem k (W a) t).isPPOver (hc a) hp
  · exact R.centerDim_assemble_over _ (fun b => ⟨_, le_rfl, hv b⟩) fun b =>
      (PPSubspaceOver.selection_mem k (Y b) t).isPPOver (hr b) hp

end OrbitCoordinates

end B0194
