module

public import B0194.Rank.StabilizerMinimum
public import B0194.Rank.TwistedBlock

@[expose] public noncomputable section

namespace B0194

variable {G : Type*} [Group G] {T : TreeAction G} {ρ κ ε ι : Type*}
  [Fintype ρ] [Fintype κ] [Fintype ε] [Fintype ι]
  {row : ρ → T.V} {loc : κ → T.V} {edge : ε → T.V × T.V} {label : ι → T.Position}
  {M : Matrix ρ ι (MonoidAlgebra ℂ G)}
  (e : κ ⊕ ε ≃ ι) (he : ∀ i, label (e i) = T.position loc edge i)
  (hM : IsIncidence T row loc edge (M.submatrix (Equiv.refl ρ) e))

include he hM

theorem reindex_respectsStabilizers :
    OrbitCoordinates.RespectsStabilizers label row (convolveCLM M) := by
  intro p x hx
  have hh := hM.isIncidenceOperator.respectsStabilizers p (coordinateRestrict e e.injective x)
    (fun q hq => hx (e q.1, q.2) (by
      change MulAction.stabilizer G (q.2⁻¹ • label (e q.1)) ≤ _
      rw [he]
      exact hq))
  rw [convolveCLM_submatrix] at hh
  have hr : coordinateExtend (Equiv.refl ρ).symm (Equiv.refl ρ).symm.injective
      (convolveCLM M x) = convolveCLM M x :=
    lp.ext (funext fun q => coordinateExtend_apply_self _ _ _ q.1 q.2)
  rwa [hr] at hh

theorem reindex_attainsMinimum (C : OrbitCoordinates G label) (R : OrbitCoordinates G row) :
    C.AttainsMinimum R (convolveCLM M) := by
  let L := convolveCLM (M.submatrix (Equiv.refl ρ) e)
  have hL : T.IsIncidenceOperator row loc edge L := hM.isIncidenceOperator
  have h := hL.admissible
  let D : InvariantSubspace (κ ⊕ ε) G := ⟨_, (TreeAction.isInvariantSpace_iff _).mp h.1⟩
  let Z : InvariantSubspace ρ G := ⟨_, (TreeAction.isInvariantSpace_iff _).mp h.2.1⟩
  let P := coordinateRestrict (G := G) e e.injective
  let X := comapInv P (coordinateRestrict_commutes e e.injective) D
  refine C.attainsMinimum_of_projection R _ X Z ?_ hL.vertex_projection ?_ ?_
  · intro v x hx
    change P (l2Select _ x) ∈ D.1
    have eq : P (l2Select {p : ι × G | p.2⁻¹ • label p.1 = v} x) =
        l2Select {p : (κ ⊕ ε) × G | p.2⁻¹ • T.position loc edge p.1 = v} (P x) := by
      refine lp.ext (funext fun q => ?_)
      unfold P
      rw [coordinateRestrict_apply, l2Select_apply, l2Select_apply]
      have hq : (e q.1, q.2) ∈ {p : ι × G | p.2⁻¹ • label p.1 = v} ↔
          q ∈ {p : (κ ⊕ ε) × G | p.2⁻¹ • T.position loc edge p.1 = v} := by
        change q.2⁻¹ • label (e q.1) = v ↔ _
        rw [he]
        rfl
      by_cases hm : q.2⁻¹ • T.position loc edge q.1 = v
      · rw [Set.indicator_of_mem (hq.mpr hm), Set.indicator_of_mem (hq.mp (hq.mpr hm))]
        rfl
      · rw [Set.indicator_of_notMem (mt hq.mp hm), Set.indicator_of_notMem]
        exact hm
    rw [eq]
    exact hL.select_position v _ hx
  · intro x hx
    have eq : L (P x) = convolveCLM M x := by
      unfold L P
      rw [convolveCLM_submatrix]
      exact lp.ext (funext fun q => coordinateExtend_apply_self _ _ _ q.1 q.2)
    rw [← eq]
    exact h.2.2.2.2.2 _ hx
  · have hd : X.1 = D.1.map (coordinateExtend (G := G) e e.injective).toLinearMap := by
      ext x
      change P x ∈ D.1 ↔ _
      constructor
      · intro hx
        refine ⟨P x, hx, lp.ext (funext fun q => ?_)⟩
        obtain ⟨j, g⟩ := q
        obtain ⟨i, rfl⟩ := e.surjective j
        exact coordinateExtend_apply_self _ _ _ i g
      · rintro ⟨y, hy, rfl⟩
        change coordinateRestrict e e.injective (coordinateExtend e e.injective y) ∈ D.1
        rwa [coordinateRestrict_coordinateExtend]
    have hr : vnDim L.range = vnDim (convolveCLM M).range := by
      have hh := vnRank_submatrix_equiv M (Equiv.refl ρ) e
      rw [vnRank_eq_vnDim, vnRank_eq_vnDim, opRange_eq_range, opRange_eq_range] at hh
      exact hh
    rw [hd, vnDim_map_coordinateExtend, ← Fintype.card_congr e, ← hr]
    exact hL.rank_eq

end B0194
