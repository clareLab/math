module

public import B0194.Rank.SubfieldSystems

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix MonoidAlgebra PP

universe u

variable {G H : Type u} [Group G] [Group H] {k : Subfield ℂ}
  {i : H →* G} (hi : Function.Injective i)

include hi in
theorem tau_agrees_of_range {J : Subgroup G} {r : SylvesterRank (MonoidAlgebra k G)}
    (hr : ∀ m n (A : Mat (MonoidAlgebra k H) m n),
      r.rank (A.map (mapDomainRingHom k i)) = tau k A) (hj : J ≤ i.range)
    (m n : ℕ) (A : Mat (MonoidAlgebra k J) m n) :
    r.rank (A.map (mapDomain ((↑) : J → G))) = tau k (A.map (mapDomain ((↑) : J → G))) := by
  let e := MulEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ he => hi (congrArg Subtype.val he), i.rangeRestrict_surjective⟩
  let j := e.symm.toMonoidHom.comp (Subgroup.inclusion hj)
  have he (x : J) : i (j x) = x := congrArg Subtype.val
    (e.apply_symm_apply (Subgroup.inclusion hj x))
  have hm : A.map (mapDomain ((↑) : J → G)) =
      (A.map (mapDomain j)).map (mapDomainRingHom k i) := by
    refine Matrix.ext fun a b => ?_
    change mapDomain ((↑) : J → G) (A a b) = mapDomain i (mapDomain j (A a b))
    induction A a b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mapDomain_add, hx, hy]
    | single x c => rw [mapDomain_single, mapDomain_single, mapDomain_single, he]
  rw [hm, hr, tau_map_hom hi]

variable {ι κ μ α β : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]

theorem length_tau (A : Matrix ι κ (MonoidAlgebra k G))
    (B : Matrix ι μ (MonoidAlgebra k G)) :
    length (tauSylvester k G) (system A B) =
      dim (projectedKernel (A.map (toComplexHom k G)) (B.map (toComplexHom k G))) := by
  rw [← length_map (toComplexHom k G) (tauSylvester k G) (vnRankSylvester G)
    (fun _ _ _ => rfl), length_system, dim_projectedKernel]

theorem length_inf_tau (A : Matrix ι κ (MonoidAlgebra k G))
    (B : Matrix ι μ (MonoidAlgebra k G)) (C : Matrix α κ (MonoidAlgebra k G))
    (D : Matrix α β (MonoidAlgebra k G)) :
    length (tauSylvester k G) (system A B ⊓ system C D) =
      dim (projectedKernel (A.map (toComplexHom k G)) (B.map (toComplexHom k G)) ⊓
        projectedKernel (C.map (toComplexHom k G)) (D.map (toComplexHom k G))) := by
  rw [← length_inf_map (toComplexHom k G) (tauSylvester k G) (vnRankSylvester G)
    (fun _ _ _ => rfl), system_inf, length_system, projectedKernel_inf, dim_projectedKernel]

namespace triangularSubring

variable {J : Subgroup (GroupDouble i)} (hj : J ≤ (doubleMap i false).range)
  (hm : RelativelyMaximal k (GroupDouble i) J)

include hi hj hm

theorem doubleIntersection_tau (A : Matrix ι κ (MonoidAlgebra k G))
    (B : Matrix ι μ (MonoidAlgebra k G)) :
    let X := projectedKernel (A.map (toComplexHom k G)) (B.map (toComplexHom k G))
    doubleIntersection (mapDomainRingHom k i) (tauSylvester k H) (tauSylvester k G)
      (fun _ _ M => tau_map_hom hi M) A B =
      dim (induced (doubleMap_injective i hi false) X ⊓
        induced (doubleMap_injective i hi true) X) := by
  intro X
  let p := tauSylvester k H
  let q := tauSylvester k G
  let s := tauSylvester k (GroupDouble i)
  let a := doubleRingMap i k false
  let b := doubleRingMap i k true
  obtain ⟨r, hr, hgreat, hv⟩ := exists_greatest_doubleRank i p q
    (fun _ _ M => tau_map_hom hi M)
  have he := hm r (hgreat s (fun j _ _ M => tau_map_hom (doubleMap_injective i hi j) M))
    (tau_agrees_of_range (doubleMap_injective i hi false) (hr false) hj)
  have hs : s.rankOf (stack (A.map a) (B.map a) (A.map b) (B.map b)) =
      (system (mapDomainRingHom k i) Bool p q).value
        (doubleIncidence (mapDomainRingHom k i) A B) := by
    refine Eq.trans ?_ (hv ι κ μ A B)
    symm
    unfold SylvesterRank.rankOf
    exact he _ _ _
  have hb (j : Bool) : s.rankOf (B.map (doubleRingMap i k j)) = q.rankOf B :=
    tau_map_hom (doubleMap_injective i hi j)
      (B.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin μ).symm)
  have hl := length_inf_tau (A.map a) (B.map a) (A.map b) (B.map b)
  rw [length_intersection, hs, show s.rankOf (B.map a) = q.rankOf B from hb false,
    show s.rankOf (B.map b) = q.rankOf B from hb true, ← two_mul] at hl
  unfold a b doubleRingMap at hl
  simp only [toComplexHom_mapDomain] at hl
  unfold X
  refine (doubleIntersection_eq (mapDomainRingHom k i) p q
    (fun _ _ M => tau_map_hom hi M) A B).trans ?_
  rw [induced_projectedKernel, induced_projectedKernel]
  exact hl

theorem exists_dimDist_lt_tau (A : Matrix ι κ (MonoidAlgebra k G))
    (B : Matrix ι μ (MonoidAlgebra k G)) (ε : ℝ) (hε : 0 < ε) :
    let X := projectedKernel (A.map (toComplexHom k G)) (B.map (toComplexHom k G))
    ∃ Y, IsPPOver k Y ∧ dimDist dim X (induced hi Y) <
      intersectionDefect (doubleMap_injective i hi false)
        (doubleMap_injective i hi true) X + ε := by
  intro X
  by_contra! h
  let f := mapDomainRingHom k i
  let p := tauSylvester k H
  let q := tauSylvester k G
  let hc := fun m n (M : Mat (MonoidAlgebra k H) m n) => tau_map_hom hi M
  have he : doubleIntersection f p q hc A B =
      dim (induced (doubleMap_injective i hi false) X ⊓
        induced (doubleMap_injective i hi true) X) := doubleIntersection_tau hi hj hm A B
  have hl : doubleIntersection f p q hc A B ≤
      doubleIntersection f p q hc A B - ε := by
    apply doubleIntersection_le
    intro α β _ _ C D
    let Y := projectedKernel (C.map (toComplexHom k H)) (D.map (toComplexHom k H))
    have hh := h Y (isPPOver_projectedKernel C D)
    rw [dimDist, dim_induced, intersectionDefect, inf_comm X] at hh
    rw [he]
    dsimp only [p, q, f]
    rw [length_inf_tau, length_tau, toComplexHom_mapDomain, toComplexHom_mapDomain,
      ← induced_projectedKernel hi]
    unfold Y at hh
    linarith
  linarith

end triangularSubring

end B0194
