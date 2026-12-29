module

public import B0188.ProP.CosetColumn

@[expose] public section

open B0176 B0183

namespace B0188

open Matrix

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k : Type u} [Field k] {a b c : ℕ} (H : Subgroup G) (ho : IsOpen (H : Set G))
  [CompactSpace H] (e : Fin H.index ≃ G ⧸ H) (ch : SeparatingChain G)
  (A : Mat (completedGroupAlgebra G k) a c)
  (B : Mat (completedGroupAlgebra H k) (a * H.index) (c * H.index))
  (D : Mat (completedGroupAlgebra G k) a b)
  (E : Mat (completedGroupAlgebra H k) (a * H.index) (b * H.index))

include ho ch in
theorem exists_mul_of_cosetRestriction (hA : IsCosetRestriction H e A B)
    (hD : IsCosetRestriction H e D E) (Y) (hy : B = E * Y) :
    ∃ X, A = D * X := by
  let j := e.symm (QuotientGroup.mk (1 : G))
  choose x hx using fun (l : Fin b) (m : Fin c) => exists_completed_cosetColumn H ho e ch j
    (fun i => Y (finProdFinEquiv (l, i)) (finProdFinEquiv (m, j)))
  let X := Matrix.of x
  have he (U : OpenNormalSubgroup G) (hu : U.toSubgroup ≤ H) :
      A.map (quotientEvaluation k U) = (D * X).map (quotientEvaluation k U) := by
    let V := subgroupIntersection H U
    let f := quotientInclusion H U
    let r := cosetRepresentatives H U e
    let _ := Fintype.ofFinite (GroupQuotient U)
    have hcol (m : Fin c) (t : Fin (b * H.index)) :
        cosetMatrix f r (X.map (quotientEvaluation k U)) t (finProdFinEquiv (m, j)) =
          Y.map (quotientEvaluation k V) t (finProdFinEquiv (m, j)) := by
      obtain ⟨⟨l, i⟩, rfl⟩ := finProdFinEquiv.surjective t
      rw [cosetMatrix_apply]
      exact hx l m U hu i
    refine Matrix.ext fun l m => cosetColumn_injective f r (cosetMap_bijective H U e hu) j ?_
    funext i
    dsimp only
    unfold f r
    rw [← cosetMatrix_apply, ← cosetMatrix_apply, Matrix.map_mul,
      cosetMatrix_mul _ _ (cosetMap_bijective H U e hu), ← hA U hu, ← hD U hu, hy,
      Matrix.map_mul, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => congrArg (_ * ·) (hcol m t).symm
  obtain ⟨n, hn⟩ := ch.exists_subset _ (ho.mem_nhds (one_mem H))
  refine ⟨X, Matrix.ext fun l m => Subtype.ext (funext fun U => ?_)⟩
  let W := ch.subgroup n ⊓ U
  have hw : W.toSubgroup ≤ H := fun _ hg => hn hg.1
  have hh : (A l m).val W = ((D * X) l m).val W := congrFun (congrFun (he W hw) l) m
  rw [← (A l m).property W U inf_le_right, hh, ((D * X) l m).property]

end B0188
