module

public import B0194.Rank.PPSelection
public import B0194.Lattice.InducedSelection

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix

variable {G H : Type*} [Group G] [Group H] {φ : H →* G} (hφ : Function.Injective φ)
  {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

theorem lmul_map_hom (φ : H →* G) (a : MonoidAlgebra ℂ H) (f : G → ℂ) (h : H) :
    lmul (MonoidAlgebra.mapDomain φ a) f (φ h) = lmul a (f ∘ φ) h := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [lmul_zero_left]
  | add a b ha hb =>
    rw [MonoidAlgebra.mapDomain_add, lmul_add_left, lmul_add_left, Pi.add_apply, Pi.add_apply,
      ha, hb]
  | single t r =>
    rw [MonoidAlgebra.mapDomain_single, lmul_single, lmul_single]
    simp only [Function.comp_apply, map_mul, map_inv]

theorem homRestrict_convolveCLM (A : Matrix ι κ (MonoidAlgebra ℂ H)) (x : L2 (κ × G)) :
    homRestrict hφ ι (convolveCLM (A.map (MonoidAlgebra.mapDomain φ)) x) =
      convolveCLM A (homRestrict hφ κ x) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, h⟩ := p
  rw [homRestrict_apply, convolveCLM_apply, convolveCLM_apply, convolve_eq_sum_lmul,
    convolve_eq_sum_lmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply, lmul_map_hom]
  rfl

include hφ in
theorem vnRank_map_hom (A : Matrix ι κ (MonoidAlgebra ℂ H)) :
    vnRank (A.map (MonoidAlgebra.mapDomain φ)) = vnRank A := by
  let e := (Fintype.equivFin ι).symm
  let f := (Fintype.equivFin κ).symm
  rw [← vnRank_submatrix_equiv A e f, ← vnRank_submatrix_equiv (A.map _) e f]
  exact vnRank_map_injective φ hφ (A.submatrix e f)

theorem induced_comapInv (A : Matrix ι κ (MonoidAlgebra ℂ H)) (X : InvariantSubspace ι H) :
    induced hφ (comapInv (convolveCLM A) (convolveCLM_commutes A) X) =
      comapInv (convolveCLM (A.map (MonoidAlgebra.mapDomain φ))) (convolveCLM_commutes _)
        (induced hφ X) := by
  let B := A.map (MonoidAlgebra.mapDomain φ)
  apply Subtype.ext
  ext x
  change (∀ g, convolveCLM A (homRestrict hφ κ (rightTranslate g x)) ∈ X.1) ↔
    ∀ g, homRestrict hφ ι (rightTranslate g (convolveCLM B x)) ∈ X.1
  refine forall_congr' fun g => ?_
  rw [← convolveCLM_commutes B g x]
  unfold B
  rw [homRestrict_convolveCLM]

theorem induced_closedRange (A : Matrix ι κ (MonoidAlgebra ℂ H)) :
    induced hφ (closedRange A) = closedRange (A.map (MonoidAlgebra.mapDomain φ)) := by
  let B := A.map (MonoidAlgebra.mapDomain φ)
  symm
  apply eq_of_le_of_dim_le
  · refine Submodule.topologicalClosure_minimal _ ?_ (induced hφ (closedRange A)).2.1
    rintro _ ⟨x, rfl⟩ g
    change homRestrict hφ ι (rightTranslate g (convolveCLM B x)) ∈ (closedRange A).1
    rw [← convolveCLM_commutes B]
    unfold B
    rw [homRestrict_convolveCLM]
    exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
  · rw [dim_induced, dim_closedRange, dim_closedRange, vnRank_map_hom hφ]

theorem induced_projectedKernel (A : Matrix ι κ (MonoidAlgebra ℂ H))
    (B : Matrix ι μ (MonoidAlgebra ℂ H)) :
    induced hφ (projectedKernel A B) = projectedKernel (A.map (MonoidAlgebra.mapDomain φ))
      (B.map (MonoidAlgebra.mapDomain φ)) := by
  rw [projectedKernel_eq_comap, projectedKernel_eq_comap, induced_comapInv, induced_closedRange]

theorem dimDist_induced (X Y : InvariantSubspace ι H) :
    dimDist dim (induced hφ X) (induced hφ Y) = dimDist dim X Y := by
  rw [dimDist, ← induced_inf, dim_induced, dim_induced, dim_induced]
  rfl

theorem IsPP.induce {X : InvariantSubspace ι H} (hx : IsPP X) : IsPP (induced hφ X) := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hx
  rw [induced_projectedKernel]
  exact isPP_projectedKernel _ _

theorem PPClosure.induce {X : InvariantSubspace ι H} (hx : PPClosure X) :
    PPClosure (induced hφ X) :=
  DimClosure.map hx _ (fun _ h => h.induce hφ) fun _ _ => (dimDist_induced hφ _ _).le

theorem induced_mapInv_le_iff (A : Matrix ι κ (MonoidAlgebra ℂ H))
    (X : InvariantSubspace κ H) (Y : InvariantSubspace ι H) :
    (∀ x ∈ (induced hφ X).1, convolveCLM (A.map (MonoidAlgebra.mapDomain φ)) x ∈
      (induced hφ Y).1) ↔ ∀ x ∈ X.1, convolveCLM A x ∈ Y.1 := by
  change induced hφ X ≤ comapInv _ (convolveCLM_commutes
    (A.map (MonoidAlgebra.mapDomain φ))) (induced hφ Y) ↔
    X ≤ comapInv _ (convolveCLM_commutes A) Y
  rw [← induced_comapInv, induced_le_induced_iff]

end B0194
