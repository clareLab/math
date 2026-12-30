module

public import B0194.Rank.SoficModels
public import B0194.Rank.UnitaryApproximation

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open Matrix hiding single
open scoped Classical

variable {G Q I : Type*} [Group G] [Group Q] (k : Subfield ℂ) {m n d : ℕ}

theorem rank_map_subfield {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ k) :
    (A.map k.subtype).rank = A.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  exact rowRank_map_of_embedding k.subtype A

theorem IsMatrixModel.of_map_subfield {ω : Ultrafilter I} {s : I → ℕ}
    (ρ : ∀ i, G → Mat k (s i) (s i))
    (h : IsMatrixModel ω s (fun i g => (ρ i g).map k.subtype)) : IsMatrixModel ω s ρ := by
  refine ⟨h.1, fun i => ?_, fun g u => ?_⟩
  · have he := h.2.1 i
    dsimp only at he
    rw [← Matrix.map_one k.subtype (map_zero _) (map_one _)] at he
    exact Matrix.ext fun a b => k.subtype.injective (congrArg (fun M => M a b) he)
  · refine (h.2.2 g u).congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [← Matrix.map_mul, ← rank_map_subfield k (ρ i (g * u) - ρ i g * ρ i u)]
    have he (A B : Mat k (s i) (s i)) :
        (A - B).map k.subtype = A.map k.subtype - B.map k.subtype :=
      Matrix.ext fun _ _ => map_sub k.subtype _ _
    rw [he]

theorem modelMatrix_subfield (ρ : G → Mat k d d) (A : Mat (MonoidAlgebra k G) m n) :
    modelMatrix (fun g => (ρ g).map k.subtype) (A.map (toComplex k)) =
      (modelMatrix ρ A).map k.subtype := by
  rw [← modelExpansion_augmentation, ← modelExpansion_augmentation]
  suffices ∀ x : MonoidAlgebra k G, ∀ i j,
      augmentation (modelBlock (fun g => (ρ g).map k.subtype) (toComplex k x) i j) =
        k.subtype (augmentation (modelBlock ρ x i j)) from
    Matrix.ext fun i j => this (A i.1 j.1) i.2 j.2
  intro x i j
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [toComplex, modelBlock_zero, augmentation_zero]
  | add x y hx hy =>
    have he : toComplex k (x + y) = toComplex k x + toComplex k y := map_add (toComplexHom k G) _ _
    rw [he, modelBlock_add, modelBlock_add, Matrix.add_apply, Matrix.add_apply,
      augmentation_add, augmentation_add, map_add, hx, hy]
  | single g a =>
    simp [toComplex, MonoidAlgebra.map_single, modelBlock_single, augmentation_single]

theorem tau_mapDomain_eq (q : G →* Q) (A : Mat (MonoidAlgebra k G) m n) :
    tau k (A.map (mapDomain q)) = vnRank ((A.map (toComplex k)).map (mapDomain q)) := by
  refine congrArg vnRank (Matrix.ext fun i j => ?_)
  simp only [Matrix.map_apply]
  induction A i j using MonoidAlgebra.induction_linear with
  | zero => simp [toComplex]
  | add x y hx hy =>
    simp only [toComplex, mapDomain_add, MonoidAlgebra.map_add] at hx hy ⊢
    rw [hx, hy]
  | single g a => simp [toComplex, MonoidAlgebra.map_single]

theorem IsSofic.quotient_bound (q : G →* Q) (h : IsSofic Q) (hq : Function.Surjective q)
    (hd : DominatesModelLimits k G (tauFun k G)) (A : Mat (MonoidAlgebra k G) m n) :
    tau k (A.map (mapDomain q)) ≤ tau k A := by
  let P := fun (l : ℕ) (X : Mat ℂ l l) => ∃ Y : Mat k l l, Y.map k.subtype = X
  obtain ⟨s, σ, hs, hp⟩ := exists_unitaryModel q P (by
    intro S ε hε
    obtain ⟨l, p, hl, ho, hm, ht⟩ := h.permutation_approximation S ε hε
    refine ⟨l, fun g => permMatrixHom (p g), hl, by simp only [ho, map_one],
      fun _ => permMatrix_unitary _, ?_, hm, ht⟩
    intro g
    refine ⟨permMatrixHom (p g), Matrix.ext fun i j => ?_⟩
    simp [PEquiv.toMatrix_apply]
    split <;> simp)
  choose ρ hρ using hp
  have he : (fun i g => (ρ i g).map k.subtype) = σ := funext fun i => funext (hρ i)
  have hm := IsMatrixModel.of_map_subfield k (s := s) (ω := modelFilter G) ρ
    (by rw [he]; exact hs.model)
  obtain ⟨r, hr, ht⟩ := hs.exists_rank hq
  rw [tau_mapDomain_eq]
  refine (hr _ _ _).trans (hd _ _ _ _ hm _ _ A _ ?_)
  refine (ht _ _ (A.map (toComplex k))).congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [← he, modelMatrix_subfield, rank_map_subfield]

end B0194
