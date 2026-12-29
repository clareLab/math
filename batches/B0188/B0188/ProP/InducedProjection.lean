module

public import B0188.ProP.InducedBasis
public import B0188.ProP.TensorAugmentation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} {R : Type u} [Field R]
  {H : Subgroup G} [CompactSpace H] {f : H →* Multiplicative ℤ_[p]}
  {t : Multiplicative ℤ_[p] →* H} [CompactSpace f.ker]
  {he : Function.RightInverse t f} {hp : (p : R) ∈ (⊥ : Ideal R)}
  {hH : IsProPGroup p H} {b : FreeProPBasis p f.ker X}
  {D : FoxDerivatives f t he hp hH b}

namespace FoxDerivatives.Presentation

variable (P : Presentation D) (n : ℕ)


open PiTensorProduct

variable [Fintype (G ⧸ H)]

omit [CompactSpace G] in
theorem tensorAugmentation_action (g : G) (x : P.inducedSpace n) :
    P.tensorAugmentation n (G ⧸ H) (P.inducedAction n g x) =
      P.tensorAugmentation n (G ⧸ H) x := by
  suffices P.tensorAugmentation n (G ⧸ H) ∘ₗ P.inducedAction n g =
      P.tensorAugmentation n (G ⧸ H) from LinearMap.congr_fun this x
  refine PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)
  change P.tensorAugmentation n (G ⧸ H)
    (tensorAction H (P.expandedAction n) g (tprod R y)) =
    P.tensorAugmentation n (G ⧸ H) (tprod R y)
  rw [tensorAction_tprod, P.tensorAugmentation_tprod, P.tensorAugmentation_tprod]
  exact Fintype.prod_equiv (MulAction.toPerm g⁻¹) _ _
    fun i => P.expandedAugmentation_action n _ _

variable [DecidableEq (G ⧸ H)]

omit [CompactSpace G] in
theorem tensorProjection_action (m : ℕ) (g : G) (x : P.inducedSpace n) :
    (P.expandedGrading n).projection (G ⧸ H) m (P.inducedAction n g x) =
    P.inducedAction n g ((P.expandedGrading n).projection (G ⧸ H) m x) := by
  let L := P.expandedGrading n
  let l := fun i => P.expandedAction n (cosetCocycle H g i)
  let T := reindex R (fun _ : G ⧸ H => P.expandedSpace n) (MulAction.toPerm g)
  change L.projection (G ⧸ H) m (PiTensorProduct.map l (T x)) =
    PiTensorProduct.map l (T (L.projection (G ⧸ H) m x))
  rw [L.projection_map L l (fun i => P.expandedGrading_action n _)]
  exact congrArg (PiTensorProduct.map l) (L.projection_reindex _ m x)

omit [CompactSpace G] in
theorem exists_projection_unit :
    ∃ x : P.inducedSpace n, (P.expandedGrading n).projection (G ⧸ H) 0 x = x ∧
      P.tensorAugmentation n (G ⧸ H) x = 1 := by
  refine ⟨_, ?_, P.tensorAugmentation_one n (G ⧸ H)⟩
  rw [P.tensorProjection_zero, map_tprod]
  apply congrArg (tprod R (s := fun _ : G ⧸ H => P.expandedSpace n))
  funext i
  simp [expandedGrading, Expansion.grading, Expansion.projection]
  rfl

end FoxDerivatives.Presentation

end B0188
