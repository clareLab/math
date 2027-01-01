module

public import B0199.Realizations.Parts

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

structure Piece (A : CyclicRealization p F L) where
  part : Submodule ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))
  proj : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))
  commute : ∀ j x,
    proj (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension)) j x) =
      actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension)) j (proj x)
  mem : ∀ x, proj x ∈ part
  proj_self : ∀ x ∈ part, proj x = x

variable (A : CyclicRealization p F L) (Q : Piece A)

theorem piece_stable : (∀ g, ∀ x ∈ Q.part, tensorD p A.rep g x ∈ Q.part) ∧
    ∀ x ∈ Q.part, zetaOp p (2 * A.dimension) x ∈ Q.part := by
  refine ⟨fun g x hx => ?_, fun x hx => ?_⟩
  · rw [← Q.proj_self x hx]
    exact (Q.commute (some g) x) ▸ Q.mem _
  · rw [← Q.proj_self x hx]
    exact (Q.commute none x) ▸ Q.mem _
def pieceRep : Representation ℚ_[p] Gal(L/F) (SpaceP p (Module.finrank ℚ_[p] (Q.part))) :=
  restrictRep p (tensorD p A.rep) (Q.proj) (Q.mem) (Q.proj_self) (piece_stable A Q).1

def pieceOp : Module.End ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (Q.part))) :=
  restrictOp p (zetaOp p (2 * A.dimension)) (Q.proj) (Q.mem)

def pieceRetraction : SpaceP p (2 * A.dimension * (p - 1)) →ₗ[ℚ_[p]]
    SpaceP p (Module.finrank ℚ_[p] (Q.part)) :=
  retractionP p (Q.part) (Q.proj) (Q.mem)

def pieceInclusion : SpaceP p (Module.finrank ℚ_[p] (Q.part)) →ₗ[ℚ_[p]]
    SpaceP p (2 * A.dimension * (p - 1)) :=
  inclusionP p (Q.part)

theorem piece_proj_rep (g : Gal(L/F)) (x : SpaceP p (2 * A.dimension * (p - 1))) :
    Q.proj (tensorD p A.rep g x) = tensorD p A.rep g (Q.proj x) :=
  Q.commute (some g) x

theorem piece_proj_op (x : SpaceP p (2 * A.dimension * (p - 1))) :
    Q.proj (zetaOp p (2 * A.dimension) x) = zetaOp p (2 * A.dimension) (Q.proj x) :=
  Q.commute none x

theorem pieceRetraction_rep (g : Gal(L/F)) (x : SpaceP p (2 * A.dimension * (p - 1))) :
    pieceRetraction A Q (tensorD p A.rep g x) = pieceRep A Q g (pieceRetraction A Q x) :=
  retractionP_rep p (Q.mem) (Q.proj_self) (piece_stable A Q).1 (piece_proj_rep A Q) g x

theorem pieceRetraction_op (x : SpaceP p (2 * A.dimension * (p - 1))) :
    pieceRetraction A Q (zetaOp p (2 * A.dimension) x) =
      pieceOp A Q (pieceRetraction A Q x) :=
  retractionP_op p (Q.mem) (Q.proj_self) (piece_stable A Q).2 (piece_proj_op A Q) x

theorem pieceInclusion_rep (g : Gal(L/F)) (y : SpaceP p (Module.finrank ℚ_[p] (Q.part))) :
    pieceInclusion A Q (pieceRep A Q g y) = tensorD p A.rep g (pieceInclusion A Q y) :=
  inclusionP_restrictRep p (Q.mem) (Q.proj_self) (piece_stable A Q).1 g y

theorem pieceInclusion_op (y : SpaceP p (Module.finrank ℚ_[p] (Q.part))) :
    pieceInclusion A Q (pieceOp A Q y) = zetaOp p (2 * A.dimension) (pieceInclusion A Q y) :=
  inclusionP_restrictOp p (Q.mem) (Q.proj_self) (piece_stable A Q).2 y

theorem pieceInclusion_retraction (x : SpaceP p (2 * A.dimension * (p - 1))) :
    pieceInclusion A Q (pieceRetraction A Q x) = Q.proj x :=
  inclusionP_retractionP p (Q.mem) x

theorem pieceRetraction_inclusion (y : SpaceP p (Module.finrank ℚ_[p] (Q.part))) :
    pieceRetraction A Q (pieceInclusion A Q y) = y :=
  retractionP_inclusionP p (Q.mem) (Q.proj_self) y

theorem pieceInclusion_injective : Function.Injective (pieceInclusion A Q) :=
  inclusionP_injective p

theorem pieceRetraction_twist (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p))
    (d : decomposition L v) (x : SpaceP p (2 * A.dimension * (p - 1))) :
    pieceRetraction A Q (localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d x) =
      localTwistP p L (pieceRep A Q) (pieceOp A Q) v ψ d (pieceRetraction A Q x) :=
  twistP_intertwine p (ρ := fun d : decomposition L v => tensorD p A.rep d)
    (σ := fun d : decomposition L v => pieceRep A Q d)
    (fun g x => pieceRetraction_rep A Q g x) (pieceRetraction_op A Q) ψ d x

theorem pieceInclusion_twist (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p))
    (d : decomposition L v) (y : SpaceP p (Module.finrank ℚ_[p] (Q.part))) :
    pieceInclusion A Q (localTwistP p L (pieceRep A Q) (pieceOp A Q) v ψ d y) =
      localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d
        (pieceInclusion A Q y) :=
  twistP_intertwine p (ρ := fun d : decomposition L v => pieceRep A Q d)
    (σ := fun d : decomposition L v => tensorD p A.rep d)
    (fun g y => pieceInclusion_rep A Q g y) (pieceInclusion_op A Q) ψ d y

def pieceConditions : LocalConditionsP p L (pieceRep A Q) (pieceOp A Q) := fun v ψ =>
  (A.twistKummer v ψ).map (h1MapP p _ _ (pieceRetraction A Q) (pieceRetraction_twist A Q v ψ))

theorem localMap_pieceRetraction :
    LocalMapP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (pieceRep A Q) (pieceOp A Q)
      (pieceRetraction A Q) A.twistKummer (pieceConditions A Q) := by
  intro v ψ u w hw hu
  refine ⟨_, hu, ?_⟩
  rw [h1MapP_mk]
  congr 1
  exact Subtype.ext (funext fun d => (hw d).symm)

end B0199.Cyclic
