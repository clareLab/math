module

public import B0199.Pieces.Basic
public import B0199.Realizations.Hypotheses

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  (A : CyclicRealization p F L) (Q : Piece A)

theorem continuous_pieceRep (hc : ContinuityP A) :
    Continuous fun x : Gal(L/F) × SpaceP p (Module.finrank ℚ_[p] (Q.part)) =>
      pieceRep A Q x.1 x.2 :=
  continuous_restrictRep p (Q.mem) (Q.proj_self) (piece_stable A Q).1 (continuous_tensorD A hc)

theorem pieceOp_commute (g : Gal(L/F)) :
    pieceOp A Q * pieceRep A Q g = pieceRep A Q g * pieceOp A Q := by
  refine LinearMap.ext fun y => pieceInclusion_injective A Q ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, pieceInclusion_op, pieceInclusion_rep,
    pieceInclusion_rep,
    pieceInclusion_op, tensorD_apply, zetaOp_tensorMap]

theorem aeval_pieceOp : Polynomial.aeval (pieceOp A Q) (Polynomial.cyclotomic p ℚ_[p]) = 0 :=
  aeval_restrictOp_eq_zero p (Q.mem) (Q.proj_self) (piece_stable A Q).2
    (aeval_zetaOp_cyclotomic p)

theorem unramifiedOutsideP_piece (hN : NeronOggShafarevichP A) :
    UnramifiedOutsideP p L (pieceRep A Q) A.badPrimes := by
  intro q hq P hP hPq g hg
  refine LinearMap.ext fun y => pieceInclusion_injective A Q ?_
  rw [pieceInclusion_rep, tensorD_apply, hN.2 q hq P hP hPq g hg, tensorMap_one]
  rfl

theorem noRootFrobenius_piece (hW : WeilBoundP A) :
    NoRootFrobenius p L (pieceRep A Q) (pieceOp A Q) A.badPrimes := by
  intro q hq P hP hPq φ hφ k y hy
  obtain ⟨f, hf, hroots⟩ := hW q hq P hP hPq φ hφ
  have hN : (Ideal.absNorm q.asIdeal : ℝ) ≠ 1 := by
    rw [Ne, Nat.cast_eq_one, Ideal.absNorm_eq_one_iff]
    exact q.isPrime.ne_top
  have hx : tensorMap p (A.rep φ) (pieceInclusion A Q y) =
      (zetaOp p (2 * A.dimension) ^ k) (pieceInclusion A Q y) := by
    rw [← tensorD_apply, ← pieceInclusion_rep, hy, pow_intertwine p (pieceInclusion_op A Q)]
  have h0 := eq_zero_of_tensorMap_eq_zetaOp_pow p (A.rep φ) f hf _ hN hroots k _ hx
  exact pieceInclusion_injective A Q (h0.trans (map_zero _).symm)

def pieceConjugate (e : Module.End ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (Q.part)))) :
    Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))) :=
  pieceInclusion A Q ∘ₗ e ∘ₗ pieceRetraction A Q

theorem pieceConjugate_apply (e : Module.End ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (Q.part))))
    (x : SpaceP p (2 * A.dimension * (p - 1))) :
    pieceConjugate A Q e x = pieceInclusion A Q (e (pieceRetraction A Q x)) := rfl

theorem isEquivariantP_pieceConjugate
    (e : Module.End ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (Q.part))))
    (he : ∀ g y, e (pieceRep A Q g y) = pieceRep A Q g (e y))
    (hZ : ∀ y, e (pieceOp A Q y) = pieceOp A Q (e y)) :
    IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (pieceConjugate A Q e) :=
  ⟨fun g x => by rw [pieceConjugate_apply, pieceConjugate_apply, pieceRetraction_rep, he,
      pieceInclusion_rep],
    fun x => by rw [pieceConjugate_apply, pieceConjugate_apply, pieceRetraction_op, hZ,
      pieceInclusion_op]⟩

set_option maxHeartbeats 2000000 in
theorem stableP_piece (hEq : EquivarianceP A) (hF : FaltingsP A) (hK : TwistKummerEndP A) :
    StableP p L (pieceRep A Q) (pieceOp A Q) (pieceConditions A Q) := by
  intro e he hZ v ψ u w hw hu
  obtain ⟨c, hc, hcu⟩ := hu
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hE := isEquivariantP_pieceConjugate A Q e.toLinearMap (fun g y => he g y) hZ
  have hEint := localTwistP_intertwine hE v ψ
  have hz' := localMap_of_equivariant hEq hF hK _ hE v ψ z
    (cocycleMapP p _ _ (pieceConjugate A Q e.toLinearMap) hEint z) (fun _ => rfl) hc
  refine ⟨_, hz', ?_⟩
  have heint : ∀ d y, e.toLinearMap (localTwistP p L (pieceRep A Q) (pieceOp A Q) v ψ d y) =
      localTwistP p L (pieceRep A Q) (pieceOp A Q) v ψ d (e.toLinearMap y) :=
    twistP_intertwine p (ρ := fun d : decomposition L v => pieceRep A Q d)
      (σ := fun d : decomposition L v => pieceRep A Q d) (fun g y => he g y) hZ ψ
  have h1 := congrArg (h1MapP p _ _ e.toLinearMap heint) hcu
  simp only [h1MapP_mk] at h1
  rw [h1MapP_mk]
  have hw' : (Submodule.Quotient.mk w : H1P p (localTwistP p L (pieceRep A Q) (pieceOp A Q) v ψ))
      = Submodule.Quotient.mk (cocycleMapP p _ _ e.toLinearMap heint u) := by
    congr 1
    exact Subtype.ext (funext fun d => hw d)
  rw [hw', ← h1]
  congr 1
  refine Subtype.ext (funext fun d => ?_)
  rw [cocycleMapP_apply, cocycleMapP_apply, cocycleMapP_apply, cocycleMapP_apply,
    pieceConjugate_apply, pieceRetraction_inclusion]

end B0199.Cyclic
