module

public import B0199.Pieces.Hypotheses
public import B0199.Realizations.Forms

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  (A : CyclicRealization p F L) (Q : Piece A)

def pieceLattice : Set (SpaceP p (Module.finrank ℚ_[p] (Q.part))) :=
  pieceRetraction A Q '' A.latticeO

theorem pieceRetraction_surjective : Function.Surjective (pieceRetraction A Q) :=
  fun y => ⟨pieceInclusion A Q y, pieceRetraction_inclusion A Q y⟩

theorem isStableLatticeP_piece (hT : TorsionP A) :
    IsStableLatticeP p (pieceRep A Q) (pieceOp A Q) (pieceLattice A Q) := by
  obtain ⟨M, hM⟩ := latticeO_eq hT
  obtain ⟨M', hM'⟩ := image_integralCube p M (pieceRetraction A Q)
    (pieceRetraction_surjective A Q)
  refine ⟨⟨M', ?_⟩, ?_, ?_⟩
  · rw [pieceLattice, hM, hM']
    rfl
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, tensorMap_rep_mem hT g hx, pieceRetraction_rep A Q g x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, zetaOp_mem hT hx, pieceRetraction_op A Q x⟩

def pieceForm (f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))) :
    LinearMap.BilinForm ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (Q.part))) :=
  (weilD p A.weil).compl₁₂ (pieceInclusion A Q) (f ∘ₗ pieceInclusion A Q)

theorem pieceForm_apply (f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))))
    (x y : SpaceP p (Module.finrank ℚ_[p] (Q.part))) :
    pieceForm A Q f x y = weilD p A.weil (pieceInclusion A Q x) (f (pieceInclusion A Q y)) :=
  rfl

variable {A Q}

theorem pieceForm_ne_zero {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hxy : ∃ x ∈ Q.part, ∃ y ∈ Q.part, weilD p A.weil x (f y) ≠ 0) :
    pieceForm A Q f ≠ 0 := by
  obtain ⟨x, hx, y, hy, hne⟩ := hxy
  obtain ⟨x', rfl⟩ := exists_inclusionP_eq p hx
  obtain ⟨y', rfl⟩ := exists_inclusionP_eq p hy
  intro h0
  apply hne
  have := congrArg (fun β : LinearMap.BilinForm ℚ_[p] _ => β x' y') h0
  simp only [pieceForm_apply, LinearMap.zero_apply] at this
  exact this

theorem pieceForm_zetaOp {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f)
    (x y : SpaceP p (Module.finrank ℚ_[p] (Q.part))) :
    pieceForm A Q f (pieceOp A Q x) (pieceOp A Q y) = pieceForm A Q f x y := by
  rw [pieceForm_apply, pieceForm_apply, pieceInclusion_op, pieceInclusion_op, hf.2, weilD_zetaOp]

theorem pieceForm_cyclotomic (hP : PolarisationP A)
    {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f) :
    IsCyclotomicP p L (pieceRep A Q) (pieceForm A Q f) := by
  intro g x y
  rw [pieceForm_apply, pieceForm_apply, pieceInclusion_rep, pieceInclusion_rep, hf.1,
    tensorD_apply]
  exact weilD_tensorMap p A.weil (A.rep g) _ (hP.2.2.1 g) _ _

set_option maxHeartbeats 1000000 in
theorem pieceForm_cup [IsAlgClosure F L] (hT : TorsionP A) (hP : PolarisationP A)
    (hD : TateDualityP A) (hK : KummerLevelsP A) (hEq : EquivarianceP A) (hF : FaltingsP A)
    (hKE : TwistKummerEndP A) (hc : ContinuityP A)
    {f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))}
    (hf : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f) :
    ∃ c : ℚ_[p], c ≠ 0 ∧ (∀ x ∈ pieceLattice A Q, ∀ y ∈ pieceLattice A Q,
      ‖c * pieceForm A Q f x y‖ ≤ 1) ∧
      CupConditionP (pieceRep A Q) (pieceOp A Q) A.badPrimes (pieceConditions A Q)
        (pieceForm A Q f) (pieceLattice A Q) c := by
  obtain ⟨N, hN⟩ := cup_vanishes_of_kummer hT hP hD hK
  obtain ⟨a, ha⟩ := exists_pow_smul_latticeO hT (Q.proj)
  obtain ⟨b, hb⟩ := exists_pow_smul_dualLatticeO hT (f * Q.proj)
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hPeq : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (Q.proj) :=
    ⟨fun g x => piece_proj_rep A Q g x, fun x => piece_proj_op A Q x⟩
  set c : ℚ_[p] := (p : ℚ_[p]) ^ (2 * N) * ((p : ℚ_[p]) ^ a * (p : ℚ_[p]) ^ b) with hcdef
  have hcform : ∀ x y : SpaceP p (Module.finrank ℚ_[p] (Q.part)), c * pieceForm A Q f x y =
      (p : ℚ_[p]) ^ (2 * N) * weilD p A.weil ((p : ℚ_[p]) ^ a • pieceInclusion A Q x)
        ((p : ℚ_[p]) ^ b • f (pieceInclusion A Q y)) := by
    intro x y
    simp only [pieceForm_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hcdef]
    ring
  refine ⟨c, by positivity, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hcform, pieceInclusion_retraction, pieceInclusion_retraction]
    have h1 := ha x hx
    have h2 := hb y hy
    rw [mul_apply_eq_comp] at h2
    exact norm_mul_le_one p (norm_p_pow_le_one p _) (h2 _ h1)
  · intro v hv ψ u w hu hw hcu hcw k hk
    by_cases hψ : IsLocallyConstant ψ
    · have hint₁ : ∀ d y, ((p : ℚ_[p]) ^ a • pieceInclusion A Q)
          (localTwistP p L (pieceRep A Q) (pieceOp A Q) v ψ d y) =
          localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d
            (((p : ℚ_[p]) ^ a • pieceInclusion A Q) y) := by
        intro d y
        rw [LinearMap.smul_apply, LinearMap.smul_apply, pieceInclusion_twist, map_smul]
      have hint₂ : ∀ d y, ((p : ℚ_[p]) ^ b • (f ∘ₗ pieceInclusion A Q))
          (localTwistP p L (pieceRep A Q) (pieceOp A Q) v ψ d y) =
          localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d
            (((p : ℚ_[p]) ^ b • (f ∘ₗ pieceInclusion A Q)) y) := by
        intro d y
        rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, pieceInclusion_twist, localTwistP_intertwine hf, map_smul]
      let z₁ := cocycleMapP p _ _ _ hint₁ u
      let z₂ := cocycleMapP p _ _ _ hint₂ w
      have hclass : ∀ (e : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))))
          (he : IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) e)
          (e' : SpaceP p (Module.finrank ℚ_[p] (Q.part)) →ₗ[ℚ_[p]]
            SpaceP p (2 * A.dimension * (p - 1)))
          (he' : ∀ x, e' (pieceRetraction A Q x) = e x) (hint : ∀ d y,
            e' (localTwistP p L (pieceRep A Q) (pieceOp A Q) v ψ d y) =
              localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ d (e' y))
          (s : cocyclesP p (localTwistP p L (pieceRep A Q) (pieceOp A Q) v ψ)),
          Submodule.Quotient.mk s ∈ pieceConditions A Q v ψ →
          Submodule.Quotient.mk (cocycleMapP p _ _ e' hint s) ∈ A.twistKummer v ψ := by
        intro e he e' he' hint s hs
        obtain ⟨c₀, hc₀, hc₀s⟩ := hs
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c₀
        have heq : (Submodule.Quotient.mk (cocycleMapP p _ _ e' hint s) :
            H1P p (localTwistP p L (tensorD p A.rep) (zetaOp p (2 * A.dimension)) v ψ)) =
            Submodule.Quotient.mk (cocycleMapP p _ _ e (localTwistP_intertwine he v ψ) z) := by
          have := congrArg (h1MapP p _ _ e' hint) hc₀s
          simp only [h1MapP_mk] at this
          rw [← this]
          congr 1
          exact Subtype.ext (funext fun d => he' (z.1 d))
        rw [heq]
        exact localMap_of_equivariant hEq hF hKE e he v ψ z _ (fun _ => rfl) hc₀
      have hz₁ := hclass ((p : ℚ_[p]) ^ a • Q.proj) (hPeq.smul _) _
        (fun x => by rw [LinearMap.smul_apply, LinearMap.smul_apply,
          pieceInclusion_retraction]) hint₁ u hcu
      have hz₂ := hclass ((p : ℚ_[p]) ^ b • (f * Q.proj)) ((hf.mul hPeq).smul _) _
        (fun x => by rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          pieceInclusion_retraction, mul_apply_eq_comp]) hint₂ w hcw
      have hl₁ : ∀ d, z₁.1 d ∈ A.latticeO := by
        intro d
        obtain ⟨x, hx, hxe⟩ := hu d
        change ((p : ℚ_[p]) ^ a • pieceInclusion A Q) (u.1 d) ∈ A.latticeO
        rw [← hxe, LinearMap.smul_apply, pieceInclusion_retraction]
        exact ha x hx
      have hl₂ : ∀ d, z₂.1 d ∈ A.dualLatticeO := by
        intro d
        obtain ⟨x, hx, hxe⟩ := hw d
        change ((p : ℚ_[p]) ^ b • (f ∘ₗ pieceInclusion A Q)) (w.1 d) ∈ A.dualLatticeO
        rw [← hxe, LinearMap.smul_apply, LinearMap.comp_apply, pieceInclusion_retraction]
        have := hb x hx
        rwa [mul_apply_eq_comp] at this
      obtain ⟨bb, hbb, hbe⟩ := hN v ψ hψ z₁ z₂ hz₁ hz₂ hl₁ hl₂ k hk
      refine ⟨bb, hbb, fun g h => ?_⟩
      rw [← hbe g h, hcform]
      have hz1g : z₁.1 g = (p : ℚ_[p]) ^ a • pieceInclusion A Q (u.1 g) := rfl
      have hz2h : A.twistAt v ψ g (z₂.1 h) = (p : ℚ_[p]) ^ b •
          f (pieceInclusion A Q (localTwistP p L (pieceRep A Q) (pieceOp A Q) v ψ g (w.1 h))) :=
        (hint₂ g (w.1 h)).symm
      rw [hz1g, hz2h]
    · have hcont : Continuous fun x : decomposition L v ×
          SpaceP p (Module.finrank ℚ_[p] (Q.part)) => pieceRep A Q x.1 x.2 :=
        continuous_subgroup_rep (decomposition L v) (continuous_pieceRep A Q hc)
      have h1 : (fun d : decomposition L v => pieceRep A Q d) 1 = 1 := by
        simp only [OneMemClass.coe_one, map_one]
      have hu0 := cocycle_eq_zero_of_not_isLocallyConstant p (G := decomposition L v)
        (ρ := fun d => pieceRep A Q d) h1 hcont (aeval_pieceOp A Q) ψ hψ u
      have hw0 := cocycle_eq_zero_of_not_isLocallyConstant p (G := decomposition L v)
        (ρ := fun d => pieceRep A Q d) h1 hcont (aeval_pieceOp A Q) ψ hψ w
      refine ⟨0, IsLocallyConstant.const 0, fun g h => ?_⟩
      have hu0' : u.1 g = 0 := by rw [show u = 0 from hu0]; rfl
      have hw0' : w.1 h = 0 := by rw [show w = 0 from hw0]; rfl
      rw [hu0', hw0', map_zero, map_zero, LinearMap.zero_apply, mul_zero, reductionP_zero]
      simp

end B0199.Cyclic
