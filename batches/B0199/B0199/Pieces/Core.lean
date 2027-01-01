module

public import B0199.Statements.Main
public import B0199.Pieces.Forms
public import B0199.Realizations.Core

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L] {A : CyclicRealization p F L} (Q : Piece A)

omit [IsAlgClosure F L] in
theorem semisimpleP_piece
    (hss : IsSemisimpleUnder
      (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension)))) :
    SemisimpleP p (pieceRep A Q) (pieceOp A Q) := by
  intro W hW hWZ
  have hU := piece_stable A Q
  have hst : IsStableUnder
      (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension)))
      (W.map (pieceInclusion A Q)) := by
    rw [isStableUnder_actionFamily]
    refine ⟨fun g x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨_, hW g y hy, pieceInclusion_rep A Q g y⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨_, hWZ y hy, pieceInclusion_op A Q y⟩
  obtain ⟨W₀, hc, hW₀⟩ := hss _ hst
  rw [isStableUnder_actionFamily] at hW₀
  refine ⟨W₀.comap (pieceInclusion A Q), ?_, fun g y hy => ?_, fun y hy => ?_⟩
  · refine IsCompl.of_eq ?_ ?_
    · refine eq_bot_iff.mpr fun y hy => ?_
      obtain ⟨hy₁, hy₂⟩ := Submodule.mem_inf.mp hy
      have h0 : pieceInclusion A Q y ∈ W.map (pieceInclusion A Q) ⊓ W₀ :=
        Submodule.mem_inf.mpr ⟨⟨y, hy₁, rfl⟩, hy₂⟩
      rw [hc.inf_eq_bot, Submodule.mem_bot] at h0
      rw [Submodule.mem_bot]
      exact pieceInclusion_injective A Q (h0.trans (map_zero _).symm)
    · refine eq_top_iff.mpr fun y _ => ?_
      have hy : pieceInclusion A Q y ∈ W.map (pieceInclusion A Q) ⊔ W₀ := by
        rw [hc.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.mp hy
      refine Submodule.mem_sup.mpr ⟨a, ha, y - a, ?_, by abel⟩
      change pieceInclusion A Q (y - a) ∈ W₀
      rw [map_sub, ← hab, add_sub_cancel_left]
      exact hb
  · change pieceInclusion A Q _ ∈ W₀
    rw [pieceInclusion_rep]
    exact hW₀.1 g _ hy
  · change pieceInclusion A Q _ ∈ W₀
    rw [pieceInclusion_op]
    exact hW₀.2 _ hy

theorem exists_piece_form (hT : TorsionP A) (hP : PolarisationP A) (hD : TateDualityP A)
    (hK : KummerLevelsP A) (hEq : EquivarianceP A) (hF : FaltingsP A) (hKE : TwistKummerEndP A)
    (hc : ContinuityP A) (hS : ∃ f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))),
      IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f ∧
      ∃ x ∈ Q.part, ∃ y ∈ Q.part, weilD p A.weil x (f y) ≠ 0) :
    ∃ β : LinearMap.BilinForm ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (Q.part))), β ≠ 0 ∧
      ((∀ x y, β x y = β y x) ∨ ∀ x y, β x y = -β y x) ∧
      (∀ x y, β (pieceOp A Q x) (pieceOp A Q y) = β x y) ∧
      IsCyclotomicP p L (pieceRep A Q) β ∧
      IsotropicP p L (pieceRep A Q) (pieceOp A Q) A.badPrimes (pieceConditions A Q) β := by
  obtain ⟨f, hf, hxy⟩ := hS
  have hne := pieceForm_ne_zero hxy
  have hZ₀ := pieceForm_zetaOp (Q := Q) hf
  have hcyc₀ := pieceForm_cyclotomic (Q := Q) hP hf
  obtain ⟨c, hc0, hb₀, hcup₀⟩ := pieceForm_cup (Q := Q) hT hP hD hK hEq hF hKE hc hf
  have hTs := (isStableLatticeP_piece A Q hT)
  have hflip := cupConditionP_flip hZ₀ hcyc₀ hTs.2 hb₀ hcup₀
  have hbflip : ∀ x ∈ pieceLattice A Q, ∀ y ∈ pieceLattice A Q,
      ‖c * (pieceForm A Q f).flip x y‖ ≤ 1 := fun x hx y hy => hb₀ y hy x hx
  have hform : ∀ s : ℚ_[p], (s = 1 ∨ s = -1) →
      (∀ x y, ((pieceForm A Q f) + s • (pieceForm A Q f).flip) (pieceOp A Q x) (pieceOp A Q y) =
        ((pieceForm A Q f) + s • (pieceForm A Q f).flip) x y) ∧
      IsCyclotomicP p L (pieceRep A Q) ((pieceForm A Q f) + s • (pieceForm A Q f).flip) ∧
      IsotropicP p L (pieceRep A Q) (pieceOp A Q) A.badPrimes (pieceConditions A Q)
        ((pieceForm A Q f) + s • (pieceForm A Q f).flip) := by
    intro s hs
    refine ⟨fun x y => ?_, fun g x y => ?_, isotropicP_of_cup hTs hc0 (fun x hx y hy => ?_)
      (cupConditionP_add hTs.2 hb₀ hbflip hcup₀ hflip s hs)⟩
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.BilinForm.flip_apply, hZ₀]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.BilinForm.flip_apply, hcyc₀ g,
        smul_eq_mul]
      ring
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.BilinForm.flip_apply,
        smul_eq_mul]
      rw [mul_add]
      refine norm_add_le_one p (hb₀ x hx y hy) ?_
      rcases hs with rfl | rfl
      · rw [one_mul]; exact hb₀ y hy x hx
      · rw [neg_one_mul, mul_neg, norm_neg]; exact hb₀ y hy x hx
  by_cases hs0 : (pieceForm A Q f) + (1 : ℚ_[p]) • (pieceForm A Q f).flip = 0
  · have ha0 : (pieceForm A Q f) + (-1 : ℚ_[p]) • (pieceForm A Q f).flip ≠ 0 := by
      intro ha
      apply hne
      have h2 : (2 : ℚ_[p]) • (pieceForm A Q f) = 0 := by
        have e : (2 : ℚ_[p]) • (pieceForm A Q f) = (pieceForm A Q f + (1 : ℚ_[p]) •
            (pieceForm A Q f).flip) +
            (pieceForm A Q f + (-1 : ℚ_[p]) • (pieceForm A Q f).flip) := by
          module
        rw [e, hs0, ha, add_zero]
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    obtain ⟨h1, h2, h3⟩ := hform (-1) (Or.inr rfl)
    refine ⟨_, ha0, Or.inr fun x y => ?_, h1, h2, h3⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.BilinForm.flip_apply,
      smul_eq_mul]
    ring
  · obtain ⟨h1, h2, h3⟩ := hform 1 (Or.inl rfl)
    refine ⟨_, hs0, Or.inl fun x y => ?_, h1, h2, h3⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.BilinForm.flip_apply,
      smul_eq_mul]
    ring

theorem piece_coreConclusion (hG : Statements.GeneratingClassesOdd)
    {𝒜 : CyclicRealizationClass} (hE : SelmerHypotheses 𝒜)
    (hp2 : p ≠ 2) (hA : A ∈ 𝒜 p F L)
    (hS : ∃ f : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))),
      IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) f ∧
      ∃ x ∈ Q.part, ∃ y ∈ Q.part, weilD p A.weil x (f y) ≠ 0) :
    CoreConclusion p L (pieceRep A Q) (pieceOp A Q) A.badPrimes (pieceConditions A Q) := by
  have hT := hE.torsion p F L A hA
  have hP := hE.polarisation p F L A hA
  have hD := hE.tateDuality p F L A hA
  have hK := hE.kummerLevels p F L A hA
  have hEq := hE.equivariance p F L A hA
  have hF := hE.faltings p F L A hA
  have hKE := hE.twistKummerEnd p F L A hA
  have hc := hE.continuity p F L A hA
  have hN := hE.neronOggShafarevich p F L A hA
  have hW := hE.weilBound p F L A hA
  obtain ⟨β, hβ0, hβs, hβZ, hβc, hβi⟩ := exists_piece_form Q hT hP hD hK hEq hF hKE hc hS
  exact hG hE.brauerInjectivity p hp2 (hE.coreInputs p hp2) F L _ (pieceRep A Q) (pieceOp A Q)
    A.badPrimes (pieceConditions A Q) β (continuous_pieceRep A Q hc)
    (fun g => pieceOp_commute A Q g) (aeval_pieceOp A Q) hN.1 (semisimpleP_piece Q
      (isSemisimpleUnder_tensorD A.rep (hE.faltings p F L A hA).1))
    (unramifiedOutsideP_piece A Q hN) (noRootFrobenius_piece A Q hW)
    (stableP_piece A Q hEq hF hKE) hβ0 hβs hβZ hβc hβi

end B0199.Cyclic
