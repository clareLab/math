module

public import B0199.Statements.Main
public import B0199.Realizations.Forms

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

open scoped Classical in
def CoreConclusion (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] (L : Type)
    [Field L] [Algebra F L] {n : ℕ} (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) : Prop :=
  let r := selmerRankP p L ρ Z S C
  let gen := IsGeneratingP p L ρ Z S C
  let b := fun H : ℝ => Real.log (Real.log H)
  (∀ χ, FiniteDimensional ℚ_[p] (selmerP p L ρ Z S C χ)) ∧
  (∀ H, (charSample p L S H).Finite) ∧
  (∀ h : ℕ, Tendsto (fun H => (∑ᶠ χ ∈ charSample p L S H,
      if gen χ then (1 + (r χ : ℝ)) ^ h else 0) / scale p F L H) atTop (𝓝 0)) ∧
  (∃ (G : ℝ → Set (Set (PrimeIdeal F))) (K : ℝ),
    (∀ M : ℕ, ∃ C₁ : ℝ, ∀ᶠ H in atTop,
      ({χ | χ ∈ charSample p L S H ∧ supportSet p L S χ ∉ G H}.ncard : ℝ) * b H ^ M ≤
        C₁ * scale p F L H) ∧
    ∀ᶠ H in atTop, (∑ᶠ χ ∈ charSample p L S H,
      if supportSet p L S χ ∈ G H ∧ gen χ then (p : ℝ) ^ ((r χ : ℝ) / (p - 1)) else 0) ≤
        K * scale p F L H) ∧
  ∀ h : ℕ, ∃ C₂ : ℝ, ∀ᶠ H in atTop,
    (∑ᶠ χ ∈ charSample p L S H, (1 + (r χ : ℝ)) ^ (2 * h)) ≤
      C₂ * (1 + b H) ^ (2 * h) * scale p F L H

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L] {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
  (i : Fin D.length)

theorem exists_part_form (hT : TorsionP A) (hP : PolarisationP A) (hD : TateDualityP A)
    (hK : KummerLevelsP A) (hEq : EquivarianceP A) (hF : FaltingsP A) (hKE : TwistKummerEndP A)
    (hc : ContinuityP A) (hS : A.SelfDualConstituents) :
    ∃ β : LinearMap.BilinForm ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] (D.part i))), β ≠ 0 ∧
      ((∀ x y, β x y = β y x) ∨ ∀ x y, β x y = -β y x) ∧
      (∀ x y, β (partOp A D i x) (partOp A D i y) = β x y) ∧
      IsCyclotomicP p L (partRep A D i) β ∧
      IsotropicP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i) β := by
  obtain ⟨f, hf, hxy⟩ := selfDual_part A D i hS
  have hne := partForm_ne_zero hxy
  have hZ₀ := partForm_zetaOp (D := D) (i := i) hf
  have hcyc₀ := partForm_cyclotomic (D := D) (i := i) hP hf
  obtain ⟨c, hc0, hb₀, hcup₀⟩ := partForm_cup (D := D) (i := i) hT hP hD hK hEq hF hKE hc hf
  have hTs := (isStableLatticeP_part A D i hT)
  have hflip := cupConditionP_flip hZ₀ hcyc₀ hTs.2 hb₀ hcup₀
  have hbflip : ∀ x ∈ partLattice A D i, ∀ y ∈ partLattice A D i,
      ‖c * (partForm A D i f).flip x y‖ ≤ 1 := fun x hx y hy => hb₀ y hy x hx
  have hform : ∀ s : ℚ_[p], (s = 1 ∨ s = -1) →
      (∀ x y, ((partForm A D i f) + s • (partForm A D i f).flip) (partOp A D i x) (partOp A D i y) =
        ((partForm A D i f) + s • (partForm A D i f).flip) x y) ∧
      IsCyclotomicP p L (partRep A D i) ((partForm A D i f) + s • (partForm A D i f).flip) ∧
      IsotropicP p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i)
        ((partForm A D i f) + s • (partForm A D i f).flip) := by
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
  by_cases hs0 : (partForm A D i f) + (1 : ℚ_[p]) • (partForm A D i f).flip = 0
  · have ha0 : (partForm A D i f) + (-1 : ℚ_[p]) • (partForm A D i f).flip ≠ 0 := by
      intro ha
      apply hne
      have h2 : (2 : ℚ_[p]) • (partForm A D i f) = 0 := by
        have e : (2 : ℚ_[p]) • (partForm A D i f) = (partForm A D i f + (1 : ℚ_[p]) •
            (partForm A D i f).flip) +
            (partForm A D i f + (-1 : ℚ_[p]) • (partForm A D i f).flip) := by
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

theorem part_coreConclusion (hG : Statements.GeneratingClassesOdd)
    {𝒜 : CyclicRealizationClass} (hE : SelmerHypotheses 𝒜)
    (hp2 : p ≠ 2) (hA : A ∈ 𝒜 p F L) (hS : A.SelfDualConstituents) :
    CoreConclusion p L (partRep A D i) (partOp A D i) A.badPrimes (partConditions A D i) := by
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
  obtain ⟨β, hβ0, hβs, hβZ, hβc, hβi⟩ := exists_part_form D i hT hP hD hK hEq hF hKE hc hS
  exact hG hE.brauerInjectivity p hp2 (hE.coreInputs p hp2) F L _ (partRep A D i) (partOp A D i)
    A.badPrimes (partConditions A D i) β (continuous_partRep A D i hc)
    (fun g => partOp_commute A D i g) (aeval_partOp A D i) hN.1 (semisimpleP_part A D i)
    (unramifiedOutsideP_part A D i hN) (noRootFrobenius_part A D i hW)
    (stableP_part A D i hEq hF hKE) hβ0 hβs hβZ hβc hβi

end B0199.Cyclic
