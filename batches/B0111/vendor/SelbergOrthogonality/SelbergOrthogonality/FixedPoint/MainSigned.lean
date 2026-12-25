module

public import SelbergOrthogonality.FixedPoint.Finish
public import SelbergOrthogonality.FixedPoint.Real
public import SelbergOrthogonality.MainFinish.Selberg
public import SelbergOrthogonality.MainFinish.Signed
public import SelbergOrthogonality.OffLine.Primitive

@[expose] public section

noncomputable section

open Filter Real

namespace Selberg.FixedPoint

theorem tau_lt_varpi {d : ℕ} (hd : 5 ≤ d) : tau d < constructionVarpi := by
  have h : (5 : ℝ) ≤ d := by exact_mod_cast hd
  unfold tau constructionVarpi
  rw [div_lt_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith

theorem system_conclusion {d : ℕ} (hd : 5 ≤ d) {S : LocalData} {C₀ : ℝ} {L₀ L : ℕ}
    (hS : IsLocalData d S C₀ L₀) (hL : L₀ ≤ L) (ε : ℕ → ℤˣ) {c : ℕ → ℂ}
    (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p))
    (hcr : RealData S L₀ → ∀ p : ℕ, p.Prime → L ≤ p → (c p).im = 0)
    (htest : ∀ y > 0, ∀ phase : ℂ, phase = 1 ∨ phase = Complex.I →
      (∑' n : ℕ, localCoeff S L ε c n *
        twistThetaTest (twistGammaProfile d L (twistE d PrimChar.one)) 1 y
          (twistRoot d L PrimChar.one) phase n).re = 0)
    (hς : (twistRoot d L PrimChar.one).re = 1 ∨ (twistRoot d L PrimChar.one).re = -1)
    (herr : ∃ C : ℝ, ∀ᶠ Z : ℝ in atTop,
      |(∑' n : ℕ, localCoeff S L ε c n * signedWindow d
          (mainBeta ((d : ℝ) / 2) (twistOscillationShift d L (twistE d PrimChar.one))
            ((twistRoot d L PrimChar.one).re)) MainFinish.oscPsi Z n).re -
        recFunctional d L (twistE d PrimChar.one) ((twistRoot d L PrimChar.one).re)
          (signedWindow d (mainBeta ((d : ℝ) / 2)
            (twistOscillationShift d L (twistE d PrimChar.one)) ((twistRoot d L PrimChar.one).re))
            MainFinish.oscPsi Z)| ≤ C * Z ^ (1 - constructionVarpi)) :
    BaseConclusion d L (localCoeff S L ε c) ∧
      (RealData S L₀ → RealCoeff (localCoeff S L ε c)) ∧ SignedAt (localCoeff S L ε c) := by
  have ha := MainFinish.ramanujan_localCoeff hS hL ε hc
  obtain ⟨⟨g, hg⟩, hΛ⟩ := base_of_tests ha (by omega) L htest
  have hSa := MainFinish.selbergClass_localCoeff (by omega) hS hL ε hc hg
  have hdeg : HasDegree (localCoeff S L ε c) d := ⟨baseArch d L, 0, g, hg, baseArch_degree d L⟩
  obtain ⟨C, hC⟩ := herr
  have hM : SignedMean (localCoeff S L ε c) d (tau d) :=
    MainFinish.signedMean_of_error hd L (twistE d PrimChar.one) hς MainFinish.oscPsi_contDiff
      MainFinish.oscPsi_tsupport MainFinish.oscPsi_nonneg (x₀ := 3 / 2)
      (by rw [MainFinish.oscPsi_center]; exact one_ne_zero) (tau_lt_varpi hd) hC
  have hprim := (hg.primitive_of_signed hSa hd (baseArch_degree d L) hM).1
  exact ⟨⟨hprim, hdeg, ⟨g, hg⟩, hΛ⟩, fun hR => localCoeff_real hS hR hL ε hc (hcr hR),
    ⟨d, hdeg, hM⟩⟩

def SignedError (sgn : Bool) (d L : ℕ) (a : Coeff) : Prop :=
  ∃ C : ℝ, ∀ᶠ Z : ℝ in atTop,
    |(∑' n : ℕ, a n * signedWindowSign sgn d
        (mainBeta ((d : ℝ) / 2) (twistOscillationShift d L (twistE d PrimChar.one))
          (twistRoot d L PrimChar.one).re) MainFinish.oscPsi Z n).re -
      recFunctional d L (twistE d PrimChar.one) (twistRoot d L PrimChar.one).re
        (signedWindowSign sgn d (mainBeta ((d : ℝ) / 2)
          (twistOscillationShift d L (twistE d PrimChar.one)) (twistRoot d L PrimChar.one).re)
          MainFinish.oscPsi Z)| ≤ C * Z ^ (1 - constructionVarpi)

def SysInput (d : ℕ) (S : LocalData) (L₀ L : ℕ) (ε : ℕ → ℤˣ) (c : ℕ → ℂ) : Prop :=
  (∀ p : ℕ, p.Prime → L ≤ p → ‖c p‖ ≤ (p : ℝ) ^ (-thetaMain d) * Real.log p ^ (-3 : ℝ)) ∧
  (∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p)) ∧
  (RealData S L₀ → ∀ p : ℕ, p.Prime → L ≤ p → (c p).im = 0) ∧
  (∀ y > 0, ∀ phase : ℂ, phase = 1 ∨ phase = Complex.I →
    (∑' n : ℕ, localCoeff S L ε c n *
      twistThetaTest (twistGammaProfile d L (twistE d PrimChar.one)) 1 y
        (twistRoot d L PrimChar.one) phase n).re = 0) ∧
  SignedError true d L (localCoeff S L ε c)

theorem main_signed_both_of
    (hsolve : ∀ d : ℕ, 5 ≤ d → ∀ (n : ℕ) (S : Fin n → LocalData) (C₀ : ℝ) (L₀ : ℕ),
      (∀ i, IsLocalData d (S i) C₀ L₀) → ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
        ((twistRoot d L PrimChar.one).re = 1 ∨ (twistRoot d L PrimChar.one).re = -1) ∧
        ∃ ε : ℕ → ℤˣ, ∀ i, ∃ c : ℕ → ℂ,
          SysInput d (S i) L₀ L ε c ∧ SignedError false d L (localCoeff (S i) L ε c)) :
    MainTheorem SignedAtBoth := by
  intro d hd n S C₀ L₀ hS
  obtain ⟨L₁, hL₀₁, hL₁⟩ := hsolve d hd n S C₀ L₀ hS
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨hς, ε, hε⟩ := hL₁ L hL
  choose c hc using hε
  refine ⟨ε, c, fun i => ?_⟩
  obtain ⟨⟨hb, hadm, hcr, htest, herr⟩, herr'⟩ := hc i
  obtain ⟨hB, hr, _⟩ :=
    system_conclusion hd (hS i) (hL₀₁.trans hL) ε hadm hcr htest hς herr
  refine ⟨hb, hB, hr, d, hB.2.1, fun sgn => ?_⟩
  have herrS : SignedError sgn d L (localCoeff (S i) L ε (c i)) := by
    cases sgn
    · exact herr'
    · exact herr
  obtain ⟨C, hC⟩ := herrS
  exact MainFinish.signedMeanSign_of_error sgn hd L (twistE d PrimChar.one) hς
    MainFinish.oscPsi_contDiff MainFinish.oscPsi_tsupport MainFinish.oscPsi_nonneg
    (x₀ := 3 / 2) (by rw [MainFinish.oscPsi_center]; exact one_ne_zero) (tau_lt_varpi hd) hC

end Selberg.FixedPoint
