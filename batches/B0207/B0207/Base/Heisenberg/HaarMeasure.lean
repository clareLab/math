module

public import B0207.Base.Statements.Main
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace B0207

open MeasureTheory

theorem measurePreserving_shear {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [SFinite μ]
    {f : α → α} (hf : MeasurePreserving f μ ν) {φ : α → ℝ} (hφ : Measurable φ) :
    MeasurePreserving (fun p : α × ℝ => (f p.1, p.2 + φ p.1)) (μ.prod volume) (ν.prod volume) :=
  hf.skew_product (measurable_snd.add (hφ.comp measurable_fst))
    (Filter.Eventually.of_forall fun x => (measurePreserving_add_right volume (φ x)).map_eq)

theorem measurePreserving_realHeisenbergMul_left (h : ℝ × ℝ × ℝ) :
    MeasurePreserving (realHeisenbergMul h) volume volume := by
  have hS := measurePreserving_shear
    ((measurePreserving_add_right volume h.1).prod (measurePreserving_add_right volume h.2.1))
    (φ := fun p : ℝ × ℝ => h.2.2 + (h.1 * p.2 - h.2.1 * p.1) / 2) (by fun_prop)
  have hA := volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)
  have e : realHeisenbergMul h = ⇑MeasurableEquiv.prodAssoc ∘
      (fun p : (ℝ × ℝ) × ℝ => (Prod.map (· + h.1) (· + h.2.1) p.1,
        p.2 + (h.2.2 + (h.1 * p.1.2 - h.2.1 * p.1.1) / 2))) ∘
      ⇑MeasurableEquiv.prodAssoc.symm := by
    funext g
    show realHeisenbergMul h g =
      (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + (h.2.2 + (h.1 * g.2.1 - h.2.1 * g.1) / 2))
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [realHeisenbergMul] <;> ring
  rw [e]
  exact hA.comp (hS.comp hA.symm)

theorem measurePreserving_realHeisenbergMul_right (h : ℝ × ℝ × ℝ) :
    MeasurePreserving (fun g => realHeisenbergMul g h) volume volume := by
  have hS := measurePreserving_shear
    ((measurePreserving_add_right volume h.1).prod (measurePreserving_add_right volume h.2.1))
    (φ := fun p : ℝ × ℝ => h.2.2 + (p.1 * h.2.1 - p.2 * h.1) / 2) (by fun_prop)
  have hA := volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)
  have e : (fun g => realHeisenbergMul g h) = ⇑MeasurableEquiv.prodAssoc ∘
      (fun p : (ℝ × ℝ) × ℝ => (Prod.map (· + h.1) (· + h.2.1) p.1,
        p.2 + (h.2.2 + (p.1.1 * h.2.1 - p.1.2 * h.1) / 2))) ∘
      ⇑MeasurableEquiv.prodAssoc.symm := by
    funext g
    show realHeisenbergMul g h =
      (g.1 + h.1, g.2.1 + h.2.1, g.2.2 + (h.2.2 + (g.1 * h.2.1 - g.2.1 * h.1) / 2))
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [realHeisenbergMul]
    ring
  rw [e]
  exact hA.comp (hS.comp hA.symm)

theorem realHeisenbergMul_neg_left (h g : ℝ × ℝ × ℝ) :
    realHeisenbergMul (-h) (realHeisenbergMul h g) = g := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [realHeisenbergMul, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem realHeisenbergMul_neg_right (h g : ℝ × ℝ × ℝ) :
    realHeisenbergMul (realHeisenbergMul g h) (-h) = g := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [realHeisenbergMul, Prod.fst_neg, Prod.snd_neg] <;> ring

noncomputable def realHeisenbergLeftTranslation (h : ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) where
  toFun := realHeisenbergMul h
  invFun := realHeisenbergMul (-h)
  left_inv := realHeisenbergMul_neg_left h
  right_inv g := by
    have := realHeisenbergMul_neg_left (-h) g
    rwa [neg_neg] at this
  measurable_toFun := by
    change Measurable (realHeisenbergMul h)
    unfold realHeisenbergMul
    fun_prop
  measurable_invFun := by
    change Measurable (realHeisenbergMul (-h))
    unfold realHeisenbergMul
    fun_prop

noncomputable def realHeisenbergRightTranslation (h : ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) where
  toFun g := realHeisenbergMul g h
  invFun g := realHeisenbergMul g (-h)
  left_inv g := realHeisenbergMul_neg_right h g
  right_inv g := by
    have := realHeisenbergMul_neg_right (-h) g
    rwa [neg_neg] at this
  measurable_toFun := by
    change Measurable fun g => realHeisenbergMul g h
    unfold realHeisenbergMul
    fun_prop
  measurable_invFun := by
    change Measurable fun g => realHeisenbergMul g (-h)
    unfold realHeisenbergMul
    fun_prop

theorem integral_realHeisenbergMul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ × ℝ × ℝ) (F : ℝ × ℝ × ℝ → E) :
    ∫ g, F (realHeisenbergMul h g) = ∫ g, F g :=
  (measurePreserving_realHeisenbergMul_left h).integral_comp'
    (f := realHeisenbergLeftTranslation h) F

theorem integral_realHeisenbergMul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ × ℝ × ℝ) (F : ℝ × ℝ × ℝ → E) :
    ∫ g, F (realHeisenbergMul g h) = ∫ g, F g :=
  (measurePreserving_realHeisenbergMul_right h).integral_comp'
    (f := realHeisenbergRightTranslation h) F

end B0207
