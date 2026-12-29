module

public import B0189.MagicSquare.Dimension
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

@[expose] public section

noncomputable section

namespace B0189

open CategoryTheory CategoryTheory.Limits

attribute [local instance] Abelian.hasBinaryBiproducts

structure Length (C : Type) [SmallCategory C] [Abelian C] where
  val : C → ℝ
  nonneg : ∀ X, 0 ≤ val X
  faithful : ∀ X, val X = 0 ↔ IsZero X
  iso : ∀ {X Y : C}, (X ≅ Y) → val X = val Y
  add : ∀ S : ShortComplex C, S.ShortExact → val S.X₂ = val S.X₁ + val S.X₃

namespace Length

variable {C : Type} [SmallCategory C] [Abelian C] {X Y : C} (l : Length C)

theorem biprod (X Y : C) : l.val (X ⊞ Y) = l.val X + l.val Y :=
  l.add _ (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

theorem image_retract {f : X ⟶ X} (hf : f ≫ f = f) :
    image.ι f ≫ factorThruImage f = 𝟙 (image f) := by
  apply (cancel_epi (factorThruImage f)).mp
  apply (cancel_mono (image.ι f)).mp
  rw [← Category.assoc, image.fac, Category.comp_id, Category.assoc, image.fac, hf]

theorem image_split {f : X ⟶ X} (p : X ⟶ Y) (i : Y ⟶ X)
    (h : p ≫ i = f) (k : i ≫ p = 𝟙 Y) : l.val (image f) = l.val Y := by
  have hf : f ≫ f = f := by rw [← h, Category.assoc, ← Category.assoc i, k, Category.id_comp]
  have hr := image_retract hf
  apply l.iso
  refine ⟨image.ι f ≫ p, i ≫ factorThruImage f, ?_, ?_⟩
  · have hi : image.ι f ≫ f = image.ι f := by
      conv_lhs => rhs; rw [← image.fac f]
      rw [← Category.assoc, hr, Category.id_comp]
    rw [Category.assoc, ← Category.assoc p, h, ← Category.assoc, hi, hr]
  · rw [Category.assoc, ← Category.assoc (factorThruImage f), image.fac, ← h,
      ← Category.assoc, ← Category.assoc, k, Category.id_comp, k]

theorem image_disjoint {f g : X ⟶ X} (h : f ≫ g = 0) :
    image.ι f ≫ factorThruImage g = 0 := by
  apply (cancel_epi (factorThruImage f)).mp
  apply (cancel_mono (image.ι g)).mp
  rw [← Category.assoc, image.fac, Category.assoc, image.fac, h, comp_zero, zero_comp]

theorem image_add {f g : X ⟶ X} (hf : f ≫ f = f) (hg : g ≫ g = g)
    (h : f ≫ g = 0) (k : g ≫ f = 0) :
    l.val (image (f + g)) = l.val (image f) + l.val (image g) := by
  rw [← l.biprod]
  apply l.image_split (biprod.lift (factorThruImage f) (factorThruImage g))
    (biprod.desc (image.ι f) (image.ι g))
  · rw [biprod.lift_desc, image.fac, image.fac]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [image_retract hf, image_retract hg, image_disjoint h, image_disjoint k]

theorem image_cyclic {f g : X ⟶ X} (h : f ≫ g ≫ f = f) :
    l.val (image (g ≫ f)) = l.val (image (f ≫ g)) := by
  let e := g ≫ f
  have he : e ≫ e = e := by unfold e; rw [Category.assoc, h]
  have hr := image_retract he
  symm
  apply l.image_split (f ≫ factorThruImage e) (image.ι e ≫ g)
  · rw [Category.assoc, ← Category.assoc (factorThruImage e), image.fac,
      ← Category.assoc, show f ≫ e = f from h]
  · rw [Category.assoc, ← Category.assoc g, show g ≫ f = e from rfl, ← Category.assoc]
    have hi : image.ι e ≫ e = image.ι e := by
      conv_lhs => rhs; rw [← image.fac e]
      rw [← Category.assoc, hr, Category.id_comp]
    rw [hi, hr]

def endDimension (X : C) : IdempotentDimension (End X) where
  dim P := l.val (image P.asHom)
  faithful := by
    intro P _ h
    have hz := (l.faithful _).mp h
    apply End.ext
    change P.asHom = 0
    rw [← image.fac P.asHom, hz.eq_of_src (image.ι P.asHom) 0, comp_zero]
  add := by
    intro P Q hp hq hpq hqp
    exact l.image_add (congrArg End.asHom hp) (congrArg End.asHom hq)
      (congrArg End.asHom hqp) (congrArg End.asHom hpq)
  cyclic := by
    intro P Q h
    exact l.image_cyclic (congrArg End.asHom h)

theorem dim_one (X : C) : (l.endDimension X).dim 1 = l.val X :=
  l.image_split (𝟙 X) (𝟙 X) (Category.id_comp _) (Category.id_comp _)

end Length

end B0189

end
