module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot

@[expose] public section

noncomputable section

namespace B0192

universe u

variable {E D₁ D₂ : Type u} [Ring E] [Ring D₁] [Ring D₂]

inductive AmalgamatedRel (f₁ : E →+* D₁) (f₂ : E →+* D₂) :
    FreeAlgebra ℤ (D₁ ⊕ D₂) → FreeAlgebra ℤ (D₁ ⊕ D₂) → Prop
  | zero₁ : AmalgamatedRel f₁ f₂ (FreeAlgebra.ι ℤ (.inl 0)) 0
  | one₁ : AmalgamatedRel f₁ f₂ (FreeAlgebra.ι ℤ (.inl 1)) 1
  | add₁ (a b : D₁) : AmalgamatedRel f₁ f₂ (FreeAlgebra.ι ℤ (.inl (a + b)))
      (FreeAlgebra.ι ℤ (.inl a) + FreeAlgebra.ι ℤ (.inl b))
  | mul₁ (a b : D₁) : AmalgamatedRel f₁ f₂ (FreeAlgebra.ι ℤ (.inl (a * b)))
      (FreeAlgebra.ι ℤ (.inl a) * FreeAlgebra.ι ℤ (.inl b))
  | zero₂ : AmalgamatedRel f₁ f₂ (FreeAlgebra.ι ℤ (.inr 0)) 0
  | one₂ : AmalgamatedRel f₁ f₂ (FreeAlgebra.ι ℤ (.inr 1)) 1
  | add₂ (a b : D₂) : AmalgamatedRel f₁ f₂ (FreeAlgebra.ι ℤ (.inr (a + b)))
      (FreeAlgebra.ι ℤ (.inr a) + FreeAlgebra.ι ℤ (.inr b))
  | mul₂ (a b : D₂) : AmalgamatedRel f₁ f₂ (FreeAlgebra.ι ℤ (.inr (a * b)))
      (FreeAlgebra.ι ℤ (.inr a) * FreeAlgebra.ι ℤ (.inr b))
  | glue (e : E) : AmalgamatedRel f₁ f₂ (FreeAlgebra.ι ℤ (.inl (f₁ e)))
      (FreeAlgebra.ι ℤ (.inr (f₂ e)))

def AmalgamatedProduct (f₁ : E →+* D₁) (f₂ : E →+* D₂) : Type u :=
  RingQuot (AmalgamatedRel f₁ f₂)

instance (f₁ : E →+* D₁) (f₂ : E →+* D₂) : Ring (AmalgamatedProduct f₁ f₂) :=
  inferInstanceAs (Ring (RingQuot (AmalgamatedRel f₁ f₂)))

namespace AmalgamatedProduct

variable (f₁ : E →+* D₁) (f₂ : E →+* D₂)

def inl : D₁ →+* AmalgamatedProduct f₁ f₂ where
  toFun a := RingQuot.mkRingHom (AmalgamatedRel f₁ f₂) (FreeAlgebra.ι ℤ (.inl a))
  map_zero' := (RingQuot.mkRingHom_rel AmalgamatedRel.zero₁).trans (map_zero _)
  map_one' := (RingQuot.mkRingHom_rel AmalgamatedRel.one₁).trans (map_one _)
  map_add' a b := (RingQuot.mkRingHom_rel (AmalgamatedRel.add₁ a b)).trans (map_add _ _ _)
  map_mul' a b := (RingQuot.mkRingHom_rel (AmalgamatedRel.mul₁ a b)).trans (map_mul _ _ _)

def inr : D₂ →+* AmalgamatedProduct f₁ f₂ where
  toFun a := RingQuot.mkRingHom (AmalgamatedRel f₁ f₂) (FreeAlgebra.ι ℤ (.inr a))
  map_zero' := (RingQuot.mkRingHom_rel AmalgamatedRel.zero₂).trans (map_zero _)
  map_one' := (RingQuot.mkRingHom_rel AmalgamatedRel.one₂).trans (map_one _)
  map_add' a b := (RingQuot.mkRingHom_rel (AmalgamatedRel.add₂ a b)).trans (map_add _ _ _)
  map_mul' a b := (RingQuot.mkRingHom_rel (AmalgamatedRel.mul₂ a b)).trans (map_mul _ _ _)

theorem inl_apply_eq (e : E) : inl f₁ f₂ (f₁ e) = inr f₁ f₂ (f₂ e) :=
  RingQuot.mkRingHom_rel (AmalgamatedRel.glue e)

theorem inl_comp_eq : (inl f₁ f₂).comp f₁ = (inr f₁ f₂).comp f₂ :=
  RingHom.ext (inl_apply_eq f₁ f₂)

variable {f₁ f₂}

def lift {S : Type*} [Ring S] (g₁ : D₁ →+* S) (g₂ : D₂ →+* S) (h : ∀ e, g₁ (f₁ e) = g₂ (f₂ e)) :
    AmalgamatedProduct f₁ f₂ →+* S :=
  RingQuot.lift ⟨(FreeAlgebra.lift ℤ (Sum.elim g₁ g₂)).toRingHom, by
    intro x y r
    cases r <;> simp [h]⟩

@[simp]
theorem lift_inl {S : Type*} [Ring S] (g₁ : D₁ →+* S) (g₂ : D₂ →+* S)
    (h : ∀ e, g₁ (f₁ e) = g₂ (f₂ e)) (a : D₁) : lift g₁ g₂ h (inl f₁ f₂ a) = g₁ a := by
  show RingQuot.lift _ (RingQuot.mkRingHom (AmalgamatedRel f₁ f₂) (FreeAlgebra.ι ℤ (.inl a))) = _
  rw [RingQuot.lift_mkRingHom_apply]
  simp

@[simp]
theorem lift_inr {S : Type*} [Ring S] (g₁ : D₁ →+* S) (g₂ : D₂ →+* S)
    (h : ∀ e, g₁ (f₁ e) = g₂ (f₂ e)) (a : D₂) : lift g₁ g₂ h (inr f₁ f₂ a) = g₂ a := by
  show RingQuot.lift _ (RingQuot.mkRingHom (AmalgamatedRel f₁ f₂) (FreeAlgebra.ι ℤ (.inr a))) = _
  rw [RingQuot.lift_mkRingHom_apply]
  simp

theorem induction {motive : AmalgamatedProduct f₁ f₂ → Prop}
    (inl : ∀ a, motive (inl f₁ f₂ a)) (inr : ∀ a, motive (inr f₁ f₂ a))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) (x : AmalgamatedProduct f₁ f₂) :
    motive x := by
  obtain ⟨z, rfl⟩ := RingQuot.mkRingHom_surjective (AmalgamatedRel f₁ f₂) x
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    have h : RingQuot.mkRingHom (AmalgamatedRel f₁ f₂)
        (algebraMap ℤ (FreeAlgebra ℤ (D₁ ⊕ D₂)) r) = AmalgamatedProduct.inl f₁ f₂ (r : D₁) := by
      simp only [eq_intCast, map_intCast]
      rfl
    rw [h]
    exact inl _
  | grade1 a =>
    rcases a with a | a
    · exact inl a
    · exact inr a
  | mul a b ha hb =>
    rw [map_mul]
    exact mul _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add _ _ ha hb

theorem ringHom_ext {S : Type*} [Ring S] {g g' : AmalgamatedProduct f₁ f₂ →+* S}
    (h₁ : ∀ a, g (AmalgamatedProduct.inl f₁ f₂ a) = g' (AmalgamatedProduct.inl f₁ f₂ a))
    (h₂ : ∀ a, g (AmalgamatedProduct.inr f₁ f₂ a) = g' (AmalgamatedProduct.inr f₁ f₂ a)) :
    g = g' := by
  ext x
  induction x using induction with
  | inl a => exact h₁ a
  | inr a => exact h₂ a
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]

end AmalgamatedProduct

end B0192
