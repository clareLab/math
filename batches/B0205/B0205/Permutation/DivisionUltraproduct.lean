module

public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public noncomputable section

namespace B0205

open Filter

variable {I : Type*} (ω : Ultrafilter I) (E : I → Type*) [∀ i, DivisionRing (E i)]

def ultraCongruence : RingCon (∀ i, E i) where
  r x y := ∀ᶠ i in (ω : Filter I), x i = y i
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl, fun h => h.mono fun _ h => h.symm,
    fun h₁ h₂ => (h₁.and h₂).mono fun _ h => h.1.trans h.2⟩
  mul' h₁ h₂ := (h₁.and h₂).mono fun i h => by simp [h.1, h.2]
  add' h₁ h₂ := (h₁.and h₂).mono fun i h => by simp [h.1, h.2]

abbrev DivisionUltraproduct := (ultraCongruence ω E).Quotient

namespace DivisionUltraproduct

theorem coe_eq_iff (x y : ∀ i, E i) :
    (x : DivisionUltraproduct ω E) = y ↔ ∀ᶠ i in (ω : Filter I), x i = y i :=
  RingCon.eq _

instance : Nontrivial (DivisionUltraproduct ω E) := by
  refine ⟨⟨((0 : ∀ i, E i) : DivisionUltraproduct ω E), ((1 : ∀ i, E i) : _), fun h => ?_⟩⟩
  obtain ⟨i, hi⟩ := ((coe_eq_iff ω E _ _).mp h).exists
  exact zero_ne_one hi

theorem isUnit_or_eq_zero (q : DivisionUltraproduct ω E) : IsUnit q ∨ q = 0 := by
  obtain ⟨x, rfl⟩ := RingCon.mk'_surjective (ultraCongruence ω E) q
  rw [RingCon.coe_mk']
  by_cases hx : ∀ᶠ i in (ω : Filter I), x i = 0
  · right
    rw [← RingCon.coe_zero, coe_eq_iff]
    exact hx
  · left
    have hne : ∀ᶠ i in (ω : Filter I), x i ≠ 0 := Ultrafilter.eventually_not.mpr hx
    let y : ∀ i, E i := fun i => (x i)⁻¹
    refine ⟨⟨x, y, ?_, ?_⟩, rfl⟩
    · rw [← RingCon.coe_mul, ← RingCon.coe_one, coe_eq_iff]
      exact hne.mono fun i hi => by simp [y, hi]
    · rw [← RingCon.coe_mul, ← RingCon.coe_one, coe_eq_iff]
      exact hne.mono fun i hi => by simp [y, hi]

instance : DivisionRing (DivisionUltraproduct ω E) :=
  DivisionRing.ofIsUnitOrEqZero (isUnit_or_eq_zero ω E)

variable {ω E} {R : Type*} [Ring R]

def lift (f : (∀ i, E i) →+* R) (hf : ∀ x, (∀ᶠ i in (ω : Filter I), x i = 0) → f x = 0) :
    DivisionUltraproduct ω E →+* R :=
  (ultraCongruence ω E).lift f <| RingCon.le_def.mpr fun {x y} h => by
    rw [RingCon.ker_apply, ← sub_eq_zero, ← map_sub]
    exact hf _ (h.mono fun i hi => by simp [hi])

theorem lift_coe (f : (∀ i, E i) →+* R)
    (hf : ∀ x, (∀ᶠ i in (ω : Filter I), x i = 0) → f x = 0) (x : ∀ i, E i) :
    lift f hf (x : DivisionUltraproduct ω E) = f x :=
  RingCon.lift_coe _ _

variable (ω) in
def diagonal (K : Type*) [DivisionRing K] : K →+* DivisionUltraproduct ω (fun _ => K) :=
  (ultraCongruence ω fun _ => K).mk'.comp (RingHom.pi fun _ => RingHom.id K)

end DivisionUltraproduct

end B0205
