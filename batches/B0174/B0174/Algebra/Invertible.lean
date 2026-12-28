module

public import B0174.Graded.Shift
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace B0174

open Module

noncomputable section

def Monomial.degree : Monomial → ℕ
  | .one => 0
  | .x => 1
  | .y => 1
  | .x2 => 2
  | .xy => 2
  | .y2 => 2
  | .x3 => 3
  | .x2y => 3
  | .xy2 => 3
  | .y3 => 3
  | .top => 4

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def VanishesBelow (ℓ : ℕ) (h : Monomial → V) : Prop := ∀ t, t.degree < ℓ → h t = 0

def IsFiltered (Z : Module.End ℂ (Monomial → V)) : Prop :=
  ∀ ℓ h, VanishesBelow ℓ h → VanishesBelow ℓ (Z h)

def IsRaising (Z : Module.End ℂ (Monomial → V)) : Prop :=
  ∀ ℓ h, VanishesBelow ℓ h → VanishesBelow (ℓ + 1) (Z h)

omit [Module ℂ V] in
theorem VanishesBelow.mono {ℓ ℓ' : ℕ} {h : Monomial → V} (hh : VanishesBelow ℓ h)
    (hℓ : ℓ' ≤ ℓ) : VanishesBelow ℓ' h := fun t ht => hh t (by omega)

theorem IsRaising.isFiltered {Z : Module.End ℂ (Monomial → V)} (hZ : IsRaising Z) :
    IsFiltered Z := fun ℓ h hh => (hZ ℓ h hh).mono (Nat.le_succ ℓ)

theorem isFiltered_algebraMap (r : ℂ) : IsFiltered (algebraMap ℂ (Module.End ℂ (Monomial → V)) r) :=
  fun ℓ h hh t ht => by simp [Module.algebraMap_end_apply, hh t ht]

theorem IsFiltered.add {Z Z' : Module.End ℂ (Monomial → V)} (hZ : IsFiltered Z)
    (hZ' : IsFiltered Z') : IsFiltered (Z + Z') :=
  fun ℓ h hh t ht => by simp [hZ ℓ h hh t ht, hZ' ℓ h hh t ht]

theorem IsFiltered.mul {Z Z' : Module.End ℂ (Monomial → V)} (hZ : IsFiltered Z)
    (hZ' : IsFiltered Z') : IsFiltered (Z * Z') :=
  fun ℓ h hh => hZ ℓ _ (hZ' ℓ h hh)

theorem IsRaising.add {Z Z' : Module.End ℂ (Monomial → V)} (hZ : IsRaising Z)
    (hZ' : IsRaising Z') : IsRaising (Z + Z') :=
  fun ℓ h hh t ht => by simp [hZ ℓ h hh t ht, hZ' ℓ h hh t ht]

theorem IsRaising.mul_left {Z Z' : Module.End ℂ (Monomial → V)} (hZ : IsFiltered Z)
    (hZ' : IsRaising Z') : IsRaising (Z * Z') :=
  fun ℓ h hh => hZ (ℓ + 1) _ (hZ' ℓ h hh)

theorem IsRaising.mul_right {Z Z' : Module.End ℂ (Monomial → V)} (hZ : IsRaising Z)
    (hZ' : IsFiltered Z') : IsRaising (Z * Z') :=
  fun ℓ h hh => hZ ℓ _ (hZ' ℓ h hh)

theorem isRaising_zero : IsRaising (0 : Module.End ℂ (Monomial → V)) :=
  fun _ _ _ _ _ => rfl

theorem isFiltered_diagMap (A : Module.End ℂ V) : IsFiltered (diagMap A) :=
  fun ℓ h hh t ht => by simp [hh t ht]

theorem isRaising_shiftX (B : Fin 5 → Module.End ℂ V) : IsRaising (shiftX B) := by
  intro ℓ h hh t ht
  have hh' : ∀ s : Monomial, s.degree < ℓ → h s = 0 := hh
  cases t <;> simp only [Monomial.degree] at ht <;>
    simp (disch := (simp only [Monomial.degree]; omega)) [shiftXFun, hh']

theorem isRaising_shiftY (B : Fin 5 → Module.End ℂ V) : IsRaising (shiftY B) := by
  intro ℓ h hh t ht
  have hh' : ∀ s : Monomial, s.degree < ℓ → h s = 0 := hh
  cases t <;> simp only [Monomial.degree] at ht <;>
    simp (disch := (simp only [Monomial.degree]; omega)) [shiftYFun, hh']

theorem lift_filtered {c : ℕ} (F F₀ : Fin c → Module.End ℂ (Monomial → V))
    (hF₀ : ∀ i, IsFiltered (F₀ i)) (hF : ∀ i, IsRaising (F i - F₀ i))
    (x : FreeAlgebra ℂ (Fin c)) :
    IsFiltered (FreeAlgebra.lift ℂ F x) ∧ IsFiltered (FreeAlgebra.lift ℂ F₀ x) ∧
      IsRaising (FreeAlgebra.lift ℂ F x - FreeAlgebra.lift ℂ F₀ x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    simp only [AlgHom.commutes, sub_self]
    exact ⟨isFiltered_algebraMap r, isFiltered_algebraMap r, isRaising_zero⟩
  | grade1 i =>
    simp only [FreeAlgebra.lift_ι_apply]
    refine ⟨?_, hF₀ i, hF i⟩
    have e : F i = F₀ i + (F i - F₀ i) := by abel
    rw [e]
    exact (hF₀ i).add (hF i).isFiltered
  | mul x y hx hy =>
    simp only [map_mul]
    refine ⟨hx.1.mul hy.1, hx.2.1.mul hy.2.1, ?_⟩
    have e : FreeAlgebra.lift ℂ F x * FreeAlgebra.lift ℂ F y -
        FreeAlgebra.lift ℂ F₀ x * FreeAlgebra.lift ℂ F₀ y =
        FreeAlgebra.lift ℂ F x * (FreeAlgebra.lift ℂ F y - FreeAlgebra.lift ℂ F₀ y) +
          (FreeAlgebra.lift ℂ F x - FreeAlgebra.lift ℂ F₀ x) * FreeAlgebra.lift ℂ F₀ y := by
      rw [mul_sub, sub_mul]
      abel
    rw [e]
    exact (hy.2.2.mul_left hx.1).add (hx.2.2.mul_right hy.2.1)
  | add x y hx hy =>
    simp only [map_add]
    refine ⟨hx.1.add hy.1, hx.2.1.add hy.2.1, ?_⟩
    rw [add_sub_add_comm]
    exact hx.2.2.add hy.2.2

theorem injective_of_raising_perturbation (Q : Module.End ℂ V) (hQ : Function.Injective Q)
    (Z : Module.End ℂ (Monomial → V)) (hZ : IsRaising (Z - diagMap Q)) :
    Function.Injective Z := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  have step : ∀ ℓ, VanishesBelow ℓ h := by
    intro ℓ
    induction ℓ with
    | zero => exact fun t ht => absurd ht (Nat.not_lt_zero _)
    | succ ℓ ih =>
      intro t ht
      have h1 := hZ ℓ h ih t ht
      simp only [LinearMap.sub_apply, hh, diagMap_apply, Pi.sub_apply, Pi.zero_apply,
        zero_sub, neg_eq_zero] at h1
      exact hQ (by rw [h1, map_zero])
  funext t
  exact step 5 t (by cases t <;> simp [Monomial.degree])

end

end B0174
