module

public import B0174.Linear.Filtration
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace B0174

open Module B0038

inductive Monomial
  | one | x | y | x2 | xy | y2 | x3 | x2y | xy2 | y3 | top
  deriving DecidableEq

instance : Fintype Monomial where
  elems := {.one, .x, .y, .x2, .xy, .y2, .x3, .x2y, .xy2, .y3, .top}
  complete t := by cases t <;> simp

theorem card_monomial : Fintype.card Monomial = 11 := rfl

noncomputable section

variable {k : Type*} [Field k]
variable {V : Type*} [AddCommGroup V] [Module k V]

def shiftXFun (B : Fin 5 → Module.End k V) (h : Monomial → V) : Monomial → V
  | .one => 0
  | .x => h .one
  | .y => 0
  | .x2 => h .x
  | .xy => h .y
  | .y2 => 0
  | .x3 => h .x2
  | .x2y => h .xy
  | .xy2 => h .y2
  | .y3 => 0
  | .top => B 4 (h .x3) + B 3 (h .x2y) + B 2 (h .xy2) + B 1 (h .y3)

def shiftYFun (B : Fin 5 → Module.End k V) (h : Monomial → V) : Monomial → V
  | .one => 0
  | .x => 0
  | .y => h .one
  | .x2 => 0
  | .xy => h .x
  | .y2 => h .y
  | .x3 => 0
  | .x2y => h .x2
  | .xy2 => h .xy
  | .y3 => h .y2
  | .top => B 3 (h .x3) + B 2 (h .x2y) + B 1 (h .xy2) + B 0 (h .y3)

def shiftX (B : Fin 5 → Module.End k V) : Module.End k (Monomial → V) where
  toFun := shiftXFun B
  map_add' h h' := by
    funext t
    cases t <;> simp [shiftXFun, add_add_add_comm]
  map_smul' c h := by
    funext t
    cases t <;> simp [shiftXFun]

def shiftY (B : Fin 5 → Module.End k V) : Module.End k (Monomial → V) where
  toFun := shiftYFun B
  map_add' h h' := by
    funext t
    cases t <;> simp [shiftYFun, add_add_add_comm]
  map_smul' c h := by
    funext t
    cases t <;> simp [shiftYFun]

def diagMap (A : Module.End k V) : Module.End k (Monomial → V) :=
  LinearMap.pi fun t => A ∘ₗ LinearMap.proj t

def topInclusion : V →ₗ[k] (Monomial → V) := LinearMap.single k (fun _ => V) .top

def bottomProjection : (Monomial → V) →ₗ[k] V := LinearMap.proj .one

variable (B : Fin 5 → Module.End k V)

@[simp] theorem shiftX_apply (h : Monomial → V) (t : Monomial) :
    shiftX B h t = shiftXFun B h t := rfl

@[simp] theorem shiftY_apply (h : Monomial → V) (t : Monomial) :
    shiftY B h t = shiftYFun B h t := rfl

@[simp] theorem diagMap_apply (A : Module.End k V) (h : Monomial → V) (t : Monomial) :
    diagMap A h t = A (h t) := rfl

theorem shiftX_mul_shiftY : shiftX B * shiftY B = shiftY B * shiftX B := by
  refine LinearMap.ext fun h => funext fun t => ?_
  cases t <;> simp [shiftXFun, shiftYFun, mul_apply_eq_comp]

theorem shiftX_pow_five : shiftX B ^ 5 = 0 := by
  refine LinearMap.ext fun h => funext fun t => ?_
  cases t <;> simp [shiftXFun, pow_succ, mul_apply_eq_comp]

theorem shiftY_pow_five : shiftY B ^ 5 = 0 := by
  refine LinearMap.ext fun h => funext fun t => ?_
  cases t <;> simp [shiftYFun, pow_succ, mul_apply_eq_comp]

theorem shiftX_pow_mul_shiftY_pow (hB : B 0 = 1) (i : Fin 5) :
    shiftX B ^ (i : ℕ) * shiftY B ^ (4 - (i : ℕ)) =
      topInclusion ∘ₗ B i ∘ₗ bottomProjection := by
  refine LinearMap.ext fun h => funext fun t => ?_
  fin_cases i <;> cases t <;>
    simp [shiftXFun, shiftYFun, pow_succ, mul_apply_eq_comp, topInclusion, bottomProjection,
      hB]

theorem diagMap_mul_shiftY (A : Module.End k V) (h₀ : A * B 0 = B 0 * A)
    (h₁ : A * B 1 = B 1 * A) (h₂ : A * B 2 = B 2 * A) (h₃ : A * B 3 = B 3 * A) :
    diagMap A * shiftY B = shiftY B * diagMap A := by
  have e : ∀ F : Module.End k V, A * F = F * A → ∀ v, A (F v) = F (A v) :=
    fun F hF v => LinearMap.congr_fun hF v
  refine LinearMap.ext fun h => funext fun t => ?_
  cases t <;> simp [shiftYFun, mul_apply_eq_comp, e _ h₀, e _ h₁, e _ h₂, e _ h₃]

theorem diagMap_mul_shiftX_sub (A : Module.End k V)
    (h₁ : A * B 1 = B 1 * A) (h₂ : A * B 2 = B 2 * A) (h₃ : A * B 3 = B 3 * A) :
    diagMap A * shiftX B - shiftX B * diagMap A =
      topInclusion ∘ₗ (A * B 4 - B 4 * A) ∘ₗ LinearMap.proj Monomial.x3 := by
  have e : ∀ F : Module.End k V, A * F = F * A → ∀ v, A (F v) = F (A v) :=
    fun F hF v => LinearMap.congr_fun hF v
  refine LinearMap.ext fun h => funext fun t => ?_
  cases t <;> simp [shiftXFun, mul_apply_eq_comp, e _ h₁, e _ h₂, e _ h₃, topInclusion]

end

end B0174
