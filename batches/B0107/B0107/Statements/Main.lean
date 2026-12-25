module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

universe u

namespace B0107

open Finset

abbrev Coordinate (k : ℕ) := ZMod (2 * k + 1)

abbrev Point (k : ℕ) := Coordinate k → ZMod 2

abbrev Message (k : ℕ) (M : Type*) := Point k → Coordinate k → M

def oddOffsets (k : ℕ) (i : Coordinate k) : Finset (Coordinate k) :=
  (range k).image fun t : ℕ => i + 1 + 2 * (t : Coordinate k)

def agreement {k : ℕ} (x y : Point k) (j : Coordinate k) : ZMod 2 := 1 + x j + y j

def agreementProduct {k : ℕ} (x y : Point k) (i : Coordinate k) : ZMod 2 :=
  ∏ j ∈ oddOffsets k i, agreement x y j

def sideInformation {k : ℕ} {M : Type*} [AddCommGroup M] (y : Point k) (z : Message k M) :
    Point k → Coordinate k → Coordinate k → M :=
  fun x i j => if agreementProduct x y i = 0 then z x i
    else if agreementProduct x y j = 1 then z x i - z x j else 0

def Decodable {k : ℕ} {M : Type*} {A : Type*} [AddCommGroup M] (E : Message k M → A) : Prop :=
  ∃ D : Point k → (Point k → Coordinate k → Coordinate k → M) → A → M,
    ∀ y z, D y (sideInformation y z) (E z) = z y 0

def cycleForm {k : ℕ} (c w : Coordinate k → ZMod 2) : ZMod 2 := ∑ i, c i * w i * w (i + 1)

def quadraticBroadcast {k : ℕ} (z : Message k (ZMod 2)) : Option (Coordinate k) → ZMod 2
  | none => ∑ x, ∑ i, (1 + x i) * z x i * z x (i + 1)
  | some i => ∑ x, z x i * z x (i + 1)

namespace Statements

/-- R0248 Quadratic broadcast of d + 1 bits for index coding with coded side information: for
  every k ≥ 0 and d = 2k + 1, in the index coding instance over F₂ with message bits z_{x,i}
  (x ∈ F₂^d, i ∈ ℤ/d) and receivers y ∈ F₂^d, where receiver y demands z_{y,0} and knows on each
  block x the bits z_{x,i} with v_i(x, y) = 0 and the sums z_{x,i} + z_{x,j} with
  v_i(x, y) = v_j(x, y) = 1, for a_j(x, y) = 1 + x_j + y_j and
  v_i(x, y) = ∏_{j ∈ {i + 1 + 2t : 0 ≤ t < k}} a_j(x, y), the d + 1 bits
  c_∗ = Σ_x Σ_i (1 + x_i) z_{x,i} z_{x,i+1} and c_i = Σ_x z_{x,i} z_{x,i+1} (i ∈ ℤ/d) are quadratic
  forms in the message bits and form a zero-error broadcast (every receiver has a decoder, a
  function of its side information and the broadcast); for each receiver y there is an F₂-linear
  map R_y on its side information s_y(z) such that, with w = R_y(s_y(z)),
  z_{y,0} = c_∗ + Σ_i y_i c_i + Σ_x Σ_i a_i(x, y) w_{x,i} w_{x,i+1} -/
def QuadraticBroadcast : Prop :=
  ∀ k : ℕ, Fintype.card (Option (Coordinate k)) = 2 * k + 2 ∧
    (∀ o, ∃ Q : QuadraticForm (ZMod 2) (Message k (ZMod 2)), ∀ z, quadraticBroadcast z o = Q z) ∧
    Decodable (quadraticBroadcast (k := k)) ∧
    ∀ y : Point k, ∃ R : (Point k → Coordinate k → Coordinate k → ZMod 2) →ₗ[ZMod 2]
        Message k (ZMod 2),
      ∀ z, z y 0 = quadraticBroadcast z none + ∑ i, y i * quadraticBroadcast z (some i) +
        ∑ x, cycleForm (agreement x y) (R (sideInformation y z) x)

def GeneralLowerBound : Prop :=
  (∀ (k : ℕ) (A : Type u) [Fintype A] (E : Message k (ZMod 2) → A),
    Decodable E → 2 ^ (k + 1) + (2 * k + 1) ≤ (2 * k + 1) * Fintype.card A) ∧
  ∀ (k ℓ : ℕ) (E : Message k (ZMod 2) → Fin ℓ → ZMod 2), Decodable E →
    Real.logb 2 (1 + 2 ^ (k + 1) / (2 * k + 1)) ≤ ℓ

def LinearBroadcastDimensionThree : Prop :=
  ∃ E : Message 1 (ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2), Decodable ⇑E

/-- R0249 Lower bound for every zero-error broadcast of one copy, attained in bits at d = 3: for
  every k ≥ 0 and d = 2k + 1, every zero-error broadcast for the instance of R0248 with values in a
  finite set A satisfies d·|A| ≥ 2^{k+1} + d, and one with values in F₂^ℓ has
  ℓ ≥ log₂(1 + 2^{k+1}/d); for k = 1 there is an F₂-linear zero-error broadcast with values
  in F₂² -/
def OneCopyLowerBound : Prop :=
  GeneralLowerBound.{u} ∧ LinearBroadcastDimensionThree

def LinearLowerBound : Prop :=
  ∀ (F : Type u) [Field F] (k b ℓ : ℕ) (E : Message k (Fin b → F) →ₗ[F] (Fin ℓ → F)),
    Decodable ⇑E → b * 2 ^ (k + 1) ≤ (2 * k + 1) * ℓ

def LinearUpperBound : Prop :=
  ∀ (F : Type u) [Field F] (k b : ℕ),
    ∃ E : Message k (Fin b → F) →ₗ[F] ((Fin (k + 1) → ZMod 2) × Fin b → F),
      (∀ z t c, E z (t, c) =
        ∑ x ∈ univ.filter (fun x : Point k => ∀ s : Fin (k + 1), x (2 * (s : ℕ)) = t s),
          z x 0 c) ∧
      Decodable ⇑E

/-- R0250 Linear broadcasts of b copies over every field need at least b·2^{k+1}/d and at most
  b·2^{k+1} symbols: for every field F, every k ≥ 0, d = 2k + 1 and all b, ℓ ≥ 0, in the instance
  of R0248 over F with b copies (messages z_{x,i} ∈ F^b, receiver y demanding z_{y,0} and knowing
  on each block x the z_{x,i} with v_i(x, y) = 0 and the differences z_{x,i} − z_{x,j} with
  v_i(x, y) = v_j(x, y) = 1), every F-linear zero-error broadcast with values in F^ℓ satisfies
  d·ℓ ≥ b·2^{k+1}; and the F-linear map whose symbol (t, c) for t ∈ F₂^{k+1} and c < b is the sum
  of the z_{x,0,c} over the x ∈ F₂^d with x_{2s} = t_s for 0 ≤ s ≤ k is a zero-error broadcast -/
def LinearLengthBounds : Prop :=
  LinearLowerBound.{u} ∧ LinearUpperBound.{u}

end Statements

end B0107
