module

public import B0169.SymmetricLift

@[expose] public section

namespace B0169

open Module Finset

def pairFirst : Fin 10 → Fin 5 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]

def pairSecond : Fin 10 → Fin 5 := ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]

def pairComplement : Fin 10 → Fin 3 → Fin 5 :=
  ![![2, 3, 4], ![1, 3, 4], ![1, 2, 4], ![1, 2, 3], ![0, 3, 4], ![0, 2, 4], ![0, 2, 3],
    ![0, 1, 4], ![0, 1, 3], ![0, 1, 2]]

def matchingFirst : Fin 15 → Fin 10 := ![0, 1, 2, 0, 1, 3, 0, 2, 3, 1, 2, 3, 4, 5, 6]

def matchingSecond : Fin 15 → Fin 10 := ![7, 5, 4, 8, 6, 4, 9, 6, 5, 9, 8, 7, 9, 8, 7]

def matchingPoint : Fin 15 → Fin 5 := ![4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 0, 0, 0]

theorem pairFirst_lt_pairSecond : ∀ j, pairFirst j < pairSecond j := by decide

theorem pairComplement_strictMono : ∀ j, StrictMono (pairComplement j) := by decide

theorem pairComplement_ne : ∀ j c, pairComplement j c ≠ pairFirst j ∧
    pairComplement j c ≠ pairSecond j := by decide

theorem matching_disjoint : ∀ x, ({pairFirst (matchingFirst x), pairSecond (matchingFirst x),
    pairFirst (matchingSecond x), pairSecond (matchingSecond x), matchingPoint x} :
      Finset (Fin 5)) = univ := by decide

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

def pairExpansion {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F) (h : Fin 5 → W) : F :=
  ∑ j, ∑ i, β i (h (pairFirst j)) (h (pairSecond j)) * G j i (h ∘ pairComplement j)

def matchingExpansion {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (y : Fin 15 → Fin b → Fin b → Dual F W) (h : Fin 5 → W) : F :=
  ∑ x, ∑ k, ∑ l, β k (h (pairFirst (matchingFirst x))) (h (pairSecond (matchingFirst x))) *
    β l (h (pairFirst (matchingSecond x))) (h (pairSecond (matchingSecond x))) *
      y x k l (h (matchingPoint x))

def FreeCoordinates {b : ℕ} (β : Fin b → W →ₗ[F] W →ₗ[F] F) : Prop :=
  (∀ (G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F) (y : Fin 15 → Fin b → Fin b → Dual F W),
      (∀ h, pairExpansion β G h = matchingExpansion β y h) →
        ∀ j i, G j i ∈ LinearMap.range (pairSum β)) ∧
    ∀ y : Fin 15 → Fin b → Fin b → Dual F W, (∀ h, matchingExpansion β y h = 0) → y = 0

end B0169
