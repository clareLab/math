module

public import B0055.Forms
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace B0138

open Finset B0055

structure MultilinearSystem (K W : Type) [Field K] [AddCommGroup W] [Module K W] (k : ℕ) where
  size : ℕ
  support : Fin size → Finset (Fin k)
  form : Fin size → (Fin k → W) → K
  isMultilinearOn : ∀ j, IsMultilinearOn (support j) (form j)

namespace MultilinearSystem

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {k : ℕ}

def variety (Γ : MultilinearSystem K W k) : Set (Fin k → W) :=
  {x | ∀ j, Γ.form j x = 0}

end MultilinearSystem

variable {K : Type} [Field K] {n : ℕ}

def fibreMatrix (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (x : Fin 2 → Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => T ![x 0, x 1, Pi.single i 1, Pi.single j 1]

end B0138
