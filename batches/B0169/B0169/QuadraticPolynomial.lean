module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace B0169

open Module MvPolynomial

noncomputable def quadraticPolynomial {K σ : Type*} [Field K] [Fintype σ] (A : Matrix σ σ K) :
    MvPolynomial σ K :=
  ∑ i, ∑ j, C (A i j) * X i * X j

theorem isHomogeneous_quadraticPolynomial {K σ : Type*} [Field K] [Fintype σ]
    (A : Matrix σ σ K) : (quadraticPolynomial A).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun _ _ => IsHomogeneous.sum _ _ _ fun _ _ =>
    ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).mul (isHomogeneous_X _ _)

def QuadricsRegularOfPolarSlope : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (σ : Type) [Fintype σ] (m : ℕ)
    (A : Fin m → Matrix σ σ K),
    (∀ D : Submodule K (Fin m → K), D ≠ ⊥ →
      ∃ v ∈ D, 16 * finrank K D < (∑ l, v l • (A l + (A l).transpose)).rank) →
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ K)
      (List.ofFn fun l => quadraticPolynomial (A l))

end B0169
