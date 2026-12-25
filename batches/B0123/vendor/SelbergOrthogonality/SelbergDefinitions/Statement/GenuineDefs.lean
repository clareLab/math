module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import SelbergDefinitions.Induction.ArchCasimir
public import SelbergDefinitions.Induction.ArchTempered
public import SelbergDefinitions.Induction.PadicTempered
public import SelbergDefinitions.Induction.SmoothDual

@[expose] public section

noncomputable section
open Finset Matrix Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff
open Selberg.Automorphic Selberg.Automorphic.Cusp Selberg.Automorphic.Reduce
open Selberg.Automorphic.RS Selberg.Automorphic.Local Selberg.Automorphic.Measure

namespace Selberg
variable {n : ℕ}
section SelfDual

def GenuineSelfDual (π : AdmissibleRepresentation n) : Prop :=
  Selberg.Induction.GenuineSelfDual π

end SelfDual
section Tempered

structure IsUnitaryHermitian (π : AdmissibleRepresentation n) (H : π.V → π.V → ℂ) : Prop where
  add_left : ∀ φ₁ φ₂ ψ : π.V, H (φ₁ + φ₂) ψ = H φ₁ ψ + H φ₂ ψ
  smul_left : ∀ (c : ℂ) (φ ψ : π.V), H (c • φ) ψ = c * H φ ψ
  conj_symm : ∀ φ ψ : π.V, H ψ φ = starRingEnd ℂ (H φ ψ)
  vanish_left : ∀ φ ψ : π.V, φ.1 ∈ π.W → H φ ψ = 0
  pos_def : ∀ φ : π.V, φ.1 ∉ π.W → 0 < (H φ φ).re
  inv_finite : ∀ (h : GL (Fin n) FiniteAdeles) (φ ψ : π.V),
    H (Selberg.Induction.vFinite π h φ) (Selberg.Induction.vFinite π h ψ) = H φ ψ
  inv_real : ∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ ψ : π.V),
    H (Selberg.Induction.vReal π k hk φ) (Selberg.Induction.vReal π k hk ψ) = H φ ψ
  skew_lie : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (φ ψ : π.V),
    H (Selberg.Induction.vLie π X φ) ψ + H φ (Selberg.Induction.vLie π X ψ) = 0

def IsPadicTemperedAt (π : AdmissibleRepresentation n) (H : π.V → π.V → ℂ) (v : Place) : Prop :=
  ∀ φ₁ φ₂ : π.V,
    (∃ C : ℝ, 0 ≤ C ∧ ∀ g : Selberg.Induction.PadicModel.G (pr v) n,
      ‖H (Selberg.Induction.vFinite π (iota v g) φ₁) φ₂‖ ≤
        C * Selberg.Induction.PadicModel.XiPadic (pr v) n g) ∧
    ∃ F : Selberg.Induction.PadicModel.G (pr v) n ⧸ Selberg.Induction.PadicModel.Z (pr v) n → ℝ,
      (∀ g : Selberg.Induction.PadicModel.G (pr v) n,
        F (QuotientGroup.mk g) = ‖H (Selberg.Induction.vFinite π (iota v g) φ₁) φ₂‖) ∧
      ∀ [MeasurableSpace
          (Selberg.Induction.PadicModel.G (pr v) n ⧸ Selberg.Induction.PadicModel.Z (pr v) n)]
        [BorelSpace
          (Selberg.Induction.PadicModel.G (pr v) n ⧸ Selberg.Induction.PadicModel.Z (pr v) n)]
        (ν : Measure
          (Selberg.Induction.PadicModel.G (pr v) n ⧸ Selberg.Induction.PadicModel.Z (pr v) n)),
        [IsMulLeftInvariant ν] → [IsFiniteMeasureOnCompacts ν] →
        ∀ ε : ℝ, 0 < ε →
          MemLp F (ENNReal.ofReal (2 + ε)) ν

def IsArchTempered (π : AdmissibleRepresentation n) (H : π.V → π.V → ℂ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
    (ι : π.V →ₗ[ℂ] E) (ρ : GL (Fin n) ℝ → E ≃ₗᵢ[ℂ] E),
    (∀ φ ψ : π.V, @inner ℂ E _ (ι ψ) (ι φ) = H φ ψ) ∧
    (∀ x : E, ρ 1 x = x) ∧
    (∀ (g₁ g₂ : GL (Fin n) ℝ) (x : E), ρ (g₁ * g₂) x = ρ g₁ (ρ g₂ x)) ∧
    (∀ x : E, Continuous fun g : GL (Fin n) ℝ => ρ g x) ∧
    (∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ : π.V),
      ρ k (ι φ) = ι (Selberg.Induction.vReal π k hk φ)) ∧
    (∀ (X : Matrix (Fin n) (Fin n) ℝ) (φ : π.V),
      HasDerivAt (fun t : ℝ => ρ (expGL (t • X)) (ι φ))
        (ι (Selberg.Induction.vLie π X φ)) 0) ∧
    (∀ (h : GL (Fin n) FiniteAdeles) (g : GL (Fin n) ℝ) (φ ψ : π.V),
      @inner ℂ E _ (ι (Selberg.Induction.vFinite π h ψ))
        (ρ g (ι (Selberg.Induction.vFinite π h φ))) =
      @inner ℂ E _ (ι ψ) (ρ g (ι φ))) ∧
    (∀ φ₁ φ₂ : π.V,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ g : GL (Fin n) ℝ,
        ‖@inner ℂ E _ (ι φ₂) (ρ g (ι φ₁))‖ ≤ C * Selberg.Induction.ArchModel.XiR n g) ∧
      ∃ F : GL (Fin n) ℝ ⧸ Selberg.Induction.ArchModel.centerGL n → ℝ,
        (∀ g : GL (Fin n) ℝ,
          F (QuotientGroup.mk g) = ‖@inner ℂ E _ (ι φ₂) (ρ g (ι φ₁))‖) ∧
        ∀ (μ : Measure (GL (Fin n) ℝ ⧸ Selberg.Induction.ArchModel.centerGL n)),
          [IsHaarMeasure μ] →
          ∀ ε : ℝ, 0 < ε →
            MemLp F (ENNReal.ofReal (2 + ε)) μ)

def GenuineEverywhereTempered (π : AdmissibleRepresentation n) : Prop :=
  ∃ H : π.V → π.V → ℂ,
    IsUnitaryHermitian π H ∧
    (∀ v : Place, IsPadicTemperedAt π H v) ∧
    IsArchTempered π H

end Tempered
section Generic

def archWhitChar : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)

def IsUnipReal (u : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, u i i = 1) ∧ ∀ i j, j < i → u i j = 0

def psiReal (ε : ℂ) (u : Matrix (Fin n) (Fin n) ℝ) : ℂ :=
  Complex.exp (ε * ∑ i : Fin n, ∑ j : Fin n, if j.val = i.val + 1 then (u i j : ℂ) else 0)

def IsArchWhittakerFn (ε : ℂ) (f : GL (Fin n) ℝ → ℂ) : Prop :=
  ∀ u g : GL (Fin n) ℝ, IsUnipReal (u : Matrix (Fin n) (Fin n) ℝ) →
    f (u * g) = psiReal ε (u : Matrix (Fin n) (Fin n) ℝ) * f g

def IsPadicGenericAt (π : AdmissibleRepresentation n) (v : Place) : Prop :=
  ∃ Λ : π.V →ₗ[ℂ] ℂ,
    (∀ φ : π.V, φ.1 ∈ π.W → Λ φ = 0) ∧
    (∃ φ : π.V, φ.1 ∉ π.W ∧ Λ φ ≠ 0) ∧
    ∀ (u : GL (Fin n) ℚ_[pr v]), u ∈ JPSS.unipSub ℚ_[pr v] n →
      ∀ φ : π.V,
        Λ (Selberg.Induction.vFinite π (iota v u) φ) =
          stdCharValue (pr v) (superSum u.val) * Λ φ

def IsArchGeneric (π : AdmissibleRepresentation n) : Prop :=
  ∃ (Λ : π.V →ₗ[ℂ] ℂ) (W : π.V →ₗ[ℂ] (GL (Fin n) ℝ → ℂ)),
    (∀ φ : π.V, Λ φ = W φ 1) ∧
    (∀ φ : π.V, φ.1 ∈ π.W → W φ = 0) ∧
    (∃ φ : π.V, φ.1 ∉ π.W ∧ W φ 1 ≠ 0) ∧
    (∀ φ : π.V, Selberg.Automorphic.Arch.Smooth (W φ)) ∧
    (∀ φ : π.V, IsArchWhittakerFn archWhitChar (W φ)) ∧
    (∀ (k : GL (Fin n) ℝ) (hk : IsOrthogonal k) (φ : π.V) (g : GL (Fin n) ℝ),
      W (Selberg.Induction.vReal π k hk φ) g = W φ (g * k)) ∧
    (∀ (X : Matrix (Fin n) (Fin n) ℝ) (φ : π.V) (g : GL (Fin n) ℝ),
      W (Selberg.Induction.vLie π X φ) g = Selberg.Automorphic.Arch.R X (W φ) g) ∧
    (∀ (i j : Fin n), i < j → j.val = i.val + 1 → ∀ φ : π.V,
      Λ (Selberg.Induction.vLie π (Matrix.single i j (1 : ℝ)) φ) = archWhitChar * Λ φ) ∧
    (∀ (i j : Fin n), i < j → i.val + 1 < j.val → ∀ φ : π.V,
      Λ (Selberg.Induction.vLie π (Matrix.single i j (1 : ℝ)) φ) = 0)

def GenuineLocallyGeneric (π : AdmissibleRepresentation n) : Prop :=
  (∀ v : Place, IsPadicGenericAt π v) ∧ IsArchGeneric π

end Generic
section RegularAlgebraic

def GenuineRegularAlgebraic (π : AdmissibleRepresentation n) : Prop :=
  ∃ μ : Multiset ℂ,
    Multiset.card μ = n ∧
    μ.Nodup ∧
    (∀ w ∈ μ, ∃ m : ℤ, w = ((n : ℂ) - 1) / 2 + m) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ φ ∈ π.V,
      casimir k φ - Selberg.Induction.ArchModel.hcScalar n k μ • φ ∈ π.W

end RegularAlgebraic
end Selberg
