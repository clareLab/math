module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import SelbergDefinitions.Interpolation.Operators

@[expose] public section

noncomputable section
open Finset Real MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Interpolation

def lam (i : ℕ) : ℝ := if i < 7 then mainLevels.u i + 7 / 100 else 1

structure ErrHyp (D : Data) (ε C1 C2 C3 : ℝ) : Prop where
  w_norm : ‖D.w‖ = 1
  short : ∀ l s h : ℕ, 2 ^ l ≤ s → s + h ≤ 2 * 2 ^ l →
    ‖∑ n ∈ Ico s (s + h), D.A n‖ ≤ C3 * (((2 : ℝ) ^ l) ^ ε * √(h : ℝ))
  ks1 : ∀ I : Idx, D.Retained I → ∀ (μ : ℕ) (y x : ℝ), 0 < y → x ∈ Set.Icc (D.X I) (D.X I + D.H I) →
    ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), D.A m *
        secK (fun v => ((recKernel D.d D.L D.e v : ℝ) : ℂ)) (D.X I) (D.H I) y x m‖ ≤
      C1 * ((2 : ℝ) ^ μ * D.X I) ^ ε * √((2 : ℝ) ^ μ) *
        ((2 : ℝ) ^ μ * D.X I * y) ^ (-constructionVarpi) * (D.H I / D.X I) ^ (199 / 100 : ℝ)
  ksTaylor : ∀ I : Idx, D.Retained I → ∀ (μ : ℕ) (y x : ℝ), 0 < y → x ∈ Set.Icc (D.X I) (D.X I + D.H I) →
    ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), D.A m *
        taylorK (fun v => ((recKernel D.d D.L D.e v : ℝ) : ℂ)) (D.X I) y x m‖ ≤
      C1 * ((2 : ℝ) ^ μ * D.X I) ^ ε * √((2 : ℝ) ^ μ) *
        ((2 : ℝ) ^ μ * D.X I * y) ^ (-constructionVarpi) * (D.H I / D.X I) ^ (199 / 100 : ℝ)
  ks2 : ∀ (μ : ℕ) (y : ℝ), 0 < y →
    ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), D.A m *
        delK (fun v => ((recKernel D.d D.L D.e v : ℝ) : ℂ)) (blockB (2 ^ μ)) y m‖ ≤
      C2 * ((2 : ℝ) ^ μ) ^ (1 / 2 + ε) * ((2 : ℝ) ^ μ * y) ^ (-constructionVarpi) *
        (blockB (2 ^ μ) / 2 ^ μ) ^ (199 / 100 : ℝ)

end Selberg.Interpolation
