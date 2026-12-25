-- Changed for B0111: ported to Lean v4.36.0 and Mathlib fc4f59e5.
module

public import Theorems.Riemann
public import Mathlib
public import SelbergOrthogonality.ShortPrimes.PsiPointwise
public import SelbergOrthogonality.ShortPrimes.Explicit
public import SelbergOrthogonality.ShortPrimes.Pointwise
public import SelbergOrthogonality.ShortPrimes.MeanValue
public import SelbergOrthogonality.ShortPrimes.Mertens

@[expose] public section

noncomputable section

open Finset Chebyshev

namespace Selberg.ShortPrimes

theorem errPsi_le : ∃ A : ℝ, ∀ y : ℝ, 0 ≤ y → |errPsi y| ≤ A * (√y * Real.log (y + 2) ^ 2 + 1) :=
  psi_bound_of_decomposition (decompData Theorems.riemannHypothesis (by norm_num) (by norm_num))

theorem delta_meanSquare_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    ∃ C : ℝ, ∀ X h : ℝ, 2 ≤ X → 1 ≤ h → h ≤ X →
      ∫ x in c₁ * X..c₂ * X, Delta (Set.Ioc x (x + h)) ^ 2 ≤ C * X * h * Real.log X ^ 2 :=
  meanSquare_of_decomp (fun _ _ hc hcd => decompData Theorems.riemannHypothesis hc hcd) hc₁ hc

theorem delta_tiling_le {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    ∃ C : ℝ, ∀ (X h a : ℝ) (K : ℕ), 2 ≤ X → 1 ≤ h → h ≤ X → c₁ * X ≤ a → a + K * h ≤ c₂ * X →
      ∀ J : ℕ → Set ℝ,
        (∀ k < K, (J k).OrdConnected ∧ J k ⊆ Set.Icc (a + k * h) (a + (k + 1) * h)) →
        ∑ k ∈ range K, Delta (J k) ^ 2 ≤ C * X * Real.log X ^ 4 :=
  tiling_of_meanSquare errPsi_le (fun _ _ h₁ h₂ => delta_meanSquare_le h₁ h₂) hc₁ hc

theorem theta_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → |θ t - t| ≤ B * (√t * Real.log (t + 2) ^ 2 + 1) :=
  theta_bound_of errPsi_le

end Selberg.ShortPrimes
