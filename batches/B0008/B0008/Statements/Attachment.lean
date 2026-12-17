import B0008.Statements.Basic

namespace B0008.Statements

open OAI.LinearAlgebra.SpectralBooks

open scoped Classical in
/-- R0025 Attachment principle for spectral placement prices: for a finite spectral space X, a
  point u, a set C not containing u, a subset Y0 of C and lam >= 0, X embeds with all prices
  kept into a finite spectral space containing a copy of C glued at u that keeps every price
  of placements into C with u, with joint diagonal delta(X) + delta(C with u)/(lam+1), and for
  each y in Y0 a point at distance lam/(lam+1)·d(u,y) from u and d(u,y)/(lam+1) from both y
  and its copy -/
def Attachment : Prop :=
  ∀ (K : Type) [Field K] (X : Type) [MetricSpace X] [Fintype X]
    (P : SpectralPlacementPrices K X) (u : X) (C Y₀ : Finset X) (lam : ℝ),
    u ∉ C → Y₀ ⊆ C → 0 ≤ lam →
    ∃ (X' : Type) (_ : MetricSpace X') (_ : Finite X') (P' : SpectralPlacementPrices K X')
      (e : PriceEmbedding P P') (j w : X → X'),
      j u = e.map u ∧
      (∀ (I : Type) [Fintype I] (T : SiteTensor.Raw.{0} I K) (p : I → X),
        (∀ i, p i = u ∨ p i ∈ C) → P'.price T (j ∘ p) = P.price T p) ∧
      P'.diagonal (Finset.univ.image e.map ∪ C.image j) =
        P.diagonal Finset.univ + P.diagonal (insert u C) / (lam + 1) ∧
      ∀ y ∈ Y₀, dist (w y) (e.map u) = lam / (lam + 1) * dist u y ∧
        dist (w y) (e.map y) = dist u y / (lam + 1) ∧
        dist (w y) (j y) = dist u y / (lam + 1)

end B0008.Statements
