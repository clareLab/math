module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory

noncomputable def distortion {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ x, ⨅ b : B, ‖x - (b : EuclideanSpace ℝ (Fin d))‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d))

noncomputable def crossRadius (n d : ℕ) (h : n ≤ d) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), ⨆ i : Fin n, |x (Fin.castLE h i)|
    ∂stdGaussian (EuclideanSpace ℝ (Fin d))

def crossPolytope (n d : ℕ) (h : n ≤ d) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ i : Fin n, x = EuclideanSpace.single (Fin.castLE h i) r ∨
    x = EuclideanSpace.single (Fin.castLE h i) (-r)}

namespace Statements

/-- R0151 Cross-polytopes in higher dimensions are strict one-site local minima of Gaussian
  quantisation distortion that a two-site move improves: for every n ≥ 2 there are c, C, s₀ > 0 such
  that for every d ≥ n + 1, with D the quantisation distortion of the standard Gaussian on ℝ^d,
  (e_i) the standard basis, m = E max_{i ≤ n} |G_i| for G standard Gaussian, A = {±m e_i : i ≤ n}
  and every 0 < s < s₀, the minimum of D((A ∖ {m e_1}) ∪ {y}) over |y − m e_1| = s is attained at
  some y₀ with c·s^(n+1) ≤ D((A ∖ {m e_1}) ∪ {y₀}) − D(A) ≤ C·s^(n+1), and c·s² ≤ D(A) −
  D((A ∖ {m e_1, m e_2}) ∪ {m e_1 + s e_(n+1), m e_2 − s e_(n+1)}) -/
def CrossPolytopeLocalMinimum : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n), ∃ c C s₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < s₀ ∧
    ∀ (d : ℕ) (hd : n + 1 ≤ d),
      let m := crossRadius n d (by omega)
      let A := crossPolytope n d (by omega) m
      let p₁ := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) m
      let p₂ := EuclideanSpace.single (⟨1, by omega⟩ : Fin d) m
      let e := EuclideanSpace.single (⟨n, by omega⟩ : Fin d) (1 : ℝ)
      ∀ s : ℝ, 0 < s → s < s₀ →
        (∃ y₀ ∈ Metric.sphere p₁ s,
          IsMinOn (fun y ↦ distortion ((A \ {p₁}) ∪ {y})) (Metric.sphere p₁ s) y₀ ∧
          c * s ^ (n + 1) ≤ distortion ((A \ {p₁}) ∪ {y₀}) - distortion A ∧
          distortion ((A \ {p₁}) ∪ {y₀}) - distortion A ≤ C * s ^ (n + 1)) ∧
        c * s ^ 2 ≤ distortion A - distortion ((A \ {p₁, p₂}) ∪ {p₁ + s • e, p₂ - s • e})

end Statements

end B0071
