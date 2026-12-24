module

public import B0086.Statements.Main

@[expose] public section

namespace B0086

universe u v w

namespace DecisionTree

variable {σ : Type u} {K : Type v} {O : Type w} [CommSemiring K]

theorem output_node_of_eq {P : MvPolynomial σ K} {t₀ t₁ : DecisionTree σ K O} {x : σ → K}
    (h : MvPolynomial.eval x P = 0) : (node P t₀ t₁).output x = t₀.output x := by
  rw [output, ite_eq_left h]

theorem output_node_of_ne {P : MvPolynomial σ K} {t₀ t₁ : DecisionTree σ K O} {x : σ → K}
    (h : MvPolynomial.eval x P ≠ 0) : (node P t₀ t₁).output x = t₁.output x := by
  rw [output, ite_eq_right h]

theorem cost_node_of_eq {P : MvPolynomial σ K} {t₀ t₁ : DecisionTree σ K O} {x : σ → K}
    (h : MvPolynomial.eval x P = 0) : (node P t₀ t₁).cost x = t₀.cost x := by
  rw [cost, ite_eq_left h]

theorem cost_node_of_ne {P : MvPolynomial σ K} {t₀ t₁ : DecisionTree σ K O} {x : σ → K}
    (h : MvPolynomial.eval x P ≠ 0) :
    (node P t₀ t₁).cost x = P.totalDegree + t₁.cost x := by
  rw [cost, ite_eq_right h]

end DecisionTree

theorem card_univ_fun {K : Type v} [Fintype K] {d : ℕ} :
    (Finset.univ : Finset (Fin d → K)).card = Fintype.card K ^ d := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

end B0086
