module

public import B0076.Kraus.Separable

@[expose] public section

namespace B0076

open Matrix Statements

theorem hasDecomposition_of_nonempty {A B A' B' : Type} {S : Map (A × B) (A' × B') → Prop}
    {G : Map (A × B) (A' × B')} {x : ℝ} (hx : 0 ≤ x)
    (h : Nonempty A' → Nonempty B' → HasDecomposition S G x) : HasDecomposition S G x := by
  rcases isEmpty_or_nonempty A' with hA' | hA'
  · exact (hasDecomposition_zero hx).congr fun _ => by
      ext p
      exact isEmptyElim p.1
  rcases isEmpty_or_nonempty B' with hB' | hB'
  · exact (hasDecomposition_zero hx).congr fun _ => by
      ext p
      exact isEmptyElim p.2
  exact h hA' hB'

theorem cost_isSignedLO_le {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype A'] [Fintype B'] (N : Map (A × B) (A' × B')) {k : ℝ} (hk : 0 < k)
    (h : ∀ G : Map (A × B) (A' × B'), IsSEPStar G → Nonempty A' → Nonempty B' → ∀ η : ℝ,
      0 < η → HasDecomposition IsSignedLO G (k + η)) :
    cost IsSignedLO N ≤ ENNReal.ofReal k * cost IsSEPStar N :=
  cost_le_mul_cost hk fun G hG η hη =>
    hasDecomposition_of_nonempty (add_pos hk hη).le fun hA hB => h G hG hA hB η hη

theorem product_cost_elementary : Statements.ProductCostElementary := by
  intro A B A' B' _ _ _ _ _ _ _ _ N
  have hk : (0 : ℝ) < Fintype.card A * Fintype.card B :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have h := cost_isSignedLO_le N hk fun G hG _ _ η hη => by
    classical
    exact hasDecomposition_of_isSEPStar hG hη
  rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast] at h

end B0076
