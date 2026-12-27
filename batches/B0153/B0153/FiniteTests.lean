module

public import B0153.Algebras
public import B0153.Pairs

@[expose] public section

namespace B0153

theorem kroneckerAgreeOnFiniteTests_of_testFamilies :
    B0078.Statements.KroneckerAgreeOnFiniteTests := by
  intro m t T
  obtain ⟨Q, hQP, -, h⟩ := kroneckerAgreeOnTestFamilies (Fin m) t T
    (Matrix.of fun _ _ => 1) (fun _ _ _ => by simp) (fun _ => Set.univ)
    (fun _ => infinite_and_lt_of_finite Set.infinite_univ)
  exact ⟨Q, fun i j hij => by rw [hQP i j hij]; simp, h⟩

theorem controlledWildAlgebras_of_testFamilies : B0078.Statements.ControlledWildAlgebras := by
  intro A _ _ _ E c C hE m t T
  obtain ⟨Q, X, Y, hQP, -, h⟩ := controlledWildAlgebrasTestFamilies A E C hE (Fin m) t T
    (Matrix.of fun _ _ => 1) (fun _ _ _ => by simp) (fun _ => Set.univ)
    (fun _ => infinite_and_lt_of_finite Set.infinite_univ)
  exact ⟨Q, X, Y, fun i j hij => by rw [hQP i j hij]; simp, h⟩

theorem shiftedPairsAgreeOnFiniteTests_of_testFamilies :
    B0078.Statements.ShiftedPairsAgreeOnFiniteTests := by
  intro m t T
  obtain ⟨c, ⟨n, rfl⟩, hin, hout, hpen, htests, hdeg⟩ := shiftedPairsAgreeOnTestFamilies (Fin m) t
    T (Set.range (Nat.cast : ℕ → ℂ)) (Set.infinite_range_of_injective Nat.cast_injective)
    (infinite_and_lt_of_finite (Set.infinite_range_of_injective Nat.cast_injective)).2
  exact ⟨n, hin, hout, hpen, fun l => ⟨(htests l).1.trans (htests l).2.1.symm,
    (htests l).2.2.1.trans (htests l).2.2.2.symm⟩, hdeg⟩

end B0153
