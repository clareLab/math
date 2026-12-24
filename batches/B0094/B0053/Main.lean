module

public import B0053.Encoding.Size
public import B0053.Graph.Exists
public import B0053.LowerBound
public import B0053.Soundness
public import B0053.UpperBound

@[expose] public section

namespace B0053

open Statements

theorem extend_nil {n : ℕ} (F : CNF n) : extend F ([] : CNF (n + 0)) = F := by
  have e : ∀ c : Clause n, embedClause 0 c = c := fun c => by
    unfold embedClause
    exact (List.map_congr_left (g := id) fun l _ => rfl).trans (List.map_id c)
  unfold extend
  rw [List.append_nil]
  exact (List.map_congr_left (g := id) fun c _ => e c).trans (List.map_id F)

theorem boundedDefinitions_nil (n b : ℕ) : BoundedDefinitions n 0 b ([] : CNF (n + 0)) :=
  ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun _ _ hc => by simp at hc⟩

theorem width_three_round_hierarchy : WidthThreeRoundHierarchy := by
  intro k t N hk ht hN
  obtain ⟨G, hG⟩ := exists_robust (N := N) (by omega)
  have hlow : ∀ (m : ℕ) (Γ : CNF (numVars t G + m)),
      BoundedDefinitions (numVars t G) m (N / (1200 * k)) Γ →
        ¬ Vanishes (rounds (extend (formula t G) Γ) k (t - 1)) ∧
          ¬ Vanishes ((operator k)^[t - 1] (partialSolutions (extend (formula t G) Γ) k)) := by
    intro m Γ hΓ
    have h := lower_bound (by omega) hN hG ht Γ hΓ
    exact ⟨h, fun hv => h fun U s hs => hv U s (rounds_sub_operator_iterate _ k _ U s hs)⟩
  have hup : ∀ (m : ℕ) (Γ : CNF (numVars t G + m)),
      Vanishes (rounds (extend (formula t G) Γ) k t) ∧
        Vanishes ((operator k)^[t] (partialSolutions (extend (formula t G) Γ) k)) :=
    fun m Γ => ⟨rounds_vanish_extend (by omega) ht Γ, operator_vanishes_extend (by omega) ht Γ⟩
  have hlow0 := hlow 0 [] (boundedDefinitions_nil _ _)
  have hup0 := hup 0 []
  rw [extend_nil] at hlow0 hup0
  exact ⟨numVars t G, formula t G, unsatisfiable_of_vanishes hup0.1, width_le_three t G,
    occurrences_le_five t G, (numVars_bounds t G ht).1, (numVars_bounds t G ht).2,
    (length_formula_bounds t G ht).1, (length_formula_bounds t G ht).2, hlow0.1, hup0.1,
    hlow0.2, hup0.2, hlow, hup⟩

end B0053
