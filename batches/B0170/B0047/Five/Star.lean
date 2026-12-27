module

public import B0047.Cut.Closure

@[expose] public section

namespace B0047

section Star

variable {L : Type} [Fintype L] [DecidableEq L]

def starW (c : L → ℝ) : L ⊕ Unit → L ⊕ Unit → ℝ
  | .inl _, .inl _ => 0
  | .inl a, .inr _ => c a
  | .inr _, .inl a => c a
  | .inr _, .inr _ => 0

theorem cut_starW (c : L → ℝ) (S : Finset L) (J : Finset Unit) :
    cutWeight (starW c) (S.disjSum J) =
      (1 - ind J ()) * ∑ a ∈ S, c a + ind J () * ∑ a ∈ Sᶜ, c a := by
  have hl : ∀ a, ind (S.disjSum J) (Sum.inl a) = ind S a := fun a => by simp [ind]
  have hr : ∀ u, ind (S.disjSum J) (Sum.inr u) = ind J u := fun u => by simp [ind]
  rw [cutWeight_eq_ind]
  simp only [Fintype.sum_sum_type, starW, hl, hr, zero_mul, Finset.sum_const_zero, zero_add,
    add_zero, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  rw [← sum_ind_mul S, ← sum_mul_ind_compl S, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem ind_unit (J : Finset Unit) : ind J () = 0 ∨ ind J () = 1 := by
  unfold ind
  split_ifs <;> simp

theorem isMinCutTable_star (c : L → ℝ) (hc : ∀ a, 0 ≤ c a) :
    IsMinCutTable fun S : Finset L => min (∑ a ∈ S, c a) (∑ a ∈ Sᶜ, c a) := by
  have hs : ∀ u v, starW c u v = starW c v u := by
    intro u v
    rcases u with a | u <;> rcases v with b | v <;> rfl
  have hn : ∀ u v, 0 ≤ starW c u v := by
    intro u v
    rcases u with a | u <;> rcases v with b | v
    · exact le_rfl
    · exact hc a
    · exact hc b
    · exact le_rfl
  have h : minCut (starW c) = fun S : Finset L => min (∑ a ∈ S, c a) (∑ a ∈ Sᶜ, c a) := by
    funext S
    refine inf'_univ_eq_of _ _ (fun J => ?_) ?_
    · rw [cut_starW]
      rcases ind_unit J with h | h
      · rw [h]
        simp
      · rw [h]
        simp
    · by_cases hle : ∑ a ∈ S, c a ≤ ∑ a ∈ Sᶜ, c a
      · refine ⟨∅, ?_⟩
        rw [cut_starW, min_eq_left hle]
        simp [ind]
      · refine ⟨Finset.univ, ?_⟩
        rw [cut_starW, min_eq_right (le_of_lt (not_le.mp hle))]
        simp [ind]
  rw [← h]
  exact isMinCutTable_minCut _ hs hn

end Star

def starTable (w : Fin 6 → ℕ) (T : Finset (Fin 6)) : ℕ := min (∑ a ∈ T, w a) (∑ a ∈ Tᶜ, w a)

def starDecompSum (C : List (ℕ × (Fin 6 → ℕ))) (T : Finset (Fin 6)) : ℕ :=
  (C.map fun p => p.1 * starTable p.2 T).sum

theorem isMinCutTable_starDecompSum (C : List (ℕ × (Fin 6 → ℕ))) (D : ℝ) (hD : 0 ≤ D) :
    IsMinCutTable fun T => (starDecompSum C T : ℝ) / D := by
  induction C with
  | nil =>
    have h : (fun T : Finset (Fin 6) => ((starDecompSum [] T : ℕ) : ℝ) / D) = 0 := by
      funext T
      simp [starDecompSum]
    rw [h]
    exact isMinCutTable_zero
  | cons p C ih =>
    have h : (fun T => ((starDecompSum (p :: C) T : ℕ) : ℝ) / D) =
        ((p.1 : ℝ) / D) • (fun T => (starTable p.2 T : ℝ)) +
          fun T => (starDecompSum C T : ℝ) / D := by
      funext T
      simp only [starDecompSum, List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      push_cast
      ring
    have hs : IsMinCutTable fun T => (starTable p.2 T : ℝ) := by
      convert isMinCutTable_star (fun a => (p.2 a : ℝ)) (fun a => Nat.cast_nonneg _) using 2 with T
      simp [starTable]
    rw [h]
    exact (hs.smul (div_nonneg (Nat.cast_nonneg _) hD)).add ih

end B0047
