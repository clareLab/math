module

public import B0079.Rank.Partition
public import B0079.Circulation.Grouped

@[expose] public section

namespace B0079

open B0073 Module

theorem girth_rank_inequality {V A : Type} [Fintype V] [DecidableEq V] [Fintype A]
    {ends : A → V × V} {g : ℕ}
    (hcyc : ∀ (m : ℕ) (c : Fin (m + 1) → A) (v : Fin (m + 1) → V), IsCycle ends c v → g ≤ m + 1)
    {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] [AddCommGroup Y]
    [Module ℂ Y] [FiniteDimensional ℂ Y] (M : A → X →ₗ[ℂ] Y) (hM : IsCirculation ends M) :
    (g - 1) * ncRank M ≤ ∑ a, finrank ℂ (LinearMap.range (M a)) := by
  classical
  rcases Nat.lt_or_ge g 2 with hg | hg
  · rw [show g - 1 = 0 by omega, zero_mul]
    exact Nat.zero_le _
  have hd : (1 : ℝ) < g := by exact_mod_cast hg
  have h := grouped_inequality (Left := Unit) (Gr := A) hd (hasPotentialProperty_of_girth hg hcyc)
    (fun _ => M) (fun _ => hM) (fun _ σ => σ) (fun _ => Function.injective_id)
    (fun u u' _ _ _ _ hu => absurd (Subsingleton.elim u u') hu)
  have h1 : ncRank M ≤ ncRank (fun p : Unit × A => M p.2) :=
    ncRank_le_of_members _ _ fun a => ⟨((), a), Or.inl rfl⟩
  have h2 : ∀ w, ncRank (fun p : {p : Unit × A // p.2 = w} => M p.1.2) ≤
      finrank ℂ (LinearMap.range (M w)) := fun w =>
    (ncRank_le_of_members (fun _ : Unit => M w) _ fun p => ⟨(), Or.inl (by rw [p.2])⟩).trans
      ((ncRank_le_sum_finrank_range _).trans (by simp))
  have h3 : ((g - 1 : ℕ) : ℝ) * ncRank M ≤ ∑ a, (finrank ℂ (LinearMap.range (M a)) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h1) (by linarith)).trans
      (h.trans (Finset.sum_le_sum fun w _ => Nat.cast_le.mpr (h2 w)))
  exact_mod_cast h3

end B0079
