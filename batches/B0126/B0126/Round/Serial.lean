module

public import B0126.Statements.Main
public import B0126.Code.Load

@[expose] public section

namespace B0126

open B0073 B0073.Network
open scoped ENNReal

namespace Network

variable {N : B0073.Network} {F : Type*} [Field F]

theorem mem_of_range_eq_append_cons {T a τ : ℕ} {a₁ a₂ : List ℕ}
    (h : List.range T = a₁ ++ a :: a₂) (hτ : τ < a) : τ ∈ a₁ := by
  have ha : a ∈ List.range T := by
    rw [h]
    exact List.mem_append_right _ List.mem_cons_self
  have hτT : τ ∈ List.range T := List.mem_range.mpr (hτ.trans (List.mem_range.mp ha))
  have hpw := List.pairwise_lt_range (n := T)
  rw [h, List.pairwise_append] at hpw
  rw [h] at hτT
  rcases List.mem_append.mp hτT with h1 | h1
  · exact h1
  · rcases List.mem_cons.mp h1 with h2 | h2
    · exact absurd h2 hτ.ne
    · exact absurd ((List.pairwise_cons.mp hpw.2.1).1 τ h2) (lt_asymm hτ)

theorem achievesRate_of_roundAchievesRate {k T : ℕ} (h : Network.RoundAchievesRate N F k T) :
    N.AchievesRate F k T := by
  obtain ⟨R, hcap, hcaus, hdec⟩ := h
  refine ⟨(List.range T).flatMap R, ⟨fun l₁ t l₂ hC => ?_, hdec⟩, fun e => ?_⟩
  · obtain ⟨a₁, a, a₂, u₁, u₂, hr, hg, rfl⟩ :=
      exists_of_flatMap_eq_append_cons R (List.range T) l₁ l₂ t hC
    have haT : a < T := by
      have : a ∈ List.range T := by
        rw [hr]
        exact List.mem_append_right _ List.mem_cons_self
      exact List.mem_range.mp this
    have ht : t ∈ R a := by
      rw [hg]
      exact List.mem_append_right _ List.mem_cons_self
    refine N.knowledge_mono _ (fun x hx => ?_) _ (hcaus a haT t ht)
    obtain ⟨τ, hτ, hxτ⟩ := List.mem_flatMap.mp hx
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨τ, mem_of_range_eq_append_cons hr (List.mem_range.mp hτ), hxτ⟩)
  · rw [load_flatMap]
    calc ((List.range T).map fun τ => N.load (R τ) e).sum
        ≤ ((List.range T).map fun τ => N.load (R τ) e).length • N.cap e :=
          List.sum_le_length_nsmul _ _ fun x hx => by
            obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx
            exact hcap τ (List.mem_range.mp hτ) e
      _ = N.cap e * T := by
          rw [List.length_map, List.length_range, smul_eq_mul, mul_comm]

theorem roundCapacity_le_linearCodingCapacity :
    Network.roundCapacity N F ≤ N.linearCodingCapacity F := by
  unfold Network.roundCapacity linearCodingCapacity
  exact iSup₂_le fun k T => iSup₂_le fun hT h =>
    le_iSup₂_of_le k T (le_iSup₂_of_le hT (achievesRate_of_roundAchievesRate h) le_rfl)

end Network

end B0126
