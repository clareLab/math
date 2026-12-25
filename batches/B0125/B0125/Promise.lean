module

public import B0125.Bounds

@[expose] public section

namespace B0125

open B0015.Search B0015.Statements B0125.Statements

theorem frozenWithinRadius_of {ρ : ℕ → ℕ} {oracle : CNF → ℕ → Bool}
    (ok : RadiusOnSmallNonBackbone ρ oracle) (n : ℕ) :
    FrozenWithinRadius oracle (size n (depth n)) n (ρ (querySize n)) := by
  rw [← querySize_eq]
  intro f shape scope sat frozen
  have exact3 : Exact3 (querySize n) f := by
    intro c hc
    refine ⟨(shape c hc).1, (shape c hc).2, fun l hl => ?_⟩
    have mem : l.1 ∈ vars f := mem_vars.mpr ⟨c, hc, l, hl, rfl⟩
    rw [show vars f = Finset.range (querySize n) from scope, Finset.mem_range] at mem
    exact mem
  obtain ⟨E, -, card, agree⟩ := frozen
  have few : NonBackboneAtMost (querySize n) (Nat.sqrt (querySize n / 2)) f :=
    ⟨E, card.trans (le_sqrt_half n), fun a a' ha ha' i hi hE =>
      agree a a' ha ha' i (Finset.mem_range.mpr hi) hE⟩
  obtain ⟨x, sol, close⟩ := ok (querySize n) f exact3 scope sat few
  refine ⟨ext x, sol, (le_of_eq ?_).trans close⟩
  have eq : ∀ i : Fin (querySize n), ext x i.val = x i := by
    intro i
    simp [ext]
  rw [← number_hamming (Equiv.refl (Fin (querySize n))), hammingDist]
  simp [restrict, eq]

theorem admissible_half : Admissible (fun N => N / 2) := by
  intro n
  have := (powTwoAbove_bounds n).1
  dsimp only
  omega

theorem radiusOnSmallNonBackbone_of_halfRadius {oracle : CNF → ℕ → Bool} (ok : HalfRadius oracle) :
    RadiusOnSmallNonBackbone (fun N => N / 2) oracle :=
  fun N G shape scope sat _ => ok N G shape scope sat

end B0125
