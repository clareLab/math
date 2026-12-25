module

public import B0015.Interface.Formula

@[expose] public section

namespace B0015.Search

open B0015.Statements

theorem halfRadiusAt_of_halfRadius {guess : CNF → ℕ → Bool} (ok : HalfRadius guess) :
    HalfRadiusAt guess := by
  intro N f shape scope sat
  have exact3 : Exact3 N f := by
    intro c hc
    refine ⟨(shape c hc).1, (shape c hc).2, fun l hl => ?_⟩
    have mem : l.1 ∈ vars f := mem_vars.mpr ⟨c, hc, l, hl, rfl⟩
    rw [show vars f = Finset.range N from scope, Finset.mem_range] at mem
    exact mem
  obtain ⟨x, sol, close⟩ := ok N f exact3 scope sat
  refine ⟨ext x, sol, (le_of_eq ?_).trans close⟩
  have eq : ∀ i : Fin N, ext x i.val = x i := by
    intro i
    simp [ext]
  rw [← number_hamming (Equiv.refl (Fin N)), hammingDist]
  simp [restrict, eq]

theorem recover_sat {n : ℕ} {G : CNF} {guess : CNF → ℕ → Bool} (h : Exact3 n G)
    (ok : HalfRadius guess) :
    (recover (depth (varCount G)) (formula G) guess).isSome = true ↔ Sat G :=
  (recover_iff_halfRadiusAt (formula_exact h) (halfRadiusAt_of_halfRadius ok)).trans
    (formula_sat_iff G).symm

theorem recover_holds {d : ℕ} {G : CNF} {guess : CNF → Assignment} {x : Vec (varCount G)}
    (result : recover d (formula G) guess = some x) : holds (wordBit (List.ofFn x)) G = true :=
  (formula_wordBit G x).trans (sound result)

end B0015.Search
