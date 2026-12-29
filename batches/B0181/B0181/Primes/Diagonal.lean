module

public import B0181.Primes.Multipliers
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

open B0178

namespace B0181

open Subgroup

variable {G : Type} [Group G]

def diagonalRows (a b : G) (j i : Fin 2) : G :=
  if j = i then if i = 0 then a else b else 1

def diagonalHom (a b : G) : zpowers a × zpowers b →* (Fin 2 → G) where
  toFun z i := if i = 0 then z.1.val else z.2.val
  map_one' := by ext i; fin_cases i <;> simp
  map_mul' := by intro x y; ext i; fin_cases i <;> simp

theorem diagonalHom_injective (a b : G) : Function.Injective (diagonalHom a b) := by
  intro x y h
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact congrFun h 0
  · exact congrFun h 1

theorem diagonalHom_range (a b : G) :
    (diagonalHom a b).range = closure (Set.range (diagonalRows a b)) := by
  let f := diagonalHom a b
  let u : zpowers a × zpowers b := (⟨a, mem_zpowers a⟩, 1)
  let v : zpowers a × zpowers b := (1, ⟨b, mem_zpowers b⟩)
  have hu : f u = diagonalRows a b 0 := by
    funext i
    fin_cases i <;> simp [f, u, diagonalHom, diagonalRows]
  have hv : f v = diagonalRows a b 1 := by
    funext i
    fin_cases i <;> simp [f, v, diagonalHom, diagonalRows]
  apply le_antisymm
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp x.property
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp y.property
    have he : (x, y) = u ^ n * v ^ m := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · simp [u, v, hn]
      · simp [u, v, hm]
    change f (x, y) ∈ _
    rw [he, map_mul, map_zpow, map_zpow, hu, hv]
    exact mul_mem (zpow_mem (subset_closure (Set.mem_range_self _)) _)
      (zpow_mem (subset_closure (Set.mem_range_self _)) _)
  · rw [closure_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact ⟨u, hu⟩
    · exact ⟨v, hv⟩

theorem isCyclic_diagonalRows_iff (a b : G) :
    IsCyclic (closure (Set.range (diagonalRows a b))) ↔ (orderOf a).Coprime (orderOf b) := by
  rw [← diagonalHom_range, ← (MonoidHom.ofInjective (diagonalHom_injective a b)).isCyclic,
    Group.isCyclic_prod_iff, Nat.card_zpowers, Nat.card_zpowers]
  exact ⟨fun h => h.2.2, fun h => ⟨inferInstance, inferInstance, h⟩⟩

end B0181
