module

public import B0027.Blocks
public import B0027.Uniform
public import B0027.Mixed
public import B0027.Statements.Main
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0027
open Finset B0023.Statements B0027.Statements

private theorem two_A (m : ℕ) (hm : 2 ≤ m) : ∀ i, 2 ≤ sizeA m i := fun _ => hm

private theorem two_B (m : ℕ) (hm : 2 ≤ m) : ∀ i, 2 ≤ sizeB m i := by
  rintro (a | b)
  · exact hm
  · exact le_rfl

theorem vcDim_A (m : ℕ) (hm : 2 ≤ m) : vcDimOf (evalA m) = m := by
  rw [vcDim_tuple _ (two_A m hm), Fintype.card_fin]

theorem vcDim_B (m : ℕ) (hm : 2 ≤ m) : vcDimOf (evalB m) = m := by
  rw [vcDim_tuple _ (two_B m hm), Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

theorem hollow_A (m : ℕ) (hm : 2 ≤ m) : HollowStarNumber (evalA m) m := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have top : univ.sup (sizeA m) = m := sup_const univ_nonempty m
  have := hollow_tuple _ (two_A m hm)
  rwa [top] at this

theorem hollow_B (m : ℕ) (hm : 2 ≤ m) : HollowStarNumber (evalB m) m := by
  have top : univ.sup (sizeB m) = m := by
    refine le_antisymm (Finset.sup_le ?_) ?_
    · rintro (a | b) -
      · exact le_rfl
      · exact hm
    · exact le_sup (f := sizeB m) (mem_univ (Sum.inl (0 : Fin 1)))
  have := hollow_tuple _ (two_B m hm)
  rwa [top] at this

theorem compression_A_large (m k : ℕ) :
    Nonempty (Compression Unit (fitsOf (evalA m)) k) → m * (m - 1) ≤ 2 * k :=
  large_A m k

theorem compression_B_small (m : ℕ) (pos : 0 < m) :
    Nonempty (StrongCompression Unit (fitsOf (evalB m)) m) :=
  small_B m pos

theorem twoFamilies : TwoFamilies := by
  intro c
  refine ⟨2 * c + 2, by omega, vcDim_A _ (by omega), vcDim_B _ (by omega),
    hollow_A _ (by omega), hollow_B _ (by omega), compression_B_small _ (by omega),
    fun k C => ?_⟩
  have le := compression_A_large _ k C
  have eq : (2 * c + 2) * (2 * c + 2 - 1) = 2 * (c * (2 * c + 2)) + (2 * c + 2) := by
    rw [show 2 * c + 2 - 1 = 2 * c + 1 by omega]
    ring
  omega

end B0027
