module

public import B0198.Arithmetic.HerbrandQuotient
public import Mathlib.LinearAlgebra.Dimension.RankNullity

public section

namespace B0198.Arithmetic

variable {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]

theorem normIndexRank (d n : G →+ G) (hn : n.range ≤ d.ker) (hd : d.range = n.ker)
    (hs : ∀ x, d x + n x = 2 • x) (m : ℕ)
    (hm : Module.finrank ℤ G + m = 2 * Module.finrank ℤ d.ker + 1) :
    0 < m ∧ homologyOrder d n = 2 ^ (m - 1) := by
  obtain ⟨hp, _, he⟩ := herbrandQuotientRank d n hn hd.le hs
  have ht : homologyOrder n d = 1 := by rw [homologyOrder, hd, AddSubgroup.relIndex_self]
  rw [ht, one_mul] at he
  have hr := (LinearMap.ker d.toIntLinearMap).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq d.toIntLinearMap.quotKerEquivRange] at hr
  change Module.finrank ℤ d.range + Module.finrank ℤ d.ker = _ at hr
  rw [hd] at hr
  have hk : Module.finrank ℤ n.ker ≤ Module.finrank ℤ d.ker := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    rw [← he]
    exact Nat.le_mul_of_pos_left _ hp
  refine ⟨by omega, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ Module.finrank ℤ n.ker by positivity)
  rw [he, ← pow_add, show m - 1 + Module.finrank ℤ n.ker = Module.finrank ℤ d.ker by omega]

end B0198.Arithmetic
