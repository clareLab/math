module

public import B0198.RamifiedCharacters.Algebra.TameCoboundary
import B0198.RamifiedCharacters.Algebra.AffineIsometries
import Mathlib.Tactic.Abel

public section

namespace B0198.RamifiedCharacters

variable {G M : Type} [Group G] [AddCommGroup M] [Module Binary M] [DistribMulAction G M]

omit [Module Binary M] in
theorem inertia_powers (τ : G) (ht : ∀ x : M, τ • x = x) (q : ℕ) (x : M) :
    τ ^ q • x = x := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ, mul_smul, ht, ih]

theorem crossed_inertia_powers (τ : G) (ht : ∀ x : M, τ • x = x)
    (c : G → M) (hc : ∀ g h, c (g * h) = c g + g • c h) (n : ℕ) :
    c (τ ^ (2 * n + 1)) = c τ ∧ c (τ ^ (2 * n + 2)) = 0 := by
  have even (m : ℕ) : c (τ ^ (2 * m)) = 0 := by
    induction m with
    | zero => simpa using (hc 1 1).symm
    | succ m ih =>
      rw [Nat.mul_succ, pow_add, hc, ih, sq, hc, ht, binary_sum, smul_zero, add_zero]
  exact ⟨by rw [pow_succ, hc, even, inertia_powers τ ht, zero_add], even (n + 1)⟩

theorem tame_cup : Statements.TameCup := by
  intro G M N _ _ _ _ _ _ _ φ τ n rel ht hu B inv c d hc hd w
  have fix : φ • d τ = d τ := by
    have e := congrArg d rel
    rw [hd, hd, (crossed_inertia_powers τ hu d hd n).1, inertia_powers τ hu,
      add_comm (d τ)] at e
    exact add_left_cancel e
  constructor
  · intro g h k
    unfold w pairedCup
    rw [hc, hd, smul_add, map_add, AddMonoidHom.add_apply, map_add, mul_smul, inv]
    abel
  intro b
  rw [tame_coboundary φ τ _ rel]
  have sum (m : ℕ) :
      ∑ i ∈ Finset.range (2 * m), w (τ ^ (i + 1)) τ = m • B (c τ) (d τ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, succ_nsmul]
      have h := crossed_inertia_powers τ ht c hc m
      unfold w pairedCup
      rw [h.1, h.2, inertia_powers τ hu, map_zero, AddMonoidHom.zero_apply, add_zero]
  have even (a : Binary) : (2 * n) • a = 0 := by
    rw [mul_smul, two_smul]
    exact (by decide : ∀ x : Binary, x + x = 0) _
  unfold tameError
  rw [sum, even, sub_zero]
  unfold w pairedCup
  rw [fix, (crossed_inertia_powers τ ht c hc n).1, inertia_powers τ hu]
  exact (by decide : ∀ x y z : Binary, x - y - z = x + y + z) _ _ _

end B0198.RamifiedCharacters
