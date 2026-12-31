module

public import B0198.Moment.Local.LevelForm
public import B0198.RamifiedCharacters.Arithmetic.CyclotomicKummerLifting
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment Topology Filter

noncomputable def squareRootUnit {L : Type} [Field L] [IsAlgClosed L] (u : Lˣ) : Lˣ :=
  Units.mk0 (Classical.choose (IsAlgClosed.exists_pow_nat_eq (u : L) two_pos)) (by
    intro h
    have e := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (u : L) two_pos)
    rw [h, zero_pow two_ne_zero] at e
    exact u.ne_zero e.symm)

theorem squareRootUnit_sq {L : Type} [Field L] [IsAlgClosed L] (u : Lˣ) :
    squareRootUnit u ^ 2 = u :=
  Units.ext (by
    rw [Units.val_pow_eq_pow_val]
    exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (u : L) two_pos))

noncomputable def rootChain (L : Type) [Field L] [IsAlgClosed L] : ℕ → Lˣ
  | 0 => 1
  | 1 => -1
  | k + 2 => squareRootUnit (rootChain L (k + 1))

theorem rootChain_succ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (k : ℕ) :
    IsPrimitiveRoot (rootChain L (k + 1)) (2 ^ (k + 1)) := by
  induction k with
  | zero =>
    rw [← IsPrimitiveRoot.coe_units_iff]
    change IsPrimitiveRoot ((-1 : Lˣ) : L) 2
    rw [Units.val_neg, Units.val_one]
    exact IsPrimitiveRoot.neg_one 0 (by norm_num)
  | succ k ih =>
    have sq : rootChain L (k + 2) ^ 2 = rootChain L (k + 1) := squareRootUnit_sq _
    have hnot : ¬ rootChain L (k + 2) ^ 2 ^ (k + 1) = 1 := by
      rw [pow_succ, mul_comm, pow_mul, sq]
      exact ih.pow_ne_one_of_pos_of_lt (by positivity) (pow_lt_pow_right₀ one_lt_two
        (Nat.lt_succ_self k))
    have hfin : rootChain L (k + 2) ^ 2 ^ (k + 1 + 1) = 1 := by
      rw [pow_succ 2 (k + 1), mul_comm, pow_mul, sq]
      exact ih.pow_eq_one
    have o := orderOf_eq_prime_pow hnot hfin
    rw [← o]
    exact IsPrimitiveRoot.orderOf _

theorem rootSystem_spec (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (k : ℕ) :
    IsPrimitiveRoot (rootSystem L k) (2 ^ k) ∧ rootSystem L (k + 1) ^ 2 = rootSystem L k := by
  have ex : ∃ ζ : ℕ → Lˣ, ∀ k, IsPrimitiveRoot (ζ k) (2 ^ k) ∧ ζ (k + 1) ^ 2 = ζ k := by
    refine ⟨rootChain L, fun k => ⟨?_, ?_⟩⟩
    · cases k with
      | zero => exact IsPrimitiveRoot.one
      | succ k => exact rootChain_succ L k
    · cases k with
      | zero =>
        change (-1 : Lˣ) ^ 2 = 1
        rw [neg_one_sq]
      | succ k => exact squareRootUnit_sq _
  exact Classical.epsilon_spec ex k

variable {D : Datum} {T : Set (Space D.n)}

open scoped Classical in
theorem quadraticCharacter_locallyConstant (a : SquareClass D.F) :
    IsLocallyConstant fun g : Gal(D.L/D.F) => quadraticCharacter D.L a g := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  set z := squareRoot D.L a
  have hs : IsOpen (MulAction.stabilizer Gal(D.L/D.F) z : Set Gal(D.L/D.F)) :=
    stabilizer_isOpen_of_isIntegral z
  have o : IsOpen ((fun k => g⁻¹ * k) ⁻¹' (MulAction.stabilizer Gal(D.L/D.F) z :
      Set Gal(D.L/D.F))) := hs.preimage (continuous_const.mul continuous_id)
  have m : g ∈ (fun k => g⁻¹ * k) ⁻¹' (MulAction.stabilizer Gal(D.L/D.F) z :
      Set Gal(D.L/D.F)) := by
    change g⁻¹ * g ∈ MulAction.stabilizer Gal(D.L/D.F) z
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  filter_upwards [o.mem_nhds m] with k hk
  have e : (g⁻¹ * k) z = z := MulAction.mem_stabilizer_iff.mp hk
  have e' : k z = g z := by
    have := congrArg g e
    rwa [← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul] at this
  change (if k z = z then (1 : ℤˣ) else -1) = if g z = z then 1 else -1
  rw [e']

end B0198.Moment.Local
