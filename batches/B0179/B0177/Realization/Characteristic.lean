module

public import B0177.Realization.Field
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.MixedCharZero
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public noncomputable section

namespace B0177

open RelationHom RankedAlgebra

universe u

variable {R : Type u} [Ring R]

theorem algebraRat_of_isUnit_prime
    (h : ∀ p : ℕ, p.Prime → IsUnit (p : R)) : Nonempty (Algebra ℚ R) := by
  let C := Subring.center R
  have hc : ∀ p : ℕ, p.Prime → IsUnit (p : C) := by
    intro p hp
    obtain ⟨v, hv⟩ := h p hp
    have hi : (↑v⁻¹ : R) ∈ C := by
      apply Subring.mem_center_iff.mpr
      intro g
      apply v.isUnit.mul_right_cancel
      rw [mul_assoc, Units.inv_mul, mul_one, mul_assoc,
        show g * (v : R) = ↑v * g by rw [hv, Nat.cast_comm], ← mul_assoc, Units.inv_mul, one_mul]
    exact ⟨⟨p, ⟨_, hi⟩, Subtype.ext (show (p : R) * ↑v⁻¹ = 1 by rw [← hv, Units.mul_inv]),
      Subtype.ext (show (↑v⁻¹ : R) * p = 1 by rw [← hv, Units.inv_mul])⟩, rfl⟩
  have hu : ∀ n : ℕ, n ≠ 0 → IsUnit (n : C) := by
    intro n
    induction n using Nat.recOnMul with
    | zero => exact fun hn => (hn rfl).elim
    | one => exact fun _ => by rw [Nat.cast_one]; exact isUnit_one
    | prime p hp => exact fun _ => hc p hp
    | mul a b ha hb =>
      intro hn
      rw [Nat.cast_mul]
      exact (ha (left_ne_zero_of_mul hn)).mul (hb (right_ne_zero_of_mul hn))
  have hQ : Nonempty (Algebra ℚ C) := by
    apply (EqualCharZero.nonempty_algebraRat_iff C).2
    intro I hI
    obtain ⟨n, hn⟩ := CharP.exists (C ⧸ I)
    by_cases hz : n = 0
    · subst n
      exact CharP.charP_to_charZero _
    · have h0 := CharP.cast_eq_zero (C ⧸ I) n
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem] at h0
      exact (hI (I.eq_top_of_isUnit_mem h0 (hu n hz))).elim
  let := hQ.some
  exact ⟨RingHom.toAlgebra' (C.subtype.comp (algebraMap ℚ C))
    fun q x => (Subring.mem_center_iff.mp (algebraMap ℚ C q).property x).symm⟩

namespace SylvesterRank

variable (r : SylvesterRank R)

theorem isRegular_of_algebra (K : Type) [Field K] [Algebra K R] : r.IsRegular := by
  obtain ⟨U, _, _, s, f, hU, _, hf⟩ := algebraRankRegular K R r
  exact ⟨U, inferInstance, s, f.toRingHom, hU, hf⟩

theorem IsRegular.of_inducedBy {S : Type u} [Ring S] {s : SylvesterRank S}
    {f : R →+* S} (hs : s.IsRegular) (hf : r.InducedBy f s) : r.IsRegular := by
  obtain ⟨U, _, t, g, hU, hg⟩ := hs
  exact ⟨U, inferInstance, t, g.comp f, hU, inducedBy_comp hf hg⟩

theorem isRegular_of_prime_zero {p : ℕ} (hp : p.Prime) (h : r.rankOf (p : R) = 0) :
    r.IsRegular := by
  have h0 : (p : NullQuotient r) = 0 := by
    rw [← map_natCast (nullCon r).mk', ← map_zero (nullCon r).mk']
    apply Quotient.sound
    change r.rankOf ((p : R) - 0) = 0
    rwa [sub_zero]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := CharP.exists (NullQuotient r)
  let := ZMod.algebra' (NullQuotient r) m ((CharP.cast_eq_zero_iff _ m p).1 h0)
  exact IsRegular.of_inducedBy r ((nullRank r).isRegular_of_algebra (ZMod p))
    (nullRank_inducedBy r)

theorem isRegular_of_prime_one (h : ∀ p : ℕ, p.Prime → r.rankOf (p : R) = 1) :
    r.IsRegular := by
  have hu : ∀ p : ℕ, p.Prime → IsUnit (p : EndRing r) := by
    intro p hp
    have he := (h p hp).trans r.rankOf_one.symm
    obtain ⟨w, hw, hw'⟩ := exists_inverse r (one_mul (1 : R)) (mul_one _) (one_mul _) he he
    rw [map_natCast, map_one] at hw hw'
    exact ⟨⟨_, w, hw', hw⟩, rfl⟩
  let := (algebraRat_of_isUnit_prime hu).some
  exact IsRegular.of_inducedBy r ((endRank r).isRegular_of_algebra ℚ) (endRank_inducedBy r)

theorem IsRegular.rankOf_natCast_sq {s : SylvesterRank R} (h : s.IsRegular) (c : ℕ) :
    s.rankOf ((c : R) ^ 2) = s.rankOf (c : R) := by
  obtain ⟨U, _, t, f, hU, hf⟩ := h
  have he (x : R) : t.rankOf (f x) = s.rankOf x :=
    hf (Matrix.of fun _ _ => x : RM R 1 1)
  rw [← he, ← he (c : R), map_pow, map_natCast, pow_two]
  obtain ⟨b, hb⟩ := hU c
  rw [Nat.cast_comm c b, mul_assoc] at hb
  refine le_antisymm (t.rankOf_mul_le _ _) ?_
  have h' := t.rankOf_mul_le_right b ((c : U) * c)
  rwa [hb] at h'

theorem IsRegular.faithful {s : SylvesterRank R} (h : s.IsRegular) :
    ∃ (U : Type u) (_ : Ring U) (t : SylvesterRank U) (f : R →+* U),
      IsVonNeumannRegular U ∧ t.IsFaithful ∧ s.InducedBy f t := by
  obtain ⟨U, _, t, f, hU, hf⟩ := h
  refine ⟨NullQuotient t, inferInstance, nullRank t, (nullCon t).mk'.comp f, ?_,
    nullRank_isFaithful t, inducedBy_comp hf (nullRank_inducedBy t)⟩
  intro x
  obtain ⟨b, hb⟩ := hU (nullLift t x)
  refine ⟨(nullCon t).mk' b, ?_⟩
  simpa only [map_mul, mk_nullLift] using congrArg (nullCon t).mk' hb

end SylvesterRank

end B0177
