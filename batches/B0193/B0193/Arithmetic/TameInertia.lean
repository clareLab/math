module

public import B0193.Arithmetic.GradedInertia
public import B0193.Arithmetic.GradedRigidity
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius

public section

open NumberField

namespace B0193

theorem tame_inertia : Statements.TameInertia := by
  intro p hp K L _ _ _ _ _ _ _ hc hG P _ hP σ hs
  let G := L ≃ₐ[K] L
  let : Finite G := IsGaloisGroup.finite G K L
  let h := IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 L) K L
  let : SMulCommClass G (𝓞 K) (𝓞 L) := h.commutes
  let : Algebra.IsInvariant (𝓞 K) (𝓞 L) G := h.isInvariant
  have hn := Ideal.IsMaximal.ne_bot_of_isIntegral_int P
  have : Finite (𝓞 L ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hn
  obtain ⟨τ, ht⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) G P
  let q := Nat.card (𝓞 K ⧸ P.under (𝓞 K))
  have he := graded_inertia (𝓞 L) G P hn σ τ q ht.card_pos hs
    (IsArithFrobAt.mem_stabilizer ht) (isMulCommutative_iff.mp hc σ τ) ht
  obtain ⟨n, hσ⟩ := hG (σ ^ (q - 1))
  have hu : ((p ^ n : ℕ) : 𝓞 L) ∉ P := by
    rw [Nat.cast_pow]
    exact fun hm => hP (Ideal.IsPrime.mem_of_pow_mem inferInstance n hm)
  apply h.faithful.eq_of_smul_eq_smul
  intro x
  rw [one_smul]
  exact graded_rigidity (𝓞 L) G P hn (σ ^ (q - 1)) (p ^ n)
    (pow_pos hp.out.pos _) hσ hu he x

end B0193
