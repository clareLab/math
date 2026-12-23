module

public import B0064.Basic.SolutionList
public import B0064.Binary.Orbit
public import B0064.Binary.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace B0064

open B0040

structure Detects (P : FinPres) (w : Word P.n) (q : ℕ) {V : Type}
    (IsSol : ∀ {H : Type} [Group H], (V → H) → H → Prop) : Prop where
  trivial : P.word w = 1 → ∀ (H : Type) [Group H] (X : V → H) (j : H), IsSol X j → j = 1
  finite : ¬ NontrivialInFiniteQuotient (P.word w) →
    ∀ (H : Type) [Group H] [Finite H] (X : V → H) (j : H), IsSol X j → j = 1
  algebra : P.word w ≠ 1 → ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (_ : Nontrivial A)
    (X : V → Aˣ), IsSol X (scalarUnit A q)
  finiteAlgebra : NontrivialInFiniteQuotient (P.word w) → ∃ (A : Type) (_ : Ring A)
    (_ : Algebra ℂ A) (_ : Nontrivial A) (_ : FiniteDimensional ℂ A) (X : V → Aˣ),
    IsSol X (scalarUnit A q)

variable {P : FinPres} {w : Word P.n}

theorem toUnits_ωU (q : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Unitary.toUnits (ωU q H) = scalarUnit (H →L[ℂ] H) q :=
  Units.ext (by
    rw [coe_scalarUnit, Algebra.algebraMap_eq_smul_one]
    rfl)

theorem algebra_of_opSol {q : ℕ} (S : LinSys q) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (X : S.V → unitary (H →L[ℂ] H))
    (h : S.IsSol X (ωU q H)) :
    S.IsSol (Unitary.toUnits ∘ X) (scalarUnit (H →L[ℂ] H) q) := by
  have := h.map S Unitary.toUnits
  rwa [toUnits_ωU] at this

theorem detects_of_J {q : ℕ} (hq : q.Prime) (S : LinSys q)
    (h1 : P.word w = 1 → S.J = 1)
    (h2 : NontrivialInFiniteQuotient S.J → NontrivialInFiniteQuotient (P.word w))
    (h3 : P.word w ≠ 1 → S.J ≠ 1)
    (h4 : NontrivialInFiniteQuotient (P.word w) → NontrivialInFiniteQuotient S.J) :
    Detects P w q S.IsSol where
  trivial hw H _ X j h := by rw [← S.lift_J h, h1 hw, map_one]
  finite hw H _ _ X j h := by
    by_contra hj
    exact hw (h2 ((S.nontrivialInFiniteQuotient_J_iff).mpr
      ⟨H, inferInstance, inferInstance, X, j, h, hj⟩))
  algebra hw := by
    obtain ⟨H, i1, i2, i3, i4, X, hX⟩ := hasOpSol_of_J_ne_one hq S (h3 hw)
    exact ⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance, _, algebra_of_opSol S H X hX⟩
  finiteAlgebra hw := by
    obtain ⟨H, i1, i2, i3, i5, i4, X, hX⟩ := hasFinOpSol_of_nontrivialInFiniteQuotient hq S (h4 hw)
    exact ⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance, inferInstance, _,
      algebra_of_opSol S H X hX⟩

theorem primeSystem_detects {p : ℕ} (hp : p.Prime) (P : FinPres) (w : Word P.n) :
    Detects P w p (primeSystem p P w).IsSol := by
  rcases hp.two_le.eq_or_lt with h2 | h3
  · subst h2
    exact detects_of_J Nat.prime_two _ binary_J_eq_one_of_word
      binary_nontrivialInFiniteQuotient_word_of_J
      binary_J_ne_one_of_word binary_nontrivialInFiniteQuotient_J_of_word
  · obtain ⟨n, rfl⟩ : ∃ n, p = n + 3 := ⟨p - 3, by omega⟩
    have : Fact (n + 3).Prime := ⟨hp⟩
    exact detects_of_J hp (reduce (n + 3) P w) (J_eq_one_of_word h3)
      (nontrivialInFiniteQuotient_word_of_J h3)
      (J_ne_one_of_word h3) (nontrivialInFiniteQuotient_J_of_word h3)

end B0064
