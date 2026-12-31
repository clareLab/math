module

public import B0198.RamifiedCharacters.Defs
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.RamificationInertia.HilbertTheory

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField

theorem inertia_card {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (G : Type) [Group G] [Finite G] [MulSemiringAction G E]
    [IsGaloisGroup G K E] (w : PrimeIdeal E) :
    Nat.card (w.asIdeal.inertia G) = w.asIdeal.ramificationIdx (𝓞 K) := by
  let p := w.asIdeal.under (𝓞 K)
  have hn : p ≠ ⊥ := Ideal.IsIntegral.under_ne_bot (𝓞 K) w.ne_bot
  have : p.IsMaximal := (⟨p, inferInstance, hn⟩ : PrimeIdeal K).isMaximal
  have : Finite (𝓞 K ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hn
  rw [Ideal.card_inertia_eq_ramificationIdxIn p, Ideal.ramificationIdxIn_eq_ramificationIdx p
    w.asIdeal G]

theorem inertia_field : Statements.InertiaField := by
  intro K E _ _ _ _ _ _ w F
  let I := w.asIdeal.inertia Gal(E/K)
  have : IsGaloisGroup I F E := IsGaloisGroup.subgroup Gal(E/K) K E I
  have eq : w.asIdeal.inertia I = ⊤ := by
    exact top_unique fun g _ => g.property
  have he : w.asIdeal.ramificationIdx (𝓞 F) = w.asIdeal.ramificationIdx (𝓞 K) := by
    erw [← inertia_card (K := F) I w, eq, ← inertia_card (K := K) Gal(E/K) w]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have hp := Ideal.ramificationIdx_tower (R := 𝓞 K) (w.asIdeal.under (𝓞 F)) w.asIdeal
  rw [he] at hp
  exact mul_right_cancel₀ (Ideal.ramificationIdx_pos (𝓞 K) w.asIdeal).ne'
    (hp.symm.trans (one_mul _).symm)

end B0198.RamifiedCharacters
