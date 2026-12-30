module

public import B0193.Arithmetic.UniquePrimeLayers
public import B0193.Arithmetic.FiniteLayerClasses
import Mathlib.Data.Nat.Factorization.Defs

public section

open NumberField

namespace B0193

theorem unique_prime_classes : Statements.UniquePrimeClasses := by
  intro p d hp K Ω _ _ _ _ _ hv hc π cπ sπ
  have ha : Nat.card (PrimaryClasses p K) = 1 := by
    rw [primary_class_order p K, Nat.factorization_eq_zero_of_not_dvd hc, pow_zero]
  let : Subsingleton (PrimaryClasses p K) := (Nat.card_eq_one_iff_unique.mp ha).1
  obtain ⟨e⟩ := ordinary_class_group p K Ω
  have hk : abelianProPKernel p (ordinaryRelations K Ω) = ⊤ := by
    apply top_unique
    intro g _
    exact (QuotientGroup.eq_one_iff _).mp (e.injective (Subsingleton.elim _ _))
  have hs := (unique_prime_layers p d K Ω hv hk π cπ sπ).1
  refine ⟨hs, ?_⟩
  intro E _ h
  let : NumberField E := NumberField.of_module_finite K E
  obtain ⟨⟨f⟩, _⟩ := finite_layer_classes p K Ω E
  let : Subsingleton (unramifiedModule K Ω p E.fixingSubgroup) := hs _ h
  exact ⟨fun x y => f.symm.injective (Subsingleton.elim _ _)⟩

end B0193
