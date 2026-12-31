module

public import B0198.RamifiedCharacters.Arithmetic.InertiaField
public import B0198.RamifiedCharacters.Arithmetic.SchreierBound
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCharacters

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField
open scoped Classical

set_option linter.concreteInstances false in
theorem finite_galois_bound {K E : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] [IsGalois K E]
    (S T : Finset (PrimeIdeal K)) (w : PrimeIdeal K → PrimeIdeal E) (sub : S ⊆ T)
    (over : ∀ p, (w p).asIdeal.LiesOver p.asIdeal) :
    ∀ [TopologicalSpace Binary] [DiscreteTopology Binary],
      let B := binaryCharacters (chosenInertia T w)
      Finite B ∧ Nat.card B ≤ 2 ^ (T \ S).card * Nat.card (powerClasses K 2 S) := by
  intro _ _ B
  have h2 : (2 : K) ≠ 0 := by norm_num
  let f (χ : B) : QuadraticCharacter K E :=
    ⟨χ.val, χ.property.1, χ.property.2.1, by simp⟩
  choose a z hz he using fun χ : B => quadratic_generator h2 (f χ)
  have div (χ : B) (p : PrimeIdeal K) (hp : p ∉ T) : ((2 : ℕ) : ℤ) ∣ ord p (a χ) := by
    let F := fixedField ((w p).asIdeal.inertia Gal(E/K))
    have mem : z χ ∈ F := (mem_fixedField_iff _ _).mpr fun g hg =>
      (he χ g).mpr (χ.property.2.2 g ⟨p, hp, hg⟩)
    let q := (w p).asIdeal.under (𝓞 F)
    let v : PrimeIdeal F := ⟨q, inferInstance, Ideal.IsIntegral.under_ne_bot _ (w p).ne_bot⟩
    have hw := over p
    have hv : v.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot (w p).asIdeal q p.asIdeal
    have sq : (⟨z χ, mem⟩ : F) ^ 2 = algebraMap K F (a χ).val := Subtype.ext (hz χ)
    have one : v.asIdeal.ramificationIdx (𝓞 K) = 1 := inertia_field K E (w p)
    exact (ramification_divisibility K F p v hv 2 (by decide) (a χ) ⟨_, sq⟩).2
      (by rw [one]; decide)
  let c (χ : B) : powerClasses K 2 T := ⟨QuotientGroup.mk (a χ), a χ, rfl, div χ⟩
  have inj : Function.Injective c := by
    intro χ ψ h
    obtain ⟨x, hx, e⟩ := square_class_stabilizer (hz χ) (congrArg Subtype.val h)
    apply Subtype.ext
    funext g
    change (f χ).val g = (f ψ).val g
    rw [binary_eq, ← he, ← he, ← e]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans (hz ψ).symm) with eq | eq
    · rw [eq]
    · rw [eq, map_neg, neg_inj]
  obtain ⟨fin, bound⟩ := power_class_bound K 2 (by decide) S T sub
  exact ⟨Finite.of_injective c inj, (Nat.card_le_card_of_injective c inj).trans bound⟩

theorem galois_character_bound : Statements.GaloisCharacterBound := by
  intro K L _ _ _ _ _ _ _ E _ _ S T w sub over Q _ _ π hp sur kill H
  obtain ⟨fin, bound⟩ := finite_galois_bound S T w sub over
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  obtain ⟨fin', bound'⟩ := schreier_bound Gal(E/K) Q π (chosenInertia T w) hp sur
    continuous_of_discreteTopology kill fin
  exact ⟨fin', bound'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))⟩

end B0198.RamifiedCharacters
