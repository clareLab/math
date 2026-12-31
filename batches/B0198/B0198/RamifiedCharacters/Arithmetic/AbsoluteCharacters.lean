module

import Mathlib.FieldTheory.Galois.Profinite
public import B0198.RamifiedCharacters.Arithmetic.FiniteInertiaDetection
public import B0198.RamifiedCharacters.Arithmetic.GaloisCharacterBound

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField

theorem absolute_character_bound : Statements.AbsoluteCharacterBound := by
  classical
  intro K L _ _ _ _ _ _ _ S T P sub over H
  have h2 : (2 : K) ≠ 0 := by norm_num
  let f (χ : H) : QuadraticCharacter K L :=
    ⟨χ.val, χ.property.1, χ.property.2.1, by simp⟩
  obtain ⟨e, spec⟩ := quadratic_kummer K L h2
  have mem (χ : H) : ∃ a : Kˣ, QuotientGroup.mk a = e (f χ) ∧
      ∀ p : PrimeIdeal K, p ∉ T → ((2 : ℕ) : ℤ) ∣ ord p a := by
    obtain ⟨a, z, hz, he⟩ := quadratic_generator h2 (f χ)
    refine ⟨a, ((spec (f χ) a).mpr ⟨z, hz, he⟩).symm, ?_⟩
    intro p hp
    let C := (χ.val ⁻¹' ({0} : Set Binary))ᶜ
    have hc : IsCompact C :=
      (χ.property.1.isOpen_preimage {0} (isOpen_discrete _)).isClosed_compl.isCompact
    have dis (g : Gal(L/K)) (hg : g ∈ C) (hi : g ∈ (P p).inertia Gal(L/K)) : False :=
      hg (χ.property.2.2 g ⟨p, hp, hi⟩)
    let M := K⟮z⟯
    have fm : FiniteDimensional K M :=
      adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
    obtain ⟨prime, lies⟩ := over p
    obtain ⟨E, fin, gal, le, det⟩ := finite_inertia_detection K L (P p) prime C hc dis M fm
    have : NumberField E := NumberField.of_module_finite K E
    let y : E := ⟨z, le (mem_adjoin_simple_self K z)⟩
    let w : PrimeIdeal E := ⟨(P p).under (𝓞 E), inferInstance,
      Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
    have hw : w.asIdeal.LiesOver p.asIdeal :=
      Ideal.LiesOver.tower_bot (P p) w.asIdeal p.asIdeal
    let J := fixedField (w.asIdeal.inertia Gal(E/K))
    have hy : y ∈ J := by
      apply (mem_fixedField_iff _ _).mpr
      intro σ hσ
      obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
      have zero : χ.val g = 0 := by
        by_contra ng
        exact det g ng hσ
      apply Subtype.ext
      rw [AlgEquiv.restrictNormalHom_apply]
      exact (he g).mpr zero
    let q : PrimeIdeal J := ⟨w.asIdeal.under (𝓞 J), inferInstance,
      Ideal.IsIntegral.under_ne_bot _ w.ne_bot⟩
    have hq : q.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot w.asIdeal q.asIdeal _
    have sq : (⟨y, hy⟩ : J) ^ 2 = algebraMap K J a.val := Subtype.ext (Subtype.ext hz)
    have one : q.asIdeal.ramificationIdx (𝓞 K) = 1 := inertia_field K E w
    exact (ramification_divisibility K J p q hq 2 (by decide) a ⟨_, sq⟩).2
      (by rw [one]; decide)
  let c (χ : H) : powerClasses K 2 T := ⟨e (f χ), mem χ⟩
  have inj : Function.Injective c := by
    intro χ ψ h
    have he : f χ = f ψ := e.injective (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun z : QuadraticCharacter K L => z.val) he)
  obtain ⟨fin, bound⟩ := power_class_bound K 2 (by decide) S T sub
  exact ⟨Finite.of_injective c inj, (Nat.card_le_card_of_injective c inj).trans bound⟩

theorem absolute_schreier_bound : Statements.AbsoluteSchreierBound := by
  intro K L _ _ _ _ _ _ _ S T P sub over Q _ _ _ _ π hp sur con kill H
  obtain ⟨fin, bound⟩ := absolute_character_bound K L S T P sub over
  obtain ⟨fin', bound'⟩ := schreier_bound Gal(L/K) Q π (absoluteInertia T P) hp sur
    con kill fin
  exact ⟨fin', bound'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))⟩

end B0198.RamifiedCharacters
