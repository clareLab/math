module

public import B0198.RamifiedCharacters.Arithmetic.GaloisCharacterBound

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

theorem intermediate_character_bound : Statements.IntermediateCharacterBound := by
  classical
  intro F E _ _ _ _ _ _ _ _ K A w S T sub over above H
  have exists_prime (q : PrimeIdeal K) :
      ∃ v : PrimeIdeal E, v.asIdeal.LiesOver q.asIdeal := by
    obtain ⟨P, hp, ho⟩ := (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 E)))
    exact ⟨⟨P, hp, Ideal.ne_bot_of_liesOver_of_ne_bot q.ne_bot P⟩, ho⟩
  choose v hv using exists_prime
  let e := K.fixingSubgroupEquiv.symm
  have incl (g : Gal(E/K)) (hg : g ∈ chosenInertia T v) :
      (e g).val ∈ conjugates (chosenInertia A w) := by
    obtain ⟨q, hq, hg⟩ := hg
    let p : PrimeIdeal F := ⟨q.asIdeal.under (𝓞 F), inferInstance,
      Ideal.IsIntegral.under_ne_bot _ q.ne_bot⟩
    have hqp : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
    have hp : p ∉ A := fun h => hq (above p h q hqp)
    have h1 := over p
    have h2 := hv q
    have h3 := Ideal.LiesOver.trans (v q).asIdeal q.asIdeal p.asIdeal
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal (w p).asIdeal
      (v q).asIdeal Gal(E/F)
    have hi : (e g).val ∈ (v q).asIdeal.inertia Gal(E/F) := hg
    rw [← hσ, Ideal.inertia_smul] at hi
    obtain ⟨t, ht, he⟩ := hi
    exact ⟨σ, t, ⟨p, hp, ht⟩, he.symm⟩
  let f (χ : H) : binaryCharacters (chosenInertia T v) :=
    ⟨fun g => χ.val (e g), continuous_of_discreteTopology,
      fun g h => by simp only [map_mul, χ.property.2.1],
      fun g hg => χ.property.2.2 _ (incl g hg)⟩
  have inj : Function.Injective f := by
    intro χ ψ h
    apply Subtype.ext
    funext g
    obtain ⟨u, rfl⟩ := e.surjective g
    exact congrFun (congrArg Subtype.val h) u
  obtain ⟨fin, bound⟩ := finite_galois_bound S T v sub hv
  exact ⟨Finite.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans bound⟩

end B0198.RamifiedCharacters
