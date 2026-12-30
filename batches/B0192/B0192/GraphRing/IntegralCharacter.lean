module

public import B0192.GraphRing.FreeQuotient

@[expose] public section

namespace B0192

universe u

variable {G K : Type u} [Group G] [DivisionRing K]

theorem exists_freeGroupHom_of_character (χ : G →* Multiplicative ℤ) :
    ∃ f : G →* FreeGroup (ULift.{u} Unit), f.ker = χ.ker := by
  let a := FreeGroup.of (ULift.up () : ULift.{u} Unit)
  let t := zpowersHom (FreeGroup (ULift.{u} Unit)) a
  let s := FreeGroup.lift fun _ : ULift.{u} Unit => Multiplicative.ofAdd (1 : ℤ)
  have he (z : Multiplicative ℤ) : s (t z) = z := by
    have ha : s a = Multiplicative.ofAdd 1 := FreeGroup.lift_apply_of
    rw [show t z = a ^ z.toAdd from rfl, map_zpow, ha, ← ofAdd_zsmul, smul_eq_mul, mul_one,
      ofAdd_toAdd]
  refine ⟨t.comp χ, ?_⟩
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply]
  exact ⟨fun h => by rw [← he (χ g), h, map_one], fun h => by rw [h, map_one]⟩

theorem hasHughesFree_of_character (χ : G →* Multiplicative ℤ) (X : CrossedProduct K G)
    (hk : X.HasHughesFree χ.ker) : X.HasHughesFree ⊤ := by
  obtain ⟨f, hf⟩ := exists_freeGroupHom_of_character χ
  exact hasHughesFree_of_free_quotient f X (by rwa [hf])

theorem isHughesFreeEmbeddable_of_character (χ : G →* Multiplicative ℤ)
    (hk : IsHughesFreeEmbeddable χ.ker) : IsHughesFreeEmbeddable G := by
  obtain ⟨f, hf⟩ := exists_freeGroupHom_of_character χ
  exact isHughesFreeEmbeddable_of_free_quotient f (by rwa [hf])

theorem isHereditarilyHughesFreeEmbeddable_of_character (χ : G →* Multiplicative ℤ)
    (hk : IsHereditarilyHughesFreeEmbeddable χ.ker) :
    IsHereditarilyHughesFreeEmbeddable G := by
  obtain ⟨f, hf⟩ := exists_freeGroupHom_of_character χ
  exact isHereditarilyHughesFreeEmbeddable_of_free_quotient f (by rwa [hf])

end B0192
