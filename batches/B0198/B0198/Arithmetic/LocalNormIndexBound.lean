module

public import B0198.Arithmetic.BinaryCharacters
public import B0198.Arithmetic.NormCharacters

public section

namespace B0198.Arithmetic

open NumberField

variable {K : Type*} [Field K] [NumberField K] {S : Finset (PrimeIdeal K)}

theorem squareClass_sq {k : Type*} [Field k] (x : SquareClass k) : x ^ 2 = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨y, rfl⟩

theorem localClasses_sq (x : LocalClasses S) : x ^ 2 = 1 := by
  apply Prod.ext
  · funext p
    exact squareClass_sq (x.1 p)
  · funext v
    exact squareClass_sq (x.2 v)

theorem localNormIndexBound : Statements.LocalNormIndexBound := by
  intro K L _ _ _ _ _ _ hd a ha hs S T hT hS hc H hH
  have : H.Normal := ⟨fun x hx y => by
    rw [show y * x * y⁻¹ = x from (congrArg (· * y⁻¹) (mul_comm y x)).trans
      (mul_inv_cancel_right x y)]
    exact hx⟩
  let f := QuotientGroup.mk' H
  have he : localUnits S ≤ f.ker := by
    intro x hx
    obtain ⟨u, rfl⟩ := (mem_localUnits hS _).mp hx
    exact (QuotientGroup.eq_one_iff _).mpr (hH u.val (Or.inl ((mem_sUnits S _).mp u.property)))
  let g : CosetGroup (localUnits S) →* (LocalClasses S ⧸ H) :=
    QuotientGroup.lift (localUnits S) f he
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨cosetHom (localUnits S) y, rfl⟩
  have ht (χ : (LocalClasses S ⧸ H) →* Multiplicative (ZMod 2)) :
      trivialOnNorms a (χ.comp g) := by
    intro b hb
    change χ (QuotientGroup.mk (localize S (QuotientGroup.mk b))) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr (hH b (Or.inr hb)), map_one]
  have hi : Function.Injective (fun χ : (LocalClasses S ⧸ H) →* Multiplicative (ZMod 2) =>
      χ.comp g) := by
    intro χ ψ h
    apply MonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hg x
    exact DFunLike.congr_fun h y
  change Nat.card (LocalClasses S ⧸ H) ≤ 2
  let cg : CommGroup (LocalClasses S ⧸ H) :=
    { (inferInstance : Group (LocalClasses S ⧸ H)) with
      mul_comm := by
        intro x y
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
        exact congrArg f (mul_comm x y) }
  apply card_le_two_of_unique_character
  · intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, localClasses_sq, QuotientGroup.mk_one]
  · intro χ ψ hx hy
    exact hi (unique_norm_character hd a ha hs hT hc hS _ _ (ht χ) (ht ψ)
      (fun h => hx (hi h)) (fun h => hy (hi h)))

end B0198.Arithmetic
