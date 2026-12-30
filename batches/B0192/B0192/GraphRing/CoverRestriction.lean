module

public import B0192.GraphRing.CyclicCover

public section

namespace B0192

universe u

variable {P G D K : Type u} [Group P] [Group G] [Group D] [DivisionRing K]

theorem exists_restriction_to_character_kernel (ψ : G →* Multiplicative ℤ)
    (e : D ≃* ψ.ker) (L : Subgroup G) :
    let N := (ψ.comp L.subtype).ker
    ∃ (M : Subgroup D) (f : M ≃* N),
      (∀ m, (f m).val.val = (e m.val).val) ∧
      ∀ X : CrossedProduct K L,
        ((X.restrict N).relabel f).HasHughesFree ⊤ → X.HasHughesFree ⊤ := by
  intro N
  let j := (L.subtype.comp N.subtype).codRestrict ψ.ker (fun x => x.2)
  have hj : Function.Injective j := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : ψ.ker => x.val) h))
  let i := e.symm.toMonoidHom.comp j
  let f := (MonoidHom.ofInjective (show Function.Injective i from e.symm.injective.comp hj)).symm
  refine ⟨i.range, f, fun m => ?_, fun X hx => ?_⟩
  · have hh : e.symm (j (f m)) = m.val :=
      congrArg Subtype.val (f.symm_apply_apply m)
    exact congrArg Subtype.val (e.symm_apply_eq.mp hh)
  obtain ⟨_, hh⟩ := hx
  exact hasHughesFree_of_character (ψ.comp L.subtype) X
    (X.hasHughesFree_of_restrict N ⟨_, (X.restrict N).isHughesFree_of_relabel f hh⟩)

theorem exists_restriction_to_cyclic_cover (χ : P →* Multiplicative ℤ)
    (hχ : Function.Surjective χ) {w : P} (hw : χ w = 1) :
    let G := P ⧸ Subgroup.normalClosure {w}
    let p := QuotientGroup.mk' (Subgroup.normalClosure {w})
    ∃ (ψ : G →* Multiplicative ℤ) (s : P) (r : ℤ → χ.ker)
      (e : (χ.ker ⧸ Subgroup.normalClosure (Set.range r)) ≃* ψ.ker),
      Function.Surjective ψ ∧ (∀ x, ψ (p x) = χ x) ∧
      χ s = Multiplicative.ofAdd 1 ∧ (∀ i, (r i).val = s ^ i * w * (s ^ i)⁻¹) ∧
      (∀ x : χ.ker, (e (QuotientGroup.mk x)).val = p x.val) ∧
      ∀ L : Subgroup G,
        let N := (ψ.comp L.subtype).ker
        ∃ (M : Subgroup (χ.ker ⧸ Subgroup.normalClosure (Set.range r))) (f : M ≃* N),
          (∀ m, (f m).val.val = (e m.val).val) ∧
          ∀ X : CrossedProduct K L,
            ((X.restrict N).relabel f).HasHughesFree ⊤ → X.HasHughesFree ⊤ := by
  intro G p
  obtain ⟨ψ, s, r, q, hs, he, ht, hr, hq, hf, hk⟩ :=
    exists_cyclic_cover_presentation χ hχ hw
  let e := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective q hq)
  exact ⟨ψ, s, r, e, hs, he, ht, hr, hf, exists_restriction_to_character_kernel ψ e⟩

end B0192
