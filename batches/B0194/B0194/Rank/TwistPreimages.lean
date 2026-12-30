module

public import B0194.Rank.GraphClassRank
public import B0194.Rank.LocalTreeTwist

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

universe u

variable {ι F G H : Type u} [Group F] [Group G] [Group H] [Fintype ι]
  {d : ℕ} {π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ}

def TwistPreimages (G : Type u) [Group G] : Prop :=
  MaximalPreimages G ∧ ∀ (F : Type u) [Group F] (f : F →* G), LocallyIndicable f.ker →
    ∀ d : ℕ, ∀ ψ : F →* Matrix.GeneralLinearGroup (Fin d) ℂ, Twists ψ

theorem TwistPreimages.comap (h : TwistPreimages G) (f : F →* G)
    (hf : LocallyIndicable f.ker) : TwistPreimages F :=
  ⟨h.1.comap f hf, fun K _ g hg => h.2 K (f.comp g) (locallyIndicable_kernel_comp g f hg hf)⟩

theorem TwistPreimages.twists (h : TwistPreimages G)
    (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ) :
    Twists π :=
  h.2 G (MonoidHom.id G) (locallyIndicable_ker_injective Function.injective_id) d π

namespace PPSubspace

variable {i : H →* G} (hi : Function.Injective i) (h : Twists π)
  (hiπ : Twists (π.comp i)) (W : InvariantSubspace (ι × Fin d) H) (t : ℝ)

theorem twistedSelection_of_preimages (hl : TwistPreimages G) :
    (twistedSelection h (induced hi W) t).1 = induced hi (twistedSelection hiπ W t).1 := by
  let j : G →* SemidirectExtension.Extension G := SemidirectProduct.inr
  let p : SemidirectExtension.Extension G →* G := SemidirectProduct.rightHom
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  have hv := hl.comap p SemidirectExtension.locallyIndicable_kernel
  have ht := hv.twists (π.comp p)
  have hs : ∀ k ∉ (j.comp i).range, ∃ ψ : SemidirectExtension.Extension G →*
      SemidirectExtension.Extension G, Function.Injective ψ ∧ ψ.comp (j.comp i) = j.comp i ∧
        (π.comp p).comp ψ = π.comp p ∧ k ∉ ψ.range := by
    intro k hk
    have hm : k.left ≠ 1 ∨ k.right ∉ i.range := by
      by_cases ha : k.left = 1
      · right
        rintro ⟨g, hg⟩
        exact hk ⟨g, SemidirectProduct.ext ha.symm hg⟩
      exact Or.inl ha
    obtain ⟨ψ, hp, hf, he, hn⟩ := SemidirectExtension.exists_endomorphism i.range k hm
    exact ⟨ψ, hp, MonoidHom.ext fun g => hf _ ⟨g, rfl⟩,
      MonoidHom.ext fun x => congrArg π (he x), hn⟩
  obtain ⟨X, he⟩ := exists_induced_twistedSelection (i := j.comp i) (hj.comp hi) ht W t hs
    hv.1.selection
  have hx := twistedSelection_of_induced (i := j.comp i) (hj.comp hi) ht hiπ W t X he
  erw [hx]
  refine congrArg Subtype.val
    (twistedSelection_of_induced hj ht h (induced hi W) t
      ⟨induced hi X.1, X.2.induce hi⟩ ?_)
  change induced hj (induced hi X.1) = _
  rw [induced_induced, induced_induced]
  exact he

end PPSubspace

end B0194
