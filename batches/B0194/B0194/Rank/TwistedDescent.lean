module

public import B0194.Rank.TwistedInduction

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

universe u

variable {ι G H : Type u} [Fintype ι] [Group G] [Group H]
  {d : ℕ} {π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ}

theorem SemidirectExtension.local_virtuallyLocallyIndicable
    (hl : ∀ S : Finset G, ∃ L : Subgroup G, (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L)
    (S : Finset (SemidirectExtension.Extension G)) :
    ∃ L : Subgroup (SemidirectExtension.Extension G), (∀ g ∈ S, g ∈ L) ∧
      VirtuallyLocallyIndicable L := by
  classical
  let p : SemidirectExtension.Extension G →* G := SemidirectProduct.rightHom
  obtain ⟨L, hs, hv⟩ := hl (S.image p)
  exact ⟨L.comap p, fun g hg => hs _ (Finset.mem_image_of_mem p hg),
    VirtuallyLocallyIndicable.of_kernel (comapInclusion p L)
      (locallyIndicable_comap_kernel p SemidirectExtension.locallyIndicable_kernel L) hv⟩

namespace PPSubspace

variable {i : H →* G} (hi : Function.Injective i) (h : Twists π)
  (hiπ : Twists (π.comp i)) (W : InvariantSubspace (ι × Fin d) H) (t : ℝ)

theorem exists_induced_twistedSelection
    (hs : ∀ g ∉ i.range, ∃ ψ : G →* G, Function.Injective ψ ∧
      ψ.comp i = i ∧ π.comp ψ = π ∧ g ∉ ψ.range)
    (hl : SelectionInduction G) :
    ∃ X : PPSubspace ι H, induced hi X.1 = (twistedSelection h (induced hi W) t).1 := by
  let Y := twistedSelection h (induced hi W) t
  let X := restrictedSpace hi Y.1
  have he : induced hi X = Y.1 := by
    refine induced_restrictedSpace hi Y.1 ?_
    intro a b g hg
    obtain ⟨ψ, hp, hf, he, hn⟩ := hs g hg
    have hu : induced hp Y.1 = Y.1 := twistedSelection_fixed hi h W t hp hf he
    rw [← hu, starProjection_induced_single, homExtend_apply_of_not_mem hp _ _ hn]
  exact ⟨⟨X, hl.reflects hi X (by rw [he]; exact Y.2)⟩, he⟩

theorem twistedSelection_induced
    (hl : ∀ S : Finset G, ∃ L : Subgroup G, (∀ g ∈ S, g ∈ L) ∧ VirtuallyLocallyIndicable L) :
    (twistedSelection h (induced hi W) t).1 = induced hi (twistedSelection hiπ W t).1 := by
  let j : G →* SemidirectExtension.Extension G := SemidirectProduct.inr
  let p : SemidirectExtension.Extension G →* G := SemidirectProduct.rightHom
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  have hv := SemidirectExtension.local_virtuallyLocallyIndicable hl
  have ht := twists_of_local_virtuallyLocallyIndicable hv (π.comp p)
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
    (selectionInduction_of_local hv)
  have hx := twistedSelection_of_induced (i := j.comp i) (hj.comp hi) ht hiπ W t X he
  erw [hx]
  refine congrArg Subtype.val
    (twistedSelection_of_induced hj ht h (induced hi W) t
      ⟨induced hi X.1, X.2.induce hi⟩ ?_)
  change induced hj (induced hi X.1) = _
  rw [induced_induced, induced_induced]
  exact he

theorem twistedSelection_induced_of_surjective (hs : Function.Surjective i) :
    (twistedSelection h (induced hi W) t).1 = induced hi (twistedSelection hiπ W t).1 := by
  let e := MulEquiv.ofBijective i ⟨hi, hs⟩
  let Z := twistedSelection h (induced hi W) t
  let X : PPSubspace ι H := ⟨_, Z.2.induce (φ := e.symm.toMonoidHom) e.symm.injective⟩
  have he : induced hi X.1 = Z.1 := induced_equiv_symm e Z.1
  rw [twistedSelection_of_induced hi h hiπ W t X he, he]

end PPSubspace

end B0194
