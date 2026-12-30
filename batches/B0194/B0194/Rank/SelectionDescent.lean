module

public import B0194.Rank.DoubleIntersection

@[expose] public noncomputable section

namespace B0194.PPSubspace

open InvariantSubspace

variable {ι H G K : Type*} [Fintype ι] [Group H] [Group G] [Group K]
  {i : H →* G} {j : G →* K} (hi : Function.Injective i) (hj : Function.Injective j)

theorem selection_induced_le (W : InvariantSubspace ι H) (t : ℝ)
    (Z : InvariantSubspace ι H) (hz : PPClosure Z)
    (he : induced hi Z = selection (induced hi W) t) :
    selection W t = Z := by
  have ha := objective_le (induced hi W) t ((selection_mem W t).induce hi)
  rw [← he, ← induced_inf, ← induced_inf, dim_induced, dim_induced, dim_induced,
    dim_induced] at ha
  have hb := objective_le W t hz
  have hc : induced hi (selection W t) ≤ induced hi Z := by
    rw [he]
    apply le_selection _ _ ((selection_mem W t).induce hi)
    rw [← he, ← induced_inf, ← induced_inf, dim_induced, dim_induced, dim_induced,
      dim_induced]
    exact hb
  exact le_antisymm (le_of_induced_le hi hc) (le_selection W t hz ha)

theorem selection_fixed (W : InvariantSubspace ι H) (t : ℝ)
    {ψ : G →* G} (hψ : Function.Injective ψ) (he : ψ.comp i = i) :
    induced hψ (selection (induced hi W) t) = selection (induced hi W) t := by
  let V := induced hi W
  let X := selection V t
  have hv : induced hψ V = V :=
    (induced_induced hi hψ W).trans (induced_congr _ _ he W)
  apply eq_of_le_of_dim_le _ _ _ (dim_induced hψ X).ge
  apply le_selection V t ((selection_mem V t).induce hψ)
  have he' : V ⊓ induced hψ X = induced hψ (V ⊓ X) := by
    rw [induced_inf, hv]
  change dim (V ⊓ X) - t * dim X ≤ dim (V ⊓ induced hψ X) - t * dim (induced hψ X)
  rw [he', dim_induced, dim_induced]

theorem exists_induced_selection (W : InvariantSubspace ι H) (t : ℝ)
    (hs : ∀ g ∉ i.range, ∃ ψ : G →* G, Function.Injective ψ ∧ ψ.comp i = i ∧ g ∉ ψ.range) :
    ∃ Z : InvariantSubspace ι H, induced hi Z = selection (induced hi W) t := by
  let X := selection (induced hi W) t
  refine ⟨restrictedSpace hi X, induced_restrictedSpace hi X ?_⟩
  intro a b g hg
  obtain ⟨ψ, hψ, he, hm⟩ := hs g hg
  have hx : induced hψ X = X := selection_fixed hi W t hψ he
  rw [← hx, starProjection_induced_single, homExtend_apply_of_not_mem hψ _ _ hm]

theorem selection_induced_of_extension
    (hs : ∀ k ∉ (j.comp i).range, ∃ ψ : K →* K, Function.Injective ψ ∧
      ψ.comp (j.comp i) = j.comp i ∧ k ∉ ψ.range)
    (hr : ∀ X : InvariantSubspace ι H,
      PPClosure (induced (φ := j.comp i) (hj.comp hi) X) → PPClosure X)
    (W : InvariantSubspace ι H) (t : ℝ) :
    selection (induced hi W) t = induced hi (selection W t) := by
  obtain ⟨Z, hz⟩ := exists_induced_selection (i := j.comp i) (hj.comp hi) W t hs
  have hp := hr Z (by rw [hz]; exact selection_mem _ _)
  have he := selection_induced_le (i := j.comp i) (hj.comp hi) W t Z hp hz
  rw [he]
  refine selection_induced_le hj _ _ _ (hp.induce hi) ?_
  rw [induced_induced, induced_induced]
  exact hz

theorem selection_induced_semidirect (W : InvariantSubspace ι H) (t : ℝ) :
    let j : G →* SemidirectExtension.Extension G := SemidirectProduct.inr
    let hj : Function.Injective j := SemidirectProduct.inr_injective
    (∀ X : InvariantSubspace ι H,
      PPClosure (induced (φ := j.comp i) (hj.comp hi) X) → PPClosure X) →
      selection (induced hi W) t = induced hi (selection W t) := by
  intro j hj hr
  refine selection_induced_of_extension hi hj ?_ hr W t
  intro k hk
  have hm : k.left ≠ 1 ∨ k.right ∉ i.range := by
    by_cases hl : k.left = 1
    · right
      rintro ⟨g, hg⟩
      exact hk ⟨g, SemidirectProduct.ext hl.symm hg⟩
    · exact Or.inl hl
  obtain ⟨ψ, hψ, he, _, hm'⟩ := SemidirectExtension.exists_endomorphism i.range k hm
  exact ⟨ψ, hψ, MonoidHom.ext fun g => he _ ⟨g, rfl⟩, hm'⟩

end B0194.PPSubspace
