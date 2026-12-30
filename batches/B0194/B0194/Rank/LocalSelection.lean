module

public import B0194.Rank.IntersectionDescent
public import B0194.Rank.VirtualIndicability

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

universe u

variable {G H ι : Type u} [Group G] [Group H] [Fintype ι]

theorem IsPP.exists_subgroup (P : Subgroup G → Prop)
    (hp : ∀ S : Finset G, ∃ L : Subgroup G, (∀ g ∈ S, g ∈ L) ∧ P L)
    {X : InvariantSubspace ι G} (hx : IsPP X) :
    ∃ L : Subgroup G, P L ∧ ∃ Y : InvariantSubspace ι L, IsPP Y ∧
      induced L.subtype_injective Y = X := by
  obtain ⟨ρ, κ, _, _, A, B, rfl⟩ := hx
  obtain ⟨L, hl, C, he⟩ := exists_subgroup_matrix P hp (Matrix.fromCols A B)
  let D : Matrix ρ ι (MonoidAlgebra ℂ L) := fun r j => C r (Sum.inl j)
  let E : Matrix ρ κ (MonoidAlgebra ℂ L) := fun r j => C r (Sum.inr j)
  have ha : D.map (MonoidAlgebra.mapDomain L.subtype) = A :=
    Matrix.ext fun r j => congrArg (fun M => M r (Sum.inl j)) he
  have hb : E.map (MonoidAlgebra.mapDomain L.subtype) = B :=
    Matrix.ext fun r j => congrArg (fun M => M r (Sum.inr j)) he
  refine ⟨L, hl, _, isPP_projectedKernel D E, ?_⟩
  rw [induced_projectedKernel, ha, hb]

theorem ppClosure_of_local_selection {i : H →* G} (hi : Function.Injective i)
    (hp : ∀ S : Finset G, ∃ L : Subgroup G, (∀ g ∈ S, g ∈ L) ∧
      SelectionInduction L ∧ ∀ g ∉ i.range, ∃ ψ : G →* G, Function.Injective ψ ∧
        ψ.comp i = i ∧ g ∉ ψ.range ∧ ∀ l ∈ L, ψ l ∈ L)
    (W : InvariantSubspace ι H) (hw : PPClosure (induced hi W)) : PPClosure W := by
  apply DimClosure.trans isDimension
  intro ε hε
  obtain ⟨X, hx, he⟩ := hw ε hε
  obtain ⟨L, ⟨hl, hs⟩, Y, hy, rfl⟩ := IsPP.exists_subgroup
    (fun L => SelectionInduction L ∧ ∀ g ∉ i.range, ∃ ψ : G →* G, Function.Injective ψ ∧
      ψ.comp i = i ∧ g ∉ ψ.range ∧ ∀ l ∈ L, ψ l ∈ L) hp hx
  obtain ⟨Z, hz, ht⟩ := nearest_subspace_of_injective_endomorphisms hi L hl hs W Y hy.closure
  exact ⟨Z, hz, ht.trans_lt he⟩

theorem selectionInduction_of_local
    (hp : ∀ S : Finset G, ∃ L : Subgroup G, (∀ g ∈ S, g ∈ L) ∧
      VirtuallyLocallyIndicable L) : SelectionInduction G := by
  classical
  intro K _ i hi κ _ W t
  apply PPSubspace.selection_induced_semidirect hi W t
  let j : G →* SemidirectExtension.Extension G := SemidirectProduct.inr
  have hj : Function.Injective j := SemidirectProduct.inr_injective
  apply ppClosure_of_local_selection (i := j.comp i) (hj.comp hi)
  let p : SemidirectExtension.Extension G →* G := SemidirectProduct.rightHom
  intro S
  obtain ⟨L, hs, hl⟩ := hp (S.image p)
  let U := L.comap p
  have hu : VirtuallyLocallyIndicable U :=
    VirtuallyLocallyIndicable.of_kernel (comapInclusion p L)
      (locallyIndicable_comap_kernel p SemidirectExtension.locallyIndicable_kernel L) hl
  refine ⟨U, fun g hg => hs _ (Finset.mem_image_of_mem p hg), hu.selectionInduction, ?_⟩
  intro k hk
  have hm : k.left ≠ 1 ∨ k.right ∉ i.range := by
    by_cases h : k.left = 1
    · right
      rintro ⟨x, hx⟩
      exact hk ⟨x, SemidirectProduct.ext h.symm hx⟩
    exact Or.inl h
  obtain ⟨ψ, hψ, he, hr, hn⟩ := SemidirectExtension.exists_endomorphism i.range k hm
  refine ⟨ψ, hψ, MonoidHom.ext fun x => he _ ⟨x, rfl⟩, hn, fun l h => ?_⟩
  change (ψ l).right ∈ L
  rw [hr]
  exact h

end B0194
