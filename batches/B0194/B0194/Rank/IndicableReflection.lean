module

public import B0194.Rank.ConjugateRows
public import B0194.Rank.RationalRows
public import B0194.Rank.SubgroupCentralizer

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace MonoidAlgebra

universe u v

variable {M D H : Type*} [Group M] [DivisionRing D] [Group H] {V : Subgroup M}
  (φ : MonoidAlgebra ℂ M →+* D) (c : M) (i : H →* V) (hi : Function.Injective i)
  (he : ∀ m n (A : Mat (MonoidAlgebra ℂ M) m n), vnRank A = rowRank (A.map φ))
  (hc : ∀ t : V, Commute t.val c ↔ t ∈ i.range)
  (hk : ∀ x ∈ Subfield.closure (Set.range (φ.comp (mapDomainRingHom ℂ V.subtype))),
    Commute x (φ (single c 1)) ↔ x ∈ Subfield.closure
      {y | ∃ t : V, t ∈ i.range ∧ ∃ e : ℂ, y = φ (single t.val e)})
  {κ : Type u} [Fintype κ]

include he hc hk in
theorem isPP_of_centralizer (W : InvariantSubspace κ H) (hw : IsPP (induced hi W)) :
    IsPP W := by
  obtain ⟨ι, μ, _, _, A, B, hW⟩ := hw
  let ψ := φ.comp (mapDomainRingHom ℂ V.subtype)
  let ρ := φ.comp (mapDomainRingHom ℂ (V.subtype.comp i))
  let K := Subfield.closure (Set.range ψ)
  have hm := rowRelations_stable φ c i hi he hc A B W hW
  obtain ⟨T, C, hC, hr⟩ := exists_rows_over_centralizer (A.map ψ) (B.map ψ) K
    (fun a b => Subfield.subset_closure ⟨A a b, rfl⟩)
    (fun a b => Subfield.subset_closure ⟨B a b, rfl⟩) _ hm
  have ht (a b) : C a b ∈ Subfield.closure (Set.range ρ) := by
    obtain ⟨h1, h2⟩ := hC a b
    refine Subfield.closure_mono ?_ ((hk _ h1).mp h2)
    rintro y ⟨t, ⟨s, rfl⟩, e, rfl⟩
    exact ⟨single s e, by simp [ρ]⟩
  obtain ⟨α, ν, _, _, P, Q, hPQ⟩ := hasRowPresentation_closure.{u} ρ T κ C ht
  have hf := V.subtype_injective
  let j := V.subtype.comp i
  have hj : Function.Injective j := hf.comp hi
  refine ⟨α, ν, inferInstance, inferInstance, P, Q, induced_injective hj ?_⟩
  rw [show induced hj W = induced hf (induced hi W) from (induced_induced hi hf W).symm,
    hW, induced_projectedKernel, induced_projectedKernel, projectedKernel_eq_iff_rowRelations φ he]
  exact hr.symm.trans hPQ

theorem LocallyIndicable.reflects_isPP {G : Type v} [Group G] (hl : LocallyIndicable G)
    {j : H →* G} (hj : Function.Injective j) (W : InvariantSubspace κ H)
    (hw : IsPP (induced hj W)) : IsPP W := by
  obtain ⟨M, _, V, hm, ⟨e⟩, hc⟩ :=
    LocallyIndicable.exists_centralizer_extension.{v, 0, v + 1} hl
  let l := e.toMonoidHom
  have he : Function.Injective l := e.injective
  let i := l.comp j
  have hi : Function.Injective i := he.comp hj
  have hW : IsPP (induced hi W) := by
    rw [← induced_induced hj he W]
    exact hw.induce he
  obtain ⟨c, ht, hk⟩ := hc i.range
  obtain ⟨D, _, φ, hf, hφ⟩ := hm.exists_hughesFree
  exact isPP_of_centralizer φ c i hi hφ ht (hk ℂ D φ hf) W hW

theorem LocallyIndicable.reflects_ppClosure {G : Type v} [Group G] (hl : LocallyIndicable G)
    {j : H →* G} (hj : Function.Injective j) (W : InvariantSubspace κ H)
    (hw : PPClosure (induced hj W)) : PPClosure W :=
  (hl.reflects_isPP hj W (hw.isPP hl.integralRanks.denominator zero_lt_one)).closure

end B0194
