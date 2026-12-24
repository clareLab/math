module

public import B0100.PermutationModule
public import B0100.Marks

@[expose] public section

namespace B0100

open Matrix

variable {G G' : Type} [Group G] [Group G']

noncomputable def pullbackEquiv (π : G' →* G) (hπ : Function.Surjective π) (H : Subgroup G) :
    G' ⧸ H.comap π ≃ G ⧸ H :=
  Equiv.ofBijective
    (Quotient.map' π fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      simpa using hab)
    ⟨by
      intro x y hxy
      induction x using QuotientGroup.induction_on with
      | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
      have : ((π a : G) : G ⧸ H) = (π b : G ⧸ H) := hxy
      rw [QuotientGroup.eq] at this ⊢
      simpa [Subgroup.mem_comap] using this,
    by
      intro z
      induction z using QuotientGroup.induction_on with
      | H g =>
      obtain ⟨a, rfl⟩ := hπ g
      exact ⟨(a : G' ⧸ H.comap π), rfl⟩⟩

theorem pullbackEquiv_mk (π : G' →* G) (hπ : Function.Surjective π) (H : Subgroup G) (a : G') :
    pullbackEquiv π hπ H (a : G' ⧸ H.comap π) = (π a : G ⧸ H) := rfl

theorem pullbackEquiv_smul (π : G' →* G) (hπ : Function.Surjective π) (H : Subgroup G) (a : G')
    (z : G' ⧸ H.comap π) : pullbackEquiv π hπ H (a • z) = π a • pullbackEquiv π hπ H z := by
  induction z using QuotientGroup.induction_on with
  | H b =>
  rw [smul_coe, pullbackEquiv_mk, pullbackEquiv_mk, smul_coe, map_mul]

theorem pullbackEquiv_symm_smul (π : G' →* G) (hπ : Function.Surjective π) (H : Subgroup G)
    (a : G') (z : G ⧸ H) :
    (pullbackEquiv π hπ H).symm (π a • z) = a • (pullbackEquiv π hπ H).symm z := by
  apply (pullbackEquiv π hπ H).injective
  rw [Equiv.apply_symm_apply, pullbackEquiv_smul, Equiv.apply_symm_apply]

theorem SolvablyEquivalent.comap {H₁ H₂ : Subgroup G} (h : SolvablyEquivalent H₁ H₂)
    (π : G' →* G) (hπ : Function.Surjective π) :
    SolvablyEquivalent (H₁.comap π) (H₂.comap π) := by
  intro K hK
  have hK' : Group.IsSolvable (K.map π) :=
    Group.isSolvable_of_surjective (π.subgroupMap_surjective K)
  obtain ⟨e, he⟩ := h _ hK'
  refine ⟨(pullbackEquiv π hπ H₁).trans (e.trans (pullbackEquiv π hπ H₂).symm), ?_⟩
  intro k hk z
  simp only [Equiv.trans_apply]
  rw [pullbackEquiv_smul, he (π k) ⟨k, hk, rfl⟩, pullbackEquiv_symm_smul]

theorem IntegrallyEquivalent.comap [Finite G] [Finite G'] {H₁ H₂ : Subgroup G}
    (h : IntegrallyEquivalent H₁ H₂) (π : G' →* G) (hπ : Function.Surjective π) :
    IntegrallyEquivalent (H₁.comap π) (H₂.comap π) := by
  classical
  have := Fintype.ofFinite (G ⧸ H₁)
  have := Fintype.ofFinite (G ⧸ H₂)
  have := Fintype.ofFinite (G' ⧸ H₁.comap π)
  have := Fintype.ofFinite (G' ⧸ H₂.comap π)
  rw [integrallyEquivalent_iff_matrix] at h ⊢
  obtain ⟨k, k', hk, hk', h1, h2⟩ := h
  let p₁ := pullbackEquiv π hπ H₁
  let p₂ := pullbackEquiv π hπ H₂
  refine ⟨k.submatrix p₂ p₁, k'.submatrix p₁ p₂, fun a y x => ?_, fun a x y => ?_, ?_, ?_⟩
  · simp only [Matrix.submatrix_apply, p₁, p₂, pullbackEquiv_smul, hk]
  · simp only [Matrix.submatrix_apply, p₁, p₂, pullbackEquiv_smul, hk']
  · rw [Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, h2, Matrix.submatrix_one_equiv]

end B0100
