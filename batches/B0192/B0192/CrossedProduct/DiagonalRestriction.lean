module

public import B0192.CrossedProduct.DiagonalBasis
public import B0192.CrossedProduct.InducedTranslation

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

variable {k G : Type*} [Field k] [Group G] (H : Subgroup G)
  {M V : Type*} [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M]
  [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k H) V]
  [IsScalarTower k (MonoidAlgebra k H) V]
  {α ι : Type*}

theorem bijective_rightRepresentative_mul :
    Function.Bijective fun y : H × (G ⧸ H) => y.1.val * rightRepresentative H y.2 := by
  constructor
  · rintro ⟨h, x⟩ ⟨l, y⟩ he
    change h.val * rightRepresentative H x = l.val * rightRepresentative H y at he
    have hxy : x = y := by
      apply rightRepresentative_injective
      have hh := congrArg (fun z => h.val⁻¹ * z * (rightRepresentative H y)⁻¹) he
      rw [inv_mul_cancel_left, ← mul_assoc, mul_inv_cancel_right] at hh
      rw [hh]
      exact H.mul_mem (H.inv_mem h.2) l.2
    subst y
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  · intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (s := H) g⁻¹
    refine ⟨(h, ↑g⁻¹), ?_⟩
    change h.val * (↑g⁻¹ : G ⧸ H).out⁻¹ = g
    rw [hh, mul_inv_rev, inv_inv, mul_inv_cancel_left]

theorem exists_diagonal_basis_restrict (b : Module.Basis α (MonoidAlgebra k G) M)
    (v : Module.Basis ι k V) :
    ∃ B : Module.Basis (((G ⧸ H) × α) × ι) (MonoidAlgebra k H)
        (diagonalRepresentation H k M V).asModule,
      ∀ a i, B (a, i) =
        diagonalTensor H k (of k G (rightRepresentative H a.1) • b a.2) (v i) := by
  let e := (Equiv.prodAssoc H (G ⧸ H) α).symm.trans
    ((Equiv.ofBijective _ (bijective_rightRepresentative_mul H)).prodCongr (Equiv.refl α))
  let c := ((MonoidAlgebra.basis G k).smulTower b).reindex e.symm
  apply exists_diagonal_basis H _ v c
  rintro h ⟨x, j⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.smulTower_apply]
  change of k G (h.val * rightRepresentative H x) • b j =
    of k G h.val • of k G (rightRepresentative H x) • b j
  rw [map_mul, mul_smul]

theorem exists_diagonal_basis_regular (v : Module.Basis ι k V) :
    ∃ B : Module.Basis ((G ⧸ H) × ι) (MonoidAlgebra k H)
        (diagonalRepresentation H k (MonoidAlgebra k G) V).asModule,
      ∀ a i, B (a, i) = diagonalTensor H k (of k G (rightRepresentative H a)) (v i) := by
  let e := Equiv.ofBijective _ (bijective_rightRepresentative_mul H)
  let c := (MonoidAlgebra.basis G k).reindex e.symm
  apply exists_diagonal_basis H _ v c
  intro h x
  rw [Module.Basis.reindex_apply, Equiv.symm_symm]
  change of k G (h.val * rightRepresentative H x) = of k G h.val * _
  rw [map_mul]

end B0192
