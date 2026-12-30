module

public import B0192.CrossedProduct.DiagonalCoherence
public import B0192.CrossedProduct.VirtualFreeness

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

universe u

variable {G k M α : Type u} [Group G] [Field k]
  [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M]
  (H : Subgroup G) (he : (groupAlgebra k H).HasHughesFree ⊤)
  (b : Module.Basis α (MonoidAlgebra k G) M)
  (δ : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
  (hδ : ∀ x, x ∈ δ.range ↔ MonoidAlgebra.lift k k G 1 x = 0)

include b he hδ

theorem isLeftCoherent_of_injective_boundary (hz : δ.ker = ⊥) :
    IsLeftCoherent (MonoidAlgebra k H) := by
  classical
  obtain ⟨E, hE⟩ := he
  let φ := groupAlgebraMap H E
  let _ : Module (MonoidAlgebra k H) E.D := Module.compHom E.D φ
  have hi : Function.Injective φ := fun _ _ h => congrArg Subtype.val (hE.2.1 h)
  apply isLeftCoherent_of_independent_boundary φ hi (fun _ _ => rfl)
  intro J _
  let V := (MonoidAlgebra k H) ⧸ J
  let v := Module.Free.chooseBasis k V
  obtain ⟨B, _⟩ := exists_diagonal_basis_regular H v
  obtain ⟨A, _⟩ := exists_diagonal_basis_restrict H b v
  refine ⟨_, _, PEmpty.{u+1} →₀ MonoidAlgebra k H, E.D, PEmpty.{u+1},
    _, _, _, _, _, _, _, _, Module.Projective.of_basis B, Module.Projective.of_basis A,
    Finsupp.basisSingleOne, diagonalAugmentation H V, diagonalMap H V δ, 0, 0,
    diagonalAugmentation_surjective H, diagonalMap_range H V δ hδ, ?_, ?_⟩
  · have hin : Function.Injective (diagonalMap H V δ) :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := V) (δ.restrictScalars k)
        (show Function.Injective δ from LinearMap.ker_eq_bot.mp hz)
    exact LinearMap.range_zero.trans (LinearMap.ker_eq_bot.mpr hin).symm
  · exact linearIndependent_empty_type

theorem isLeftCoherent_of_cyclic_kernel [H.Normal] (hg : IsLocallyIndicable G)
    (z : M) (hz : δ.ker = Submodule.span (MonoidAlgebra k G) {z}) :
    IsLeftCoherent (MonoidAlgebra k H) := by
  classical
  by_cases h : z = 0
  · apply isLeftCoherent_of_injective_boundary H he b δ hδ
    rw [hz, h, Submodule.span_zero_singleton]
  obtain ⟨i, hi⟩ : ∃ i, b.coord i z ≠ 0 := by
    by_contra! h'
    exact h (b.ext_elem_iff.mpr fun i => by rw [map_zero]; exact h' i)
  let t := b.coord i z
  have ht : t.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hi)
  let C := (⊥ : Subgroup G)
  let _ := Fintype.ofFinite C
  have hh : ∑ c : C, of k G c.val • z = z := by
    rw [Fintype.sum_unique]
    change of k G 1 • z = z
    rw [map_one, one_smul]
  apply isLeftCoherent_of_diagonal_boundary H C (fun c hc _ => hc) he b δ hδ z
    (by rwa [hh]) (MonoidHom.id G) hg _ ht id (fun _ _ _ _ h => h) t.coeff
    (fun _ h => Finsupp.mem_support_iff.mp h) (b.coord i)
  simpa only [Finsupp.sum, of_apply, smul_single, smul_eq_mul, mul_one, id_eq] using!
    (sum_coeff_single t).symm

end B0192
