module

public import B0192.CrossedProduct.DiagonalBoundary
public import B0192.CrossedProduct.IndependentBoundary

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

universe u

variable {G k M α : Type u} [Group G] [Field k]
  [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M] {I Q : Type*} [Group Q]

omit [Module k M] [IsScalarTower k (MonoidAlgebra k G) M] in
theorem invariant_subgroup_sum (C : Subgroup G) [Fintype C] (z : M) (h : C) :
    of k G h.val • (∑ c : C, of k G c.val • z) = ∑ c : C, of k G c.val • z := by
  rw [Finset.smul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun c => by
    rw [← mul_smul, ← map_mul]
    rfl

theorem isLeftCoherent_of_diagonal_boundary (H C : Subgroup G) [H.Normal] [Fintype C]
    (hc : ∀ c ∈ C, c ∈ H → c = 1) (he : (groupAlgebra k H).HasHughesFree ⊤)
    (b : Module.Basis α (MonoidAlgebra k G) M)
    (δ : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
    (hδ : ∀ x, x ∈ δ.range ↔ MonoidAlgebra.lift k k G 1 x = 0)
    (z : M) (hz : δ.ker = Submodule.span (MonoidAlgebra k G) {∑ c : C, of k G c.val • z})
    (π : G →* Q) (hq : IsLocallyIndicable Q) (S : Finset I) (hs : S.Nonempty)
    (g : I → G) (hg : Set.InjOn (π ∘ g) S) (a : I → k) (ha : ∀ i ∈ S, a i ≠ 0)
    (P : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
    (hp : P z = ∑ i ∈ S, a i • of k G (g i)) : IsLeftCoherent (MonoidAlgebra k H) := by
  classical
  obtain ⟨E, hE⟩ := he
  let φ : MonoidAlgebra k H →+* E.D := (groupAlgebra k H).totalMap E
  let _ : Module (MonoidAlgebra k H) E.D := Module.compHom E.D φ
  have hi : Function.Injective φ := fun _ _ h => congrArg Subtype.val (hE.2.1 h)
  apply isLeftCoherent_of_independent_boundary φ hi (fun _ _ => rfl)
  intro J _
  let V := (MonoidAlgebra k H) ⧸ J
  let ι := Module.Free.ChooseBasisIndex k V
  let v := Module.Free.chooseBasis k V
  obtain ⟨B, hB⟩ := exists_diagonal_basis_regular H v
  obtain ⟨A, _⟩ := exists_diagonal_basis_restrict H b v
  let L := C.map (QuotientGroup.mk' H)
  let κ := ((G ⧸ H) ⧸ L) × ι
  let m := ∑ c : C, of k G c.val • z
  let d := Finsupp.linearCombination (MonoidAlgebra k H) fun j : κ =>
    diagonalTensor H k (of k G (rightRepresentative H j.1.out⁻¹) • m) (v j.2)
  let l := (scalarCoordinates B φ).comp (diagonalMap H V P)
  refine ⟨_, _, κ →₀ MonoidAlgebra k H, ((G ⧸ H) × ι) →₀ E.D, κ,
    _, _, _, _, _, _, _, _, Module.Projective.of_basis B, Module.Projective.of_basis A,
    Finsupp.basisSingleOne, diagonalAugmentation H V, diagonalMap H V δ, d, l,
    diagonalAugmentation_surjective H, diagonalMap_range H V δ hδ, ?_, ?_⟩
  · exact diagonal_orbit_ker H v m C hc (invariant_subgroup_sum C z) δ hz
  · simp only [Finsupp.coe_basisSingleOne, d, Finsupp.linearCombination_single, one_smul]
    exact linearIndependent_diagonal_boundary H v B hB E C hc hE π hq S hs g hg a ha P z hp

end B0192
