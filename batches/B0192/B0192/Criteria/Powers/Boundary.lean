module

public import B0192.Criteria.Powers.Orbit

public section

namespace B0192

open MonoidAlgebra

universe u

variable {G k M α J Q : Type u} [Group G] [Field k] [Group Q]
  [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M]

theorem isLeftCoherent_of_norm_family (H : Subgroup G) [H.Normal]
    (he : (groupAlgebra k H).HasHughesFree ⊤)
    (b : Module.Basis α (MonoidAlgebra k G) M)
    (δ : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
    (hδ : ∀ x, x ∈ δ.range ↔ MonoidAlgebra.lift k k G 1 x = 0)
    (C : J → Subgroup G) [∀ j, Fintype (C j)]
    (hc : ∀ j, ∀ c ∈ C j, c ∈ H → c = 1) (m : J → M)
    (hz : δ.ker = Submodule.span (MonoidAlgebra k G)
      (Set.range fun j => ∑ c : C j, of k G c.val • m j))
    (π : G →* Q) (hq : IsLocallyIndicable Q)
    (h : ∀ S : Finset J, S.Nonempty → ∃ j ∈ S,
      ∃ P : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G, P (m j) ≠ 0 ∧
        Set.InjOn π ↑(P (m j)).coeff.support ∧ ∀ i ∈ S, i ≠ j → P (m i) = 0) :
    IsLeftCoherent (MonoidAlgebra k H) := by
  classical
  obtain ⟨E, hE⟩ := he
  let φ := groupAlgebraMap H E
  let _ : Module (MonoidAlgebra k H) E.D := Module.compHom E.D φ
  have hi : Function.Injective φ := fun _ _ h' => congrArg Subtype.val (hE.2.1 h')
  apply isLeftCoherent_of_independent_boundary φ hi (fun _ _ => rfl)
  intro I _
  let V := (MonoidAlgebra k H) ⧸ I
  let ι := Module.Free.ChooseBasisIndex k V
  let v := Module.Free.chooseBasis k V
  obtain ⟨B, hB⟩ := exists_diagonal_basis_regular H v
  obtain ⟨A, _⟩ := exists_diagonal_basis_restrict H b v
  let L := fun j => (C j).map (QuotientGroup.mk' H)
  let κ := fun j => ((G ⧸ H) ⧸ L j) × ι
  let U := ((G ⧸ H) × ι) →₀ E.D
  let P := (M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
  let z := fun j => ∑ c : C j, of k G c.val • m j
  let w (a : Σ j, κ j) := diagonalTensor H k
    (of k G (rightRepresentative H a.2.1.out⁻¹) • z a.1) (v a.2.2)
  let d := Finsupp.linearCombination (MonoidAlgebra k H) w
  let l (p : P) := (scalarCoordinates B φ).comp (diagonalMap H V p)
  let e : (diagonalRepresentation H k M V).asModule →ₛₗ[φ] (P → U) :=
    { toFun := fun x p => l p x
      map_add' := fun x y => funext fun p => map_add (l p) x y
      map_smul' := fun r x => funext fun p => map_smulₛₗ (l p) r x }
  refine ⟨_, _, (Σ j, κ j) →₀ MonoidAlgebra k H, P → U, Σ j, κ j,
    _, _, _, _, _, _, _, _, Module.Projective.of_basis B, Module.Projective.of_basis A,
    Finsupp.basisSingleOne, diagonalAugmentation H V, diagonalMap H V δ, d, e,
    diagonalAugmentation_surjective H, diagonalMap_range H V δ hδ,
    diagonal_orbit_sigma H v δ z hz C hc (fun j => invariant_subgroup_sum (C j) (m j)), ?_⟩
  simp only [Finsupp.coe_basisSingleOne, d, Finsupp.linearCombination_single, one_smul]
  apply linearIndependent_sigma_of_projection
  intro S hs
  obtain ⟨j, hj, p, hp, hin, h0⟩ := h S hs
  refine ⟨j, hj, p, ?_, ?_⟩
  · let t := p (m j)
    have ht : t.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hp)
    have heq : p (m j) = ∑ g ∈ t.coeff.support, t.coeff g • of k G g := by
      simpa only [Finsupp.sum, of_apply, smul_single, smul_eq_mul, mul_one] using!
        (sum_coeff_single t).symm
    exact linearIndependent_diagonal_boundary H v B hB E (C j) (hc j) hE π hq _ ht
      id hin t.coeff (fun _ h' => Finsupp.mem_support_iff.mp h') p (m j) heq
  intro a ha hn i
  change scalarCoordinates B φ (diagonalMap H V p (w ⟨a, i⟩)) = 0
  unfold w z
  simp only [diagonalMap_apply, map_smul p, map_sum p, h0 a ha hn, smul_zero,
    Finset.sum_const_zero, map_zero, LinearMap.zero_apply]

end B0192
