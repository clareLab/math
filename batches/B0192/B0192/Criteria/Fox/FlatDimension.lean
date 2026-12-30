module

public import B0192.Criteria.FlatDimension
public import B0192.Criteria.Fox.Theorems

public section

namespace B0192

open MonoidAlgebra

universe u

variable {G k M α J : Type u} [Group G] [Field k]
  [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M]

theorem flatDimension_of_triangular_boundary (H : Subgroup G) [H.Normal]
    (E : DivRep ((groupAlgebra k H).sub ⊤)) (hE : (groupAlgebra k H).IsHughesFree ⊤ E)
    (hg : IsLocallyIndicable G)
    (b : Module.Basis α (MonoidAlgebra k G) M)
    (δ : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
    (hδ : ∀ x, x ∈ δ.range ↔ MonoidAlgebra.lift k k G 1 x = 0)
    (z : J → M) (hz : δ.ker = Submodule.span (MonoidAlgebra k G) (Set.range z))
    (h : ∀ S : Finset J, S.Nonempty → ∃ j ∈ S,
      ∃ P : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G,
        P (z j) ≠ 0 ∧ ∀ i ∈ S, i ≠ j → P (z i) = 0) :
    HasRightFlatDimensionLEOne (groupAlgebraMap H E) := by
  classical
  let φ := groupAlgebraMap H E
  have hi : Function.Injective φ := fun _ _ h' => congrArg Subtype.val (hE.2.1 h')
  apply flatDimension_of_independent_resolution φ hi
  intro V _ _
  let _ : Module k V := Module.compHom V (algebraMap k (MonoidAlgebra k H))
  have : IsScalarTower k (MonoidAlgebra k H) V := by
    constructor
    intro a b v
    rw [Algebra.smul_def, mul_smul]
    rfl
  let ι := Module.Free.ChooseBasisIndex k V
  let v := Module.Free.chooseBasis k V
  obtain ⟨B, hB⟩ := exists_diagonal_basis_regular H v
  obtain ⟨A, _⟩ := exists_diagonal_basis_restrict H b v
  let C := (⊥ : Subgroup G)
  let L := C.map (QuotientGroup.mk' H)
  let κ := ((G ⧸ H) ⧸ L) × ι
  let U := ((G ⧸ H) × ι) →₀ E.D
  let P := (M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
  let w (a : J × κ) := diagonalTensor H k
    (of k G (rightRepresentative H a.2.1.out⁻¹) • z a.1) (v a.2.2)
  let d := Finsupp.linearCombination (MonoidAlgebra k H) w
  let l (p : P) := (scalarCoordinates B φ).comp (diagonalMap H V p)
  let e : (diagonalRepresentation H k M V).asModule →ₛₗ[φ] (P → U) :=
    { toFun := fun x p => l p x
      map_add' := fun x y => funext fun p => map_add (l p) x y
      map_smul' := fun r x => funext fun p => map_smulₛₗ (l p) r x }
  refine ⟨_, _, (J × κ) →₀ MonoidAlgebra k H, P → U, J × κ,
    _, _, _, _, _, _, _, _, Module.Projective.of_basis B, Module.Projective.of_basis A,
    Finsupp.basisSingleOne, diagonalAugmentation H V, diagonalMap H V δ, d, e,
    diagonalAugmentation_surjective H, diagonalMap_range H V δ hδ,
    diagonal_orbit_family H v δ z hz, ?_⟩
  simp only [Finsupp.coe_basisSingleOne, d, Finsupp.linearCombination_single, one_smul]
  apply linearIndependent_of_fiber_projection
  intro S hs
  obtain ⟨j, hj, p, hp, h0⟩ := h S hs
  refine ⟨j, hj, p, ?_, ?_⟩
  · let t := p (z j)
    have ht : t.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hp)
    have heq : p (z j) = ∑ g ∈ t.coeff.support, t.coeff g • of k G g := by
      simpa only [Finsupp.sum, of_apply, smul_single, smul_eq_mul, mul_one] using!
        (sum_coeff_single t).symm
    let _ := Fintype.ofFinite C
    have hh : ∑ c : C, of k G c.val • z j = z j := by
      rw [Fintype.sum_unique]
      change of k G 1 • z j = z j
      rw [map_one, one_smul]
    have hl := linearIndependent_diagonal_boundary H v B hB E C (fun _ hc _ => hc)
      hE (MonoidHom.id G) hg _ ht id (fun _ _ _ _ h' => h') t.coeff
      (fun _ h' => Finsupp.mem_support_iff.mp h') p (z j) heq
    dsimp only at hl
    rw [hh] at hl
    exact hl
  intro a ha hn i
  change scalarCoordinates B φ (diagonalMap H V p (w (a, i))) = 0
  unfold w
  rw [diagonalMap_apply, map_smul p, h0 a ha hn, smul_zero, map_zero,
    LinearMap.zero_apply, map_zero]

theorem flatDimension_of_fox_derivatives {I : Type u}
    (p : FreeGroup I →* G) (w : J → FreeGroup I) (hs : Function.Surjective p)
    (hp : p.ker = Subgroup.normalClosure (Set.range w)) (hg : IsLocallyIndicable G)
    (h : ∀ S : Finset J, S.Nonempty → ∃ j ∈ S, ∃ d : FreeGroup I → MonoidAlgebra k G,
      (∀ a b, d (a * b) = d a + of k G (p a) * d b) ∧
        d (w j) ≠ 0 ∧ ∀ i ∈ S, i ≠ j → d (w i) = 0)
    (H : Subgroup G) [H.Normal] (E : DivRep ((groupAlgebra k H).sub ⊤))
    (hE : (groupAlgebra k H).IsHughesFree ⊤ E) :
    HasRightFlatDimensionLEOne (groupAlgebraMap H E) := by
  let b := Finsupp.basisSingleOne (ι := I) (R := MonoidAlgebra k G)
  let δ := b.constr k (fun i => of k G (p (FreeGroup.of i)) - 1)
  have hv (i) : δ (b i) = of k G (p (FreeGroup.of i)) - 1 := b.constr_basis _ _ i
  obtain ⟨d, h1, ho, hd⟩ := exists_fox_derivative (k := k) p b
  have hz : δ.ker = Submodule.span (MonoidAlgebra k G) (Set.range (d ∘ w)) := by
    rw [ker_boundary_eq_span p b δ hv d h1 ho hd hs hp, Set.range_comp]
  apply flatDimension_of_triangular_boundary H E hE hg b δ
    (mem_range_boundary_iff p b hs δ hv) _ hz
  intro S hS
  obtain ⟨j, hj, D, hD, hn, h0⟩ := h S hS
  let P := b.constr k fun i => D (FreeGroup.of i)
  have hP : P ∘ d = D := by
    refine fox_derivative_ext (p := p) (k := k) ?_ hD ?_
    · intro x y
      simp only [Function.comp_apply, hd, map_add, map_smul]
    · intro i
      rw [Function.comp_apply, ho]
      exact b.constr_basis _ _ i
  exact ⟨j, hj, P, fun hz' => hn ((congrFun hP _).symm.trans hz'),
    fun i hi hi' => (congrFun hP _).trans (h0 i hi hi')⟩

end B0192
