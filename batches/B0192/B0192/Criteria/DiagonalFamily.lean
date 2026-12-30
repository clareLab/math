module

public import B0192.CrossedProduct.CyclicKernel

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

theorem linearIndependent_of_fiber_projection {D J I P U : Type*} [DivisionRing D]
    [AddCommGroup U] [Module D U] (f : J × I → P → U)
    (h : ∀ S : Finset J, S.Nonempty → ∃ j ∈ S, ∃ p : P,
      LinearIndependent D (fun i => f (j, i) p) ∧ ∀ a ∈ S, a ≠ j → ∀ i, f (a, i) p = 0) :
    LinearIndependent D f := by
  classical
  rw [linearIndependent_iff']
  intro s c hc x hx
  by_contra hn
  let t := s.filter fun y => c y ≠ 0
  have ht : x ∈ t := Finset.mem_filter.mpr ⟨hx, hn⟩
  obtain ⟨j, hj, p, hi, hz⟩ := h (t.image Prod.fst) ⟨_, Finset.mem_image_of_mem _ ht⟩
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hj
  let r := t.filter fun z => z.1 = j
  have hr : y ∈ r := Finset.mem_filter.mpr ⟨hy, he⟩
  have hu : Function.Injective (fun z : r => z.val.2) := by
    intro a b hab
    exact Subtype.ext (Prod.ext (((Finset.mem_filter.mp a.2).2).trans
      (Finset.mem_filter.mp b.2).2.symm) hab)
  apply (Finset.mem_filter.mp hy).2
  refine Fintype.linearIndependent_iff.mp (hi.comp _ hu) (fun z => c z.val) ?_ ⟨y, hr⟩
  have hsum : ∑ z ∈ r, c z • f z p = ∑ z ∈ s, c z • f z p := by
    refine Finset.sum_subset (fun z hzr => (Finset.mem_filter.mp
      (show z ∈ t from (Finset.mem_filter.mp hzr).1)).1) ?_
    intro z hzs hzr
    by_cases hcz : c z = 0
    · rw [hcz, zero_smul]
    have hzt : z ∈ t := Finset.mem_filter.mpr ⟨hzs, hcz⟩
    have hne : z.1 ≠ j := fun h' => hzr (Finset.mem_filter.mpr ⟨hzt, h'⟩)
    have h0 : f z p = 0 := hz _ (Finset.mem_image_of_mem _ hzt) hne z.2
    rw [h0, smul_zero]
  have hp := congrFun hc p
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hp
  refine Eq.trans ?_ (hsum.trans hp)
  rw [← Finset.sum_coe_sort r]
  apply Finset.sum_congr rfl
  intro z _
  change c z.val • f (j, z.val.2) p = c z.val • f z.val p
  rw [← (Finset.mem_filter.mp z.2).2]

universe u

variable {G k M J V ι : Type u} [Group G] [Field k] (H : Subgroup G)
  [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M]
  [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k H) V]
  [IsScalarTower k (MonoidAlgebra k H) V]

theorem diagonalMap_ker_family (δ : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
    (z : J → M) (hz : δ.ker = Submodule.span (MonoidAlgebra k G) (Set.range z))
    (W : Submodule (MonoidAlgebra k H) (diagonalRepresentation H k M V).asModule)
    (hw : ∀ j, (diagonalMap H V (cyclicMap (R := MonoidAlgebra k G) (z j))).range ≤ W) :
    (diagonalMap H V δ).ker ≤ W := by
  let f := Finsupp.linearCombination (MonoidAlgebra k G) z
  have he : Function.Exact (f.restrictScalars k) (δ.restrictScalars k) := by
    have h : Function.Exact f δ := by
      rw [LinearMap.exact_iff, hz]
      unfold f
      rw [Finsupp.range_linearCombination]
    exact fun x => h x
  have ht : Function.Exact (diagonalMap H V f) (diagonalMap H V δ) :=
    fun x => Module.Flat.rTensor_exact V he x
  rw [LinearMap.exact_iff.mp ht]
  rintro _ ⟨x, rfl⟩
  let e := (diagonalRepresentation H k (J →₀ MonoidAlgebra k G) V).asModuleEquiv
  obtain ⟨t, rfl⟩ := e.symm.surjective x
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add]; exact W.add_mem ha hb
  | tmul m v =>
    change diagonalMap H V f (diagonalTensor H k m v) ∈ W
    rw [diagonalMap_apply]
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply]; exact W.add_mem ha hb
    | single j r =>
      apply hw j
      refine ⟨diagonalTensor H k r v, ?_⟩
      unfold f
      rw [diagonalMap_apply, Finsupp.linearCombination_single]
      rfl

theorem diagonal_orbit_family [H.Normal] (v : Module.Basis ι k V)
    (δ : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
    (z : J → M) (hz : δ.ker = Submodule.span (MonoidAlgebra k G) (Set.range z)) :
    let L := (⊥ : Subgroup G).map (QuotientGroup.mk' H)
    let x := fun a : (G ⧸ H) ⧸ L => a.out⁻¹
    (Finsupp.linearCombination (MonoidAlgebra k H) fun j : J × (((G ⧸ H) ⧸ L) × ι) =>
      diagonalTensor H k (of k G (rightRepresentative H (x j.2.1)) • z j.1) (v j.2.2)).range =
        (diagonalMap H V δ).ker := by
  intro L x
  let C := (⊥ : Subgroup G)
  rw [Finsupp.range_linearCombination]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, i⟩, rfl⟩
    have h : z j ∈ δ.ker := by
      rw [hz]
      exact Submodule.subset_span (Set.mem_range_self j)
    simp only [SetLike.mem_coe, LinearMap.mem_ker, diagonalMap_apply, map_smul,
      LinearMap.mem_ker.mp h, smul_zero, map_zero, LinearMap.zero_apply]
  apply diagonalMap_ker_family H δ z hz
  intro j
  have hh (c : C) : of k G c.val • z j = z j := by
    rw [show c.val = 1 from c.2, map_one, one_smul]
  rw [← span_diagonal_orbit H v (z j) x C
    (bijective_rightTranslate H C (fun _ hc _ => hc)).2 hh]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨(j, i), rfl⟩

end B0192
