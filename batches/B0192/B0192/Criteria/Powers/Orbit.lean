module

public import B0192.Criteria.DiagonalFamily
public import B0192.CrossedProduct.PowerBoundary

@[expose] public section

namespace B0192

open MonoidAlgebra

theorem linearIndependent_sigma_of_projection {D J P U : Type*} {I : J → Type*}
    [DivisionRing D] [AddCommGroup U] [Module D U] (f : (Σ j, I j) → P → U)
    (h : ∀ S : Finset J, S.Nonempty → ∃ j ∈ S, ∃ p : P,
      LinearIndependent D (fun i => f ⟨j, i⟩ p) ∧ ∀ a ∈ S, a ≠ j → ∀ i, f ⟨a, i⟩ p = 0) :
    LinearIndependent D f := by
  classical
  rw [linearIndependent_iff']
  intro s c hc x hx
  by_contra hn
  let t := s.filter fun y => c y ≠ 0
  have ht : x ∈ t := Finset.mem_filter.mpr ⟨hx, hn⟩
  obtain ⟨j, hj, p, hi, hz⟩ := h (t.image Sigma.fst) ⟨_, Finset.mem_image_of_mem _ ht⟩
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hj
  let r := t.filter fun z => z.1 = j
  have hr : y ∈ r := Finset.mem_filter.mpr ⟨hy, he⟩
  have hrep (z : r) : ∃ i : I j, Sigma.mk j i = z.val := by
    obtain ⟨⟨a, i⟩, h⟩ := z
    have haj : a = j := (Finset.mem_filter.mp h).2
    subst a
    exact ⟨i, rfl⟩
  choose i heq using hrep
  have hu : Function.Injective i := fun a b hab =>
    Subtype.ext ((heq a).symm.trans ((congrArg (Sigma.mk j) hab).trans (heq b)))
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
  change c z.val • f ⟨j, i z⟩ p = c z.val • f z.val p
  rw [heq]

universe u

variable {G k M J V ι : Type u} [Group G] [Field k] (H : Subgroup G)
  [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M]
  [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k H) V]
  [IsScalarTower k (MonoidAlgebra k H) V]

theorem diagonal_orbit_sigma [H.Normal] (v : Module.Basis ι k V)
    (δ : M →ₗ[MonoidAlgebra k G] MonoidAlgebra k G)
    (z : J → M) (hz : δ.ker = Submodule.span (MonoidAlgebra k G) (Set.range z))
    (C : J → Subgroup G) (hc : ∀ j, ∀ c ∈ C j, c ∈ H → c = 1)
    (hi : ∀ j, ∀ c : C j, of k G c.val • z j = z j) :
    let L := fun j => (C j).map (QuotientGroup.mk' H)
    (Finsupp.linearCombination (MonoidAlgebra k H) fun a : Σ j, ((G ⧸ H) ⧸ L j) × ι =>
      diagonalTensor H k (of k G (rightRepresentative H a.2.1.out⁻¹) • z a.1) (v a.2.2)).range =
        (diagonalMap H V δ).ker := by
  intro L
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
  let x := fun a : (G ⧸ H) ⧸ L j => a.out⁻¹
  rw [← span_diagonal_orbit H v (z j) x (C j)
    (bijective_rightTranslate H (C j) (hc j)).2 (hi j)]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨⟨j, i⟩, rfl⟩

end B0192
