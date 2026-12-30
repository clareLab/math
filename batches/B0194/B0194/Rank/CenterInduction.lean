module

public import B0194.Rank.FiniteCenter
public import B0194.Rank.InducedKernel
public import B0194.Rank.LocalTransfer

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace
open scoped InnerProductSpace InnerProduct Classical

universe u

variable {ι κ G H : Type*} [Group G] [Group H] [Fintype ι] [Fintype κ]
  {k : Subfield ℂ} {f : H →* G} (hf : Function.Injective f)

def induceCenter : L2 H →L[ℂ] L2 G :=
  (conjInvariant G).topologicalClosure.starProjection ∘L l2Extend f hf

theorem induceCenter_centerTrace (x : L2 H) :
    induceCenter hf (centerTrace x) = centerTrace (l2Extend f hf x) := by
  refine ext_inner_left ℂ fun w => ?_
  have hw : l2Restrict f hf (centerTrace w) ∈ conjInvariant H := by
    intro g y
    rw [l2Restrict_apply, l2Restrict_apply, map_mul, map_mul, map_inv, centerTrace_invariant]
  have he := Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ hw)
  change ⟪w, (conjInvariant G).topologicalClosure.starProjection
    (l2Extend f hf (centerTrace x))⟫_ℂ =
    ⟪w, (conjInvariant G).topologicalClosure.starProjection _⟫_ℂ
  rw [← Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right (conjInvariant G).topologicalClosure w
      (l2Extend f hf x), inner_l2Extend_right, inner_l2Extend_right]
  change ⟪l2Restrict f hf (centerTrace w),
    (conjInvariant H).topologicalClosure.starProjection x⟫_ℂ =
    ⟪l2Restrict f hf (centerTrace w), x⟫_ℂ
  rw [← Submodule.inner_starProjection_left_eq_right, he]

omit [Fintype ι] in
theorem component_homExtend (x : L2 (ι × H)) (i : ι) :
    component i (homExtend hf ι x) = l2Extend f hf (component i x) := by
  refine lp.ext (funext fun g => ?_)
  by_cases hg : g ∈ f.range
  · obtain ⟨h, rfl⟩ := hg
    rw [l2Extend_apply_self]
    exact homExtend_apply_self hf x i h
  · rw [l2Extend_apply_of_not_mem _ _ _ _ (fun h he => hg ⟨h, he⟩)]
    exact homExtend_apply_of_not_mem hf _ i hg

theorem centerRank_map (A : Matrix ι κ (MonoidAlgebra ℂ H)) :
    centerRank (A.map (MonoidAlgebra.mapDomain f)) = induceCenter hf (centerRank A) := by
  unfold centerRank centerDimension
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [induceCenter_centerTrace, ← component_homExtend]
  congr 2
  have h := starProjection_induced_single hf (closedRange A) i
  let B := A.map (MonoidAlgebra.mapDomain f)
  have : CompleteSpace (closedRange A).1 := (closedRange A).2.1.completeSpace_coe
  have : CompleteSpace (closedRange B).1 := (closedRange B).2.1.completeSpace_coe
  rw [induced_closedRange,
    starProjection_eq_of_eq (closedRange B).2.1.submodule_topologicalClosure_eq,
    starProjection_eq_of_eq (closedRange A).2.1.submodule_topologicalClosure_eq] at h
  exact h

include hf in
theorem coeff_mapDomain_injective {R : Type*} [Semiring R] (p : MonoidAlgebra R H) (h : H) :
    (MonoidAlgebra.mapDomain f p).coeff (f h) = p.coeff h := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [MonoidAlgebra.mapDomain_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
  | single t c =>
    simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, hf.eq_iff]

theorem coeff_mapDomain_outside {R : Type*} [Semiring R] (p : MonoidAlgebra R H)
    {g : G} (hg : g ∉ f.range) : (MonoidAlgebra.mapDomain f p).coeff g = 0 := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [MonoidAlgebra.mapDomain_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      add_zero]
  | single t c =>
    simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right (show f t ≠ g from fun he => hg ⟨t, he⟩)]

theorem induceCenter_mem {x : L2 H} (hx : x ∈ centerTraceGroup k H) :
    induceCenter hf x ∈ centerTraceGroup k G := by
  suffices centerTraceGroup k H ≤
      (centerTraceGroup k G).comap (induceCenter hf).toLinearMap.toAddMonoidHom from this hx
  rw [centerTraceGroup, AddSubgroup.closure_le]
  rintro _ ⟨F, p, hF, hs, hp, ha, rfl⟩
  change induceCenter hf _ ∈ centerTraceGroup k G
  rw [induceCenter_centerTrace]
  apply AddSubgroup.subset_closure
  refine ⟨F.map f, MonoidAlgebra.mapDomain f p, ((Set.toFinite (F : Set H)).image f).to_subtype,
    ?_, ?_, ?_, ?_⟩
  · intro g hg
    by_cases h : g ∈ f.range
    · obtain ⟨b, rfl⟩ := h
      rw [Finsupp.mem_support_iff, coeff_mapDomain_injective hf] at hg
      exact ⟨b, hs b (Finsupp.mem_support_iff.mpr hg), rfl⟩
    · exact (Finsupp.mem_support_iff.mp hg (coeff_mapDomain_outside p h)).elim
  · exact (map_mul (MonoidAlgebra.mapDomainRingHom k f) p p).symm.trans
      (congrArg (MonoidAlgebra.mapDomain f) hp)
  · intro g
    by_cases h : g ∈ f.range
    · obtain ⟨b, rfl⟩ := h
      rw [← map_inv, coeff_mapDomain_injective hf, coeff_mapDomain_injective hf]
      exact ha b
    · have h' : g⁻¹ ∉ f.range := mt f.range.inv_mem_iff.mp h
      rw [coeff_mapDomain_outside p h, coeff_mapDomain_outside p h']
      simp
  · apply congrArg centerTrace
    refine lp.ext (funext fun g => ?_)
    rw [vectorOf_apply, coeff_toComplex]
    by_cases h : g ∈ f.range
    · obtain ⟨b, rfl⟩ := h
      rw [l2Extend_apply_self, vectorOf_apply, coeff_toComplex, coeff_mapDomain_injective hf]
    · rw [l2Extend_apply_of_not_mem _ _ _ _ (fun b he => h ⟨b, he⟩), coeff_mapDomain_outside p h]
      simp

theorem centerValuedAtiyah_of_local
    (h : ∀ S : Finset G, ∃ K : Subgroup G, (∀ g ∈ S, g ∈ K) ∧ CenterValuedAtiyah k K) :
    CenterValuedAtiyah k G := by
  rw [centerValuedAtiyah_iff]
  intro m n A
  obtain ⟨K, hK, B, rfl⟩ := exists_subgroup_matrix (fun K => CenterValuedAtiyah k K) h A
  have he : (B.map (MonoidAlgebra.mapDomain ((↑) : K → G))).map (toComplex k) =
      (B.map (toComplex k)).map (MonoidAlgebra.mapDomain K.subtype) :=
    Matrix.ext fun i j => toComplex_mapDomain k (B i j)
  rw [he, centerRank_map K.subtype_injective]
  exact induceCenter_mem _ ((centerValuedAtiyah_iff k).mp hK m n B)

theorem centerValuedAtiyah_unionClosed (k : Subfield ℂ) :
    UnionClosed.{u} (fun G _ => CenterValuedAtiyah k G) := by
  intro G _ S hs hc hp
  exact centerValuedAtiyah_of_local (local_of_union S hs hc hp)

theorem centerValuedAtiyah_locallyFinite (hk : IsConjugationStable k)
    (h : ∀ S : Finset G, ∃ K : Subgroup G, (∀ g ∈ S, g ∈ K) ∧ Finite K) :
    CenterValuedAtiyah k G := by
  apply centerValuedAtiyah_of_local
  intro S
  obtain ⟨K, hs, hK⟩ := h S
  let := Fintype.ofFinite K
  exact ⟨K, hs, centerValuedAtiyah_finite hk⟩

end B0194
