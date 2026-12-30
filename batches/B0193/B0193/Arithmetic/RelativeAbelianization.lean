module

public import B0193.Arithmetic.UnramifiedRestriction
public import B0193.Algebra.CompactImageSpan
public import B0193.Algebra.UniformDifference
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.GroupTheory.Abelianization.Defs

public section

namespace B0193

private theorem lattice_powers {p d : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (π : G →* Multiplicative (Fin d → PadicInt p)) (cπ : Continuous π)
    (J : Subgroup G) (cJ : IsClosed (J : Set G))
    (V : Subgroup J) (ho : IsOpen (V : Set J)) :
    ∃ l : ℕ, ∀ x : J, ∃ y ∈ V, π y.val = π (x.val ^ p ^ l) := by
  let : CompactSpace J := isCompact_iff_compactSpace.mp cJ.isCompact
  let A := latticeImage π J
  let u : J →* Multiplicative ↥A :=
    { toFun := fun x => .ofAdd ⟨(π x.val).toAdd, Submodule.subset_span
        ⟨x.val, x.property, rfl⟩⟩
      map_one' := Multiplicative.toAdd.injective
        (Subtype.ext (congrArg Multiplicative.toAdd (map_one π)))
      map_mul' := fun x y => Multiplicative.toAdd.injective
        (Subtype.ext (congrArg Multiplicative.toAdd (map_mul π x.val y.val))) }
  have cu : Continuous u := continuous_ofAdd.comp
    ((continuous_toAdd.comp (cπ.comp continuous_subtype_val)).subtype_mk _)
  have su : Function.Surjective u := by
    intro x
    have hx : x.toAdd.val ∈ (latticeImage π J : Set (Fin d → PadicInt p)) := x.toAdd.property
    rw [latticeImage, compact_image_span p G _ π cπ J cJ] at hx
    obtain ⟨g, hg, eg⟩ := hx
    exact ⟨⟨g, hg⟩, Multiplicative.toAdd.injective (Subtype.ext eg)⟩
  have hA : IsCompact (A : Set (Fin d → PadicInt p)) := by
    unfold A latticeImage
    rw [compact_image_span p G _ π cπ J cJ]
    exact cJ.isCompact.image (continuous_toAdd.comp cπ)
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let : T2Space (Multiplicative ↥A) := inferInstanceAs (T2Space ↥A)
  have hv : IsOpen (V.map u : Set (Multiplicative ↥A)) := by
    rw [← (cu.isClosedMap.isQuotientMap cu su).isCoinducing.isOpen_preimage]
    exact Subgroup.isOpen_mono (Subgroup.le_comap_map u V) ho
  obtain ⟨l, hl⟩ := uniform_padic_exponent (p := p) (M := ↥A) (V.map u).toAddSubgroup hv
  refine ⟨l, fun x => ?_⟩
  have hx : u (x ^ p ^ l) ∈ V.map u := by
    rw [map_pow]
    exact hl (u x).toAdd
  obtain ⟨y, hy, he⟩ := hx
  exact ⟨y, hy, Multiplicative.toAdd.injective (congrArg (fun z => z.toAdd.val) he)⟩

theorem relative_abelianization : Statements.RelativeAbelianization := by
  intro p d hp K Ω _ _ _ _ _ π cπ J cJ h N
  let G := Ω ≃ₐ[K] Ω
  let H := π.ker
  let U := unramifiedKernel K Ω p H
  let S := relativeRelations π J
  let M := abelianProPKernel p S
  let i := Subgroup.inclusion h
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  let : T2Space (Multiplicative (Fin d → PadicInt p)) :=
    inferInstanceAs (T2Space (Fin d → PadicInt p))
  have ch : IsClosed (H : Set G) := isClosed_eq cπ (continuous_const (y := 1))
  let : CompactSpace H := isCompact_iff_compactSpace.mp ch.isCompact
  let : CompactSpace J := isCompact_iff_compactSpace.mp cJ.isCompact
  obtain ⟨hn, hc, _⟩ := unramified_restriction p K Ω H ch
  let : (U.map H.subtype).Normal := hn
  let : N.Normal := Subgroup.Normal.comap hn J.subtype
  have cn : IsClosed (N : Set J) := hc.preimage continuous_subtype_val
  let : IsClosed (N : Set J) := cn
  refine ⟨cn, inferInstance, ?_⟩
  let B := J ⧸ N
  let C := (commutator B).topologicalClosure
  let : IsClosed (C : Set B) := Subgroup.isClosed_topologicalClosure _
  let q := QuotientGroup.mk' N
  let a := QuotientGroup.mk' C
  let b := a.comp q
  have cb : Continuous b := QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
  have sb : Function.Surjective b :=
    (QuotientGroup.mk'_surjective C).comp (QuotientGroup.mk'_surjective N)
  have hn' : N ≤ b.ker := by
    intro x hx
    change a (q x) = 1
    rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, map_one]
  have hs : S ⊆ N := by
    rintro x ⟨hx, ht⟩
    exact ⟨⟨x.val, hx⟩, Subgroup.mem_iInf.mpr fun k => k.property.2.2.1 ht, rfl⟩
  have hmb : M ≤ b.ker := by
    let L : ClosedSubgroup J := ⟨b.ker, isClosed_eq cb (continuous_const (y := 1))⟩
    intro x hx
    change x ∈ L.toSubgroup
    rw [ProfiniteGrp.closedSubgroup_eq_sInf_open L, Subgroup.mem_sInf]
    rintro V ⟨ho, hl⟩
    have hv : N ≤ V := hn'.trans hl
    have hcomm := (Group.Abelianization.commutator_le_ker b).trans hl
    have hu : (U : Set H) ⊆ i ⁻¹' (V : Set J) := fun y hy => hv ⟨y, hy, rfl⟩
    obtain ⟨k, hk⟩ := (abelian_pro_p_quotient p H (H.subtype ⁻¹' ordinaryRelations K Ω)).2.2.2.2
      _ (ho.preimage ci) hu
    obtain ⟨l, he⟩ := lattice_powers π cπ J cJ V ho
    let : V.Normal := Subgroup.Normal.of_commutator_le J hcomm
    let f := QuotientGroup.mk' V
    refine Subgroup.mem_iInf.mp hx ⟨V, ho, hcomm, fun _ hy => hv (hs hy), l + k, fun t => ?_⟩
    obtain ⟨y, hy, ey⟩ := he t
    let z : H := ⟨t.val ^ p ^ l * y.val⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ey, mul_inv_cancel]⟩
    have hf : f ((t ^ p ^ l * y⁻¹) ^ p ^ k) = 1 := (QuotientGroup.eq_one_iff _).mpr (hk z)
    rw [map_pow, map_mul, map_inv, show f y = 1 from (QuotientGroup.eq_one_iff _).mpr hy,
      inv_one, mul_one, ← map_pow, ← pow_mul, ← pow_add] at hf
    exact (QuotientGroup.eq_one_iff _).mp hf
  have hbm : b.ker ≤ M := by
    have hu : U ≤ M.comap i := (abelian_pro_p_map p H J
      (H.subtype ⁻¹' ordinaryRelations K Ω) S i ci (fun x hx => ⟨x.property, hx⟩)).1
    have hm : N ≤ M := by
      rintro x ⟨y, hy, ey⟩
      exact (show i y = x from Subtype.ext ey) ▸ (show i y ∈ M from hu hy)
    let : IsClosed (M : Set J) := (abelian_pro_p_quotient p J S).1
    let f := QuotientGroup.lift N (QuotientGroup.mk' M) (by
      rw [QuotientGroup.ker_mk']
      exact hm)
    have cf : Continuous f := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
      QuotientGroup.continuous_mk
    have hf : C ≤ f.ker := Subgroup.topologicalClosure_minimal _
      (Group.Abelianization.commutator_le_ker f) (isClosed_eq cf continuous_const)
    intro x hx
    have hx' : q x ∈ C := (QuotientGroup.eq_one_iff _).mp hx
    exact (QuotientGroup.eq_one_iff _).mp (show (QuotientGroup.mk x : J ⧸ M) = 1 from hf hx')
  let e := QuotientGroup.liftEquiv M sb (le_antisymm hmb hbm)
  have ce : Continuous e := (QuotientGroup.isQuotientMap_mk M).continuous_iff.mpr cb
  exact ⟨e, ce, (e.toEquiv.toHomeomorphOfContinuousClosed ce ce.isClosedMap).continuous_symm,
    fun _ => rfl⟩

end B0193
