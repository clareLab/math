module

public import B0193.Algebra.AbelianKernelImage
public import B0193.Arithmetic.UnramifiedModule
public import B0193.Arithmetic.LatticeRamification
public import B0193.Arithmetic.OrdinaryConjugation
import Mathlib.NumberTheory.Padics.RingHoms

public section

namespace B0193

open Submodule

private theorem linear_descent {p : ℕ} [Fact p.Prime] {G U W : Type}
    [Group G] [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup U] [Module (PadicInt p) U] [TopologicalSpace U] [T2Space U]
    [ContinuousSMul (PadicInt p) U]
    [AddCommGroup W] [Module (PadicInt p) W] [TopologicalSpace W] [T2Space W]
    [ContinuousSMul (PadicInt p) W]
    (u : G → U) (v : G → W) (cu : Continuous u) (cv : Continuous v)
    (su : Function.Surjective u) (sv : Function.Surjective v)
    (hu : ∀ x y, u (x * y) = u x + u y) (hv : ∀ x y, v (x * y) = v x + v y)
    (he : ∀ x y, u x = u y → v x = v y) :
    ∃ f : U →ₗ[PadicInt p] W, Continuous f ∧ Function.Surjective f ∧ ∀ x, f (u x) = v x := by
  have su₀ := su
  choose s hs using su₀
  let a := fun x => v (s x)
  have ha (x) : a (u x) = v x := he _ _ (hs _)
  have ca : Continuous a := (cu.isClosedMap.isQuotientMap cu su).continuous_iff.mpr
    (cv.congr fun x => (ha x).symm)
  have hadd (x y) : a (x + y) = a x + a y := by
    obtain ⟨x, rfl⟩ := su x
    obtain ⟨y, rfl⟩ := su y
    rw [← hu, ha, ha, ha, hv]
  let b : U →+ W := AddMonoidHom.mk' a hadd
  have hb (r : PadicInt p) (x : U) : b (r • x) = r • b x := by
    refine PadicInt.denseRange_natCast.induction_on r
      (isClosed_eq (ca.comp (continuous_id.smul continuous_const))
        (continuous_id.smul continuous_const)) ?_
    intro n
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]
  refine ⟨{ b with map_smul' := hb }, ca, ?_, ha⟩
  intro w
  obtain ⟨x, rfl⟩ := sv w
  exact ⟨u x, ha _⟩

theorem unramified_cokernel : Statements.UnramifiedCokernel := by
  intro p d hp K Ω _ _ _ _ _ π cπ J hJ _ Y j U u S μ cμ D
  let G := Ω ≃ₐ[K] Ω
  let V := Fin d → PadicInt p
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isCompact
  let : Module (PadicInt p) Y := μ
  let : ContinuousSMul (PadicInt p) Y := cμ
  let : T2Space Y := (unramified_module p K Ω J hJ).2.1
  let N := unramifiedKernel K Ω p J
  let q : J →* Multiplicative Y := QuotientGroup.mk' N
  have cj : Continuous j := continuous_ofMul.comp QuotientGroup.continuous_mk
  let H := (π.comp J.subtype).ker
  have cH : IsClosed (H : Set J) := by
    let : T2Space (Multiplicative V) := inferInstanceAs (T2Space V)
    exact isClosed_eq (cπ.comp continuous_subtype_val) (continuous_const (y := 1))
  have hd : (D : Set Y) = j '' (H : Set J) :=
    compact_image_span p J Y q QuotientGroup.continuous_mk H cH
  have cd : IsClosed (D : Set Y) := hd.symm ▸ (cH.isCompact.image cj).isClosed
  have cu : Continuous u := (continuous_toAdd.comp (cπ.comp continuous_subtype_val)).subtype_mk _
  have su : Function.Surjective u := by
    intro x
    have hx : x.val ∈ (latticeImage π J : Set V) := x.property
    rw [latticeImage, compact_image_span p G V π cπ J hJ] at hx
    obtain ⟨g, hg, eg⟩ := hx
    exact ⟨⟨g, hg⟩, Subtype.ext eg⟩
  let v := fun x => D.mkQ (j x)
  have sv : Function.Surjective v := by
    intro w
    obtain ⟨y, rfl⟩ := D.mkQ_surjective w
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N y.toMul
    exact ⟨x, congrArg D.mkQ (congrArg Additive.ofMul hx)⟩
  have hsub (x y : J) : j (x / y) = j x - j y := congrArg Additive.ofMul (map_div q x y)
  have hu (x y : J) : u (x * y) = u x + u y := by
    apply Subtype.ext
    change (π (x.val * y.val)).toAdd = (π x.val).toAdd + (π y.val).toAdd
    rw [map_mul, toAdd_mul]
  have hv (x y : J) : v (x * y) = v x + v y := by
    have h : j (x * y) = j x + j y := congrArg Additive.ofMul (map_mul q x y)
    simp only [v, h, map_add]
  have he (x y : J) (h : u x = u y) : v x = v y := by
    have ht : π x.val = π y.val := Multiplicative.toAdd.injective (congrArg Subtype.val h)
    change D.mkQ _ = D.mkQ _
    rw [← sub_eq_zero, ← map_sub, ← hsub]
    apply (Submodule.Quotient.mk_eq_zero D).mpr
    exact subset_span ⟨x / y, show π (x.val / y.val) = 1 by rw [map_div, ht, div_self'], rfl⟩
  obtain ⟨f, cf, sf, hf⟩ :=
    linear_descent (p := p) u v cu (D.continuous_mkQ.comp cj) su sv hu hv he
  refine ⟨Module.Finite.of_surjective f sf, f, cf, sf, hf, le_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨x, rfl⟩ := su z
    have hx : j x ∈ (D : Set Y) := (Submodule.Quotient.mk_eq_zero D).mp
      ((hf x).symm.trans (LinearMap.mem_ker.mp hz))
    rw [hd] at hx
    obtain ⟨y, hy, ey⟩ := hx
    have hxy : x / y ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      apply Additive.ofMul.injective
      change j (x / y) = 0
      rw [hsub, ey, sub_self]
    let T := J.subtype ⁻¹' ordinaryRelations K Ω
    let b := π.comp J.subtype
    have hπ : (π x.val).toAdd ∈ (span (PadicInt p) ((fun t => (b t).toAdd) '' T) : Set V) := by
      rw [← abelian_kernel_image p d J T b (cπ.comp continuous_subtype_val)]
      refine ⟨x / y, hxy, ?_⟩
      change (π (x.val / y.val)).toAdd = _
      rw [map_div, show π y.val = 1 from hy, div_one]
    let L := span (PadicInt p) (u '' S)
    have hle : span (PadicInt p) ((fun t => (b t).toAdd) '' T) ≤ L.map U.subtype := by
      apply span_le.mpr
      rintro _ ⟨t, ht, rfl⟩
      change (π t.val).toAdd ∈ L.map U.subtype
      rcases ht with ⟨P, hm, ht⟩ | ht
      · have hi : t.val ∈ P.inertia G := Ideal.mem_inertia.mpr ht
        by_cases h : (p : integralClosure ℤ Ω) ∈ P
        · exact ⟨u t, subset_span ⟨t, ⟨P, hm, h, hi⟩, rfl⟩, rfl⟩
        have hmem : π t.val ∈ (P.inertia G).map π := ⟨_, hi, rfl⟩
        rw [lattice_ramification p d K Ω π cπ P h] at hmem
        rw [show π t.val = 1 from hmem, toAdd_one]
        exact zero_mem _
      · have ht' : π t.val = 1 := (real_splitting K Ω t.val ht).2 _ π
        rw [ht', toAdd_one]
        exact zero_mem _
    obtain ⟨w, hw, ew⟩ := hle hπ
    exact (show w = u x from Subtype.ext ew) ▸ hw
  · apply span_le.mpr
    rintro _ ⟨x, ⟨P, hm, _, hx⟩, rfl⟩
    have hxN : x ∈ N := Subgroup.mem_iInf.mpr fun i =>
      i.property.2.2.1 (.inl ⟨P, hm, Ideal.mem_inertia.mp hx⟩)
    have hj : j x = 0 := congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr hxN)
    apply LinearMap.mem_ker.mpr
    rw [hf]
    exact (congrArg D.mkQ hj).trans (map_zero _)

end B0193
