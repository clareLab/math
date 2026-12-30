module

public import B0193.Arithmetic.RelativeCoinvariants
public import B0193.Arithmetic.UnramifiedModule
public import B0193.Algebra.CoinvariantEndomorphisms
public import B0193.Algebra.AbelianRelationKernel
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.Separation.Connected

public section

open scoped commutatorElement

namespace B0193

private theorem trace_range {p : ℕ} [Fact p.Prime] {A M : Type}
    [AddCommGroup M] [Module (PadicInt p) M] (j : A → M) (sj : Function.Surjective j)
    (F : ℕ → Module.End (PadicInt p) M) (u : ℕ → A → A)
    (h : ∀ i x, F i (j x) = j (u i x)) (r : ℕ) :
    AddSubgroup.closure (Set.range fun x => ∑ i ∈ Finset.range r, j (u i x)) =
      (LinearMap.range (∑ i ∈ Finset.range r, F i)).toAddSubgroup := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨j x, by simp only [LinearMap.sum_apply, h]⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := sj z
    exact AddSubgroup.subset_closure ⟨x, by simp only [LinearMap.sum_apply, h]⟩

private theorem differences_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {p : ℕ} [Fact p.Prime] {D : Type} [Group D] (π : (Ω ≃ₐ[K] Ω) →* D)
    (J : Subgroup (Ω ≃ₐ[K] Ω)) (h : π.ker ≤ J)
    [Module (PadicInt p) (unramifiedModule K Ω p π.ker)]
    [ContinuousSMul (PadicInt p) (unramifiedModule K Ω p π.ker)]
    (N : Subgroup J) [N.Normal] (L : Subgroup (J ⧸ N))
    (e : Multiplicative (unramifiedModule K Ω p π.ker) ≃* L)
    (he : ∀ x : π.ker, (e (QuotientGroup.mk x)).val =
      QuotientGroup.mk (Subgroup.inclusion h x)) :
    unramifiedDifferences p π J = conjugationDifferences p e := by
  let X := unramifiedModule K Ω p π.ker
  let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
  let q := QuotientGroup.mk' N
  let i := Subgroup.inclusion h
  have hc (g : J) (x : π.ker) :
      (e (.ofAdd (j (MulAut.conjNormal g.val x) - j x))).val =
        ⁅q g, (e (.ofAdd (j x))).val⁆ := by
    rw [ofAdd_sub, map_div, Subgroup.coe_div]
    change (e (QuotientGroup.mk (MulAut.conjNormal g.val x))).val /
      (e (QuotientGroup.mk x)).val = ⁅q g, (e (QuotientGroup.mk x)).val⁆
    rw [he, he]
    change q (i (MulAut.conjNormal g.val x)) / q (i x) = ⁅q g, q (i x)⁆
    rw [← map_div, ← map_commutatorElement]
    exact congrArg q (Subtype.ext (by rw [commutatorElement_def, div_eq_mul_inv]; rfl))
  unfold unramifiedDifferences conjugationDifferences
  dsimp only
  apply congrArg Submodule.topologicalClosure
  apply congrArg (Submodule.span (PadicInt p))
  ext z
  constructor
  · rintro ⟨g, x, rfl⟩
    exact ⟨q g, e (.ofAdd (j x)), hc g x⟩
  · rintro ⟨g, y, hz⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N g
    obtain ⟨w, rfl⟩ := e.surjective y
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (unramifiedKernel K Ω p π.ker) w
    refine ⟨u, x, Multiplicative.ofAdd.injective (e.injective (Subtype.ext ?_))⟩
    exact hz.trans ((congrArg (fun t => ⁅q u, (e t).val⁆) hx.symm).trans (hc u x).symm)

theorem coinvariant_trace_comparison : Statements.CoinvariantTraceComparison := by
  intro p d hp K Ω _ _ _ _ _ π cπ J _ cJ h τ r hr μ cμ
  let G := Ω ≃ₐ[K] Ω
  let U := unramifiedKernel K Ω p π.ker
  let N := (U.map π.ker.subtype).comap J.subtype
  let S := relativeRelations π J
  let V := latticeImage π J
  let X := unramifiedModule K Ω p π.ker
  let W := abelianProPModule p S
  let : T2Space (Multiplicative (Fin d → PadicInt p)) :=
    inferInstanceAs (T2Space (Fin d → PadicInt p))
  have ch : IsClosed (π.ker : Set G) := isClosed_eq cπ (continuous_const (y := 1))
  let : CompactSpace J := isCompact_iff_compactSpace.mp cJ.isCompact
  let : CompactSpace X := (unramified_module p K Ω π.ker ch).1
  let : Module (PadicInt p) X := μ
  let : ContinuousSMul (PadicInt p) X := cμ
  let : TotallySeparatedSpace (J ⧸ abelianProPKernel p S) :=
    (abelian_pro_p_quotient p J S).2.2.2.1
  let : T2Space W := inferInstanceAs (T2Space (J ⧸ abelianProPKernel p S))
  obtain ⟨ν, ⟨cν, _⟩, _⟩ := abelian_relation_kernel p J S S (Set.Subset.refl _)
  let : Module (PadicInt p) W := ν
  let : ContinuousSMul (PadicInt p) W := cν
  obtain ⟨cn, hn, w, _, cw, hw⟩ := relative_abelianization p d K Ω π cπ J cJ h
  let : N.Normal := hn
  let : IsClosed (N : Set J) := cn
  obtain ⟨_, ρ, cρ, sρ, hρ, e, ce, he, _⟩ := relative_coinvariants p d K Ω π cπ J cJ h
  have norm := (unramified_restriction p K Ω π.ker ch).1
  let u := fun i : ℕ => (MulAut.conjNormal (τ ^ i) : MulAut J).toMonoidHom
  have hu (i : ℕ) : N ≤ N.comap (u i) :=
    fun x hx => norm.conj_mem x.val hx (τ ^ i)
  let f := fun i => QuotientGroup.map N N (u i) (hu i)
  have cf (i : ℕ) : Continuous (f i) := by
    have cu : Continuous (u i) :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    exact (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp cu)
  have hf (i : ℕ) (x : J ⧸ N) : ρ (f i x) = ρ x := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (ρ (QuotientGroup.mk (u i y))).toAdd.val = _
    rw [hρ, hρ]
    apply congrArg Multiplicative.toAdd
    change π (τ ^ i * y.val * (τ ^ i)⁻¹) = π y.val
    rw [map_mul, map_mul, map_inv, mul_comm _ (π y.val), mul_inv_cancel_right]
  obtain ⟨_, F, H, _, _, hF, result⟩ :=
    coinvariant_endomorphisms p (J ⧸ N) ↥V X W ρ cρ sρ e ce w.symm cw r hr f cf hf
  let D := conjugationDifferences p e
  let j := fun x : π.ker => D.mkQ (.ofMul (QuotientGroup.mk x))
  let b := fun x : J => (Additive.ofMul (QuotientGroup.mk x) : W)
  have sj : Function.Surjective j := D.mkQ_surjective.comp
    (Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective U))
  have sb : Function.Surjective b := Additive.ofMul.surjective.comp
    (QuotientGroup.mk'_surjective (abelianProPKernel p S))
  have Hx (i : ℕ) (x : J) : H i (b x) = b (u i x) := by
    have hb (y : J) : Additive.ofMul
        (w.symm (QuotientGroup.mk (QuotientGroup.mk' N y))) = b y :=
      congrArg Additive.ofMul (w.symm_apply_eq.mpr (hw y).symm)
    rw [← hb, ← hb]
    exact (hF i).2.2.2.1 (QuotientGroup.mk x)
  let t := fun i : ℕ => (MulAut.conjNormal (τ ^ i) : MulAut π.ker)
  have Fx (i : ℕ) (x : π.ker) : F i (j x) = j (t i x) := by
    have hx : f i (e (QuotientGroup.mk x)).val = (e (QuotientGroup.mk (t i x))).val := by
      rw [he, he]
      rfl
    have eq := (hF i).2.2.1 (e (QuotientGroup.mk x)) (e (QuotientGroup.mk (t i x))) hx
    let a := fun z : Multiplicative X => D.mkQ z.toAdd
    have H (z : Multiplicative X) : a (e.symm (e z)) = a z :=
      congrArg a (e.symm_apply_apply z)
    exact (congrArg (F i) (H (QuotientGroup.mk x))).symm.trans
      (eq.trans (H (QuotientGroup.mk (t i x))))
  unfold coinvariantTraceCokernel relativeTraceImage
  rw [differences_eq π J h N ρ.ker e he]
  change Finite ((X ⧸ D) ⧸ AddSubgroup.closure
    (Set.range fun x => ∑ i ∈ Finset.range r, j (t i x))) ↔
    Finite (W ⧸ AddSubgroup.closure (Set.range fun x => ∑ i ∈ Finset.range r, b (u i x)))
  rw [trace_range j sj F (fun i => t i) Fx r, trace_range b sb H (fun i => u i) Hx r]
  exact result

end B0193
