module

public import B0193.Arithmetic.WeightedInertiaBound
public import B0193.Arithmetic.UnramifiedModule
public import B0193.Algebra.CokernelComparison
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

private theorem conjugation_trace {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (J : Subgroup G) [J.Normal]
    [CompactSpace J] (S : Set J) (τ : G) (r : ℕ)
    (hs : ∀ x ∈ S, MulAut.conjNormal τ x ∈ S) :
    let W := abelianProPModule p S
    let w := fun x : J => (Additive.ofMul (QuotientGroup.mk x) : W)
    ∀ μ : Module (PadicInt p) W, letI := μ
      ContinuousSMul (PadicInt p) W →
      ∃ F : Module.End (PadicInt p) W, Continuous F ∧
        (∀ x : J, F (w x) = w (MulAut.conjNormal τ x)) ∧
        ∀ x : J, (∑ i ∈ Finset.range r, F ^ i) (w x) =
          ∑ i ∈ Finset.range r, w (MulAut.conjNormal (τ ^ i) x) := by
  intro W w μ cμ
  let : Module (PadicInt p) W := μ
  let : ContinuousSMul (PadicInt p) W := cμ
  let N := abelianProPKernel p S
  let : TotallySeparatedSpace (J ⧸ N) := (abelian_pro_p_quotient p J S).2.2.2.1
  let : T2Space W := inferInstanceAs (T2Space (J ⧸ N))
  let β := (MulAut.conjNormal τ : MulAut J).toMonoidHom
  have cb : Continuous β :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  obtain ⟨b, ⟨c, h⟩, _⟩ := (abelian_pro_p_map p J J S S β cb hs).2
  obtain ⟨F, cf, hf⟩ := linear_of_continuous p (M := W) (W := W) b c
  have hw (x : J) : F (w x) = w (MulAut.conjNormal τ x) :=
    (hf _).trans (congrArg Additive.ofMul (h x))
  refine ⟨F, cf, hw, fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  clear hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, hw, pow_succ', map_mul]
    rfl

private theorem trace_power {G : Type} [Group G] (J : Subgroup G) [J.Normal]
    (τ : G) (x : J) (i : ℕ) :
    (MulAut.conjNormal (τ ^ i) x).val = (MulAut.conj τ).toMonoidHom^[i] x.val := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', map_mul, Function.iterate_succ_apply', ← ih]
    rfl

theorem relative_trace_comparison : Statements.RelativeTraceComparison := by
  intro p d hp K Ω _ _ _ _ _ π cπ J _ cJ G W Y τ r hr hτ μ cμ ν cν f hf hfg
  let S := relativeRelations π J
  let T := J.subtype ⁻¹' ordinaryRelations K Ω
  let N := abelianProPKernel p S
  let w := fun x : J => (Additive.ofMul (QuotientGroup.mk x) : W)
  let y := fun x : J => (Additive.ofMul (QuotientGroup.mk x) : Y)
  let : CompactSpace J := isCompact_iff_compactSpace.mp cJ.isCompact
  let : TotallySeparatedSpace (J ⧸ N) := (abelian_pro_p_quotient p J S).2.2.2.1
  let : T2Space W := inferInstanceAs (T2Space (J ⧸ N))
  let : Module (PadicInt p) W := μ
  let : ContinuousSMul (PadicInt p) W := cμ
  let : Module (PadicInt p) Y := ν
  let : ContinuousSMul (PadicInt p) Y := cν
  have sw : Function.Surjective w := Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective N)
  have sy : Function.Surjective y :=
    Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective (abelianProPKernel p T))
  have ht (x : J) (hx : x ∈ T) : MulAut.conjNormal τ x ∈ T :=
    ordinary_conjugation K Ω x.val τ hx
  have hs (x : J) (hx : x ∈ S) : MulAut.conjNormal τ x ∈ S := by
    refine ⟨?_, ht x hx.2⟩
    change π (τ * x.val * τ⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hx.1, mul_one, mul_inv_cancel]
  obtain ⟨F, cf, hw, hF⟩ := conjugation_trace J S τ r hs μ cμ
  obtain ⟨H, _, _, hH⟩ := conjugation_trace J T τ r ht ν cν
  let A := ∑ i ∈ Finset.range r, F ^ i
  let B := ∑ i ∈ Finset.range r, H ^ i
  have ea : relativeTraceImage p r π J τ = (LinearMap.range A).toAddSubgroup := by
    apply le_antisymm
    · unfold relativeTraceImage
      rw [AddSubgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact ⟨w x, hF x⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := sw z
      exact AddSubgroup.subset_closure ⟨x, (hF x).symm⟩
  have eb : traceImage p r J (MulAut.conj τ).toMonoidHom =
      (LinearMap.range B).toAddSubgroup := by
    apply le_antisymm
    · unfold traceImage
      rw [AddSubgroup.closure_le]
      rintro _ ⟨x, z, hz, rfl⟩
      refine ⟨y x, (hH x).trans ?_⟩
      exact Finset.sum_congr rfl fun i _ =>
        congrArg y (Subtype.ext ((trace_power J τ x i).trans (hz i).symm))
    · rintro _ ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := sy z
      exact AddSubgroup.subset_closure
        ⟨x, fun i => MulAut.conjNormal (τ ^ i) x, trace_power J τ x, hH x⟩
  obtain ⟨μ', ⟨cμ', u⟩, _⟩ := abelian_relation_kernel p J S T (fun _ hx => hx.2)
  have eμ : μ' = μ := continuous_module_eq p W μ' cμ' μ cμ
  subst μ'
  obtain ⟨b, _, sb, hb, hk⟩ := u ν cν
  have ef : b = f := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := sw z
    exact (hb x).trans (hf x).symm
  subst b
  have fixed : LinearMap.ker f ≤ LinearMap.ker (F - LinearMap.id) := by
    change (LinearMap.ker f : Set W) ⊆ (LinearMap.ker (F - LinearMap.id) : Set W)
    rw [hk]
    apply closure_minimal _ (isClosed_eq (cf.sub continuous_id) continuous_const)
    change Submodule.span (PadicInt p) (w '' T) ≤ LinearMap.ker (F - LinearMap.id)
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change F (w x) - w x = 0
    rw [hw, sub_eq_zero]
    by_cases hz : π x.val = 1
    · have hzero (z : J) (h : z ∈ S) : w z = 0 :=
        congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr
          ((abelian_pro_p_quotient p J S).2.1 h))
      exact (hzero _ (hs x ⟨hz, hx⟩)).trans (hzero x ⟨hz, hx⟩).symm
    have hu : x.val ∈ finiteInertia K Ω := Or.resolve_right hx fun h =>
      hz ((real_splitting K Ω x.val h).2 _ π)
    obtain ⟨P, hm, hi⟩ := hu
    have hxI : x.val ∈ P.inertia G := Ideal.mem_inertia.mpr hi
    have hmem : (p : integralClosure ℤ Ω) ∈ P := by
      by_contra hn
      have ht' : π x.val ∈ (P.inertia G).map π := ⟨_, hxI, rfl⟩
      rw [lattice_ramification p d K Ω π cπ P hn] at ht'
      exact hz ht'
    exact relative_inertia_action p d K Ω π cπ J cJ P hm τ (hτ P hm hmem) x hxI
  have hcomm (z : W) : f (A z) = B (f z) := by
    obtain ⟨x, rfl⟩ := sw z
    rw [show A (w x) = _ from hF x, map_sum, show f (w x) = y x from hf x]
    exact (Finset.sum_congr rfl fun i _ => hf _).trans (hH x).symm
  have hc : Module.Finite (PadicInt p) (Y ⧸ LinearMap.range f) := by
    rw [LinearMap.range_eq_top_of_surjective f sb]
    infer_instance
  unfold traceCokernel
  rw [ea, eb]
  refine cokernel_comparison p W Y f A B hfg hc hcomm
    ⟨r, Nat.cast_ne_zero.mpr hr.ne', ?_⟩
    ⟨1, 1, one_ne_zero, one_ne_zero, fun z => sb _⟩
  intro x hx
  have he : F x = x := sub_eq_zero.mp (fixed hx)
  have hi (i : ℕ) : (F ^ i) x = x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, he]
  exact ⟨x, by simp only [A, LinearMap.sum_apply, hi, Finset.sum_const,
    Finset.card_range, Nat.cast_smul_eq_nsmul]⟩

end B0193
