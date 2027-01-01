module

public import B0198.Arithmetic.PrincipalResidues

@[expose] public section

namespace B0198.Arithmetic

open NumberField mixedEmbedding fundamentalCone NumberField.Units
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {m J L : IntegralIdeal K}

noncomputable def rayIdealSublevel (m J : IntegralIdeal K) (Y : ℝ) :=
  (idealsUpTo K Y).filter fun I => True ∧ rayEquivalent m I J

noncomputable def coneGenerators (m J L : IntegralIdeal K) (Y : ℝ) : Set (𝓞 K) :=
  {x | mixedEmbedding K x.val ∈ fundamentalCone K ∧
    ∃ I ∈ rayIdealSublevel m J Y, (I * L).val = Ideal.span {x}}

theorem rayEquivalent.class_eq {I : IntegralIdeal K} (h : rayEquivalent m I J) :
    ClassGroup.mk0 I = ClassGroup.mk0 J := by
  obtain ⟨x, y, hx, hy, _, _, _, he⟩ := h
  exact ClassGroup.mk0_eq_mk0_iff.mpr ⟨x, y, hx, hy, he⟩

noncomputable def coneEquiv (K : Type*) [Field K] [NumberField K] :
    {x : 𝓞 K // mixedEmbedding K x.val ∈ fundamentalCone K} ≃
      {I : IntegralIdeal K // I.val.IsPrincipal} × torsion K :=
  let f : {x : 𝓞 K // mixedEmbedding K x.val ∈ fundamentalCone K} → integerSet K :=
    fun x => ⟨mixedEmbedding K x.val.val, mem_integerSet.mpr ⟨x.property, x.val, rfl⟩⟩
  (Equiv.ofBijective f (by
    constructor
    · intro x y he
      exact Subtype.ext (RingOfIntegers.coe_injective
        ((mixedEmbedding K).injective (congrArg Subtype.val he)))
    · rintro ⟨z, hz⟩
      obtain ⟨hc, x, rfl⟩ := mem_integerSet.mp hz
      exact ⟨⟨x, hc⟩, rfl⟩)).trans (integerSetEquiv K)

theorem coneEquiv_span (x : {x : 𝓞 K // mixedEmbedding K x.val ∈ fundamentalCone K}) :
    (coneEquiv K x).1.val.val = Ideal.span {x.val} := by
  let h := mem_integerSet.mpr ⟨x.property, x.val, rfl⟩
  change (integerSetEquiv K ⟨mixedEmbedding K x.val.val, h⟩).1.val.val = _
  rw [integerSetEquiv_apply_fst, preimageOfMemIntegerSet_mixedEmbedding]

noncomputable def generatorEquiv (hL : ClassGroup.mk0 J * ClassGroup.mk0 L = 1)
    (m : IntegralIdeal K) (Y : ℝ) :
    (rayIdealSublevel m J Y × torsion K) ≃ coneGenerators m J L Y := by
  let C := {x : 𝓞 K // mixedEmbedding K x.val ∈ fundamentalCone K}
  let f (z : rayIdealSublevel m J Y × torsion K) : C :=
    (coneEquiv K).symm (⟨z.1.val * L, by
      have he := (Finset.mem_filter.mp z.1.property).2.2.class_eq
      apply (ClassGroup.mk0_eq_one_iff (z.1.val * L).property).mp
      change ClassGroup.mk0 (z.1.val * L) = 1
      rw [map_mul, he, hL]⟩, z.2)
  have he (z) : (coneEquiv K (f z)).1.val = z.1.val * L ∧
      (coneEquiv K (f z)).2 = z.2 := by simp [f]
  have hg (z) : (f z).val ∈ coneGenerators m J L Y := by
    refine ⟨(f z).property, z.1.val, z.1.property, ?_⟩
    rw [← (he z).1, coneEquiv_span]
  refine Equiv.ofBijective (fun z => ⟨(f z).val, hg z⟩) ⟨?_, ?_⟩
  · intro z w h
    have hh : f z = f w :=
      Subtype.ext (congrArg (fun x : coneGenerators m J L Y => x.val) h)
    apply Prod.ext
    · apply Subtype.ext
      apply mul_right_cancel (b := L)
      rw [← (he z).1, ← (he w).1, hh]
    · rw [← (he z).2, ← (he w).2, hh]
  · rintro ⟨x, hx, I, hi, hI⟩
    let y : C := ⟨x, hx⟩
    let z : rayIdealSublevel m J Y × torsion K := (⟨I, hi⟩, (coneEquiv K y).2)
    have hh : f z = y := by
      apply (coneEquiv K).injective
      apply Prod.ext
      · apply Subtype.ext
        rw [(he z).1]
        apply Subtype.ext
        rw [coneEquiv_span]
        exact hI
      · exact (he z).2
    exact ⟨z, Subtype.ext (congrArg (fun t : C => t.val) hh)⟩

end B0198.Arithmetic
