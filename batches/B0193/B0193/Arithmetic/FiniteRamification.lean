module

public import B0193.Arithmetic.AbsoluteInertia
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Localization.Integral

public section

open NumberField

namespace B0193

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]

theorem exists_moved_integer (g : Ω ≃ₐ[K] Ω) (hg : g ≠ 1) :
    ∃ x : integralClosure ℤ Ω, g • x ≠ x := by
  let : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  let : Algebra.IsAlgebraic ℤ Ω := IsFractionRing.comap_isAlgebraic_iff (K := ℚ) |>.mpr
    inferInstance
  let : IsFractionRing (integralClosure ℤ Ω) Ω :=
    integralClosure.isFractionRing_of_algebraic fun x hx => by simpa using hx
  by_contra! h
  have he : g.toRingEquiv.toRingHom = RingHom.id Ω :=
    IsFractionRing.ringHom_ext (A := integralClosure ℤ Ω) fun x => congrArg Subtype.val (h x)
  exact hg (AlgEquiv.ext fun x => DFunLike.congr_fun he x)

theorem finite_contractions (K : Type) [Field K] [NumberField K] [Algebra K Ω]
    (x : integralClosure ℤ Ω) (hx : x ≠ 0) :
    {v : Ideal (𝓞 K) | ∃ P : Ideal (integralClosure ℤ Ω),
      P.comap (integerEmbedding K Ω) = v ∧ x ∈ P}.Finite := by
  let I := Ideal.span {x}
  have hi : I ≠ ⊥ := by simpa [I] using hx
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.under_ne_bot ℤ hi)
  apply (Ring.HasFiniteQuotients.finite_setOfPred_mem (n : 𝓞 K)
    (Int.cast_ne_zero.mpr hn0)).subset
  rintro v ⟨P, rfl, hP⟩
  change integerEmbedding K Ω (n : 𝓞 K) ∈ P
  rw [map_intCast]
  exact (P.span_singleton_le_iff_mem.mpr hP : I ≤ P) hn

theorem finite_ramification : Statements.FiniteRamification := by
  intro K Ω _ _ _ _ _ S hs h1
  let A := integralClosure ℤ Ω
  let G := Ω ≃ₐ[K] Ω
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : ContinuousSMul G A := continuous_integral_action K Ω
  let J := {z : A × A // z.2 ≠ z.1}
  let U := fun z : J => {g : G | g • z.val.1 = z.val.2}
  have ho (z : J) : IsOpen (U z) :=
    (isOpen_discrete {z.val.2}).preimage (continuous_id.smul continuous_const)
  have hc : S ⊆ ⋃ z, U z := by
    intro g hg
    obtain ⟨x, hx⟩ := exists_moved_integer g (fun h => h1 (h ▸ hg))
    exact Set.mem_iUnion.mpr ⟨⟨(x, g • x), hx⟩, rfl⟩
  obtain ⟨s, hsub⟩ := hs.elim_finite_subcover U ho hc
  apply (s.finite_toSet.biUnion fun z _ =>
    finite_contractions K (z.val.2 - z.val.1) (sub_ne_zero.mpr z.property)).subset
  rintro v ⟨P, _, hv, g, hg, hi⟩
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hsub hg)
  obtain ⟨hm, he⟩ := Set.mem_iUnion.mp hz
  have he' : g • z.val.1 = z.val.2 := he
  refine Set.mem_biUnion hm ⟨P, hv, ?_⟩
  rw [← he']
  exact Ideal.mem_inertia.mp hi _

end B0193
