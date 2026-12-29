module

public import B0188.LinearAlgebra.ReducedImage
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.TensorProduct
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Flat.Localization

@[expose] public section

noncomputable section

namespace B0188

open Matrix Module IsLocalRing IsDiscreteValuationRing

universe u v w

variable {R : Type u} [CommRing R] [IsDomain R]
  {ι : Type v} {κ : Type w} [Fintype κ] (A : Matrix ι κ R)

theorem fractionRank_eq_rank [IsPrincipalIdealRing R] :
    (A.map (algebraMap R (FractionRing R))).rank = A.rank := by
  let K := FractionRing R
  let f : (ι → R) →ₗ[R] (ι → K) :=
    LinearMap.pi fun i => (Algebra.linearMap R K).comp (LinearMap.proj i)
  have hi : Function.Injective f := fun _ _ he =>
    funext fun i => IsFractionRing.injective R K (congrFun he i)
  let N := Submodule.span R (Set.range A.col)
  have hn : Submodule.map f N = Submodule.span R (Set.range (A.map (algebraMap R K)).col) := by
    rw [show N = Submodule.span R (Set.range A.col) from rfl, Submodule.map_span,
      ← Set.range_comp]
    rfl
  have : Module.Finite R (Submodule.span R (Set.range (A.map (algebraMap R K)).col)) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols,
    Submodule.finrank_span_eq_finrank_span R K, ← hn]
  exact (Submodule.equivMapOfInjective f hi N).finrank_eq.symm

variable [IsDiscreteValuationRing R] (s : R) (hs : Irreducible s)

include hs in
theorem dvd_mul_iff_mem_maximalIdeal_pow {a : R} {e : ℕ} (ha : Associated a (s ^ e))
    (x : R) (h : ℕ) :
    s ^ h ∣ a * x ↔ x ∈ maximalIdeal R ^ (h - e) := by
  rw [hs.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← addVal_le_iff_dvd, ← addVal_le_iff_dvd, (addVal R).map_mul,
    (addVal_eq_iff_associated _ _).mpr ha,
    hs.addVal_pow, hs.addVal_pow, hs.addVal_pow]
  cases hx : addVal R x with
  | top => simp
  | coe n =>
    rw [← Nat.cast_add, Nat.cast_le, Nat.cast_le]
    omega

variable [Fintype ι] {n : ℕ} (b : Basis.SmithNormalForm (LinearMap.range A.mulVecLin) ι n)
  (e : Fin n → ℕ) (he : ∀ i, Associated (b.a i) (s ^ e i))

include hs he in
theorem reducedImageLength_smith (h : ℕ) :
    reducedImageLength s A h = ↑(∑ i, (h - e i)) := by
  classical
  let I := fun i => maximalIdeal R ^ (h - e i)
  let T := b.bN.equivFun.toLinearMap.comp A.mulVecLin.rangeRestrict
  let g : (κ → R) →ₗ[R] (∀ i, R ⧸ I i) :=
    LinearMap.pi fun i => (I i).mkQ.comp ((LinearMap.proj i).comp T)
  have hg : Function.Surjective g := by
    intro z
    choose y hy using fun i => (I i).mkQ_surjective (z i)
    obtain ⟨x, hx⟩ := b.bN.equivFun.surjective y
    obtain ⟨w, hw⟩ := x.property
    have hw : A.mulVecLin.rangeRestrict w = x := Subtype.ext hw
    have ht : T w = y := by
      change b.bN.equivFun (A.mulVecLin.rangeRestrict w) = _
      rw [hw, hx]
    exact ⟨w, funext fun i => by change (I i).mkQ (T w i) = _; rw [ht, hy]⟩
  have hk : LinearMap.ker (reducedMatrixMap s A h) = LinearMap.ker g := by
    ext x
    rw [mem_ker_reducedMatrixMap, LinearMap.mem_ker, funext_iff]
    let m := A.mulVecLin.rangeRestrict x
    have hc (i : Fin n) : b.bM.equivFun (A *ᵥ x) (b.f i) = b.a i * T x i := by
      change b.bM.repr (m : ι → R) (b.f i) = b.a i * b.bN.repr m i
      rw [b.repr_apply_embedding_eq_repr_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hz (i : Fin n) : g x i = 0 ↔ s ^ h ∣ b.a i * T x i := by
      rw [dvd_mul_iff_mem_maximalIdeal_pow s hs (he i)]
      exact Submodule.Quotient.mk_eq_zero _
    constructor
    · rintro ⟨y, hy⟩ i
      apply (hz i).mpr
      rw [← hc, hy, map_smul]
      exact ⟨_, rfl⟩
    · intro hx
      have hd (j : ι) : s ^ h ∣ b.bM.equivFun (A *ᵥ x) j := by
        by_cases hj : j ∈ Set.range b.f
        · obtain ⟨i, rfl⟩ := hj
          rw [hc]
          exact (hz i).mp (hx i)
        change s ^ h ∣ b.bM.repr (m : ι → R) j
        rw [b.repr_eq_zero_of_notMem_range m hj]
        exact dvd_zero _
      choose y hy using hd
      refine ⟨b.bM.equivFun.symm y, b.bM.equivFun.injective ?_⟩
      rw [map_smul, LinearEquiv.apply_symm_apply]
      exact funext hy
  rw [reducedImageLength, ← (reducedMatrixMap s A h).quotKerEquivRange.length_eq,
    hk, (g.quotKerEquivOfSurjective hg).length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => length_quotient_pow_maximalIdeal R _

end B0188
