module

public import B0183.ProP.RankSpecialization

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w z t

variable {k : Type u} [Field k] {D : Type w} [DivisionRing D] [Algebra k D]
  {V : Type z} [AddCommGroup V] [Module D V] {a c : ℕ}

def operatorMatrixMap (A : Mat (Module.End D V) a c) : (Fin c → V) →ₗ[D] (Fin a → V) :=
  LinearMap.pi fun i => ∑ j, A i j ∘ₗ LinearMap.proj (R := D) j

theorem operatorMatrixMap_apply (A : Mat (Module.End D V) a c) (x : Fin c → V) (i : Fin a) :
    operatorMatrixMap A x i = ∑ j, A i j (x j) := by
  simp [operatorMatrixMap]

theorem card_mul_finrank_operatorMatrixMap_le {C : Type v} [Group C] [Fintype C]
    {p : ℕ} [Fact p.Prime] [CharP k p] (hC : IsPGroup p C) [FiniteDimensional D V]
    (ψ : MonoidAlgebra k C →+* Module.End D V)
    (hψ : ∀ r, ψ (algebraMap k _ r) = scalarEnd D V r)
    (A : Mat (MonoidAlgebra k C) a c) :
    Fintype.card C * Module.finrank D (LinearMap.range (operatorMatrixMap (A.map ψ))) ≤
      (regularMatrix A).rank * Module.finrank D V := by
  let ρ := ψ.toMonoidHom.comp (MonoidAlgebra.of k C)
  have he : operatorMatrixMap (A.map ψ) = modelMap ρ A := by
    apply LinearMap.ext
    intro x
    funext i
    rw [operatorMatrixMap_apply, modelMap_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_apply]
    conv_lhs => rw [eq_sum_univ_smul_single (A i j)]
    simp only [map_sum, LinearMap.sum_apply, Algebra.smul_def, map_mul, hψ]
    rfl
  rw [he]
  exact card_mul_finrank_range_modelMap_le ρ p hC A

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] [CharP k p] {X : Type t}
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

theorem exists_quotient_representation (ψ : Series k X →+* Module.End D V)
    (hψ : ∀ r, ψ (Series.C r) = scalarEnd D V r)
    (n : ℕ) (J : Finset X) (hn : ∀ f : Series k X,
      (∀ w : List X, w.length < n → (∀ x ∈ w, x ∈ J) → f.coeff w = 0) → ψ f = 0) :
    ∃ U : OpenNormalSubgroup G, ∃ θ : MonoidAlgebra k (GroupQuotient U) →+* Module.End D V,
      (∀ r, θ (algebraMap k _ r) = scalarEnd D V r) ∧
      ∀ f, θ (quotientSeriesEval ⊥ (Ideal.mem_bot.mpr (CharP.cast_eq_zero k p)) hG b U f) =
        ψ f := by
  have hp : (p : k) ∈ (⊥ : Ideal k) := Ideal.mem_bot.mpr (CharP.cast_eq_zero k p)
  obtain ⟨U, hU⟩ := exists_quotientSeriesEval_ker_le ⊥ hp hG b 1 (n + 1) (by omega) J
  let Φ := quotientSeriesEval ⊥ hp hG b U
  have hker : RingHom.ker Φ ≤ RingHom.ker ψ := by
    intro f hf
    refine RingHom.mem_ker.mpr (hn f fun w hw hJ => ?_)
    have hm := hU f (RingHom.mem_ker.mp hf) w (by omega) hJ
    rwa [pow_one, Ideal.mem_bot] at hm
  let hs := quotientSeriesEval_surjective ⊥ hp hG b U
  let θ := Φ.liftOfSurjective hs ⟨ψ, hker⟩
  have hθ : ∀ f, θ (Φ f) = ψ f := Φ.liftOfSurjective_comp_apply hs ⟨ψ, hker⟩
  refine ⟨U, θ, fun r => ?_, hθ⟩
  rw [← quotientSeriesEval_C ⊥ hp hG b U r, ← hψ r]
  exact hθ _

end B0183

namespace B0183

open Filter

universe u v w z t

variable {k : Type u} [Field k] {D : Type w} [DivisionRing D] [Algebra k D]
  {V : Type z} [AddCommGroup V] [Module D V] [FiniteDimensional D V]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] [CharP k p] {X : Type t}
  {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

omit [IsDomain R] in
theorem specializedMatrix_basisEvaluation (φ : R →+* k) {a c : ℕ} (F : Mat (Series R X) a c)
    (U : OpenNormalSubgroup G) :
    specializedMatrix φ (F.map (basisEvaluation (IsLocalRing.maximalIdeal R) hp hG b)) U =
      (F.map (Series.mapRingHom φ)).map
        (quotientSeriesEval ⊥ (Ideal.mem_bot.mpr (CharP.cast_eq_zero k p)) hG b U) := by
  have he : φ ((p : R) ^ 1) = 0 := by rw [pow_one, map_natCast, CharP.cast_eq_zero k p]
  refine Matrix.ext fun i j => ?_
  simp only [specializedMatrix, Matrix.map_apply, quotientEvaluation_basisEvaluation]
  rw [mapRingHom_quotientSeriesEval_eq_eval hp hG b φ he U]
  exact Series.NilpotentFamily.eval_congr rfl _

theorem eventually_finrank_operatorMatrixMap_le (φ : R →+* k)
    (ψ : Series k X →+* Module.End D V) (hψ : ∀ r, ψ (Series.C r) = scalarEnd D V r)
    (n : ℕ) (J : Finset X) (hn : ∀ f : Series k X,
      (∀ w : List X, w.length < n → (∀ x ∈ w, x ∈ J) → f.coeff w = 0) → ψ f = 0) :
    ∀ᶠ U in (atBot : Filter (OpenNormalSubgroup G)), ∀ {a c : ℕ} (F : Mat (Series R X) a c),
      (Module.finrank D (LinearMap.range
        (operatorMatrixMap ((F.map (Series.mapRingHom φ)).map ψ))) : ℝ) ≤
          normalizedRank ((F.map (basisEvaluation (IsLocalRing.maximalIdeal R) hp hG b)).map
            (toLocalization G R)) U * Module.finrank D V := by
  classical
  obtain ⟨W, θ, hθ, he⟩ := exists_quotient_representation hG b ψ hψ n J hn
  let _ := Fintype.ofFinite (GroupQuotient W)
  filter_upwards [eventually_le_atBot W] with U hU
  intro a c F
  let A := F.map (basisEvaluation (IsLocalRing.maximalIdeal R) hp hG b)
  have heq : (specializedMatrix φ A W).map θ = (F.map (Series.mapRingHom φ)).map ψ := by
    unfold A
    rw [specializedMatrix_basisEvaluation hp hG b]
    exact Matrix.ext fun i j => he _
  have hr := card_mul_finrank_operatorMatrixMap_le (hG.isPGroup_quotient W) θ hθ
    (specializedMatrix φ A W)
  rw [heq] at hr
  have hbound := normalizedRank_specialization_le hG φ A hU
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _))
  have hc : W.toSubgroup.index = Fintype.card (GroupQuotient W) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  rw [hc, div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast Fintype.card_pos), mul_comm]
  exact_mod_cast hr

end B0183
