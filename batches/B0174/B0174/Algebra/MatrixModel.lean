module

public import B0174.Algebra.Localization
public import B0174.Algebra.Reduction
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

namespace B0174

open Matrix

noncomputable section

theorem exists_centered_noether (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (hR : 3 ≤ ringKrullDim R) (n : ℕ) (φ : FreeAlgebra ℂ (Fin n) →ₐ[ℂ] R)
    (hφ : Function.Surjective φ) :
    ∃ (𝔭 : Ideal R) (_ : 𝔭.IsPrime) (c : ℕ) (g : MvPolynomial (Fin c) ℂ →ₐ[ℂ] R ⧸ 𝔭)
      (q : Fin c → FreeAlgebra ℂ (Fin n)), 3 ≤ c ∧ Function.Injective g ∧ g.Finite ∧
      (∀ i, constantTerm ℂ n (q i) = 0) ∧
        ∀ i, Ideal.Quotient.mkₐ ℂ 𝔭 (φ (q i)) = g (MvPolynomial.X i) := by
  obtain ⟨𝔭, h𝔭, c, g, hc, hinj, hfin⟩ := exists_noether_three R hR
  choose r hr using fun i : Fin c => Ideal.Quotient.mkₐ_surjective ℂ 𝔭 (g (MvPolynomial.X i))
  choose q₀ hq₀ using fun i : Fin c => hφ (r i)
  set a : Fin c → ℂ := fun i => constantTerm ℂ n (q₀ i) with ha
  set q : Fin c → FreeAlgebra ℂ (Fin n) := fun i => q₀ i - algebraMap ℂ _ (a i) with hq
  set σ : MvPolynomial (Fin c) ℂ →ₐ[ℂ] MvPolynomial (Fin c) ℂ :=
    MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (a i) with hσ
  set σ' : MvPolynomial (Fin c) ℂ →ₐ[ℂ] MvPolynomial (Fin c) ℂ :=
    MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (a i) with hσ'
  have h1 : σ'.comp σ = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i => by simp [hσ, hσ']
  have h2 : σ.comp σ' = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i => by simp [hσ, hσ']
  have hσinj : Function.Injective σ := fun x y hxy => by
    have := congrArg σ' hxy
    rwa [← AlgHom.comp_apply, h1, ← AlgHom.comp_apply, h1] at this
  have hσsurj : Function.Surjective σ := fun x => ⟨σ' x, by
    rw [← AlgHom.comp_apply, h2, AlgHom.id_apply]⟩
  refine ⟨𝔭, h𝔭, c, g.comp σ, q, hc, hinj.comp hσinj, ?_, fun i => ?_, fun i => ?_⟩
  · exact RingHom.Finite.comp hfin (RingHom.Finite.of_surjective _ hσsurj)
  · simp [hq, ha]
  · simp only [hq, map_sub, AlgHom.commutes, hq₀, hr, AlgHom.comp_apply, hσ, MvPolynomial.aeval_X,
      ← MvPolynomial.algebraMap_eq]

theorem exists_matrix_model (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (hR : 3 ≤ ringKrullDim R) (n : ℕ) (φ : FreeAlgebra ℂ (Fin n) →ₐ[ℂ] R)
    (hφ : Function.Surjective φ) :
    ∃ (c b : ℕ) (D : FreeAlgebra ℂ (Fin c))
      (Λ : Fin n → Matrix (Fin b) (Fin b) (FreeAlgebra ℂ (Fin (c + 1))))
      (q : Fin c → FreeAlgebra ℂ (Fin n)),
      3 ≤ c ∧ 1 ≤ b ∧ abelianizationMap c D ≠ 0 ∧ (∀ i, constantTerm ℂ n (q i) = 0) ∧
      (∀ x, φ x = 0 → ∀ k l, FreeAlgebra.lift ℂ Λ x k l ∈ localizationIdeal D) ∧
      ∀ i k l, (FreeAlgebra.lift ℂ Λ (q i) - Matrix.diagonal fun _ => FreeAlgebra.ι ℂ i.succ :
        Matrix (Fin b) (Fin b) (FreeAlgebra ℂ (Fin (c + 1)))) k l ∈
        localizationIdeal D := by
  classical
  obtain ⟨𝔭, h𝔭, c, g, q, hc, hinj, hfin, hq0, hqg⟩ := exists_centered_noether R hR n φ hφ
  set S := MvPolynomial (Fin c) ℂ
  set R₀ := R ⧸ 𝔭
  have : IsDomain R₀ := Ideal.Quotient.isDomain 𝔭
  let : Algebra S R₀ := g.toRingHom.toAlgebra
  have : Module.Finite S R₀ := hfin
  have hgS : ∀ s : S, algebraMap S R₀ s = g s := fun _ => rfl
  have : IsScalarTower ℂ S R₀ := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hgS, ← g.commutes r]
  set M := nonZeroDivisors S
  set T := Algebra.algebraMapSubmonoid R₀ M
  set B := Localization T
  set K := coordinateField c
  have : Module.Finite K B := Module.Finite.of_isLocalization S R₀ M
  have hT : T ≤ nonZeroDivisors R₀ := by
    rintro _ ⟨m, hm, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
    have : m = 0 := hinj (by rw [← hgS, h0, map_zero])
    exact nonZeroDivisors.ne_zero hm this
  have hRB : Function.Injective (algebraMap R₀ B) := IsLocalization.injective B hT
  have : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one (hRB (by rw [map_zero, map_one, h]))⟩⟩
  set b := Module.finrank K B
  have hb : 1 ≤ b := Module.finrank_pos
  set μ := Algebra.leftMulMatrix (Module.finBasis K B)
  set Θ₀ : R →+* Matrix (Fin b) (Fin b) K :=
    μ.toRingHom.comp ((algebraMap R₀ B).comp (Ideal.Quotient.mk 𝔭))
  have hΘS : ∀ s : S, ∀ r : R, Ideal.Quotient.mk 𝔭 r = algebraMap S R₀ s →
      Θ₀ r = Matrix.diagonal fun _ => coordinateMap c s := by
    intro s r hr
    simp only [Θ₀, RingHom.comp_apply, hr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← IsScalarTower.algebraMap_apply S R₀ B, IsScalarTower.algebraMap_apply S K B,
      AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
    rfl
  choose pr hpr using fun t : Fin n × Fin b × Fin b =>
    IsLocalization.mk'_surjective M (Θ₀ (φ (FreeAlgebra.ι ℂ t.1)) t.2.1 t.2.2 : K)
  set D₀ : S := ∏ t, ((pr t).2 : S) with hD₀
  have hD₀M : D₀ ∈ M := Submonoid.prod_mem _ fun t _ => (pr t).2.2
  have hD₀0 : D₀ ≠ 0 := nonZeroDivisors.ne_zero hD₀M
  have hcinj : Function.Injective (coordinateMap c) := IsFractionRing.injective _ _
  have hden : ∀ t, coordinateMap c ((pr t).2 : S) ≠ 0 := fun t h =>
    nonZeroDivisors.ne_zero (pr t).2.2 (hcinj (by rw [h, map_zero]))
  set num : Fin n × Fin b × Fin b → S :=
    fun t => (pr t).1 * ∏ t' ∈ Finset.univ.erase t, ((pr t').2 : S) with hnum
  have hentry : ∀ t, Θ₀ (φ (FreeAlgebra.ι ℂ t.1)) t.2.1 t.2.2 =
      coordinateMap c (num t) * (coordinateMap c D₀)⁻¹ := by
    intro t
    have h := hpr t
    dsimp only at h
    rw [← h, IsFractionRing.mk'_eq_div]
    have hsplit : D₀ = (pr t).2 * ∏ t' ∈ Finset.univ.erase t, ((pr t').2 : S) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ t)).symm
    have hne : coordinateMap c (∏ t' ∈ Finset.univ.erase t, ((pr t').2 : S)) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun t' _ => hden t'
    rw [hsplit, hnum]
    simp only [map_mul]
    field_simp [hden t, hne]
    exact mul_comm _ _
  choose ñ hñ using fun t => abelianizationMap_surjective c (num t)
  obtain ⟨D, hD⟩ := abelianizationMap_surjective c D₀
  set Λ : Fin n → Matrix (Fin b) (Fin b) (FreeAlgebra ℂ (Fin (c + 1))) :=
    fun l k k' => shiftVariables c (ñ (l, k, k')) * FreeAlgebra.ι ℂ 0 with hΛ
  set ε := localizationEval (abelianizationMap c D) with hε
  have hεshift : ∀ y, ε (shiftVariables c y) = coordinateMap c (abelianizationMap c y) := by
    intro y
    have h : ε.comp (shiftVariables c) =
        (IsScalarTower.toAlgHom ℂ S K).comp (abelianizationMap c) :=
      FreeAlgebra.hom_ext (funext fun i => by
        simp [hε, localizationEval, shiftVariables, abelianizationMap]; rfl)
    have h' := congrArg (fun f : FreeAlgebra ℂ (Fin c) →ₐ[ℂ] K => f y) h
    simpa using h'
  have hε0 : ε (FreeAlgebra.ι ℂ 0) = (coordinateMap c D₀)⁻¹ := by
    simp [hε, localizationEval, hD]
  have key : ∀ x, ε.mapMatrix (FreeAlgebra.lift ℂ Λ x) = Θ₀ (φ x) := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      simp only [AlgHom.commutes]
      rw [hΘS (MvPolynomial.C r) _ (by
        rw [hgS, ← MvPolynomial.algebraMap_eq, g.commutes, Ideal.Quotient.mk_algebraMap])]
      rw [Matrix.algebraMap_eq_diagonal]
      congr 1
    | grade1 l =>
      ext k k'
      rw [FreeAlgebra.lift_ι_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, hentry (l, k, k'),
        hΛ, map_mul, hεshift, hñ, hε0]
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul, map_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have hD0 : abelianizationMap c D ≠ 0 := by rw [hD]; exact hD₀0
  refine ⟨c, b, D, Λ, q, hc, hb, hD0, hq0, fun x hx k l => ?_, fun i k l => ?_⟩
  · refine mem_localizationIdeal D hD0 _ ?_
    have h := congrArg (fun Z => Z k l) (key x)
    simp only [hx, map_zero, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at h
    exact h
  · refine mem_localizationIdeal D hD0 _ ?_
    have h2 : Θ₀ (φ (q i)) = Matrix.diagonal fun _ => coordinateMap c (MvPolynomial.X i) :=
      hΘS _ _ (by rw [hgS, ← hqg i, Ideal.Quotient.mkₐ_eq_mk])
    have h3 : ε.mapMatrix (Matrix.diagonal fun _ : Fin b => FreeAlgebra.ι ℂ i.succ) =
        Matrix.diagonal fun _ : Fin b => coordinateMap c (MvPolynomial.X i) := by
      rw [AlgHom.mapMatrix_apply, Matrix.diagonal_map (map_zero ε)]
      simp [hε, localizationEval]
    have h4 : ε.mapMatrix (FreeAlgebra.lift ℂ Λ (q i) -
        Matrix.diagonal fun _ : Fin b => FreeAlgebra.ι ℂ i.succ) = 0 := by
      rw [map_sub, key, h2, h3, sub_self]
    have h5 := congrArg (fun Z => Z k l) h4
    simpa only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] using h5

end

end B0174
