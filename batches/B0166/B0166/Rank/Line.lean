module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section

namespace B0166

open Polynomial Finset Module
open scoped Matrix

variable {F E W : Type*} [Field F] [AddCommGroup E] [Module F E] [AddCommGroup W] [Module F W]

def lineFamily (L : ℕ → E →ₗ[F] W) (K : ℕ) (t : F) : E →ₗ[F] W := ∑ m ∈ range K, t ^ m • L m

theorem lineFamily_zero (L : ℕ → E →ₗ[F] W) {K : ℕ} (hK : 0 < K) : lineFamily L K 0 = L 0 := by
  rw [lineFamily, Finset.sum_eq_single 0 (fun m _ hm => by rw [zero_pow hm, zero_smul])
    (fun h => absurd (mem_range.mpr hK) h), pow_zero, one_smul]

def linePolynomial (L : ℕ → E →ₗ[F] W) (K : ℕ) (φ : W →ₗ[F] F) (x : E) : F[X] :=
  ∑ m ∈ range K, C (φ (L m x)) * X ^ m

theorem eval_linePolynomial (L : ℕ → E →ₗ[F] W) (K : ℕ) (φ : W →ₗ[F] F) (x : E) (t : F) :
    (linePolynomial L K φ x).eval t = φ (lineFamily L K t x) := by
  simp only [linePolynomial, lineFamily, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul, eval_finsetSum]
  exact sum_congr rfl fun m _ => by rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]

theorem exists_pivot [FiniteDimensional F W] (L₀ : E →ₗ[F] W) :
    ∃ (h : Fin (finrank F (LinearMap.range L₀)) → E)
      (φ : W →ₗ[F] (Fin (finrank F (LinearMap.range L₀)) → F)),
      ∀ i j, φ (L₀ (h j)) i = if i = j then 1 else 0 := by
  let bR := Module.finBasis F (LinearMap.range L₀)
  have hh : ∀ j, ∃ e, L₀ e = (bR j : W) := fun j => LinearMap.mem_range.mp (bR j).2
  choose h hh using hh
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend bR.equivFun.toLinearMap
  refine ⟨h, φ, fun i j => ?_⟩
  rw [hh j]
  have : φ (bR j : W) = bR.equivFun (bR j) := by
    have := congrArg (fun g => g (bR j)) hφ
    simpa using this
  rw [this, Basis.equivFun_self]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

theorem linearIndependent_of_det {r : ℕ} (φ : W →ₗ[F] (Fin r → F)) (v : Fin r → W)
    (hdet : (Matrix.of fun i j => φ (v j) i).det ≠ 0) : LinearIndependent F v := by
  have := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  refine LinearIndependent.of_comp φ ?_
  convert this using 1
  funext j i
  rfl

section Pivot

variable [FiniteDimensional F W] (L : ℕ → E →ₗ[F] W) (K : ℕ)
  (h : Fin (finrank F (LinearMap.range (L 0))) → E)
  (φ : W →ₗ[F] (Fin (finrank F (LinearMap.range (L 0))) → F))

def pivotMatrix : Matrix (Fin (finrank F (LinearMap.range (L 0))))
    (Fin (finrank F (LinearMap.range (L 0)))) F[X] :=
  Matrix.of fun i j => linePolynomial L K ((LinearMap.proj i).comp φ) (h j)

omit [FiniteDimensional F W] in
theorem pivotMatrix_map (t : F) :
    (pivotMatrix L K h φ).map (eval t) = Matrix.of fun i j => φ (lineFamily L K t (h j)) i := by
  ext i j
  simp [pivotMatrix, eval_linePolynomial]

omit [FiniteDimensional F W] in
theorem eval_det_pivotMatrix (t : F) :
    (pivotMatrix L K h φ).det.eval t = (Matrix.of fun i j => φ (lineFamily L K t (h j)) i).det := by
  rw [← pivotMatrix_map]
  exact RingHom.map_det (evalRingHom t) _

omit [FiniteDimensional F W] in
theorem pivotMatrix_zero (hK : 0 < K) (hφ : ∀ i j, φ (L 0 (h j)) i = if i = j then 1 else 0) :
    (Matrix.of fun i j => φ (lineFamily L K 0 (h j)) i) = 1 := by
  ext i j
  simp [lineFamily_zero L hK, hφ, Matrix.one_apply]

omit [FiniteDimensional F W] in
theorem det_pivotMatrix_ne_zero (hK : 0 < K)
    (hφ : ∀ i j, φ (L 0 (h j)) i = if i = j then 1 else 0) : (pivotMatrix L K h φ).det ≠ 0 := by
  intro h0
  have := eval_det_pivotMatrix L K h φ 0
  rw [h0, eval_zero, pivotMatrix_zero L K h φ hK hφ, Matrix.det_one] at this
  exact zero_ne_one this

theorem le_rank_of_det (t : F)
    (hne : (Matrix.of fun i j => φ (lineFamily L K t (h j)) i).det ≠ 0) :
    finrank F (LinearMap.range (L 0)) ≤ finrank F (LinearMap.range (lineFamily L K t)) := by
  have hli := linearIndependent_of_det φ _ hne
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  rw [← h1]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact LinearMap.mem_range_self _ _

end Pivot

theorem finite_rank_lt [FiniteDimensional F W] (L : ℕ → E →ₗ[F] W) {K : ℕ} (hK : 0 < K) :
    {t : F | finrank F (LinearMap.range (lineFamily L K t)) <
      finrank F (LinearMap.range (L 0))}.Finite := by
  obtain ⟨h, φ, hφ⟩ := exists_pivot (L 0)
  refine (finite_setOfPred_isRoot (det_pivotMatrix_ne_zero L K h φ hK hφ)).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, IsRoot.def] at ht ⊢
  by_contra hne
  rw [eval_det_pivotMatrix] at hne
  exact absurd ht (not_lt.mpr (le_rank_of_det L K h φ t hne))

theorem exists_lift [FiniteDimensional F W] (L : ℕ → E →ₗ[F] W) {K : ℕ} (hK : 0 < K)
    (hmax : ∀ t, finrank F (LinearMap.range (lineFamily L K t)) ≤
      finrank F (LinearMap.range (L 0)))
    (x : E) (hx : L 0 x = 0) :
    ∃ (N : ℕ) (c : ℕ → E), 0 < N ∧ c 0 = x ∧
      {t : F | lineFamily L K t (∑ k ∈ range N, t ^ k • c k) ≠ 0}.Finite := by
  classical
  obtain ⟨h, φ, hφ⟩ := exists_pivot (L 0)
  let cv : Fin (finrank F (LinearMap.range (L 0))) → F[X] := fun i =>
    linePolynomial L K ((LinearMap.proj i).comp φ) x
  let a := (pivotMatrix L K h φ).adjugate *ᵥ cv
  let N := (pivotMatrix L K h φ).det.natDegree + ∑ j, (a j).natDegree + 1
  let c : ℕ → E := fun k => (pivotMatrix L K h φ).det.coeff k • x - ∑ j, (a j).coeff k • h j
  have e1 : ∀ (t : F) (p : F[X]), p.natDegree < N → ∀ v : E,
      ∑ k ∈ range N, t ^ k • (p.coeff k • v) = p.eval t • v := by
    intro t p hp v
    rw [eval_eq_sum_range' hp, Finset.sum_smul]
    exact sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
  have hsum : ∀ t, ∑ k ∈ range N, t ^ k • c k =
      (pivotMatrix L K h φ).det.eval t • x - ∑ j, (a j).eval t • h j := by
    intro t
    simp only [c, smul_sub, Finset.sum_sub_distrib, smul_sum]
    rw [Finset.sum_comm, e1 t _ (by simp only [N]; omega)]
    congr 1
    refine sum_congr rfl fun j _ => e1 t (a j) ?_ (h j)
    have := single_le_sum (f := fun j => (a j).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ j)
    simp only [N]
    omega
  have hev : ∀ t j, (a j).eval t = ((Matrix.of fun i j => φ (lineFamily L K t (h j)) i).adjugate
      *ᵥ fun i => φ (lineFamily L K t x) i) j := by
    intro t j
    have e2 : ((pivotMatrix L K h φ).map (eval t)).adjugate =
        (pivotMatrix L K h φ).adjugate.map (eval t) := by
      have := RingHom.map_adjugate (evalRingHom t) (pivotMatrix L K h φ)
      simpa [RingHom.mapMatrix_apply] using this.symm
    rw [← pivotMatrix_map, e2]
    simp only [a, cv, Matrix.mulVec, dotProduct, Matrix.map_apply, eval_finsetSum, eval_mul,
      eval_linePolynomial, LinearMap.comp_apply, LinearMap.proj_apply]
  have hM0 := pivotMatrix_zero L K h φ hK hφ
  refine ⟨N, c, by simp only [N]; omega, ?_,
    (finite_setOfPred_isRoot (det_pivotMatrix_ne_zero L K h φ hK hφ)).subset
    fun t ht => ?_⟩
  · have hd0 : (pivotMatrix L K h φ).det.coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, eval_det_pivotMatrix, hM0, Matrix.det_one]
    have ha0 : ∀ j, (a j).coeff 0 = 0 := by
      intro j
      rw [coeff_zero_eq_eval_zero, hev, hM0, lineFamily_zero L hK, hx]
      simp
    simp [c, hd0, ha0]
  · simp only [Set.mem_ofPred_eq, IsRoot.def] at ht ⊢
    by_contra hne
    apply ht
    rw [hsum]
    have hMdet : (Matrix.of fun i j => φ (lineFamily L K t (h j)) i).det ≠ 0 := by
      rw [← eval_det_pivotMatrix]
      exact hne
    have hli := linearIndependent_of_det φ (fun j => lineFamily L K t (h j)) hMdet
    have hspan : Submodule.span F (Set.range fun j => lineFamily L K t (h j)) =
        LinearMap.range (lineFamily L K t) := by
      apply Submodule.eq_of_le_of_finrank_le
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        exact LinearMap.mem_range_self _ _
      · rw [finrank_span_eq_card hli, Fintype.card_fin]
        exact hmax t
    have hy := LinearMap.mem_range_self (lineFamily L K t)
      ((pivotMatrix L K h φ).det.eval t • x - ∑ j, (a j).eval t • h j)
    rw [← hspan] at hy
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
    have hcol : ∀ γ : Fin (finrank F (LinearMap.range (L 0))) → F,
        ∑ j, γ j • φ (lineFamily L K t (h j)) =
          (Matrix.of fun i j => φ (lineFamily L K t (h j)) i) *ᵥ γ := by
      intro γ
      funext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hφy : φ (lineFamily L K t ((pivotMatrix L K h φ).det.eval t • x -
        ∑ j, (a j).eval t • h j)) = 0 := by
      simp only [map_sub, map_smul, map_sum]
      rw [hcol, eval_det_pivotMatrix]
      have hv : (fun j => (a j).eval t) = _ := funext (hev t)
      rw [hv, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_eq_zero]
    have hβ0 : (Matrix.of fun i j => φ (lineFamily L K t (h j)) i) *ᵥ β = 0 := by
      rw [← hcol, ← hφy, ← hβ, map_sum]
      simp only [map_smul]
    have := Matrix.eq_zero_of_mulVec_eq_zero hMdet hβ0
    rw [← hβ, this]
    simp

end B0166
