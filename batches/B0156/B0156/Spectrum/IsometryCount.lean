module

public import B0156.Spectrum.EigenvalueCount

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma re_star_dotProduct_mulVec_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x : ι → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).re = ∑ i, hA.eigenvalues i *
      Complex.normSq ((star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i) := by
  set U := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : star U * U = 1 := (star_mul_unitary hA)
  have hU' : U * star U = 1 := (unitary_mul_star hA)
  set z := star U *ᵥ x with hz
  have hx : x = U *ᵥ z := by rw [hz, mulVec_mulVec, hU', one_mulVec]
  have hAx : A *ᵥ x = U *ᵥ (diagonal (fun i => (hA.eigenvalues i : ℂ)) *ᵥ z) := by
    have hAe := (eq_conj_diagonal hA)
    calc A *ᵥ x = (U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U) *ᵥ x := by
          rw [← hAe]
      _ = _ := by rw [← mulVec_mulVec, ← mulVec_mulVec]
  rw [hAx, hx, star_dotProduct_unitary hU]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul, re_star_mul_self_eq_normSq]

lemma sum_normSq_star_mulVec {U : Matrix ι ι ℂ} (hU : U * star U = 1) (x : ι → ℂ) :
    ∑ i, Complex.normSq ((star U *ᵥ x) i) = ∑ i, Complex.normSq (x i) := by
  rw [← re_star_dotProduct_self, ← re_star_dotProduct_self]
  have h : star (star U) * star U = 1 := by rw [star_star, hU]
  rw [star_dotProduct_unitary h x x]

theorem card_eigenvalues_le_of_isometry {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hT : ∀ x, ∑ k, Complex.normSq (T x k) = ∑ i, Complex.normSq (x i)) (c : κ → ℝ)
    (hform : ∀ x, ∑ k, c k * Complex.normSq (T x k) ≤ (star x ⬝ᵥ (A *ᵥ x)).re) (μ : ℝ) :
    (univ.filter fun i => hA.eigenvalues i ≤ μ).card ≤ (univ.filter fun k => c k ≤ μ).card := by
  set I := univ.filter fun k => c k ≤ μ
  let P : (κ → ℂ) →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun y k => y k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  set S := LinearMap.ker (P.comp T)
  have hS : ∀ x ∈ S, x ≠ 0 → μ * (star x ⬝ᵥ x).re < (star x ⬝ᵥ (A *ᵥ x)).re := by
    intro x hx hx0
    have hz : ∀ k ∈ I, T x k = 0 := fun k hk => congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩
    have hpos : 0 < ∑ k, Complex.normSq (T x k) := by
      rw [hT]
      by_contra hle
      replace hle := not_lt.mp hle
      apply hx0
      ext i
      have h0 : ∑ i, Complex.normSq (x i) = 0 :=
        le_antisymm hle (sum_nonneg fun i _ => Complex.normSq_nonneg _)
      exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ =>
        Complex.normSq_nonneg _).mp h0 i (mem_univ i))
    have hlt : μ * ∑ k, Complex.normSq (T x k) < ∑ k, c k * Complex.normSq (T x k) := by
      rw [mul_sum]
      refine sum_lt_sum (fun k _ => ?_) ?_
      · by_cases hk : k ∈ I
        · rw [hz k hk, Complex.normSq_zero, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right
            (not_le.mp fun h => hk (mem_filter.mpr ⟨mem_univ _, h⟩)).le (Complex.normSq_nonneg _)
      · have hex : ∃ k, 0 < Complex.normSq (T x k) := by
          by_contra h
          have : ∑ k, Complex.normSq (T x k) ≤ 0 :=
            sum_nonpos fun k _ => not_lt.mp fun hk => h ⟨k, hk⟩
          linarith
        obtain ⟨k, hk⟩ := hex
        refine ⟨k, mem_univ k, ?_⟩
        have hkI : k ∉ I := fun h => by
          rw [hz k h, Complex.normSq_zero] at hk
          exact lt_irrefl 0 hk
        have hck : μ < c k := not_le.mp fun h => hkI (mem_filter.mpr ⟨mem_univ _, h⟩)
        exact mul_lt_mul_of_pos_right hck hk
    rw [re_star_dotProduct_self, ← hT]
    exact lt_of_lt_of_le hlt (hform x)
  have h1 := card_eigenvalues_le_add_finrank hA μ S hS
  have h2 : Module.finrank ℂ (LinearMap.range (P.comp T)) + Module.finrank ℂ S =
      Module.finrank ℂ (ι → ℂ) := LinearMap.finrank_range_add_finrank_ker (P.comp T)
  have h3 : Module.finrank ℂ (LinearMap.range (P.comp T)) ≤ I.card := by
    have := Submodule.finrank_le (LinearMap.range (P.comp T))
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

theorem card_eigenvalues_le_of_le {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {c : ℝ} (hc : 0 < c) (h : ∀ x, c * (star x ⬝ᵥ (B *ᵥ x)).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re)
    (μ : ℝ) :
    (univ.filter fun i => hA.eigenvalues i ≤ μ).card ≤
      (univ.filter fun i => hB.eigenvalues i ≤ μ / c).card := by
  have key := card_eigenvalues_le_of_isometry hA
    (Matrix.mulVecLin (star (hB.eigenvectorUnitary : Matrix ι ι ℂ)))
    (fun x => sum_normSq_star_mulVec (unitary_mul_star hB) x) (fun i => c * hB.eigenvalues i)
    (fun x => by
      have e := re_star_dotProduct_mulVec_eq_sum_eigenvalues hB x
      simp only [Matrix.mulVecLin_apply]
      calc ∑ k, c * hB.eigenvalues k *
            Complex.normSq ((star (hB.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) k) =
          c * (star x ⬝ᵥ (B *ᵥ x)).re := by
            rw [e, mul_sum]
            exact sum_congr rfl fun k _ => by ring
        _ ≤ _ := h x) μ
  refine key.trans (le_of_eq (congrArg card (filter_congr fun i _ => ?_)))
  rw [le_div_iff₀ hc, mul_comm]

end B0156
