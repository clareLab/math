module

public import B0191.Hyperlinear.Corner

@[expose] public section

namespace B0191.Spectral

open Matrix
open scoped ComplexOrder

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem exists_singularValueDecomposition {a : Matrix σ σ ℂ} (ha : IsContraction a) :
    ∃ U ∈ unitaryGroup σ ℂ, ∃ V ∈ unitaryGroup σ ℂ, ∃ s : σ → ℝ, (∀ i, 0 ≤ s i) ∧
      (∀ i, s i ≤ 1) ∧ a = U * diagonal (fun i => (s i : ℂ)) * Vᴴ := by
  have hH : (aᴴ * a).IsHermitian := isHermitian_conjTranspose_mul_self a
  have hP : (aᴴ * a).PosSemidef := posSemidef_conjTranspose_mul_self a
  set V : Matrix σ σ ℂ := (hH.eigenvectorUnitary : Matrix σ σ ℂ) with hVdef
  have hV : V ∈ unitaryGroup σ ℂ := hH.eigenvectorUnitary.2
  set e := hH.eigenvalues
  have hofReal : ∀ x : ℝ, (RCLike.ofReal x : ℂ) = (x : ℂ) := fun x => rfl
  have hdiag : Vᴴ * (aᴴ * a) * V = diagonal fun i => ((e i : ℝ) : ℂ) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at this
    simp only [Unitary.coe_star, star_eq_conjTranspose] at this
    rw [conjTranspose_conjTranspose] at this
    exact this
  set b := a * V
  have hbb : bᴴ * b = diagonal fun i => ((e i : ℝ) : ℂ) := by
    rw [← hdiag]; simp only [b, conjTranspose_mul, mul_assoc]
  have he0 : ∀ i, 0 ≤ e i := hP.eigenvalues_nonneg
  have hecol : ∀ i, euclideanSq (fun k => b k i) = e i := fun i => by
    rw [euclideanSq_column, hbb]; simp
  have he1 : ∀ i, e i ≤ 1 := fun i => by
    rw [← hecol]
    have h1 : (fun k => b k i) = a *ᵥ fun j => V j i := by
      funext k; simp [b, Matrix.mul_apply, mulVec, dotProduct]
    rw [h1]
    refine (ha _).trans ?_
    rw [euclideanSq_column, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hV]
    simp
  set s : σ → ℝ := fun i => Real.sqrt (e i)
  have hs0 : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  have hs1 : ∀ i, s i ≤ 1 := fun i => (Real.sqrt_le_sqrt (he1 i)).trans_eq Real.sqrt_one
  have hss : ∀ i, s i * s i = e i := fun i => Real.mul_self_sqrt (he0 i)
  set u : σ → EuclideanSpace ℂ σ := fun i => WithLp.toLp 2 fun k => b k i / (s i : ℂ)
  have horth : Orthonormal ℂ ({i | 0 < e i}.domRestrict u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Subtype.mk.injEq]
    have hsi : (s i : ℂ) ≠ 0 := by
      simp only [ne_eq, Complex.ofReal_eq_zero, s, Real.sqrt_eq_zero (he0 i)]
      exact (ne_of_gt hi)
    have hsj : (s j : ℂ) ≠ 0 := by
      simp only [ne_eq, Complex.ofReal_eq_zero, s, Real.sqrt_eq_zero (he0 j)]
      exact (ne_of_gt hj)
    have hent : ∑ k, star (b k i) * b k j = if i = j then ((e i : ℝ) : ℂ) else 0 := by
      have := congrFun (congrFun hbb i) j
      simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply] at this
      rw [this]
    calc (fun k => b k j / (s j : ℂ)) ⬝ᵥ star (fun k => b k i / (s i : ℂ))
        = (∑ k, star (b k i) * b k j) / ((s i : ℂ) * (s j : ℂ)) := by
          simp only [dotProduct, Pi.star_apply, star_div₀, Complex.star_def,
            Complex.conj_ofReal, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp
      _ = _ := by
          rw [hent]
          split_ifs with h
          · subst h
            rw [← Complex.ofReal_mul, hss, div_self (by exact_mod_cast (ne_of_gt hi))]
          · simp
  obtain ⟨β, hβ⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  set U : Matrix σ σ ℂ := (EuclideanSpace.basisFun σ ℂ).toBasis.toMatrix β
  have hU : U ∈ unitaryGroup σ ℂ := OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _
  have hUapply : ∀ k i, U k i = β i k := fun k i => by
    simp [U, Module.Basis.toMatrix_apply]
  have hbU : b = U * diagonal fun i => (s i : ℂ) := by
    ext k i
    rw [mul_diagonal, hUapply]
    by_cases hi : 0 < e i
    · rw [hβ i hi]
      have hsi : (s i : ℂ) ≠ 0 := by
        simp only [ne_eq, Complex.ofReal_eq_zero, s, Real.sqrt_eq_zero (he0 i)]
        exact (ne_of_gt hi)
      simp only [u]
      field_simp
    · have hei : e i = 0 := le_antisymm (not_lt.mp hi) (he0 i)
      have hcol : euclideanSq (fun k => b k i) = 0 := by rw [hecol, hei]
      have hk : Complex.normSq (b k i) = 0 :=
        le_antisymm ((Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (b k i))
          (Finset.mem_univ k)).trans_eq hcol) (Complex.normSq_nonneg _)
      rw [Complex.normSq_eq_zero.mp hk]
      simp [s, hei]
  refine ⟨U, hU, V, hV, s, hs0, hs1, ?_⟩
  have haV : a = b * Vᴴ := by
    simp only [b]; rw [mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hV, mul_one]
  rw [haV, hbU]

theorem diagonal_mem_unitaryGroup {z : σ → ℂ} (hz : ∀ i, Complex.normSq (z i) = 1) :
    diagonal z ∈ unitaryGroup σ ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, hz i, Complex.ofReal_one]

theorem hilbertSchmidtSq_half_add_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X Y : Matrix ι κ ℂ) :
    2 * hilbertSchmidtSq ((1 / 2 : ℂ) • (X + Y)) ≤ hilbertSchmidtSq X + hilbertSchmidtSq Y := by
  rw [hilbertSchmidtSq_smul]
  have h := hilbertSchmidtSq_add_le X Y
  have e : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]
    norm_num
  rw [e]
  linarith

theorem exists_unitary_mean_eq {a : Matrix σ σ ℂ} (ha : IsContraction a) :
    ∃ v w : Matrix σ σ ℂ, v ∈ unitaryGroup σ ℂ ∧ w ∈ unitaryGroup σ ℂ ∧
      (1 / 2 : ℂ) • (v + w) = a := by
  obtain ⟨U, hU, V, hV, s, hs0, hs1, rfl⟩ := exists_singularValueDecomposition ha
  set t : σ → ℝ := fun i => Real.sqrt (1 - s i ^ 2)
  have ht : ∀ i, s i ^ 2 + t i ^ 2 = 1 := fun i => by
    have h : 0 ≤ 1 - s i ^ 2 := by nlinarith [hs0 i, hs1 i]
    simp only [t, Real.sq_sqrt h]
    ring
  have hn : ∀ (c : ℝ) i, c ^ 2 = 1 →
      Complex.normSq ((s i : ℂ) + (c * t i : ℝ) * Complex.I) = 1 := fun c i hc => by
    rw [Complex.normSq_add_mul_I, mul_pow, hc, one_mul, ht i]
  have hVh : Vᴴ ∈ unitaryGroup σ ℂ := conjTranspose_mem_unitaryGroup hV
  refine ⟨U * diagonal (fun i => (s i : ℂ) + ((1 : ℝ) * t i : ℝ) * Complex.I) * Vᴴ,
    U * diagonal (fun i => (s i : ℂ) + ((-1 : ℝ) * t i : ℝ) * Complex.I) * Vᴴ,
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hU
      (diagonal_mem_unitaryGroup fun i => hn 1 i (by norm_num))) hVh,
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hU
      (diagonal_mem_unitaryGroup fun i => hn (-1) i (by norm_num))) hVh, ?_⟩
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← diagonal_smul]
  congr 3
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem two_mul_hilbertSchmidtSq_commutator_le {v w q : Matrix σ σ ℂ} :
    2 * hilbertSchmidtSq ((1 / 2 : ℂ) • (v + w) * q - q * ((1 / 2 : ℂ) • (v + w))) ≤
      hilbertSchmidtSq (v * q - q * v) + hilbertSchmidtSq (w * q - q * w) := by
  have e : (1 / 2 : ℂ) • (v + w) * q - q * ((1 / 2 : ℂ) • (v + w)) =
      (1 / 2 : ℂ) • ((v * q - q * v) + (w * q - q * w)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    congr 1
    noncomm_ring
  rw [e]
  exact hilbertSchmidtSq_half_add_le _ _

end B0191.Spectral
