module

public import B0127.Ultraproduct.NormalizedTrace
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace B0127

open scoped ComplexOrder Matrix

variable {n r : ℕ}

noncomputable abbrev toM : Mat n ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm

theorem hsNormSq_toM_symm (A : Matrix (Fin n) (Fin n) ℂ) :
    hsNormSq (toM.symm A) = (Matrix.trace (Aᴴ * A)).re / n := rfl

theorem hsNormSq_unitary_conj {U : Matrix (Fin n) (Fin n) ℂ} (hU : star U * U = 1)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    hsNormSq (toM.symm (U * M * star U)) = hsNormSq (toM.symm M) := by
  rw [hsNormSq_toM_symm, hsNormSq_toM_symm]
  have hU' : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hU
  have h1 : (U * M * star U)ᴴ * (U * M * star U) = U * (Mᴴ * M) * Uᴴ := by
    rw [Matrix.star_eq_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU', Matrix.one_mul]
  rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]

theorem hsNormSq_diagonal (g : Fin n → ℂ) :
    hsNormSq (toM.symm (Matrix.diagonal g)) = (∑ k, ‖g k‖ ^ 2) / n := by
  rw [hsNormSq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · show ‖Matrix.diagonal g i i‖ ^ 2 = _
    rw [Matrix.diagonal_apply_eq]
  · intro j _ hj
    show ‖Matrix.diagonal g j i‖ ^ 2 = 0
    rw [Matrix.diagonal_apply_ne _ hj, norm_zero, zero_pow two_ne_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem sq_indicator_sub_le (t : ℝ) :
    ((if (1 / 2 : ℝ) ≤ t then 1 else 0) - t) ^ 2 ≤ 4 * (t * t - t) ^ 2 := by
  split_ifs with h
  · nlinarith [sq_nonneg (t - 1), mul_self_nonneg (2 * t - 1)]
  · push Not at h
    nlinarith [sq_nonneg t, mul_self_nonneg (1 - 2 * t)]

theorem exists_isometry_near (h : Mat n) (hh : IsSelfAdjoint h) :
    ∃ (r : ℕ) (W : Matrix (Fin n) (Fin r) ℂ), Wᴴ * W = 1 ∧
      hsNormSq (toM.symm (W * Wᴴ) - h) ≤ 4 * hsNormSq (h * h - h) := by
  classical
  have hA : (toM h).IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star, hh.star_eq]
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hU1' : Uᴴ * U = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact hU1
  set lam := hA.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k => (lam k : ℂ)
  have hspec : toM h = U * D * star U := by
    have h1 := hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at h1
    exact h1
  let S := Finset.univ.filter fun k : Fin n => (1 / 2 : ℝ) ≤ lam k
  obtain ⟨e, he, hmem, hsurj⟩ : ∃ e : Fin S.card → Fin n, Function.Injective e ∧
      (∀ b, e b ∈ S) ∧ ∀ k ∈ S, ∃ b, e b = k :=
    ⟨fun b => (S.equivFin.symm b : Fin n),
      fun b b' hb => S.equivFin.symm.injective (Subtype.ext hb),
      fun b => (S.equivFin.symm b).2, fun k hk => ⟨S.equivFin ⟨k, hk⟩, by simp⟩⟩
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (Fin n) (Fin S.card) ℂ, ∀ k b, J k b = if k = e b then 1 else 0 :=
    ⟨fun k b => if k = e b then 1 else 0, fun _ _ => rfl⟩
  have hJ1 : Jᴴ * J = 1 := by
    ext b b'
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (e b) (Finset.mem_univ _),
      Matrix.conjTranspose_apply, hJ (e b) b, hJ (e b) b', Matrix.one_apply]
    · rw [ite_eq_left (rfl : e b = e b), star_one, one_mul]
      by_cases hb : b = b'
      · rw [ite_eq_left (congrArg e hb), ite_eq_left hb]
      · rw [ite_eq_right (fun h => hb (he h)), ite_eq_right hb]
    · intro k _ hk
      rw [Matrix.conjTranspose_apply, hJ, ite_eq_right hk, star_zero, zero_mul]
  let E : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k => if k ∈ S then 1 else 0
  have hJ2 : J * Jᴴ = E := by
    ext k l
    simp only [E, Matrix.diagonal_apply]
    rw [Matrix.mul_apply]
    by_cases hk : k ∈ S
    · obtain ⟨b₀, rfl⟩ := hsurj k hk
      rw [Finset.sum_eq_single_of_mem b₀ (Finset.mem_univ _), Matrix.conjTranspose_apply,
        hJ (e b₀) b₀, hJ l b₀, ite_eq_left (rfl : e b₀ = e b₀), one_mul,
        ite_eq_left (hmem b₀)]
      · by_cases hl : e b₀ = l
        · rw [ite_eq_left hl.symm, ite_eq_left hl, star_one]
        · rw [ite_eq_right (Ne.symm hl), ite_eq_right hl, star_zero]
      · intro b _ hb
        rw [hJ, ite_eq_right (fun h => hb (he h).symm), zero_mul]
    · have h0 : ∀ b, J k b = 0 := fun b => by
        rw [hJ, ite_eq_right]
        intro h
        exact hk (h ▸ hmem b)
      simp only [h0, zero_mul, Finset.sum_const_zero, ite_eq_right hk, ite_self]
  refine ⟨S.card, U * J, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU1',
      Matrix.one_mul, hJ1]
  · have hQ : U * J * (U * J)ᴴ = U * E * star U := by
      rw [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, ← hJ2]
      simp only [Matrix.mul_assoc]
    have h1 : toM.symm (U * J * (U * J)ᴴ) - h = toM.symm (U * (E - D) * star U) := by
      rw [hQ, ← toM.symm_apply_apply h, hspec, ← map_sub, Matrix.mul_sub, Matrix.sub_mul]
    have h2 : h * h - h = toM.symm (U * (D * D - D) * star U) := by
      rw [← toM.symm_apply_apply h, ← map_mul, ← map_sub, hspec]
      congr 1
      calc U * D * star U * (U * D * star U) - U * D * star U =
          U * D * (star U * U) * D * star U - U * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D * D - D) * star U := by
          rw [hU1, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc U D D]
    rw [h1, h2, hsNormSq_unitary_conj hU1, hsNormSq_unitary_conj hU1]
    have hED : E - D = Matrix.diagonal fun k => (((if (1 / 2 : ℝ) ≤ lam k then 1 else 0) -
        lam k : ℝ) : ℂ) := by
      rw [Matrix.diagonal_sub]
      congr 1
      funext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> push_cast <;> ring
    have hDD : D * D - D = Matrix.diagonal fun k => ((lam k * lam k - lam k : ℝ) : ℂ) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
      congr 1
      funext k
      push_cast
      ring
    rw [hED, hDD, hsNormSq_diagonal, hsNormSq_diagonal, mul_div_assoc', Finset.mul_sum]
    gcongr with k
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact sq_indicator_sub_le (lam k)

section Compression

variable (W : Matrix (Fin n) (Fin r) ℂ)

noncomputable def compress (Z : Mat n) : Mat r := toM.symm (Wᴴ * toM Z * W)

noncomputable def rangeProj : Mat n := toM.symm (W * Wᴴ)

variable {W}

theorem compress_add (Z₁ Z₂ : Mat n) : compress W (Z₁ + Z₂) = compress W Z₁ + compress W Z₂ := by
  rw [← EquivLike.apply_eq_iff_eq toM]
  simp only [compress, map_add, StarAlgEquiv.apply_symm_apply, Matrix.mul_add, Matrix.add_mul]

theorem compress_sub (Z₁ Z₂ : Mat n) : compress W (Z₁ - Z₂) = compress W Z₁ - compress W Z₂ := by
  rw [← EquivLike.apply_eq_iff_eq toM]
  simp only [compress, map_sub, StarAlgEquiv.apply_symm_apply, Matrix.mul_sub, Matrix.sub_mul]

theorem compress_smul (c : ℂ) (Z : Mat n) : compress W (c • Z) = c • compress W Z := by
  rw [← EquivLike.apply_eq_iff_eq toM]
  simp only [compress, map_smul, StarAlgEquiv.apply_symm_apply, Matrix.mul_smul, Matrix.smul_mul]

theorem compress_star (Z : Mat n) : compress W (star Z) = star (compress W Z) := by
  rw [← EquivLike.apply_eq_iff_eq toM]
  simp only [compress, map_star, StarAlgEquiv.apply_symm_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem compress_mul (Z₁ Z₂ : Mat n) :
    compress W (Z₁ * rangeProj W * Z₂) = compress W Z₁ * compress W Z₂ := by
  rw [← EquivLike.apply_eq_iff_eq toM]
  simp only [compress, rangeProj, map_mul, StarAlgEquiv.apply_symm_apply, Matrix.mul_assoc]

theorem rangeProj_mul_mul (Z : Mat n) :
    rangeProj W * Z * rangeProj W = toM.symm (W * Wᴴ * toM Z * (W * Wᴴ)) := by
  rw [← EquivLike.apply_eq_iff_eq toM]
  simp only [rangeProj, map_mul, StarAlgEquiv.apply_symm_apply]

variable (hW : Wᴴ * W = 1)
include hW

theorem compress_rangeProj : compress W (rangeProj W) = 1 := by
  rw [← EquivLike.apply_eq_iff_eq toM]
  simp only [compress, rangeProj, StarAlgEquiv.apply_symm_apply, map_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]

theorem isStarProjection_rangeProj : IsStarProjection (rangeProj W) := by
  refine ⟨?_, ?_⟩
  · show rangeProj W * rangeProj W = rangeProj W
    rw [← EquivLike.apply_eq_iff_eq toM]
    simp only [rangeProj, map_mul, StarAlgEquiv.apply_symm_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]
  · show star (rangeProj W) = rangeProj W
    rw [← EquivLike.apply_eq_iff_eq toM]
    simp only [rangeProj, map_star, StarAlgEquiv.apply_symm_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

noncomputable def dilation : Mat r →⋆ₙₐ[ℂ] Mat n where
  toFun Y := toM.symm (W * toM Y * Wᴴ)
  map_smul' c Y := by
    rw [← EquivLike.apply_eq_iff_eq toM]
    simp only [map_smul, StarAlgEquiv.apply_symm_apply, Matrix.mul_smul, Matrix.smul_mul,
      MonoidHom.id_apply]
  map_zero' := by
    rw [← EquivLike.apply_eq_iff_eq toM]
    simp only [map_zero, Matrix.mul_zero, Matrix.zero_mul]
  map_add' Y Y' := by
    rw [← EquivLike.apply_eq_iff_eq toM]
    simp only [map_add, StarAlgEquiv.apply_symm_apply, Matrix.mul_add, Matrix.add_mul]
  map_mul' Y Y' := by
    rw [← EquivLike.apply_eq_iff_eq toM]
    simp only [map_mul, StarAlgEquiv.apply_symm_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]
  map_star' Y := by
    rw [← EquivLike.apply_eq_iff_eq toM]
    simp only [map_star, StarAlgEquiv.apply_symm_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem dilation_injective : Function.Injective (dilation hW) := by
  intro Y Y' h
  change toM.symm (W * toM Y * Wᴴ) = toM.symm (W * toM Y' * Wᴴ) at h
  have h1 := congrArg (fun Z => Wᴴ * toM Z * W) h
  simp only [StarAlgEquiv.apply_symm_apply] at h1
  simp only [← Matrix.mul_assoc, hW, Matrix.one_mul] at h1
  simp only [Matrix.mul_assoc, hW, Matrix.mul_one] at h1
  exact toM.injective h1

theorem norm_compress_le (Z : Mat n) : ‖compress W Z‖ ≤ ‖Z‖ := by
  have h1 : dilation hW (compress W Z) = rangeProj W * Z * rangeProj W := by
    change toM.symm (W * toM (toM.symm (Wᴴ * toM Z * W)) * Wᴴ) = _
    rw [← EquivLike.apply_eq_iff_eq toM]
    simp only [rangeProj, StarAlgEquiv.apply_symm_apply, map_mul, Matrix.mul_assoc]
  have h2 : ‖rangeProj W‖ ≤ 1 := (isStarProjection_rangeProj hW).norm_le
  rw [← NonUnitalStarAlgHom.norm_map (dilation hW) (dilation_injective hW), h1]
  calc ‖rangeProj W * Z * rangeProj W‖ ≤ ‖rangeProj W‖ * ‖Z‖ * ‖rangeProj W‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖Z‖ * 1 := by gcongr
    _ = ‖Z‖ := by ring

theorem trace_compress_eq (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace ((Wᴴ * M * W)ᴴ * (Wᴴ * M * W)) =
      Matrix.trace ((W * Wᴴ * M * (W * Wᴴ))ᴴ * (W * Wᴴ * M * (W * Wᴴ))) := by
  have hWW : ∀ X : Matrix (Fin r) (Fin n) ℂ, Wᴴ * (W * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hWW]
  rw [Matrix.trace_mul_comm W]
  simp only [Matrix.mul_assoc, hW, Matrix.mul_one]

theorem mul_hsNormSq_compress_eq (Z : Mat n) :
    (r : ℝ) * hsNormSq (compress W Z) = n * hsNormSq (rangeProj W * Z * rangeProj W) := by
  rw [← traceRe_star_mul_self, ← traceRe_star_mul_self, rangeProj_mul_mul]
  exact congrArg Complex.re (trace_compress_eq hW (toM Z))

theorem hsNormSq_rangeProj_mul_le (Z : Mat n) :
    hsNormSq (rangeProj W * Z * rangeProj W) ≤ hsNormSq Z := by
  have h2 : ‖rangeProj W‖ ≤ 1 := (isStarProjection_rangeProj hW).norm_le
  have h3 : ‖rangeProj W‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
  calc hsNormSq (rangeProj W * Z * rangeProj W)
      ≤ hsNormSq (rangeProj W * Z) * ‖rangeProj W‖ ^ 2 := hsNormSq_mul_le' _ _
    _ ≤ (‖rangeProj W‖ ^ 2 * hsNormSq Z) * ‖rangeProj W‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hsNormSq_mul_le _ _) (sq_nonneg _)
    _ ≤ (1 * hsNormSq Z) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h3 (hsNormSq_nonneg Z)) h3 (sq_nonneg _)
          (by rw [one_mul]; exact hsNormSq_nonneg Z)
    _ = hsNormSq Z := by ring

theorem mul_hsNormSq_compress_le (Z : Mat n) :
    (r : ℝ) * hsNormSq (compress W Z) ≤ n * hsNormSq Z := by
  rw [mul_hsNormSq_compress_eq hW]
  exact mul_le_mul_of_nonneg_left (hsNormSq_rangeProj_mul_le hW Z) (Nat.cast_nonneg n)

theorem ntrace_rangeProj : ntrace (rangeProj W) = (r : ℂ) / n := by
  show Matrix.trace (W * Wᴴ) / (n : ℂ) = (r : ℂ) / n
  rw [Matrix.trace_mul_comm, hW, Matrix.trace_one, Fintype.card_fin]

end Compression

end B0127
