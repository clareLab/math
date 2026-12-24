module

public import B0092.Sofic.Rational
public import Mathlib.Data.Matrix.Block
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements B0092.Statements

universe u

section Householder

variable {m : ℕ}

noncomputable def householderMatrix {K : Type*} [Field K] (v : Fin m → K) :
    Matrix (Fin m) (Fin m) K :=
  1 - (2 / (v ⬝ᵥ v)) • Matrix.vecMulVec v v

theorem householderMatrix_apply {K : Type*} [Field K] (v : Fin m → K) (i j : Fin m) :
    householderMatrix v i j = (1 : Matrix (Fin m) (Fin m) K) i j - 2 / (v ⬝ᵥ v) * (v i * v j) := by
  simp [householderMatrix, Matrix.vecMulVec_apply]

theorem householderMatrix_map (q : Fin m → ℚ) :
    (householderMatrix q).map ((↑) : ℚ → ℝ) = householderMatrix fun i => (q i : ℝ) := by
  ext i j
  rw [Matrix.map_apply, householderMatrix_apply, householderMatrix_apply]
  by_cases h : i = j <;> simp [Matrix.one_apply, h, dotProduct]

theorem householderMatrix_transpose {K : Type*} [Field K] (v : Fin m → K) :
    (householderMatrix v)ᵀ = householderMatrix v := by
  ext i j
  rw [Matrix.transpose_apply, householderMatrix_apply, householderMatrix_apply, mul_comm (v j)]
  by_cases h : i = j
  · rw [h]
  · simp [h, Ne.symm h]

theorem householderMatrix_mul_self {K : Type*} [Field K] (v : Fin m → K) :
    householderMatrix v * householderMatrix v = 1 := by
  by_cases hv : v ⬝ᵥ v = 0
  · simp [householderMatrix, hv]
  · have hP : Matrix.vecMulVec v v * Matrix.vecMulVec v v = (v ⬝ᵥ v) • Matrix.vecMulVec v v := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp only [householderMatrix, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul]
    have e : 2 / (v ⬝ᵥ v) * (2 / (v ⬝ᵥ v) * (v ⬝ᵥ v)) = 2 / (v ⬝ᵥ v) + 2 / (v ⬝ᵥ v) := by
      field_simp
      ring
    rw [e, add_smul]
    abel

theorem householderMatrix_mem_orthogonalGroup {K : Type*} [Field K] (v : Fin m → K) :
    householderMatrix v ∈ Matrix.orthogonalGroup (Fin m) K := by
  rw [Matrix.mem_orthogonalGroup_iff', householderMatrix_transpose]
  exact householderMatrix_mul_self v

theorem householderMatrix_mulVec (v x : Fin m → ℝ) :
    householderMatrix v *ᵥ x = x - (2 * (v ⬝ᵥ x) / (v ⬝ᵥ v)) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, householderMatrix_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem single_dotProduct' (j : Fin m) (x : Fin m → ℝ) : Pi.single j 1 ⬝ᵥ x = x j := by
  simp [dotProduct, Pi.single_apply]

theorem exists_householder_prod_aux : ∀ N : ℕ, ∀ O : Matrix (Fin m) (Fin m) ℝ, Oᵀ * O = 1 →
    (univ.filter fun j => (fun i => O i j) ≠ Pi.single j 1).card ≤ N →
    ∃ l : List (Fin m → ℝ), O = (l.map householderMatrix).prod := by
  intro N
  induction N with
  | zero =>
    intro O _ hN
    refine ⟨[], ?_⟩
    rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at hN
    ext i j
    have := congrFun (not_not.mp (hN (mem_univ j))) i
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    rw [this, Pi.single_apply]
  | succ N ih =>
    intro O hO hN
    by_cases hle : (univ.filter fun j => (fun i => O i j) ≠ Pi.single j 1).card ≤ N
    · exact ih O hO hle
    obtain ⟨j, hj⟩ : (univ.filter fun j => (fun i => O i j) ≠ Pi.single j 1).Nonempty := by
      rw [← card_pos]
      omega
    have hjne := (mem_filter.mp hj).2
    set w : Fin m → ℝ := fun i => O i j with hw
    set e : Fin m → ℝ := Pi.single j 1 with he
    set v := w - e with hv
    have hv0 : v ≠ 0 := fun h => hjne (sub_eq_zero.mp h)
    have hvv : v ⬝ᵥ v ≠ 0 := fun h => hv0 (dotProduct_self_eq_zero.mp h)
    have horth : ∀ k k', (fun i => O i k) ⬝ᵥ (fun i => O i k') =
        (1 : Matrix (Fin m) (Fin m) ℝ) k k' := by
      intro k k'
      rw [← hO]
      rfl
    have hww : w ⬝ᵥ w = 1 := by
      rw [horth, Matrix.one_apply, ite_eq_left rfl]
    set H := householderMatrix v with hH
    set O' := H * O with hO'
    have hO'o : O'ᵀ * O' = 1 := by
      rw [hO', Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᵀ, hH,
        householderMatrix_transpose, householderMatrix_mul_self, Matrix.one_mul, hO]
    have hcolO' : ∀ k, (fun i => O' i k) = H *ᵥ fun i => O i k := fun k => rfl
    have hsub : (univ.filter fun k => (fun i => O' i k) ≠ Pi.single k 1) ⊆
        (univ.filter fun k => (fun i => O i k) ≠ Pi.single k 1).erase j := by
      intro k hk
      rw [mem_filter] at hk
      rw [mem_erase, mem_filter]
      by_cases hkj : k = j
      · exfalso
        apply hk.2
        rw [hcolO', hkj, hH, householderMatrix_mulVec]
        have hvw : v ⬝ᵥ w = 1 - w j := by
          rw [hv, sub_dotProduct, hww, he, single_dotProduct']
        have hvv' : v ⬝ᵥ v = 2 - 2 * w j := by
          rw [hv, sub_dotProduct, dotProduct_sub, dotProduct_sub, hww,
            he, single_dotProduct', dotProduct_comm, single_dotProduct',
            single_dotProduct']
          simp
          ring
        have hc : 2 * (v ⬝ᵥ w) / (v ⬝ᵥ v) = 1 := by
          rw [div_eq_one_iff_eq hvv, hvw, hvv']
          ring
        show w - (2 * (v ⬝ᵥ w) / (v ⬝ᵥ v)) • v = e
        rw [hc, one_smul, hv]
        abel
      · refine ⟨hkj, mem_univ k, fun heq => hk.2 ?_⟩
        rw [hcolO', heq, householderMatrix_mulVec]
        have hvk : v ⬝ᵥ Pi.single k 1 = 0 := by
          rw [dotProduct_comm, single_dotProduct', hv, Pi.sub_apply, he,
            Pi.single_apply, ite_eq_right hkj, sub_zero]
          have h1 := horth k j
          rw [Matrix.one_apply, ite_eq_right hkj, heq, single_dotProduct'] at h1
          exact h1
        rw [hvk, mul_zero, zero_div, zero_smul, sub_zero]
    have hcard : (univ.filter fun k => (fun i => O' i k) ≠ Pi.single k 1).card ≤ N := by
      have h1 := card_le_card hsub
      rw [card_erase_of_mem hj] at h1
      omega
    obtain ⟨l, hl⟩ := ih O' hO'o hcard
    refine ⟨v :: l, ?_⟩
    rw [List.map_cons, List.prod_cons, ← hl, hO', ← Matrix.mul_assoc, hH,
      householderMatrix_mul_self, Matrix.one_mul]

theorem exists_householder_prod (O : Matrix (Fin m) (Fin m) ℝ) (hO : Oᵀ * O = 1) :
    ∃ l : List (Fin m → ℝ), (∀ v ∈ l, v ≠ 0) ∧ O = (l.map householderMatrix).prod := by
  obtain ⟨l, hl⟩ := exists_householder_prod_aux _ O hO le_rfl
  have hfil : ∀ l : List (Fin m → ℝ), (l.map householderMatrix).prod =
      ((l.filter fun v => v ≠ 0).map householderMatrix).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a = 0
      · rw [List.filter_cons_of_neg (by simp [ha]), List.map_cons, List.prod_cons, ← ih, ha]
        simp [householderMatrix]
      · rw [List.filter_cons_of_pos (by simp [ha]), List.map_cons, List.prod_cons,
          List.map_cons, List.prod_cons, ih]
  refine ⟨l.filter fun v => v ≠ 0, fun v hv => ?_, hl.trans (hfil l)⟩
  simpa using (List.mem_filter.mp hv).2

theorem prod_householderMatrix_mem (l : List (Fin m → ℚ)) :
    (l.map householderMatrix).prod ∈ Matrix.orthogonalGroup (Fin m) ℚ := by
  refine list_prod_mem fun M hM => ?_
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hM
  exact householderMatrix_mem_orthogonalGroup v

theorem hsNorm_zero : hsNorm (0 : Matrix (Fin m) (Fin m) ℝ) = 0 := by
  simp [hsNorm]

theorem exists_rat_near_householder (a : Fin m → ℝ) (ha : a ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ q : Fin m → ℚ,
      hsNorm ((householderMatrix q).map ((↑) : ℚ → ℝ) - householderMatrix a) < η := by
  have haa : a ⬝ᵥ a ≠ 0 := fun h => ha (dotProduct_self_eq_zero.mp h)
  have hden : ContinuousAt (fun x : Fin m → ℝ => 2 / (x ⬝ᵥ x)) a := by
    refine continuousAt_const.div ?_ haa
    simp only [dotProduct]
    fun_prop
  have hent : ∀ i j, ContinuousAt (fun x : Fin m → ℝ => householderMatrix x i j) a := by
    intro i j
    simp only [householderMatrix_apply]
    exact continuousAt_const.sub (hden.mul (by fun_prop))
  set f : (Fin m → ℝ) → ℝ := fun x => hsNorm (householderMatrix x - householderMatrix a) with hf
  have hfc : ContinuousAt f a := by
    simp only [hf, hsNorm]
    refine Real.continuous_sqrt.continuousAt.comp (ContinuousAt.div_const ?_ _)
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hent i j).sub continuousAt_const).pow 2
  have hfa : f a = 0 := by
    simp only [hf, sub_self, hsNorm_zero]
  have hU : f ⁻¹' Set.Iio η ∈ nhds a :=
    hfc.preimage_mem_nhds (Iio_mem_nhds (by rw [hfa]; exact hη))
  obtain ⟨t, hts, hto, hat⟩ := mem_nhds_iff.mp hU
  have hd : DenseRange (Pi.map fun (_ : Fin m) => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hd.exists_mem_open hto ⟨a, hat⟩
  refine ⟨q, ?_⟩
  rw [householderMatrix_map]
  exact hts hq

theorem exists_rat_near_prod (l : List (Fin m → ℝ)) (hl : ∀ v ∈ l, v ≠ 0) {η : ℝ}
    (hη : 0 < η) : ∃ l' : List (Fin m → ℚ),
      hsNorm (((l'.map householderMatrix).prod).map ((↑) : ℚ → ℝ) -
        (l.map householderMatrix).prod) < η := by
  induction l generalizing η with
  | nil =>
    refine ⟨[], ?_⟩
    simp only [List.map_nil, List.prod_nil, map_one_ratCast, sub_self, hsNorm_zero]
    exact hη
  | cons a l ih =>
    obtain ⟨q, hq⟩ := exists_rat_near_householder a (hl a (List.mem_cons_self ..))
      (half_pos hη)
    obtain ⟨l', hl'⟩ := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)) (half_pos hη)
    refine ⟨q :: l', ?_⟩
    have hMo := transpose_mul_self_map_of_mem (prod_householderMatrix_mem l')
    have hHo : (householderMatrix a)ᵀ * householderMatrix a = 1 := by
      rw [householderMatrix_transpose]
      exact householderMatrix_mul_self a
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul_ratCast]
    have := hsNorm_mul_sub_mul_le ((householderMatrix q).map ((↑) : ℚ → ℝ))
      (((l'.map householderMatrix).prod).map ((↑) : ℚ → ℝ)) (householderMatrix a)
      (l.map householderMatrix).prod (mul_eq_one_comm.mp hMo) hHo
    linarith

theorem exists_rat_orthogonal_near (O : Matrix (Fin m) (Fin m) ℝ) (hO : Oᵀ * O = 1) {η : ℝ}
    (hη : 0 < η) : ∃ B : Matrix (Fin m) (Fin m) ℚ, B ∈ Matrix.orthogonalGroup (Fin m) ℚ ∧
      hsNorm (B.map ((↑) : ℚ → ℝ) - O) < η := by
  obtain ⟨l, hl, hOl⟩ := exists_householder_prod O hO
  obtain ⟨l', hl'⟩ := exists_rat_near_prod l hl hη
  exact ⟨_, prod_householderMatrix_mem l', hOl ▸ hl'⟩

end Householder

section Realification

variable {n : ℕ}

noncomputable def realification (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im)
      (M.map Complex.re))

theorem map_re_mul (M N : Matrix (Fin n) (Fin n) ℂ) :
    (M * N).map Complex.re = M.map Complex.re * N.map Complex.re -
      M.map Complex.im * N.map Complex.im := by
  ext i j
  simp [Matrix.mul_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]

theorem map_im_mul (M N : Matrix (Fin n) (Fin n) ℂ) :
    (M * N).map Complex.im = M.map Complex.re * N.map Complex.im +
      M.map Complex.im * N.map Complex.re := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]

theorem realification_mul (M N : Matrix (Fin n) (Fin n) ℂ) :
    realification (M * N) = realification M * realification N := by
  simp only [realification, Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, map_re_mul, map_im_mul]
  congr 1
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | noncomm_ring | abel

theorem realification_one : realification (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).map Complex.re = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h2 : (1 : Matrix (Fin n) (Fin n) ℂ).map Complex.im = 0 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  simp only [realification, Matrix.reindex_apply, h1, h2, neg_zero, Matrix.fromBlocks_one,
    Matrix.submatrix_one_equiv]

theorem realification_sub (M N : Matrix (Fin n) (Fin n) ℂ) :
    realification (M - N) = realification M - realification N := by
  have hb : Matrix.fromBlocks ((M - N).map Complex.re) (-((M - N).map Complex.im))
      ((M - N).map Complex.im) ((M - N).map Complex.re) =
      Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im)
        (M.map Complex.re) -
      Matrix.fromBlocks (N.map Complex.re) (-(N.map Complex.im)) (N.map Complex.im)
        (N.map Complex.re) := by
    ext (i | i) (j | j) <;> first | (simp; done) | (simp; ring)
  simp only [realification, Matrix.reindex_apply]
  rw [hb]
  ext a b
  rfl

theorem realification_conjTranspose (M : Matrix (Fin n) (Fin n) ℂ) :
    realification Mᴴ = (realification M)ᵀ := by
  simp only [realification, Matrix.reindex_apply, Matrix.transpose_submatrix,
    Matrix.fromBlocks_transpose]
  congr 1
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp

theorem hsNorm_realification (M : Matrix (Fin n) (Fin n) ℂ) :
    hsNorm (realification M) = hsNormC M := by
  simp only [hsNorm, hsNormC]
  congr 1
  have hsum : ∑ a, ∑ b, realification M a b ^ 2 = 2 * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
    simp only [realification, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun s => ∑ b,
      Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im)
        (M.map Complex.re) s (finSumFinEquiv.symm b) ^ 2) fun _ => rfl]
    simp only [fun s => Fintype.sum_equiv finSumFinEquiv.symm _ (fun t =>
      Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im)
        (M.map Complex.re) s t ^ 2) fun _ => rfl]
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply,
      Matrix.neg_apply, neg_sq, Complex.sq_norm, Complex.normSq_apply]
    simp only [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [hsum, Nat.cast_add, ← two_mul, mul_div_mul_left _ _ two_ne_zero]

theorem realification_mem_orthogonal {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (realification M)ᵀ * realification M = 1 := by
  rw [← realification_conjTranspose, ← realification_mul, ← realification_one]
  congr 1
  rw [Matrix.mem_unitaryGroup_iff'] at hM
  rw [← Matrix.star_eq_conjTranspose]
  exact hM

end Realification

theorem orthogonal_models_of_isHyperlinear {G : Type u} [Group G] (hyp : IsHyperlinear G)
    (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) ℚ), 0 < n ∧
      (∀ g, A g ∈ Matrix.orthogonalGroup (Fin n) ℚ) ∧ A 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, hsNorm ((A (g * h) - A g * A h).map ((↑) : ℚ → ℝ)) ≤ ε) ∧
      ∀ g ∈ F, g ≠ 1 → Real.sqrt 2 - ε ≤ hsNorm ((A g - 1).map ((↑) : ℚ → ℝ)) := by
  classical
  set F' : Finset G := F ∪ F.biUnion (fun g => F.image fun h => g * h) ∪ {1} with hF'
  have hFF : ∀ g ∈ F, g ∈ F' := fun g hg => by simp [hF', hg]
  have hmulF : ∀ g ∈ F, ∀ h ∈ F, g * h ∈ F' := fun g hg h hh =>
    mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨g, hg, mem_image.mpr ⟨h, hh, rfl⟩⟩))
  obtain ⟨n, θ, hn, hθu, hθ1, hθdef, hθsep⟩ := hyp F' (ε / 3) (by positivity)
  set R : G → Matrix (Fin (n + n)) (Fin (n + n)) ℝ := fun g => realification (θ g) with hR
  have hRo : ∀ g, (R g)ᵀ * R g = 1 := fun g => realification_mem_orthogonal (hθu g)
  have happ : ∀ g, ∃ B : Matrix (Fin (n + n)) (Fin (n + n)) ℚ,
      B ∈ Matrix.orthogonalGroup (Fin (n + n)) ℚ ∧ (g = 1 → B = 1) ∧
        hsNorm (B.map ((↑) : ℚ → ℝ) - R g) ≤ ε / 9 := by
    intro g
    by_cases hg : g = 1
    · refine ⟨1, one_mem _, fun _ => rfl, ?_⟩
      rw [map_one_ratCast, hR]
      simp only [hg, hθ1, realification_one, sub_self, hsNorm_zero]
      positivity
    · obtain ⟨B, hB, hBn⟩ := exists_rat_orthogonal_near (R g) (hRo g) (by positivity : 0 < ε / 9)
      exact ⟨B, hB, fun h => absurd h hg, hBn.le⟩
  choose A hAo hA1 hAn using happ
  have hAro : ∀ g, ((A g).map ((↑) : ℚ → ℝ))ᵀ * (A g).map ((↑) : ℚ → ℝ) = 1 :=
    fun g => transpose_mul_self_map_of_mem (hAo g)
  refine ⟨n + n, A, by omega, hAo, hA1 1 rfl, fun g hg h hh => ?_, fun g hg hg1 => ?_⟩
  · rw [map_sub_ratCast, map_mul_ratCast]
    have h1 := hsNorm_sub_le_sub_add ((A (g * h)).map ((↑) : ℚ → ℝ)) (R (g * h))
      ((A g).map ((↑) : ℚ → ℝ) * (A h).map ((↑) : ℚ → ℝ))
    have h2 := hsNorm_sub_le_sub_add (R (g * h)) (R g * R h)
      ((A g).map ((↑) : ℚ → ℝ) * (A h).map ((↑) : ℚ → ℝ))
    have h3 := hsNorm_mul_sub_mul_le (R g) (R h) ((A g).map ((↑) : ℚ → ℝ))
      ((A h).map ((↑) : ℚ → ℝ))
      (mul_eq_one_comm.mp (hRo h)) (hAro g)
    have h4 := hAn (g * h)
    have h5 : hsNorm (R (g * h) - R g * R h) ≤ ε / 3 := by
      rw [hR]
      simp only
      rw [← realification_mul, ← realification_sub, hsNorm_realification]
      exact hθdef g (hFF g hg) h (hFF h hh)
    have h6 := hAn g
    have h7 := hAn h
    rw [hsNorm_sub_comm] at h6 h7
    linarith
  · rw [map_sub_ratCast, map_one_ratCast]
    have h1 := hsNorm_sub_le_sub_add (R g) ((A g).map ((↑) : ℚ → ℝ)) 1
    have h2 : Real.sqrt 2 - ε / 3 ≤ hsNorm (R g - 1) := by
      rw [hR]
      simp only
      rw [← realification_one, ← realification_sub, hsNorm_realification]
      exact hθsep g (hFF g hg) hg1
    have h3 := hAn g
    rw [hsNorm_sub_comm] at h3
    linarith

end B0092
