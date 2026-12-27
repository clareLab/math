module

public import B0156.Comparison.FunctionalCalculus
public import B0156.Concentration.MatrixBernstein
public import B0156.Sampling.SpectralBands

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def inverseRoot (lam : ι → ℝ) (i : ι) : ℝ :=
  if 0 < lam i then (Real.sqrt (lam i))⁻¹ else 0

noncomputable def inverseRootMatrix (lam : ι → ℝ) : Matrix ι ι ℂ :=
  diagonal fun i => (inverseRoot lam i : ℂ)

noncomputable def normalizedMatrix (lam : ι → ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (inverseRootMatrix lam)ᴴ * A * inverseRootMatrix lam

def compressionMap (R Q : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun M := Rᴴ * M * R - Qᴴ * (Rᴴ * M * R) * Q
  map_add' M M' := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c M := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

noncomputable def deviationMatrix (lam : ι → ℝ) (g : ℝ) (l : ℕ) (m : ℝ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (coordinateProjection (upperSet lam g l))ᴴ *
    ((m : ℂ) • normalizedMatrix lam A - coordinateProjection (positiveSet lam)) *
    coordinateProjection (upperSet lam g l)

noncomputable def bandMatrix (lam : ι → ℝ) (g : ℝ) (l : ℕ) (m : ℝ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  compressionMap (coordinateProjection (upperSet lam g l))
    (coordinateProjection (upperSet lam g (l + 1)))
    ((m : ℂ) • normalizedMatrix lam A - coordinateProjection (positiveSet lam))

variable {lam : ι → ℝ} {g : ℝ}

omit [Fintype ι] in
lemma inverseRootMatrix_conjTranspose : (inverseRootMatrix lam)ᴴ = inverseRootMatrix lam :=
  (isHermitian_diagonal_ofReal _).eq

omit [Fintype ι] in
lemma coordinateProjection_conjTranspose (I : Finset ι) :
    (coordinateProjection I)ᴴ = coordinateProjection I :=
  (isHermitian_coordinateProjection I).eq

lemma hermitianForm_normalizedMatrix (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianForm (normalizedMatrix lam A) x =
      hermitianForm A (scaleVector (inverseRoot lam) x) := by
  unfold normalizedMatrix inverseRootMatrix
  rw [hermitianForm_conj, diagonal_ofReal_mulVec]

lemma normalizedMatrix_mulVec (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    normalizedMatrix lam A *ᵥ x =
      scaleVector (inverseRoot lam) (A *ᵥ scaleVector (inverseRoot lam) x) := by
  unfold normalizedMatrix
  rw [inverseRootMatrix_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec]
  unfold inverseRootMatrix
  rw [diagonal_ofReal_mulVec, diagonal_ofReal_mulVec]

lemma isHermitian_normalizedMatrix {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (normalizedMatrix lam A).IsHermitian :=
  isHermitian_conjTranspose_mul_mul _ hA

omit [DecidableEq ι] in
lemma isHermitian_compressionMap (R Q : Matrix ι ι ℂ) {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) : (compressionMap R Q M).IsHermitian :=
  (isHermitian_conjTranspose_mul_mul R hM).sub
    (isHermitian_conjTranspose_mul_mul Q (isHermitian_conjTranspose_mul_mul R hM))

lemma isHermitian_bandMatrix {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (l : ℕ) (m : ℝ) :
    (bandMatrix lam g l m A).IsHermitian :=
  isHermitian_compressionMap _ _
    ((isHermitian_ofReal_smul_matrix (isHermitian_normalizedMatrix hA) m).sub
      (isHermitian_coordinateProjection _))

omit [Fintype ι] in
lemma scaleVector_restrictVector (d : ι → ℝ) (I : Finset ι) (x : ι → ℂ) :
    scaleVector d (restrictVector I x) = restrictVector I (scaleVector d x) := by
  ext i
  by_cases h : i ∈ I <;> simp [scaleVector, restrictVector, h]

lemma sqNorm_scaleVector_inverseRoot_le (hg : 0 < g) (l : ℕ) (x : ι → ℂ) :
    sqNorm (scaleVector (inverseRoot lam) (restrictVector (upperSet lam g l) x)) ≤
      sqNorm (restrictVector (upperSet lam g l) x) / (2 ^ l * g) := by
  have hpos : 0 < 2 ^ l * g := mul_pos (pow_pos two_pos l) hg
  unfold sqNorm
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ upperSet lam g l
  · have h1 := (mem_filter.mp hi).2
    have hl : 0 < lam i := lt_of_lt_of_le hpos h1
    simp only [scaleVector, restrictVector, hi, ite_true, inverseRoot, hl, Complex.normSq_mul,
      Complex.normSq_ofReal]
    have hs : (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹ = (lam i)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hl.le]
    rw [hs, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (Complex.normSq_nonneg _) hpos h1
  · simp [scaleVector, restrictVector, hi]

lemma hermitianForm_deviationMatrix (hg : 0 < g) (l : ℕ) (m : ℝ) (A : Matrix ι ι ℂ)
    (x : ι → ℂ) :
    hermitianForm (deviationMatrix lam g l m A) x =
      m * hermitianForm A (scaleVector (inverseRoot lam) (restrictVector (upperSet lam g l) x)) -
        sqNorm (restrictVector (upperSet lam g l) x) := by
  unfold deviationMatrix
  rw [hermitianForm_conj, coordinateProjection_mulVec, hermitianForm_sub, hermitianForm_smul,
    hermitianForm_normalizedMatrix, hermitianForm_coordinateProjection,
    restrictVector_of_subset (upperSet_subset_positiveSet hg l)]

lemma bandMatrix_eq (l : ℕ) (m : ℝ) (A : Matrix ι ι ℂ) :
    bandMatrix lam g l m A = deviationMatrix lam g l m A -
      (coordinateProjection (upperSet lam g (l + 1)))ᴴ * deviationMatrix lam g l m A *
        coordinateProjection (upperSet lam g (l + 1)) := rfl

lemma hermitianForm_bandMatrix (l : ℕ) (m : ℝ) (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianForm (bandMatrix lam g l m A) x = hermitianForm (deviationMatrix lam g l m A) x -
      hermitianForm (deviationMatrix lam g l m A) (restrictVector (upperSet lam g (l + 1)) x) := by
  rw [bandMatrix_eq, hermitianForm_sub, hermitianForm_conj, coordinateProjection_mulVec]

lemma hermitianForm_bounds {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {b : ℝ}
    (hb : A ≤ (b : ℂ) • 1) (x : ι → ℂ) :
    0 ≤ hermitianForm A x ∧ hermitianForm A x ≤ b * sqNorm x := by
  refine ⟨hermitianForm_nonneg hA x, ?_⟩
  have := hermitianForm_mono hb x
  rwa [hermitianForm_smul, hermitianForm_one] at this

lemma hermitianForm_deviationMatrix_bounds (hg : 0 < g) (l : ℕ) {m : ℝ} (hm : 0 ≤ m)
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {b : ℝ} (hb0 : 0 ≤ b) (hb : A ≤ (b : ℂ) • 1)
    (x : ι → ℂ) :
    -sqNorm x ≤ hermitianForm (deviationMatrix lam g l m A) x ∧
      hermitianForm (deviationMatrix lam g l m A) x ≤
        (max 1 (m * b / (2 ^ l * g)) - 1) * sqNorm x := by
  have hpos : 0 < 2 ^ l * g := mul_pos (pow_pos two_pos l) hg
  rw [hermitianForm_deviationMatrix hg]
  set u := restrictVector (upperSet lam g l) x
  have hu := sqNorm_restrictVector_le (upperSet lam g l) x
  have hsc := sqNorm_scaleVector_inverseRoot_le (lam := lam) hg l x
  obtain ⟨h1, h2⟩ := hermitianForm_bounds hA hb (scaleVector (inverseRoot lam) u)
  have hu0 := sqNorm_nonneg u
  constructor
  · nlinarith [mul_nonneg hm h1]
  · have h3 : m * hermitianForm A (scaleVector (inverseRoot lam) u) ≤
        m * b / (2 ^ l * g) * sqNorm u := by
      calc m * hermitianForm A (scaleVector (inverseRoot lam) u)
          ≤ m * (b * (sqNorm u / (2 ^ l * g))) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hsc hb0)) hm
        _ = m * b / (2 ^ l * g) * sqNorm u := by ring
    have h4 : m * b / (2 ^ l * g) ≤ max 1 (m * b / (2 ^ l * g)) := le_max_right _ _
    have h5 : 0 ≤ max 1 (m * b / (2 ^ l * g)) - 1 := by
      linarith [le_max_left 1 (m * b / (2 ^ l * g))]
    nlinarith [mul_le_mul_of_nonneg_left hu h5]

omit [Fintype ι] in
lemma restrictVector_sub_self (I : Finset ι) (c : ℂ) (a x : ι → ℂ) :
    restrictVector I (c • a - restrictVector I x) =
      c • restrictVector I a - restrictVector I x := by
  ext i
  by_cases h : i ∈ I <;> simp [restrictVector, h]

lemma star_restrictVector_dotProduct (I : Finset ι) (x v : ι → ℂ) :
    star (restrictVector I x) ⬝ᵥ restrictVector I v = star (restrictVector I x) ⬝ᵥ v := by
  unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [restrictVector, h]

lemma deviationMatrix_mulVec (hg : 0 < g) (l : ℕ) (m : ℝ) (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    deviationMatrix lam g l m A *ᵥ x = (m : ℂ) • restrictVector (upperSet lam g l)
      (normalizedMatrix lam A *ᵥ restrictVector (upperSet lam g l) x) -
        restrictVector (upperSet lam g l) x := by
  unfold deviationMatrix
  rw [coordinateProjection_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec,
    coordinateProjection_mulVec, coordinateProjection_mulVec, sub_mulVec, Matrix.smul_mulVec,
    coordinateProjection_mulVec, restrictVector_of_subset (upperSet_subset_positiveSet hg l),
    restrictVector_sub_self]

lemma hermitianForm_diagonal_inverseRoot (hl : ∀ i, 0 ≤ lam i) (y : ι → ℂ) :
    hermitianForm (diagonal fun i => (lam i : ℂ)) (scaleVector (inverseRoot lam) y) =
      sqNorm (restrictVector (positiveSet lam) y) := by
  rw [hermitianForm_diagonal, sqNorm_restrictVector, positiveSet, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : 0 < lam i
  · simp only [scaleVector, inverseRoot, h, ite_true, Complex.normSq_mul, Complex.normSq_ofReal]
    have hs : (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹ = (lam i)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h.le]
    rw [← mul_assoc, hs, mul_inv_cancel₀ h.ne', one_mul]
  · have h0 : lam i = 0 := le_antisymm (not_lt.mp h) (hl i)
    simp [h0]

lemma sqNorm_deviationMatrix_mulVec_le (hg : 0 < g) (l : ℕ) {m : ℝ} {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) {b : ℝ} (hb : A ≤ (b : ℂ) • 1) (x : ι → ℂ) :
    sqNorm (deviationMatrix lam g l m A *ᵥ x) ≤
      m ^ 2 * (b / (2 ^ l * g)) *
          hermitianForm A (scaleVector (inverseRoot lam) (restrictVector (upperSet lam g l) x)) -
        2 * m *
          hermitianForm A (scaleVector (inverseRoot lam) (restrictVector (upperSet lam g l) x)) +
        sqNorm (restrictVector (upperSet lam g l) x) := by
  have hpos : 0 < 2 ^ l * g := mul_pos (pow_pos two_pos l) hg
  rw [deviationMatrix_mulVec hg, sqNorm_smul_sub, star_restrictVector_dotProduct]
  set w := restrictVector (upperSet lam g l) x
  set v := scaleVector (inverseRoot lam) w
  have hre : (star w ⬝ᵥ (normalizedMatrix lam A *ᵥ w)).re = hermitianForm A v := by
    rw [← hermitianForm_normalizedMatrix]
    rfl
  have ha : sqNorm (restrictVector (upperSet lam g l) (normalizedMatrix lam A *ᵥ w)) ≤
      b / (2 ^ l * g) * hermitianForm A v := by
    rw [normalizedMatrix_mulVec, ← scaleVector_restrictVector]
    have h1 := sqNorm_scaleVector_inverseRoot_le (lam := lam) hg l (A *ᵥ v)
    have h2 := sqNorm_restrictVector_le (upperSet lam g l) (A *ᵥ v)
    have h3 := sqNorm_mulVec_le hA hb v
    calc _ ≤ sqNorm (restrictVector (upperSet lam g l) (A *ᵥ v)) / (2 ^ l * g) := h1
      _ ≤ sqNorm (A *ᵥ v) / (2 ^ l * g) := div_le_div_of_nonneg_right h2 hpos.le
      _ ≤ b * hermitianForm A v / (2 ^ l * g) := div_le_div_of_nonneg_right h3 hpos.le
      _ = b / (2 ^ l * g) * hermitianForm A v := by ring
  rw [hre]
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  nlinarith [mul_le_mul_of_nonneg_left ha hm2]

lemma mulVec_single_apply (M : Matrix ι ι ℂ) (i a : ι) : (M *ᵥ Pi.single i 1) a = M a i := by
  simp [mulVec, dotProduct, Pi.single_apply]

lemma sqNorm_single (i : ι) : sqNorm (Pi.single i (1 : ℂ)) = 1 := by
  unfold sqNorm
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

lemma conj_coordinateProjection_apply (I : Finset ι) (M : Matrix ι ι ℂ) (a b : ι) :
    ((coordinateProjection I)ᴴ * M * coordinateProjection I) a b =
      if a ∈ I ∧ b ∈ I then M a b else 0 := by
  rw [coordinateProjection_conjTranspose]
  unfold coordinateProjection
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp [ha, hb]

lemma isHermitian_deviationMatrix {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (l : ℕ) (m : ℝ) :
    (deviationMatrix lam g l m A).IsHermitian :=
  isHermitian_conjTranspose_mul_mul _
    ((isHermitian_ofReal_smul_matrix (isHermitian_normalizedMatrix hA) m).sub
      (isHermitian_coordinateProjection _))

lemma frobeniusSq_bandMatrix_le (hg : 0 < g) (l : ℕ) (m : ℝ) {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    frobeniusSq (bandMatrix lam g l m A) ≤
      2 * ∑ i ∈ bandSet lam g l, sqNorm (deviationMatrix lam g l m A *ᵥ Pi.single i 1) := by
  set G := deviationMatrix lam g l m A with hGdef
  have hG : G.IsHermitian := isHermitian_deviationMatrix (lam := lam) (g := g) hA l m
  set ind : ι → ℝ := fun a => if a ∈ bandSet lam g l then 1 else 0 with hind
  have hGent : ∀ a b, G a b ≠ 0 → a ∈ upperSet lam g l ∧ b ∈ upperSet lam g l := by
    intro a b h
    rw [hGdef, deviationMatrix, conj_coordinateProjection_apply] at h
    by_contra hc
    simp [hc] at h
  have hbent : ∀ a b, bandMatrix lam g l m A a b =
      if a ∈ upperSet lam g (l + 1) ∧ b ∈ upperSet lam g (l + 1) then 0 else G a b := by
    intro a b
    rw [bandMatrix_eq, Matrix.sub_apply, conj_coordinateProjection_apply]
    split_ifs <;> simp [hGdef]
  have key : ∀ a b, Complex.normSq (bandMatrix lam g l m A a b) ≤
      Complex.normSq (G a b) * (ind a + ind b) := by
    intro a b
    have hia : 0 ≤ ind a := by simp only [hind]; split_ifs <;> norm_num
    have hib : 0 ≤ ind b := by simp only [hind]; split_ifs <;> norm_num
    rw [hbent]
    by_cases h0 : G a b = 0
    · split_ifs <;> simp [h0]
    obtain ⟨ha, hb⟩ := hGent a b h0
    split_ifs with h
    · rw [Complex.normSq_zero]
      exact mul_nonneg (Complex.normSq_nonneg _) (add_nonneg hia hib)
    · have hone : 1 ≤ ind a + ind b := by
        rw [upperSet_eq_union hg l] at ha hb
        rcases mem_union.mp ha with ha' | ha'
        · have : ind a = 1 := by simp [hind, ha']
          linarith
        · rcases mem_union.mp hb with hb' | hb'
          · have : ind b = 1 := by simp [hind, hb']
            linarith
          · exact absurd ⟨ha', hb'⟩ h
      have := Complex.normSq_nonneg (G a b)
      nlinarith
  have hcol : ∀ a, ∑ b, Complex.normSq (G b a) = sqNorm (G *ᵥ Pi.single a 1) := fun a => by
    unfold sqNorm
    exact sum_congr rfl fun b _ => by rw [mulVec_single_apply]
  have hrow : ∀ a, ∑ b, Complex.normSq (G a b) = sqNorm (G *ᵥ Pi.single a 1) := fun a => by
    rw [← hcol]
    refine sum_congr rfl fun b _ => ?_
    rw [← hG.apply b a, Complex.star_def, Complex.normSq_conj]
  unfold frobeniusSq
  calc ∑ a, ∑ b, Complex.normSq (bandMatrix lam g l m A a b)
      ≤ ∑ a, ∑ b, Complex.normSq (G a b) * (ind a + ind b) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => key a b
    _ = ∑ a, ind a * ∑ b, Complex.normSq (G a b) + ∑ b, ind b * ∑ a, Complex.normSq (G a b) := by
        calc ∑ a, ∑ b, Complex.normSq (G a b) * (ind a + ind b)
            = ∑ a, ∑ b, ind a * Complex.normSq (G a b) +
                ∑ a, ∑ b, ind b * Complex.normSq (G a b) := by
              rw [← sum_add_distrib]
              refine sum_congr rfl fun a _ => ?_
              rw [← sum_add_distrib]
              exact sum_congr rfl fun b _ => by ring
          _ = _ := by
              rw [sum_comm (f := fun a b => ind b * Complex.normSq (G a b))]
              simp only [mul_sum]
    _ = 2 * ∑ i ∈ bandSet lam g l, sqNorm (G *ᵥ Pi.single i 1) := by
        simp only [hrow, hcol, hind, ite_mul, one_mul, zero_mul]
        rw [sum_ite_mem, univ_inter]
        ring

lemma sum_hermitianForm_inverseRoot (hg : 0 < g) (l : ℕ) {κ : Type*} {E : Finset κ}
    {A : κ → Matrix ι ι ℂ} (hl : ∀ i, 0 ≤ lam i)
    (hsum : ∑ e ∈ E, A e = diagonal fun i => (lam i : ℂ)) (x : ι → ℂ) :
    ∑ e ∈ E, hermitianForm (A e)
        (scaleVector (inverseRoot lam) (restrictVector (upperSet lam g l) x)) =
      sqNorm (restrictVector (upperSet lam g l) x) := by
  rw [← hermitianForm_sum, hsum, hermitianForm_diagonal_inverseRoot hl,
    restrictVector_of_subset (upperSet_subset_positiveSet hg l)]

lemma sum_sqNorm_deviationMatrix_le (hg : 0 < g) (l : ℕ) {κ : Type*} {E : Finset κ}
    {A : κ → Matrix ι ι ℂ} (hA : ∀ e ∈ E, (A e).PosSemidef) {b : ℝ} (_ : 0 ≤ b)
    (hb : ∀ e ∈ E, A e ≤ (b : ℂ) • 1) (hl : ∀ i, 0 ≤ lam i)
    (hsum : ∑ e ∈ E, A e = diagonal fun i => (lam i : ℂ)) (x : ι → ℂ) :
    ∑ e ∈ E, sqNorm (deviationMatrix lam g l E.card (A e) *ᵥ x) ≤
      E.card * (max 1 (E.card * b / (2 ^ l * g)) * sqNorm x) := by
  have hpos : 0 < 2 ^ l * g := mul_pos (pow_pos two_pos l) hg
  set m : ℝ := (E.card : ℝ) with hm
  set w := restrictVector (upperSet lam g l) x
  set h : κ → ℝ := fun e => hermitianForm (A e) (scaleVector (inverseRoot lam) w) with hh
  have hH : ∑ e ∈ E, h e = sqNorm w := sum_hermitianForm_inverseRoot hg l hl hsum x
  have hw := sqNorm_restrictVector_le (upperSet lam g l) x
  have hw0 := sqNorm_nonneg w
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h1 : ∑ e ∈ E, sqNorm (deviationMatrix lam g l m (A e) *ᵥ x) ≤
      ∑ e ∈ E, (m ^ 2 * (b / (2 ^ l * g)) * h e - 2 * m * h e + sqNorm w) :=
    sum_le_sum fun e he => sqNorm_deviationMatrix_mulVec_le hg l (hA e he) (hb e he) x
  have h2 : ∑ e ∈ E, (m ^ 2 * (b / (2 ^ l * g)) * h e - 2 * m * h e + sqNorm w) =
      m * ((m * b / (2 ^ l * g) - 1) * sqNorm w) := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hH]
    rw [← hm]
    ring
  have hK1 : m * b / (2 ^ l * g) - 1 ≤ max 1 (m * b / (2 ^ l * g)) := by
    linarith [le_max_right 1 (m * b / (2 ^ l * g))]
  have hK0 : 0 ≤ max 1 (m * b / (2 ^ l * g)) := le_trans zero_le_one (le_max_left _ _)
  calc _ ≤ _ := h1
    _ = m * ((m * b / (2 ^ l * g) - 1) * sqNorm w) := h2
    _ ≤ m * (max 1 (m * b / (2 ^ l * g)) * sqNorm x) := by
        refine mul_le_mul_of_nonneg_left ?_ hm0
        calc (m * b / (2 ^ l * g) - 1) * sqNorm w ≤ max 1 (m * b / (2 ^ l * g)) * sqNorm w :=
              mul_le_mul_of_nonneg_right hK1 hw0
          _ ≤ max 1 (m * b / (2 ^ l * g)) * sqNorm x := mul_le_mul_of_nonneg_left hw hK0

lemma abs_hermitianForm_bandMatrix_le (hg : 0 < g) (l : ℕ) {m : ℝ} (hm : 0 ≤ m)
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {b : ℝ} (hb0 : 0 ≤ b) (hb : A ≤ (b : ℂ) • 1)
    (x : ι → ℂ) :
    |hermitianForm (bandMatrix lam g l m A) x| ≤ max 1 (m * b / (2 ^ l * g)) * sqNorm x := by
  rw [hermitianForm_bandMatrix]
  obtain ⟨h1, h2⟩ := hermitianForm_deviationMatrix_bounds (lam := lam) hg l hm hA hb0 hb x
  obtain ⟨h3, h4⟩ := hermitianForm_deviationMatrix_bounds (lam := lam) hg l hm hA hb0 hb
    (restrictVector (upperSet lam g (l + 1)) x)
  have h5 := sqNorm_restrictVector_le (upperSet lam g (l + 1)) x
  have h6 : 0 ≤ max 1 (m * b / (2 ^ l * g)) - 1 := by
    linarith [le_max_left 1 (m * b / (2 ^ l * g))]
  have h7 := mul_le_mul_of_nonneg_left h5 h6
  rw [abs_le]
  constructor <;> nlinarith

lemma sum_bandMatrix_eq_zero {κ : Type*} {E : Finset κ} {m : ℝ} (hmE : (E.card : ℝ) = m)
    {A : κ → Matrix ι ι ℂ} (hsum : ∑ e ∈ E, A e = diagonal fun i => (lam i : ℂ))
    (l : ℕ) : ∑ e ∈ E, ((1 / m : ℝ) : ℂ) • bandMatrix lam g l m (A e) = 0 := by
  have hnorm : ∑ e ∈ E, normalizedMatrix lam (A e) = coordinateProjection (positiveSet lam) := by
    unfold normalizedMatrix
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, inverseRootMatrix_conjTranspose]
    unfold inverseRootMatrix coordinateProjection
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases h : 0 < lam i
    · have hmem : i ∈ positiveSet lam := mem_filter.mpr ⟨mem_univ _, h⟩
      have e1 : (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ = 1 := by
        rw [mul_comm ((Real.sqrt (lam i))⁻¹) (lam i), mul_assoc, ← mul_inv,
          Real.mul_self_sqrt h.le, mul_inv_cancel₀ h.ne']
      simp only [inverseRoot, h, ite_true, hmem]
      exact_mod_cast e1
    · have hmem : i ∉ positiveSet lam := fun hh => h (mem_filter.mp hh).2
      simp [inverseRoot, h, hmem]
  have hzero : ∑ e ∈ E, ((1 / m : ℝ) : ℂ) • ((m : ℂ) • normalizedMatrix lam (A e) -
      coordinateProjection (positiveSet lam)) = 0 := by
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, hnorm, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, show ((E.card : ℂ)) = ((m : ℝ) : ℂ) by rw [← hmE]; simp,
      sub_self, smul_zero]
  have e2 : ∑ e ∈ E, ((1 / m : ℝ) : ℂ) • bandMatrix lam g l m (A e) =
      compressionMap (coordinateProjection (upperSet lam g l))
        (coordinateProjection (upperSet lam g (l + 1)))
        (∑ e ∈ E, ((1 / m : ℝ) : ℂ) • ((m : ℂ) • normalizedMatrix lam (A e) -
          coordinateProjection (positiveSet lam))) := by
    rw [map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [map_smul]
    rfl
  rw [e2, hzero, map_zero]

lemma sum_sqNorm_bandMatrix_le (hg : 0 < g) (l : ℕ) {κ : Type*} {E : Finset κ}
    {A : κ → Matrix ι ι ℂ} (hA : ∀ e ∈ E, (A e).PosSemidef) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ e ∈ E, A e ≤ (b : ℂ) • 1) (hl : ∀ i, 0 ≤ lam i)
    (hsum : ∑ e ∈ E, A e = diagonal fun i => (lam i : ℂ)) (x : ι → ℂ) :
    ∑ e ∈ E, sqNorm (bandMatrix lam g l E.card (A e) *ᵥ x) ≤
      E.card * (4 * max 1 (E.card * b / (2 ^ l * g)) * sqNorm x) := by
  set U' := upperSet lam g (l + 1)
  have hmul : ∀ e, bandMatrix lam g l E.card (A e) *ᵥ x =
      deviationMatrix lam g l E.card (A e) *ᵥ x -
        restrictVector U' (deviationMatrix lam g l E.card (A e) *ᵥ restrictVector U' x) := by
    intro e
    rw [bandMatrix_eq, sub_mulVec, coordinateProjection_conjTranspose, ← mulVec_mulVec,
      ← mulVec_mulVec, coordinateProjection_mulVec, coordinateProjection_mulVec]
  have h1 := sum_sqNorm_deviationMatrix_le (lam := lam) hg l hA hb0 hb hl hsum x
  have h2 := sum_sqNorm_deviationMatrix_le (lam := lam) hg l hA hb0 hb hl hsum
    (restrictVector U' x)
  have h3 := sqNorm_restrictVector_le U' x
  have hK0 : 0 ≤ max 1 ((E.card : ℝ) * b / (2 ^ l * g)) :=
    le_trans zero_le_one (le_max_left _ _)
  have hm0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  calc ∑ e ∈ E, sqNorm (bandMatrix lam g l E.card (A e) *ᵥ x)
      ≤ ∑ e ∈ E, (2 * sqNorm (deviationMatrix lam g l E.card (A e) *ᵥ x) +
          2 * sqNorm (deviationMatrix lam g l E.card (A e) *ᵥ restrictVector U' x)) := by
        refine sum_le_sum fun e _ => ?_
        rw [hmul]
        refine (sqNorm_sub_le _ _).trans ?_
        have := sqNorm_restrictVector_le U'
          (deviationMatrix lam g l E.card (A e) *ᵥ restrictVector U' x)
        linarith
    _ = 2 * ∑ e ∈ E, sqNorm (deviationMatrix lam g l E.card (A e) *ᵥ x) +
          2 * ∑ e ∈ E, sqNorm (deviationMatrix lam g l E.card (A e) *ᵥ restrictVector U' x) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * (E.card * (max 1 (E.card * b / (2 ^ l * g)) * sqNorm x)) +
          2 * (E.card * (max 1 (E.card * b / (2 ^ l * g)) * sqNorm (restrictVector U' x))) := by
        linarith
    _ ≤ E.card * (4 * max 1 (E.card * b / (2 ^ l * g)) * sqNorm x) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK0) hm0
        nlinarith

lemma sum_frobeniusSq_bandMatrix_le (hg : 0 < g) (l : ℕ) {κ : Type*} {E : Finset κ}
    {A : κ → Matrix ι ι ℂ} (hA : ∀ e ∈ E, (A e).PosSemidef) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ e ∈ E, A e ≤ (b : ℂ) • 1) (hl : ∀ i, 0 ≤ lam i)
    (hsum : ∑ e ∈ E, A e = diagonal fun i => (lam i : ℂ)) :
    ∑ e ∈ E, frobeniusSq (bandMatrix lam g l E.card (A e)) ≤
      E.card * (2 * max 1 (E.card * b / (2 ^ l * g)) * (bandSet lam g l).card) := by
  have hm0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  calc ∑ e ∈ E, frobeniusSq (bandMatrix lam g l E.card (A e))
      ≤ ∑ e ∈ E, 2 * ∑ i ∈ bandSet lam g l,
          sqNorm (deviationMatrix lam g l E.card (A e) *ᵥ Pi.single i 1) :=
        sum_le_sum fun e he => frobeniusSq_bandMatrix_le hg l _ (hA e he).isHermitian
    _ = 2 * ∑ i ∈ bandSet lam g l, ∑ e ∈ E,
          sqNorm (deviationMatrix lam g l E.card (A e) *ᵥ Pi.single i 1) := by
        rw [← mul_sum, sum_comm]
    _ ≤ 2 * ∑ i ∈ bandSet lam g l, (E.card : ℝ) * (max 1 (E.card * b / (2 ^ l * g)) * 1) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
        have := sum_sqNorm_deviationMatrix_le (lam := lam) hg l hA hb0 hb hl hsum
          (Pi.single i 1)
        rwa [sqNorm_single] at this
    _ = E.card * (2 * max 1 (E.card * b / (2 ^ l * g)) * (bandSet lam g l).card) := by
        rw [sum_const, nsmul_eq_mul]
        ring

lemma hermitianForm_eq_restrict_positiveSet {κ : Type*} {E : Finset κ}
    {A : κ → Matrix ι ι ℂ} (hA : ∀ e ∈ E, (A e).PosSemidef) {b : ℝ}
    (hb : ∀ e ∈ E, A e ≤ (b : ℂ) • 1) (hl : ∀ i, 0 ≤ lam i)
    (hsum : ∑ e ∈ E, A e = diagonal fun i => (lam i : ℂ)) {e : κ} (he : e ∈ E)
    (x : ι → ℂ) :
    hermitianForm (A e) x = hermitianForm (A e) (restrictVector (positiveSet lam) x) := by
  set v := x - restrictVector (positiveSet lam) x with hv
  have hdiag : hermitianForm (diagonal fun i => (lam i : ℂ)) v = 0 := by
    rw [hermitianForm_diagonal]
    refine sum_eq_zero fun i _ => ?_
    by_cases h : 0 < lam i
    · have hmem : i ∈ positiveSet lam := mem_filter.mpr ⟨mem_univ _, h⟩
      simp [hv, restrictVector, hmem]
    · rw [le_antisymm (not_lt.mp h) (hl i), zero_mul]
  have hle : hermitianForm (A e) v ≤ hermitianForm (diagonal fun i => (lam i : ℂ)) v := by
    rw [← hsum, hermitianForm_sum]
    exact single_le_sum (f := fun e => hermitianForm (A e) v)
      (fun e' he' => hermitianForm_nonneg (hA e' he') v) he
  have hzero : hermitianForm (A e) v = 0 :=
    le_antisymm (hdiag ▸ hle) (hermitianForm_nonneg (hA e he) v)
  have hAv : A e *ᵥ v = 0 := by
    have h1 := sqNorm_mulVec_le (hA e he) (hb e he) v
    rw [hzero, mul_zero] at h1
    exact eq_zero_of_sqNorm_eq_zero (le_antisymm h1 (sqNorm_nonneg _))
  have hx : x = restrictVector (positiveSet lam) x + v := by
    rw [hv]
    abel
  conv_lhs => rw [hx]
  rw [hermitianForm_add_vector (hA e he).isHermitian, hAv, dotProduct_zero, Complex.zero_re,
    hzero]
  ring

end B0156
