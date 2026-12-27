module

public import B0156.Sampling.HermitianForm

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def restrictVector (I : Finset ι) (x : ι → ℂ) : ι → ℂ := fun i => if i ∈ I then x i else 0

def coordinateProjection (I : Finset ι) : Matrix ι ι ℂ := diagonal fun i => if i ∈ I then 1 else 0

def scaleVector (d : ι → ℝ) (x : ι → ℂ) : ι → ℂ := fun i => (d i : ℂ) * x i

lemma coordinateProjection_mulVec (I : Finset ι) (x : ι → ℂ) :
    coordinateProjection I *ᵥ x = restrictVector I x := by
  ext i
  simp only [coordinateProjection, mulVec_diagonal, restrictVector]
  split_ifs <;> simp

omit [Fintype ι] in
lemma isHermitian_coordinateProjection (I : Finset ι) :
    (coordinateProjection I).IsHermitian := by
  unfold coordinateProjection
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1
  ext i
  simp only [Pi.star_apply]
  split_ifs <;> simp

lemma diagonal_ofReal_mulVec (d : ι → ℝ) (x : ι → ℂ) :
    diagonal (fun i => (d i : ℂ)) *ᵥ x = scaleVector d x := by
  ext i
  simp [scaleVector, mulVec_diagonal]

omit [Fintype ι] in
lemma isHermitian_diagonal_ofReal (d : ι → ℝ) : (diagonal fun i => (d i : ℂ)).IsHermitian := by
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1
  ext i
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma isHermitian_ofReal_smul_matrix {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ) :
    ((c : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

lemma sqNorm_restrictVector (I : Finset ι) (x : ι → ℂ) :
    sqNorm (restrictVector I x) = ∑ i ∈ I, Complex.normSq (x i) := by
  unfold sqNorm restrictVector
  simp only [apply_ite Complex.normSq, Complex.normSq_zero]
  rw [sum_ite_mem, univ_inter]

lemma sqNorm_restrictVector_le (I : Finset ι) (x : ι → ℂ) :
    sqNorm (restrictVector I x) ≤ sqNorm x := by
  rw [sqNorm_restrictVector]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ I) fun i _ _ => Complex.normSq_nonneg _

omit [Fintype ι] in
lemma restrictVector_restrictVector (I J : Finset ι) (x : ι → ℂ) :
    restrictVector I (restrictVector J x) = restrictVector (I ∩ J) x := by
  ext i
  by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp [restrictVector, hI, hJ]

omit [Fintype ι] in
lemma restrictVector_of_subset {I J : Finset ι} (h : I ⊆ J) (x : ι → ℂ) :
    restrictVector J (restrictVector I x) = restrictVector I x := by
  rw [restrictVector_restrictVector, inter_eq_right.mpr h]

omit [Fintype ι] in
lemma restrictVector_of_subset' {I J : Finset ι} (h : I ⊆ J) (x : ι → ℂ) :
    restrictVector I (restrictVector J x) = restrictVector I x := by
  rw [restrictVector_restrictVector, inter_eq_left.mpr h]

omit [Fintype ι] in
lemma restrictVector_empty (x : ι → ℂ) : restrictVector ∅ x = 0 := by
  ext i
  simp [restrictVector]

omit [Fintype ι] in
lemma restrictVector_add (I : Finset ι) (x y : ι → ℂ) :
    restrictVector I (x + y) = restrictVector I x + restrictVector I y := by
  ext i
  by_cases h : i ∈ I <;> simp [restrictVector, h]

omit [Fintype ι] in
lemma restrictVector_smul (I : Finset ι) (c : ℂ) (x : ι → ℂ) :
    restrictVector I (c • x) = c • restrictVector I x := by
  ext i
  by_cases h : i ∈ I <;> simp [restrictVector, h]

omit [Fintype ι] in
lemma restrictVector_union {I J : Finset ι} (h : Disjoint I J) (x : ι → ℂ) :
    restrictVector (I ∪ J) x = restrictVector I x + restrictVector J x := by
  ext i
  by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J
  · exact absurd hJ (disjoint_left.mp h hI)
  · simp [restrictVector, hI, hJ]
  · simp [restrictVector, hI, hJ]
  · simp [restrictVector, hI, hJ]

lemma hermitianForm_coordinateProjection (I : Finset ι) (x : ι → ℂ) :
    hermitianForm (coordinateProjection I) x = sqNorm (restrictVector I x) := by
  unfold hermitianForm
  rw [coordinateProjection_mulVec, ← re_star_dotProduct_eq_sqNorm]
  congr 1
  unfold dotProduct restrictVector
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply]
  split_ifs <;> simp

lemma hermitianForm_diagonal (d : ι → ℝ) (x : ι → ℂ) :
    hermitianForm (diagonal fun i => (d i : ℂ)) x = ∑ i, d i * Complex.normSq (x i) := by
  unfold hermitianForm
  rw [diagonal_ofReal_mulVec]
  simp only [dotProduct, scaleVector, Pi.star_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul, re_star_mul_self]

lemma sqNorm_add_of_disjoint {I J : Finset ι} (h : Disjoint I J) (x y : ι → ℂ) :
    sqNorm (restrictVector I x + restrictVector J y) =
      sqNorm (restrictVector I x) + sqNorm (restrictVector J y) := by
  unfold sqNorm
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J
  · exact absurd hJ (disjoint_left.mp h hI)
  · simp [restrictVector, hI, hJ]
  · simp [restrictVector, hI, hJ]
  · simp [restrictVector, hI, hJ]

omit [DecidableEq ι] in
lemma sqNorm_smul_real (r : ℝ) (x : ι → ℂ) : sqNorm ((r : ℂ) • x) = r ^ 2 * sqNorm x := by
  unfold sqNorm
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

omit [DecidableEq ι] in
lemma sqNorm_neg (x : ι → ℂ) : sqNorm (-x) = sqNorm x := by
  unfold sqNorm
  simp

omit [DecidableEq ι] in
lemma sqNorm_sub_le (x y : ι → ℂ) : sqNorm (x - y) ≤ 2 * sqNorm x + 2 * sqNorm y := by
  unfold sqNorm
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg ((x i).re + (y i).re), sq_nonneg ((x i).im + (y i).im)]

omit [DecidableEq ι] in
lemma sqNorm_smul_sub (c : ℝ) (a w : ι → ℂ) :
    sqNorm ((c : ℂ) • a - w) = c ^ 2 * sqNorm a - 2 * c * (star w ⬝ᵥ a).re + sqNorm w := by
  unfold sqNorm
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

omit [DecidableEq ι] in
lemma hermitianForm_add_vector {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a c : ι → ℂ) :
    hermitianForm A (a + c) =
      hermitianForm A a + 2 * (star a ⬝ᵥ (A *ᵥ c)).re + hermitianForm A c := by
  unfold hermitianForm
  rw [star_add, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    star_dotProduct_mulVec_swap hA a c]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

omit [DecidableEq ι] in
lemma hermitianForm_real_smul_vector (A : Matrix ι ι ℂ) (r : ℝ) (a : ι → ℂ) :
    hermitianForm A ((r : ℂ) • a) = r ^ 2 * hermitianForm A a := by
  unfold hermitianForm
  rw [mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

omit [DecidableEq ι] in
lemma hermitianForm_neg_vector (A : Matrix ι ι ℂ) (a : ι → ℂ) :
    hermitianForm A (-a) = hermitianForm A a := by
  unfold hermitianForm
  simp [mulVec_neg]

omit [DecidableEq ι] in
lemma hermitianForm_zero_vector (A : Matrix ι ι ℂ) : hermitianForm A 0 = 0 := by
  simp [hermitianForm]

omit [DecidableEq ι] in
lemma re_star_dotProduct_smul_left (r : ℝ) (a v : ι → ℂ) :
    (star ((r : ℂ) • a) ⬝ᵥ v).re = r * (star a ⬝ᵥ v).re := by
  rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.re_ofReal_mul]

section Bands

variable (lam : ι → ℝ) (g : ℝ)

noncomputable def positiveSet : Finset ι := univ.filter fun i => 0 < lam i

noncomputable def upperSet (l : ℕ) : Finset ι := univ.filter fun i => 2 ^ l * g ≤ lam i

noncomputable def bandSet (l : ℕ) : Finset ι :=
  univ.filter fun i => 2 ^ l * g ≤ lam i ∧ lam i < 2 ^ (l + 1) * g

variable {lam g}

omit [DecidableEq ι] in
lemma upperSet_subset_positiveSet (hg : 0 < g) (l : ℕ) : upperSet lam g l ⊆ positiveSet lam :=
  fun i hi => by
    have h := (mem_filter.mp hi).2
    have : 0 < 2 ^ l * g := mul_pos (pow_pos two_pos l) hg
    exact mem_filter.mpr ⟨mem_univ _, by linarith⟩

omit [DecidableEq ι] in
lemma upperSet_succ_subset (hg : 0 < g) (l : ℕ) : upperSet lam g (l + 1) ⊆ upperSet lam g l :=
  fun i hi => by
    have h := (mem_filter.mp hi).2
    have : 2 ^ l * g ≤ 2 ^ (l + 1) * g := by
      rw [pow_succ]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) l]
    exact mem_filter.mpr ⟨mem_univ _, by linarith⟩

lemma upperSet_eq_union (hg : 0 < g) (l : ℕ) :
    upperSet lam g l = bandSet lam g l ∪ upperSet lam g (l + 1) := by
  ext i
  constructor
  · intro h
    have h1 := (mem_filter.mp h).2
    by_cases h2 : lam i < 2 ^ (l + 1) * g
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, not_lt.mp h2⟩)
  · intro h
    rcases mem_union.mp h with h | h
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1⟩
    · exact upperSet_succ_subset hg l h

omit [DecidableEq ι] in
lemma disjoint_bandSet_upperSet (l : ℕ) :
    Disjoint (bandSet lam g l) (upperSet lam g (l + 1)) := by
  rw [disjoint_left]
  intro i h1 h2
  have := (mem_filter.mp h1).2.2
  have := (mem_filter.mp h2).2
  linarith

omit [DecidableEq ι] in
lemma bandSet_subset_upperSet (l : ℕ) : bandSet lam g l ⊆ upperSet lam g l :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩

omit [DecidableEq ι] in
lemma eq_of_mem_bandSet (hg : 0 < g) {i : ι} {l l' : ℕ} (h : i ∈ bandSet lam g l)
    (h' : i ∈ bandSet lam g l') : l = l' := by
  have key : ∀ {a b : ℕ}, i ∈ bandSet lam g a → i ∈ bandSet lam g b → ¬ a < b := by
    intro a b ha hb hab
    have h1 := (mem_filter.mp ha).2.2
    have h2 := (mem_filter.mp hb).2.1
    have h3 : (2 : ℝ) ^ (a + 1) ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
    have : (2 : ℝ) ^ (a + 1) * g ≤ 2 ^ b * g := mul_le_mul_of_nonneg_right h3 hg.le
    linarith
  rcases lt_trichotomy l l' with hl | hl | hl
  · exact absurd hl (key h h')
  · exact hl
  · exact absurd hl (key h' h)

omit [DecidableEq ι] in
lemma upperSet_zero (hg : 0 < g) (hgap : ∀ i, lam i = 0 ∨ g ≤ lam i) :
    upperSet lam g 0 = positiveSet lam := by
  ext i
  simp only [upperSet, positiveSet, mem_filter, mem_univ, true_and, pow_zero, one_mul]
  constructor
  · intro h
    linarith
  · intro h
    rcases hgap i with h' | h'
    · linarith
    · exact h'

omit [DecidableEq ι] in
lemma upperSet_eq_empty {Lb : ℕ} (hLb : ∀ i, lam i < 2 ^ Lb * g) : upperSet lam g Lb = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro i hi
  have := (mem_filter.mp hi).2
  linarith [hLb i]

lemma sum_sqNorm_bandSet_le (hg : 0 < g) (Lb : ℕ) (y : ι → ℂ) :
    ∑ l ∈ range Lb, sqNorm (restrictVector (bandSet lam g l) y) ≤ sqNorm y := by
  simp only [sqNorm_restrictVector]
  have h1 : ∀ l, ∑ i ∈ bandSet lam g l, Complex.normSq (y i) =
      ∑ i, if i ∈ bandSet lam g l then Complex.normSq (y i) else 0 := fun l => by
    rw [sum_ite_mem, univ_inter]
  simp only [h1]
  rw [sum_comm]
  unfold sqNorm
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc' : ((range Lb).filter fun l => i ∈ bandSet lam g l).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    exact eq_of_mem_bandSet hg (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have : (((range Lb).filter fun l => i ∈ bandSet lam g l).card : ℝ) ≤ 1 := by
    exact_mod_cast hc'
  have h0 := Complex.normSq_nonneg (y i)
  nlinarith

theorem abs_hermitianForm_le_of_bands {Δ : Matrix ι ι ℂ} (hΔ : Δ.IsHermitian) (hg : 0 < g)
    (hgap : ∀ i, lam i = 0 ∨ g ≤ lam i) {Lb : ℕ} (hLb : ∀ i, lam i < 2 ^ Lb * g)
    (hsupp : ∀ y, hermitianForm Δ y = hermitianForm Δ (restrictVector (positiveSet lam) y))
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hband : ∀ l < Lb, ∀ z, |hermitianForm Δ (restrictVector (upperSet lam g l) z) -
      hermitianForm Δ (restrictVector (upperSet lam g (l + 1)) z)| ≤ τ * sqNorm z)
    (y : ι → ℂ) : |hermitianForm Δ y| ≤ τ * (1 + 2 * Real.sqrt (Lb + 1)) * sqNorm y := by
  set a : ℕ → ι → ℂ := fun l => restrictVector (bandSet lam g l) y with ha
  set c : ℕ → ι → ℂ := fun l => restrictVector (upperSet lam g (l + 1)) y with hc
  set β : ℕ → ℝ := fun l => (star (a l) ⬝ᵥ (Δ *ᵥ c l)).re with hβ
  have hsplit : ∀ l, restrictVector (upperSet lam g l) y = a l + c l := fun l => by
    rw [upperSet_eq_union hg l, restrictVector_union (disjoint_bandSet_upperSet l)]
  have hdiff : ∀ l, hermitianForm Δ (restrictVector (upperSet lam g l) y) -
      hermitianForm Δ (restrictVector (upperSet lam g (l + 1)) y) =
        hermitianForm Δ (a l) + 2 * β l := fun l => by
    rw [hsplit l, hermitianForm_add_vector hΔ]
    simp only [hc, hβ]
    ring
  have hgen : ∀ l < Lb, ∀ (r : ℝ) (c' : ι → ℂ),
      restrictVector (upperSet lam g (l + 1)) c' = c' →
      |r ^ 2 * hermitianForm Δ (a l) + 2 * r * (star (a l) ⬝ᵥ (Δ *ᵥ c')).re| ≤
        τ * (r ^ 2 * sqNorm (a l) + sqNorm c') := fun l hl r c' hc' => by
    have hcU : restrictVector (upperSet lam g l) c' = c' := by
      rw [← hc', restrictVector_of_subset (upperSet_succ_subset hg l)]
    have haU : restrictVector (upperSet lam g l) (a l) = a l :=
      restrictVector_of_subset (bandSet_subset_upperSet l) y
    have haU' : restrictVector (upperSet lam g (l + 1)) (a l) = 0 := by
      simp only [ha]
      rw [restrictVector_restrictVector, disjoint_iff_inter_eq_empty.mp
        (disjoint_bandSet_upperSet l).symm, restrictVector_empty]
    have h := hband l hl ((r : ℂ) • a l + c')
    rw [restrictVector_add, restrictVector_add, restrictVector_smul, restrictVector_smul, haU,
      hcU, haU', hc', smul_zero, zero_add, hermitianForm_add_vector hΔ,
      hermitianForm_real_smul_vector, re_star_dotProduct_smul_left] at h
    have hn : sqNorm ((r : ℂ) • a l + c') = r ^ 2 * sqNorm (a l) + sqNorm c' := by
      have e1 : (r : ℂ) • a l = restrictVector (bandSet lam g l) ((r : ℂ) • y) := by
        rw [restrictVector_smul]
      rw [e1, ← hc', sqNorm_add_of_disjoint (disjoint_bandSet_upperSet l), hc',
        restrictVector_smul, sqNorm_smul_real]
    rw [hn] at h
    have key : r ^ 2 * hermitianForm Δ (a l) + 2 * r * (star (a l) ⬝ᵥ (Δ *ᵥ c')).re =
        r ^ 2 * hermitianForm Δ (a l) + 2 * (r * (star (a l) ⬝ᵥ (Δ *ᵥ c')).re) +
          hermitianForm Δ c' - hermitianForm Δ c' := by ring
    rw [key]
    exact h
  have hfa : ∀ l < Lb, |hermitianForm Δ (a l)| ≤ τ * sqNorm (a l) := fun l hl => by
    have h0 : restrictVector (upperSet lam g (l + 1)) (0 : ι → ℂ) = 0 := by
      ext i
      simp [restrictVector]
    have h := hgen l hl 1 0 h0
    have hs0 : sqNorm (0 : ι → ℂ) = 0 := by simp [sqNorm]
    simpa [mulVec_zero, dotProduct_zero, hs0] using h
  have hβb : ∀ l < Lb, ∀ r : ℝ, 0 < r → |2 * β l| ≤ τ * (r * sqNorm (a l) + sqNorm (c l) / r) :=
    fun l hl r hr => by
      have hcc : restrictVector (upperSet lam g (l + 1)) (c l) = c l :=
        restrictVector_of_subset (subset_refl _) y
      have hcn : restrictVector (upperSet lam g (l + 1)) (-c l) = -c l := by
        rw [show -c l = ((-1 : ℝ) : ℂ) • c l by simp, restrictVector_smul, hcc]
      have h1 := hgen l hl r (c l) hcc
      have h2 := hgen l hl r (-c l) hcn
      rw [mulVec_neg, dotProduct_neg, Complex.neg_re, sqNorm_neg] at h2
      have h3 : |2 * r * β l| ≤ τ * (r ^ 2 * sqNorm (a l) + sqNorm (c l)) := by
        rw [abs_le] at h1 h2 ⊢
        simp only [hβ]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have e : τ * (r * sqNorm (a l) + sqNorm (c l) / r) * r =
          τ * (r ^ 2 * sqNorm (a l) + sqNorm (c l)) := by
        have : sqNorm (c l) / r * r = sqNorm (c l) := div_mul_cancel₀ _ hr.ne'
        calc τ * (r * sqNorm (a l) + sqNorm (c l) / r) * r =
            τ * (r ^ 2 * sqNorm (a l) + sqNorm (c l) / r * r) := by ring
          _ = τ * (r ^ 2 * sqNorm (a l) + sqNorm (c l)) := by rw [this]
      have e3 : |2 * r * β l| = |2 * β l| * r := by
        rw [show 2 * r * β l = r * (2 * β l) by ring, abs_mul, abs_of_pos hr, mul_comm]
      have h4 : |2 * β l| * r ≤ τ * (r * sqNorm (a l) + sqNorm (c l) / r) * r := by
        rw [e, ← e3]
        exact h3
      exact le_of_mul_le_mul_right h4 hr
  have htel : hermitianForm Δ y = ∑ l ∈ range Lb, (hermitianForm Δ (a l) + 2 * β l) := by
    rw [← sum_congr rfl fun l _ => hdiff l, sum_range_sub', upperSet_zero hg hgap,
      upperSet_eq_empty hLb, restrictVector_empty, hermitianForm_zero_vector, sub_zero, ← hsupp]
  set r : ℝ := Real.sqrt (Lb + 1) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrr : r * r = Lb + 1 := Real.mul_self_sqrt (by positivity)
  have hsa := sum_sqNorm_bandSet_le (lam := lam) hg Lb y
  have hsc : ∑ l ∈ range Lb, sqNorm (c l) ≤ (Lb + 1) * sqNorm y := by
    calc ∑ l ∈ range Lb, sqNorm (c l) ≤ ∑ l ∈ range Lb, sqNorm y :=
          sum_le_sum fun l _ => sqNorm_restrictVector_le _ _
      _ = Lb * sqNorm y := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (Lb + 1) * sqNorm y := by nlinarith [sqNorm_nonneg y]
  have hy0 := sqNorm_nonneg y
  calc |hermitianForm Δ y| = |∑ l ∈ range Lb, (hermitianForm Δ (a l) + 2 * β l)| := by
        rw [htel]
    _ ≤ ∑ l ∈ range Lb, (|hermitianForm Δ (a l)| + |2 * β l|) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => abs_add_le _ _)
    _ ≤ ∑ l ∈ range Lb, (τ * sqNorm (a l) + τ * (r * sqNorm (a l) + sqNorm (c l) / r)) :=
        sum_le_sum fun l hl => add_le_add (hfa l (mem_range.mp hl))
          (hβb l (mem_range.mp hl) r hr0)
    _ = τ * (1 + r) * ∑ l ∈ range Lb, sqNorm (a l) +
          τ / r * ∑ l ∈ range Lb, sqNorm (c l) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        ring
    _ ≤ τ * (1 + r) * sqNorm y + τ / r * ((Lb + 1) * sqNorm y) := by
        have h1 : 0 ≤ τ * (1 + r) := mul_nonneg hτ (by linarith)
        have h2 : 0 ≤ τ / r := div_nonneg hτ hr0.le
        exact add_le_add (mul_le_mul_of_nonneg_left hsa h1) (mul_le_mul_of_nonneg_left hsc h2)
    _ = τ * (1 + 2 * r) * sqNorm y := by
        have e : τ / r * (r * r * sqNorm y) = τ * r * sqNorm y := by
          rw [div_mul_eq_mul_div, div_eq_iff hr0.ne']
          ring
        rw [← hrr, e]
        ring

end Bands

end B0156
