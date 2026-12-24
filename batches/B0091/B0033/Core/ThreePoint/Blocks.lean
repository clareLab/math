module

public import B0033.Analysis.Cubic
public import B0033.Analysis.Graph
public import B0033.Analysis.Round

@[expose] public section

namespace B0033

open Matrix
open scoped MatrixOrder ComplexOrder

noncomputable section

variable {n : ℕ}

abbrev I3 (n : ℕ) := Fin n × Fin 3

abbrev I6 (n : ℕ) := I3 n ⊕ I3 n

def stk {κ : Type*} (Z : Fin 3 → Matrix (Fin n) κ ℂ) : Matrix (I3 n) κ ℂ :=
  of fun p j => Z p.2 p.1 j

theorem stk_conjTranspose_mul_stk {κ μ : Type*} (Z : Fin 3 → Matrix (Fin n) κ ℂ)
    (Z' : Fin 3 → Matrix (Fin n) μ ℂ) : (stk Z)ᴴ * stk Z' = ∑ k, (Z k)ᴴ * Z' k := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, stk, of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]
  exact Finset.sum_comm

theorem blockDiagonal_mul_stk {κ : Type*} (Y : Fin 3 → Mat n) (Z : Fin 3 → Matrix (Fin n) κ ℂ) :
    blockDiagonal Y * stk Z = stk (fun k => Y k * Z k) := by
  ext ⟨i, k⟩ j
  simp [Matrix.mul_apply, blockDiagonal_apply, stk, Fintype.sum_prod_type]

def wOf (n : ℕ) (w : Fin 3 → ℂ) : Matrix (I3 n) (Fin n) ℂ := stk fun k => w k • (1 : Mat n)

theorem wOf_conjTranspose_mul_stk {κ : Type*} (w : Fin 3 → ℂ) (Z : Fin 3 → Matrix (Fin n) κ ℂ) :
    (wOf n w)ᴴ * stk Z = ∑ k, star (w k) • Z k := by
  rw [wOf, stk_conjTranspose_mul_stk]
  simp [conjTranspose_smul]

theorem blockDiagonal_mul_wOf (Y : Fin 3 → Mat n) (w : Fin 3 → ℂ) :
    blockDiagonal Y * wOf n w = stk (fun k => w k • Y k) := by
  rw [wOf, blockDiagonal_mul_stk]
  simp

theorem wOf_conj_blockDiagonal (w v : Fin 3 → ℂ) (Y : Fin 3 → Mat n) :
    (wOf n w)ᴴ * blockDiagonal Y * wOf n v = ∑ k, (star (w k) * v k) • Y k := by
  rw [Matrix.mul_assoc, blockDiagonal_mul_wOf, wOf_conjTranspose_mul_stk]
  simp [smul_smul]

theorem wOf_conjTranspose_mul_wOf (w v : Fin 3 → ℂ) :
    (wOf n w)ᴴ * wOf n v = (∑ k, star (w k) * v k) • (1 : Mat n) := by
  have h := wOf_conj_blockDiagonal (n := n) w v 1
  rw [blockDiagonal_one, Matrix.mul_one] at h
  rw [h, Finset.sum_smul]
  rfl

theorem wOf_smul (c : ℂ) (w : Fin 3 → ℂ) : wOf n (fun k => c * w k) = c • wOf n w := by
  ext ⟨i, k⟩ j
  simp [wOf, stk, mul_assoc]

theorem wOf_one_mulVec_apply (v : Fin n → ℂ) (i : Fin n) (k : Fin 3) :
    (wOf n (fun _ => 1) *ᵥ v) (i, k) = v i := by
  simp [wOf, stk, mulVec, dotProduct, Matrix.one_apply]

def s3 : ℝ := (Real.sqrt 3)⁻¹

theorem s3_mul_s3 : s3 * s3 = 1 / 3 := by
  unfold s3
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem s3_ne_zero : (s3 : ℂ) ≠ 0 := by
  have h : s3 ≠ 0 := by
    intro h
    have := s3_mul_s3
    rw [h, zero_mul] at this
    norm_num at this
  exact_mod_cast h

def sgn3 : Fin 3 → ℂ := ![1, 1, -1]

theorem sgn3_zero : sgn3 0 = 1 := rfl

theorem sgn3_one : sgn3 1 = 1 := rfl

theorem sgn3_two : sgn3 2 = -1 := rfl

def wh : Fin 3 → ℂ := fun _ => (s3 : ℂ)

def wv : Fin 3 → ℂ := fun k => sgn3 k * (s3 : ℂ)

def wmh (n : ℕ) : Matrix (I3 n) (Fin n) ℂ := wOf n wh

def wmv (n : ℕ) : Matrix (I3 n) (Fin n) ℂ := wOf n wv

theorem star_s3 : star (s3 : ℂ) = (s3 : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

theorem s3_sq_complex : (star (s3 : ℂ)) * (s3 : ℂ) = 1 / 3 := by
  rw [star_s3, ← Complex.ofReal_mul, s3_mul_s3]
  push_cast
  ring

theorem wh_sq (k : Fin 3) : star (wh k) * wh k = 1 / 3 := s3_sq_complex

theorem sgn3_sq (k : Fin 3) : star (sgn3 k) * sgn3 k = 1 := by
  fin_cases k <;> simp [sgn3]

theorem wv_sq (k : Fin 3) : star (wv k) * wv k = 1 / 3 := by
  unfold wv
  calc star (sgn3 k * (s3 : ℂ)) * (sgn3 k * (s3 : ℂ)) =
        (star (sgn3 k) * sgn3 k) * (star (s3 : ℂ) * (s3 : ℂ)) := by
        rw [star_mul']
        ring
    _ = 1 / 3 := by rw [sgn3_sq, s3_sq_complex, one_mul]

theorem wmh_conj (Y : Fin 3 → Mat n) :
    (wmh n)ᴴ * blockDiagonal Y * wmh n = (3 : ℂ)⁻¹ • ∑ k, Y k := by
  rw [wmh, wOf_conj_blockDiagonal, Finset.smul_sum]
  congr 1
  funext k
  rw [wh_sq, one_div]

theorem wmv_conj (Y : Fin 3 → Mat n) :
    (wmv n)ᴴ * blockDiagonal Y * wmv n = (3 : ℂ)⁻¹ • ∑ k, Y k := by
  rw [wmv, wOf_conj_blockDiagonal, Finset.smul_sum]
  congr 1
  funext k
  rw [wv_sq, one_div]

theorem wmh_unit : (wmh n)ᴴ * wmh n = 1 := by
  rw [wmh, wOf_conjTranspose_mul_wOf, Fin.sum_univ_three, wh_sq, wh_sq, wh_sq]
  norm_num

theorem wmv_unit : (wmv n)ᴴ * wmv n = 1 := by
  rw [wmv, wOf_conjTranspose_mul_wOf, Fin.sum_univ_three, wv_sq, wv_sq, wv_sq]
  norm_num

theorem wmh_eq : wmh n = (s3 : ℂ) • wOf n (fun _ => 1) := by
  rw [wmh, ← wOf_smul]
  congr 1
  funext k
  simp [wh]

theorem wOf_one_eq : wOf n (fun _ => 1) = ((s3 : ℂ))⁻¹ • wmh n := by
  rw [wmh_eq, smul_smul, inv_mul_cancel₀ s3_ne_zero, one_smul]

theorem wmv_conj_one (T : Fin 3 → Mat n) :
    (wmv n)ᴴ * blockDiagonal T * wOf n (fun _ => 1) = (s3 : ℂ) • (T 0 + T 1 - T 2) := by
  rw [wmv, wOf_conj_blockDiagonal, Fin.sum_univ_three]
  simp only [wv, sgn3_zero, sgn3_one, sgn3_two, star_neg, star_s3, mul_one, one_mul, neg_mul]
  rw [smul_sub, smul_add, neg_smul]
  abel

theorem isStarProjection_mul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    (W : Matrix m (Fin n) ℂ) (h : Wᴴ * W = 1) : IsStarProjection (W * Wᴴ) := by
  refine ⟨?_, ?_⟩
  · show W * Wᴴ * (W * Wᴴ) = W * Wᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, h, Matrix.one_mul]
  · show star (W * Wᴴ) = W * Wᴴ
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

def qh (n : ℕ) : Matrix (I3 n) (I3 n) ℂ := wmh n * (wmh n)ᴴ

def qv (n : ℕ) : Matrix (I3 n) (I3 n) ℂ := 1 - wmv n * (wmv n)ᴴ

theorem qh_isStarProjection : IsStarProjection (qh n) :=
  isStarProjection_mul_conjTranspose _ wmh_unit

theorem qv_isStarProjection : IsStarProjection (qv n) :=
  (isStarProjection_mul_conjTranspose _ wmv_unit).one_sub

theorem qh_mul_wOf_one : qh n * wOf n (fun _ => 1) = wOf n (fun _ => 1) := by
  rw [wOf_one_eq, Matrix.mul_smul, qh, Matrix.mul_assoc, wmh_unit, Matrix.mul_one]

theorem isStarProjection_fromBlocks_diag {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    [DecidableEq l] {A : Matrix m m ℂ} {D : Matrix l l ℂ} (hA : IsStarProjection A)
    (hD : IsStarProjection D) : IsStarProjection (fromBlocks A 0 0 D) := by
  refine ⟨?_, ?_⟩
  · show fromBlocks A 0 0 D * fromBlocks A 0 0 D = fromBlocks A 0 0 D
    rw [fromBlocks_multiply, hA.isIdempotentElem.eq, hD.isIdempotentElem.eq]
    simp
  · show star (fromBlocks A 0 0 D) = fromBlocks A 0 0 D
    rw [star_eq_conjTranspose, fromBlocks_conjTranspose, ← star_eq_conjTranspose A,
      ← star_eq_conjTranspose D, hA.isSelfAdjoint.star_eq, hD.isSelfAdjoint.star_eq]
    simp

def qm (n : ℕ) : Matrix (I6 n) (I6 n) ℂ := fromBlocks (qh n) 0 0 (qv n)

theorem qm_isStarProjection : IsStarProjection (qm n) :=
  isStarProjection_fromBlocks_diag qh_isStarProjection qv_isStarProjection

theorem qm_isHermitian : (qm n).IsHermitian := qm_isStarProjection.isSelfAdjoint

theorem isStarProjection_blockDiagonal {m : Type*} [Fintype m] [DecidableEq m]
    {Y : Fin 3 → Matrix m m ℂ} (h : ∀ k, IsStarProjection (Y k)) :
    IsStarProjection (blockDiagonal Y) := by
  refine ⟨?_, ?_⟩
  · show blockDiagonal Y * blockDiagonal Y = blockDiagonal Y
    rw [← blockDiagonal_mul]
    congr 1
    funext k
    exact (h k).isIdempotentElem.eq
  · show star (blockDiagonal Y) = blockDiagonal Y
    rw [star_eq_conjTranspose, blockDiagonal_conjTranspose]
    congr 1
    funext k
    rw [← star_eq_conjTranspose]
    exact (h k).isSelfAdjoint.star_eq

theorem isStarProjection_fromBlocks_bd {m : Type*} [Fintype m] [DecidableEq m]
    (a b c d : Fin 3 → Matrix m m ℂ)
    (h : ∀ k, IsStarProjection (fromBlocks (a k) (b k) (c k) (d k))) :
    IsStarProjection (fromBlocks (blockDiagonal a) (blockDiagonal b) (blockDiagonal c)
      (blockDiagonal d)) := by
  have hi : ∀ k, a k * a k + b k * c k = a k ∧ a k * b k + b k * d k = b k ∧
      c k * a k + d k * c k = c k ∧ c k * b k + d k * d k = d k := fun k => by
    have e := (h k).isIdempotentElem.eq
    rw [fromBlocks_multiply] at e
    exact fromBlocks_inj.mp e
  have hs : ∀ k, (a k)ᴴ = a k ∧ (c k)ᴴ = b k ∧ (b k)ᴴ = c k ∧ (d k)ᴴ = d k := fun k => by
    have e := (h k).isSelfAdjoint.star_eq
    rw [star_eq_conjTranspose, fromBlocks_conjTranspose] at e
    exact fromBlocks_inj.mp e
  refine ⟨?_, ?_⟩
  · show fromBlocks (blockDiagonal a) (blockDiagonal b) (blockDiagonal c) (blockDiagonal d) *
        fromBlocks (blockDiagonal a) (blockDiagonal b) (blockDiagonal c) (blockDiagonal d) =
        fromBlocks (blockDiagonal a) (blockDiagonal b) (blockDiagonal c) (blockDiagonal d)
    rw [fromBlocks_multiply]
    simp only [← blockDiagonal_mul, ← blockDiagonal_add]
    refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> funext k
    · exact (hi k).1
    · exact (hi k).2.1
    · exact (hi k).2.2.1
    · exact (hi k).2.2.2
  · show star (fromBlocks (blockDiagonal a) (blockDiagonal b) (blockDiagonal c)
        (blockDiagonal d)) =
        fromBlocks (blockDiagonal a) (blockDiagonal b) (blockDiagonal c) (blockDiagonal d)
    rw [star_eq_conjTranspose, fromBlocks_conjTranspose, blockDiagonal_conjTranspose,
      blockDiagonal_conjTranspose, blockDiagonal_conjTranspose, blockDiagonal_conjTranspose]
    refine fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> funext k
    · exact (hs k).1
    · exact (hs k).2.1
    · exact (hs k).2.2.1
    · exact (hs k).2.2.2

def pm (T : Fin 3 → Mat n) : Matrix (I6 n) (I6 n) ℂ :=
  fromBlocks (blockDiagonal fun w => gA (T w)) (blockDiagonal fun w => gA (T w) * (T w)ᴴ)
    (blockDiagonal fun w => gB (T w)) (blockDiagonal fun w => gC (T w))

def pd (T : Fin 3 → Mat n) : Matrix (I6 n) (I6 n) ℂ :=
  fromBlocks (blockDiagonal fun w => gA (T w)) 0 0 (blockDiagonal fun w => gC (T w))

def po (T : Fin 3 → Mat n) : Matrix (I6 n) (I6 n) ℂ :=
  fromBlocks 0 (blockDiagonal fun w => gA (T w) * (T w)ᴴ) (blockDiagonal fun w => gB (T w)) 0

def pt (T : Fin 3 → Mat n) : Matrix (I6 n) (I6 n) ℂ :=
  fromBlocks (blockDiagonal fun w => rnd (gA (T w))) 0 0
    (blockDiagonal fun w => 1 - rnd (gA (T w)ᴴ))

def jm (n : ℕ) : Matrix (I6 n) (I6 n) ℂ := fromBlocks 1 0 0 (-1)

def triple {N : ℕ} (F : ZMod N → Mat n) (x y : ZMod N) : Fin 3 → Mat n := ![F x, F y, F (x + y)]

def ma (T : Fin 3 → Mat n) : Mat n := (3 : ℂ)⁻¹ • ∑ w, rnd (gA (T w))

def mb (T : Fin 3 → Mat n) : Mat n := (3 : ℂ)⁻¹ • ∑ w, rnd (gA (T w)ᴴ)

def pv (T : Fin 3 → Mat n) : Matrix (I3 n) (I3 n) ℂ :=
  blockDiagonal fun w => 1 - rnd (gA (T w)ᴴ)

theorem pm_isStarProjection (T : Fin 3 → Mat n) : IsStarProjection (pm T) :=
  isStarProjection_fromBlocks_bd _ _ _ _ fun k => graphProj_isStarProjection (T k)

theorem pm_eq (T : Fin 3 → Mat n) : pm T = pd T + po T := by
  unfold pm pd po
  rw [fromBlocks_add]
  simp

theorem pt_isStarProjection (T : Fin 3 → Mat n) : IsStarProjection (pt T) :=
  isStarProjection_fromBlocks_diag
    (isStarProjection_blockDiagonal fun _ => rnd_isStarProjection _)
    (isStarProjection_blockDiagonal fun _ => (rnd_isStarProjection _).one_sub)

theorem pv_isStarProjection (T : Fin 3 → Mat n) : IsStarProjection (pv T) :=
  isStarProjection_blockDiagonal fun _ => (rnd_isStarProjection _).one_sub

theorem trace_fromBlocks {m l : Type*} [Fintype m] [Fintype l] (A : Matrix m m ℂ)
    (B : Matrix m l ℂ) (C : Matrix l m ℂ) (D : Matrix l l ℂ) :
    trace (fromBlocks A B C D) = trace A + trace D := by
  simp [trace, Fintype.sum_sum_type]

theorem nonneg_eq_conjTranspose_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    {Y : Matrix m m ℂ} (h : 0 ≤ Y) : (CFC.sqrt Y)ᴴ * CFC.sqrt Y = Y := by
  rw [(isHermitian_of_nonneg (CFC.sqrt_nonneg Y)).eq]
  exact CFC.sqrt_mul_sqrt_self Y h

theorem blockDiagonal_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {Y : Fin 3 → Matrix m m ℂ} (h : ∀ k, 0 ≤ Y k) : 0 ≤ blockDiagonal Y := by
  have e : blockDiagonal Y = (blockDiagonal fun k => CFC.sqrt (Y k))ᴴ *
      blockDiagonal fun k => CFC.sqrt (Y k) := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    congr 1
    funext k
    exact (nonneg_eq_conjTranspose_mul_self (h k)).symm
  rw [e]
  exact conjTranspose_mul_self_nonneg _

theorem blockDiagonal_le {m : Type*} [Fintype m] [DecidableEq m]
    {Y Z : Fin 3 → Matrix m m ℂ} (h : ∀ k, Y k ≤ Z k) : blockDiagonal Y ≤ blockDiagonal Z := by
  rw [← sub_nonneg, ← blockDiagonal_sub]
  exact blockDiagonal_nonneg fun k => sub_nonneg.mpr (h k)

theorem fromBlocks_diag_nonneg {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    [DecidableEq l] {A : Matrix m m ℂ} {D : Matrix l l ℂ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    0 ≤ fromBlocks A 0 0 D := by
  have e : fromBlocks A 0 0 D = (fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt D))ᴴ *
      fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt D) := by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, nonneg_eq_conjTranspose_mul_self hA,
      nonneg_eq_conjTranspose_mul_self hD]
    simp
  rw [e]
  exact conjTranspose_mul_self_nonneg _

theorem fromBlocks_diag_sub {m l : Type*} (A A' : Matrix m m ℂ) (D D' : Matrix l l ℂ) :
    fromBlocks A' 0 0 D' - fromBlocks A 0 0 D = fromBlocks (A' - A) 0 0 (D' - D) := by
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp [sub_eq_add_neg]

theorem fromBlocks_diag_le {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    [DecidableEq l] {A A' : Matrix m m ℂ} {D D' : Matrix l l ℂ} (hA : A ≤ A') (hD : D ≤ D') :
    fromBlocks A 0 0 D ≤ fromBlocks A' 0 0 D' := by
  rw [← sub_nonneg, fromBlocks_diag_sub]
  exact fromBlocks_diag_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hD)

theorem pd_nonneg (T : Fin 3 → Mat n) : 0 ≤ pd T :=
  fromBlocks_diag_nonneg (blockDiagonal_nonneg fun _ => gA_pos _)
    (blockDiagonal_nonneg fun _ => gC_nonneg _)

theorem pd_le_one (T : Fin 3 → Mat n) : pd T ≤ 1 := by
  unfold pd
  rw [← fromBlocks_one, ← blockDiagonal_one]
  exact fromBlocks_diag_le (blockDiagonal_le fun _ => gA_le_one _)
    (blockDiagonal_le fun _ => gC_le_one _)

theorem conj_qm_nonneg {Y : Matrix (I6 n) (I6 n) ℂ} (h : 0 ≤ Y) : 0 ≤ qm n * Y * qm n :=
  conj_nonneg h qm_isHermitian

theorem conj_qm_le_one {Y : Matrix (I6 n) (I6 n) ℂ} (h : Y ≤ 1) : qm n * Y * qm n ≤ 1 := by
  have h1 := conj_le h (qm n)
  rw [qm_isHermitian.eq, Matrix.mul_one, qm_isStarProjection.isIdempotentElem.eq] at h1
  exact h1.trans qm_isStarProjection.le_one

theorem g0_mul_fixed {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {X : Matrix ι ι ℂ} {O : Matrix ι κ ℂ} (h : X * O = O) : g0 X * O = O := by
  have h2 : X * X * O = O := by rw [Matrix.mul_assoc, h, h]
  have h3 : X * X * X * O = O := by rw [Matrix.mul_assoc, h, h2]
  unfold g0
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, h3, h2,
    h]
  module

end

end B0033
