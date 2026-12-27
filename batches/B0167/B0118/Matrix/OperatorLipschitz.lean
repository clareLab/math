module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Matrix.Block

@[expose] public section

namespace B0118

open Matrix Finset
open scoped ComplexOrder MatrixOrder

noncomputable section

def frobeniusSq {a b : Type} [Fintype a] [Fintype b] (M : Matrix a b ℂ) : ℝ :=
  ∑ i, ∑ j, ‖M i j‖ ^ 2

theorem re_star_mul_self_eq (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem frobeniusSq_eq_re_trace {a b : Type} [Fintype a] [Fintype b] (M : Matrix a b ℂ) :
    frobeniusSq M = (trace (Mᴴ * M)).re := by
  unfold frobeniusSq trace
  rw [Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, re_star_mul_self_eq]

theorem frobeniusSq_nonneg {a b : Type} [Fintype a] [Fintype b] (M : Matrix a b ℂ) :
    0 ≤ frobeniusSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobeniusSq_conjTranspose {a b : Type} [Fintype a] [Fintype b] (M : Matrix a b ℂ) :
    frobeniusSq Mᴴ = frobeniusSq M := by
  simp only [frobeniusSq, conjTranspose_apply, norm_star]
  exact Finset.sum_comm

theorem frobeniusSq_fromBlocks {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    (A : Matrix a c ℂ) (B : Matrix a d ℂ) (C : Matrix b c ℂ) (D : Matrix b d ℂ) :
    frobeniusSq (fromBlocks A B C D) =
      frobeniusSq A + frobeniusSq B + frobeniusSq C + frobeniusSq D := by
  simp only [frobeniusSq, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Finset.sum_add_distrib]
  ring

theorem frobeniusSq_zero {a b : Type} [Fintype a] [Fintype b] :
    frobeniusSq (0 : Matrix a b ℂ) = 0 := by
  simp [frobeniusSq]

theorem fromBlocks_sub_fromBlocks {a b c d : Type} (A A' : Matrix a c ℂ) (B B' : Matrix a d ℂ)
    (C C' : Matrix b c ℂ) (D D' : Matrix b d ℂ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> rfl

theorem frobeniusSq_unitary_mul {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (U : Matrix a a ℂ) (hU : U ∈ unitaryGroup a ℂ) (V : Matrix b b ℂ)
    (hV : V ∈ unitaryGroup b ℂ) (M : Matrix a b ℂ) :
    frobeniusSq (star U * M * V) = frobeniusSq M := by
  have hUU : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hU
  have hVV : V * Vᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hV
  rw [frobeniusSq_eq_re_trace, frobeniusSq_eq_re_trace]
  congr 1
  rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose]
  have e : Vᴴ * (Mᴴ * U) * (Uᴴ * M * V) = Vᴴ * (Mᴴ * M) * V := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]
  rw [e, trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul]

theorem cfc_eq_unitary_mul {a : Type} [Fintype a] [DecidableEq a] {H : Matrix a a ℂ}
    (hH : H.IsHermitian) (f : ℝ → ℝ) :
    cfc f H = (hH.eigenvectorUnitary : Matrix a a ℂ) *
      diagonal (fun i => ((f (hH.eigenvalues i) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix a a ℂ) := by
  rw [hH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

theorem eq_unitary_mul {a : Type} [Fintype a] [DecidableEq a] {H : Matrix a a ℂ}
    (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix a a ℂ) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix a a ℂ) := by
  have h := cfc_eq_unitary_mul hH id
  rw [cfc_id ℝ H hH.isSelfAdjoint] at h
  exact h

theorem frobeniusSq_spectral_sub {a : Type} [Fintype a] [DecidableEq a] (U V : Matrix a a ℂ)
    (hU : U ∈ unitaryGroup a ℂ) (hV : V ∈ unitaryGroup a ℂ) (d e : a → ℝ) :
    frobeniusSq (U * diagonal (fun i => ((d i : ℝ) : ℂ)) * star U -
      V * diagonal (fun i => ((e i : ℝ) : ℂ)) * star V) =
      ∑ i, ∑ j, (d i - e j) ^ 2 * ‖(star U * V) i j‖ ^ 2 := by
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hVV : star V * V = 1 := Unitary.star_mul_self_of_mem hV
  rw [← frobeniusSq_unitary_mul U hU V hV]
  have e1 : star U * (U * diagonal (fun i => ((d i : ℝ) : ℂ)) * star U -
      V * diagonal (fun i => ((e i : ℝ) : ℂ)) * star V) * V =
      diagonal (fun i => ((d i : ℝ) : ℂ)) * (star U * V) -
        (star U * V) * diagonal (fun i => ((e i : ℝ) : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    · simp only [Matrix.mul_assoc, hVV, Matrix.mul_one]
  rw [e1, frobeniusSq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  have h : ((d i : ℝ) : ℂ) * (star U * V) i j - (star U * V) i j * ((e j : ℝ) : ℂ) =
      ((d i - e j : ℝ) : ℂ) * (star U * V) i j := by
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem frobeniusSq_cfc_sub_le {a : Type} [Fintype a] [DecidableEq a] {H K : Matrix a a ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ s t, |f s - f t| ≤ |s - t|) :
    frobeniusSq (cfc f H - cfc f K) ≤ frobeniusSq (H - K) := by
  have hU := (hH.eigenvectorUnitary).2
  have hV := (hK.eigenvectorUnitary).2
  rw [cfc_eq_unitary_mul hH, cfc_eq_unitary_mul hK,
    frobeniusSq_spectral_sub _ _ hU hV (fun i => f (hH.eigenvalues i))
      (fun j => f (hK.eigenvalues j))]
  conv_rhs => rw [eq_unitary_mul hH, eq_unitary_mul hK, frobeniusSq_spectral_sub _ _ hU hV]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs, ← sq_abs (hH.eigenvalues i - hK.eigenvalues j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf _ _) 2

theorem posSemidef_fromBlocks_zero {a b : Type} [Fintype a] [Fintype b] {A : Matrix a a ℂ}
    {D : Matrix b b ℂ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A 0 0 D).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact IsHermitian.fromBlocks hA.1 conjTranspose_zero hD.1
  · have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := (Sum.elim_comp_inl_inr x).symm
    have hs : star x = Sum.elim (star (x ∘ Sum.inl)) (star (x ∘ Sum.inr)) := by
      conv_lhs => rw [hx]
      funext i
      cases i <;> rfl
    rw [fromBlocks_mulVec, hs, sumElim_dotProduct_sumElim]
    simp only [zero_mulVec, add_zero, zero_add]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

theorem cfc_abs_dilation {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (X : Matrix a b ℂ) :
    cfc (fun t : ℝ => |t|) (fromBlocks 0 X Xᴴ 0) =
      fromBlocks (CFC.sqrt (X * Xᴴ)) 0 0 (CFC.sqrt (Xᴴ * X)) := by
  set H : Matrix (a ⊕ b) (a ⊕ b) ℂ := fromBlocks 0 X Xᴴ 0 with hHdef
  have hH : H.IsHermitian := IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero
  have hHH : H * H = fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
    rw [hHdef, fromBlocks_multiply]
    simp
  have hP : 0 ≤ X * Xᴴ := (posSemidef_self_mul_conjTranspose X).nonneg
  have hR : 0 ≤ Xᴴ * X := (posSemidef_conjTranspose_mul_self X).nonneg
  have h1 : cfc (fun t : ℝ => |t|) H * cfc (fun t : ℝ => |t|) H = H * H := by
    rw [← cfc_mul (fun t : ℝ => |t|) (fun t : ℝ => |t|) H]
    have e : cfc (fun t : ℝ => |t| * |t|) H = cfc (fun t : ℝ => t * t) H :=
      cfc_congr fun t _ => abs_mul_abs_self t
    rw [e, cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) H, cfc_id' ℝ H hH.isSelfAdjoint]
  have h2 : 0 ≤ cfc (fun t : ℝ => |t|) H := cfc_nonneg fun t _ => abs_nonneg t
  have h3 : CFC.sqrt (H * H) = cfc (fun t : ℝ => |t|) H := CFC.sqrt_unique h1 h2
  have h4 : CFC.sqrt (fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X)) =
      fromBlocks (CFC.sqrt (X * Xᴴ)) 0 0 (CFC.sqrt (Xᴴ * X)) := by
    refine CFC.sqrt_unique ?_ ?_
    · rw [fromBlocks_multiply]
      simp [CFC.sqrt_mul_sqrt_self _ hP, CFC.sqrt_mul_sqrt_self _ hR]
    · exact (posSemidef_fromBlocks_zero (CFC.sqrt_nonneg (X * Xᴴ)).posSemidef
        (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef).nonneg
  rw [← h3, hHH, h4]

theorem frobeniusSq_sqrt_sub_le {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (X Y : Matrix a b ℂ) :
    frobeniusSq (CFC.sqrt (X * Xᴴ) - CFC.sqrt (Y * Yᴴ)) ≤ 2 * frobeniusSq (X - Y) := by
  have hX : (fromBlocks 0 X Xᴴ 0 : Matrix (a ⊕ b) (a ⊕ b) ℂ).IsHermitian :=
    IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero
  have hY : (fromBlocks 0 Y Yᴴ 0 : Matrix (a ⊕ b) (a ⊕ b) ℂ).IsHermitian :=
    IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero
  have h := frobeniusSq_cfc_sub_le hX hY (fun t => |t|) fun s t => abs_abs_sub_abs_le_abs_sub s t
  rw [cfc_abs_dilation, cfc_abs_dilation, fromBlocks_sub_fromBlocks, fromBlocks_sub_fromBlocks,
    frobeniusSq_fromBlocks, frobeniusSq_fromBlocks, ← conjTranspose_sub,
    frobeniusSq_conjTranspose] at h
  simp only [sub_self, frobeniusSq_zero, add_zero, zero_add] at h
  have := frobeniusSq_nonneg (CFC.sqrt (Xᴴ * X) - CFC.sqrt (Yᴴ * Y))
  linarith

end

end B0118
