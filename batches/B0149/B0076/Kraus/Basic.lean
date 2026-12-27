module

public import B0059.Basic.Resource
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

namespace B0076

open Matrix
open scoped Kronecker ComplexOrder
open B0059

variable {V W V' W' : Type}

theorem ad_add [Fintype V] (M : Matrix W V ℂ) (X Y : Matrix V V ℂ) :
    Ad M (X + Y) = Ad M X + Ad M Y := by
  simp only [Ad, Matrix.mul_add, Matrix.add_mul]

theorem ad_conjTranspose [Fintype V] (M : Matrix W V ℂ) (X : Matrix V V ℂ) :
    Ad M Xᴴ = (Ad M X)ᴴ := by
  simp only [Ad, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem ad_zero_left [Fintype V] (X : Matrix V V ℂ) : Ad (0 : Matrix W V ℂ) X = 0 := by
  simp [Ad]

theorem star_sqrt_mul_sqrt {c : ℝ} (hc : 0 ≤ c) :
    star ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) = (c : ℂ) := by
  rw [star_ofReal', ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

theorem ad_sqrt_smul [Fintype V] {c : ℝ} (hc : 0 ≤ c) (M : Matrix W V ℂ)
    (X : Matrix V V ℂ) : Ad (((Real.sqrt c : ℝ) : ℂ) • M) X = (c : ℂ) • Ad M X := by
  rw [ad_smul_left, star_sqrt_mul_sqrt hc]

theorem gram_sqrt_smul [Fintype W] {c : ℝ} (hc : 0 ≤ c) (M : Matrix W V ℂ) :
    (((Real.sqrt c : ℝ) : ℂ) • M)ᴴ * (((Real.sqrt c : ℝ) : ℂ) • M) = (c : ℂ) • (Mᴴ * M) := by
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← star_sqrt_mul_sqrt hc]
  congr 1
  ring

theorem kronecker_gram [Fintype V'] [Fintype W'] (C : Matrix V' V ℂ) (D : Matrix W' W ℂ) :
    (C ⊗ₖ D)ᴴ * (C ⊗ₖ D) = (Cᴴ * C) ⊗ₖ (Dᴴ * D) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul]

theorem trace_gram [Fintype V] [Fintype W] (M : Matrix W V ℂ) :
    trace (Mᴴ * M) = ((∑ x, ∑ y, ‖M x y‖ ^ 2 : ℝ) : ℂ) := by
  show ∑ y, (Mᴴ * M) y y = _
  simp only [Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun x _ => star_mul_self_eq (M x y)

theorem trace_gram_re [Fintype V] [Fintype W] (M : Matrix W V ℂ) :
    (trace (Mᴴ * M)).re = ∑ x, ∑ y, ‖M x y‖ ^ 2 := by
  rw [trace_gram, Complex.ofReal_re]

theorem trace_gram_eq_ofReal [Fintype V] [Fintype W] (M : Matrix W V ℂ) :
    trace (Mᴴ * M) = (((trace (Mᴴ * M)).re : ℝ) : ℂ) := by
  rw [trace_gram_re, trace_gram]

theorem trace_gram_re_nonneg [Fintype V] [Fintype W] (M : Matrix W V ℂ) :
    0 ≤ (trace (Mᴴ * M)).re := by
  rw [trace_gram_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem eq_zero_of_trace_gram_re [Fintype V] [Fintype W] (M : Matrix W V ℂ)
    (h : (trace (Mᴴ * M)).re = 0) : M = 0 := by
  have h' : trace (Mᴴ * M) = 0 := by rw [trace_gram_eq_ofReal, h, Complex.ofReal_zero]
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp h'

theorem trace_gram_kronecker_re [Fintype V] [Fintype W] [Fintype V'] [Fintype W']
    (C : Matrix V' V ℂ) (D : Matrix W' W ℂ) :
    (trace ((C ⊗ₖ D)ᴴ * (C ⊗ₖ D))).re = (trace (Cᴴ * C)).re * (trace (Dᴴ * D)).re := by
  rw [kronecker_gram, trace_kronecker, trace_gram_eq_ofReal C, trace_gram_eq_ofReal D,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]

theorem posSemidef_of_forall [Fintype V] {M : Matrix V V ℂ} (hM : M.IsHermitian)
    (h : ∀ x, ∃ t : ℝ, 0 ≤ t ∧ star x ⬝ᵥ (M *ᵥ x) = t) : M.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hM fun x => by
    obtain ⟨t, ht, hx⟩ := h x
    rw [hx]
    exact Complex.zero_le_real.mpr ht

theorem real_smul_one_eq {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    c • (1 : Matrix ι ι ℂ) = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext i j
  simp

theorem isHermitian_ofReal_smul_one_sub [DecidableEq V] (r : ℝ) {H : Matrix V V ℂ}
    (hH : H.IsHermitian) : ((r : ℂ) • (1 : Matrix V V ℂ) - H).IsHermitian := by
  simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, star_ofReal',
    hH.eq]

theorem gram_le_trace [Fintype V] [Fintype W] [DecidableEq V] (C : Matrix W V ℂ) :
    ((((trace (Cᴴ * C)).re : ℝ) : ℂ) • (1 : Matrix V V ℂ) - Cᴴ * C).PosSemidef := by
  refine posSemidef_of_forall
    (isHermitian_ofReal_smul_one_sub _ (isHermitian_conjTranspose_mul_self C)) fun x => ?_
  refine ⟨(trace (Cᴴ * C)).re * sqNorm x - sqNorm (C *ᵥ x), ?_, ?_⟩
  · simp only [sqNorm]
    rw [sub_nonneg, trace_gram_re, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => norm_sum_mul_sq_le Finset.univ (fun j => C i j) x
  · rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      star_dotProduct_self, dotProduct_gram, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul]

theorem posSemidef_one_sub_smul_gram [Fintype V] [Fintype W] [DecidableEq V] (C : Matrix W V ℂ)
    {t : ℝ} (ht : 0 ≤ t) (htC : t * (trace (Cᴴ * C)).re ≤ 1) :
    ((1 : Matrix V V ℂ) - (t : ℂ) • (Cᴴ * C)).PosSemidef := by
  have e : (1 : Matrix V V ℂ) - (t : ℂ) • (Cᴴ * C) =
      ((1 - t * (trace (Cᴴ * C)).re : ℝ) : ℂ) • (1 : Matrix V V ℂ) +
        (t : ℂ) • ((((trace (Cᴴ * C)).re : ℝ) : ℂ) • (1 : Matrix V V ℂ) - Cᴴ * C) := by
    rw [smul_sub, smul_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      sub_smul, one_smul]
    abel
  rw [e]
  exact (PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr htC))).add
    ((gram_le_trace C).smul (Complex.zero_le_real.mpr ht))

open scoped MatrixOrder in
theorem exists_gram_eq [Fintype V] [DecidableEq V] {M : Matrix V V ℂ} (hM : M.PosSemidef) :
    ∃ F : Matrix V V ℂ, Fᴴ * F = M := by
  refine ⟨CFC.sqrt M, ?_⟩
  have h0 : 0 ≤ M := by rwa [Matrix.nonneg_iff_posSemidef]
  have hs : IsSelfAdjoint (CFC.sqrt M) := (CFC.sqrt_nonneg M).isSelfAdjoint
  rw [← star_eq_conjTranspose, hs.star_eq, CFC.sqrt_mul_sqrt_self M h0]

theorem exists_gram_family_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty W]
    {M : Matrix V V ℂ} (hM : M.PosSemidef) : ∃ E : V → Matrix W V ℂ, ∑ x, (E x)ᴴ * E x = M := by
  obtain ⟨F, hF⟩ := exists_gram_eq hM
  obtain ⟨w₀⟩ := ‹Nonempty W›
  refine ⟨fun x => Matrix.of fun i j => if i = w₀ then F x j else 0, ?_⟩
  rw [← hF]
  ext j k
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single w₀ (fun i _ hi => by simp [hi]) (by simp)]
  simp

end B0076
