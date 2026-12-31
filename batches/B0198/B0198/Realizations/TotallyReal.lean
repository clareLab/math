module

public import B0198.Statements.Main
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace B0198.Twists

open Finset

theorem isTotallyRealField_of_trace {D : Type} [DivisionRing D] [Algebra ℚ D]
    [FiniteDimensional ℚ D] (hc : ∀ x y : D, x * y = y * x)
    (hpos : ∀ x : D, x ≠ 0 → 0 < LinearMap.trace ℚ D (LinearMap.mulLeft ℚ (x * x))) :
    IsTotallyRealField D := by
  refine ⟨hc, fun f x => ?_⟩
  let τ : D →ₗ[ℚ] ℚ := LinearMap.trace ℚ D ∘ₗ LinearMap.mul ℚ D
  have hτ : ∀ z, τ z = LinearMap.trace ℚ D (LinearMap.mulLeft ℚ z) := fun z => rfl
  let B : LinearMap.BilinForm ℚ D := (LinearMap.mul ℚ D).compr₂ τ
  have hB : ∀ y z, B y z = τ (y * z) := fun y z => rfl
  have hsymm : B.IsSymm := ⟨fun y z => by rw [hB, hB, hc]⟩
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    (LinearMap.BilinForm.isSymm_iff.mp hsymm)
  let g := fun j => τ (b j * b j)
  have hg : ∀ j, 0 < g j := fun j => by
    change 0 < τ (b j * b j)
    rw [hτ]
    exact hpos _ (b.ne_zero j)
  have horth : ∀ i j, i ≠ j → τ (b i * b j) = 0 := fun i j h => hb h
  let M := fun i j => b.repr (x * b j) i
  have hM : ∀ j, x * b j = ∑ i, M i j • b i := fun j => (b.sum_repr (x * b j)).symm
  have h1 : ∀ i j, τ (b i * (x * b j)) = M i j * g i := by
    intro i j
    rw [hM j, Finset.mul_sum, map_sum]
    simp_rw [mul_smul_comm, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [horth i k (Ne.symm hk), mul_zero])
      (by simp)]
  have h2 : ∀ i j, τ ((x * b i) * b j) = M j i * g j := by
    intro i j
    rw [hM i, Finset.sum_mul, map_sum]
    simp_rw [smul_mul_assoc, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [horth k j hk, mul_zero]) (by simp)]
  have hsa : ∀ i j, M i j * g i = M j i * g j := fun i j => by
    rw [← h1, ← h2, ← mul_assoc, hc (b i) x]
  have hf : ∀ (q : ℚ) (y : D), f (q • y) = (q : ℂ) * f y := fun q y => by
    have := map_smul f.toRatAlgHom q y
    rw [Rat.smul_def] at this
    exact this
  let w := fun j => f (b j)
  have heig : ∀ j, f x * w j = ∑ i, (M i j : ℂ) * w i := by
    intro j
    change f x * f (b j) = _
    rw [← map_mul, hM j, map_sum]
    simp_rw [hf]
    rfl
  have hw : ∃ j, w j ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    have h1 : f 1 = ∑ j, (b.repr 1 j : ℂ) * w j := by
      conv_lhs => rw [← b.sum_repr 1]
      rw [map_sum]
      simp_rw [hf]
      rfl
    simp [h] at h1
  have hgC : ∀ j, (g j : ℂ) ≠ 0 := fun j => by exact_mod_cast (hg j).ne'
  let S : ℂ := ∑ j, starRingEnd ℂ (w j) * w j / (g j : ℂ)
  have hS : f x * S = starRingEnd ℂ (f x) * S := by
    calc f x * S = ∑ j, ∑ i, starRingEnd ℂ (w j) * ((M i j : ℂ) * w i) / g j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_div, ← Finset.mul_sum, ← heig]
          ring
      _ = ∑ i, ∑ j, w i * ((M j i : ℂ) * starRingEnd ℂ (w j)) / g i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hs : (M i j : ℂ) * g i = M j i * g j := by exact_mod_cast hsa i j
          field_simp [hgC i, hgC j]
          linear_combination (starRingEnd ℂ (w j) * w i) * hs
      _ = starRingEnd ℂ (f x) * S := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_div, ← Finset.mul_sum]
          have := congrArg (starRingEnd ℂ) (heig i)
          rw [map_mul, map_sum] at this
          simp_rw [map_mul, map_ratCast] at this
          rw [← this]
          ring
  have hS0 : S ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have hterm : ∀ j, (starRingEnd ℂ (w j) * w j / (g j : ℂ)).re =
        Complex.normSq (w j) / (g j : ℝ) := fun j => by
      rw [mul_comm, Complex.mul_conj, show ((g j : ℂ)) = ((g j : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_div, Complex.ofReal_re]
    simp only [S, Complex.re_sum, hterm, Complex.zero_re] at hre
    obtain ⟨j0, hj0⟩ := hw
    have hpos' : 0 < ∑ j, Complex.normSq (w j) / (g j : ℝ) :=
      Finset.sum_pos' (fun j _ => div_nonneg (Complex.normSq_nonneg _)
        (by exact_mod_cast (hg j).le)) ⟨j0, Finset.mem_univ _,
          div_pos (Complex.normSq_pos.mpr hj0) (by exact_mod_cast hg j0)⟩
    linarith
  have hμ := mul_right_cancel₀ hS0 hS
  have := congrArg Complex.im hμ
  simp only [Complex.conj_im] at this
  linarith

end B0198.Twists
