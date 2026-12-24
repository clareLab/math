module

public import B0031.PSD
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace B0031

open Complex Matrix
open scoped ComplexOrder

noncomputable section

private theorem tensorOf_apply_mk {V T₁ T₂ : Type*} (e : T₁ × T₂ ≃ V) (u : T₁ → ℂ)
    (v : T₂ → ℂ) (a : T₁) (c : T₂) : tensorOf e u v (e (a, c)) = u a * v c := by
  show u (e.symm (e (a, c))).1 * v (e.symm (e (a, c))).2 = u a * v c
  simp only [Equiv.symm_apply_apply]

private theorem holderConjugate_four : Real.HolderConjugate 4 (4 / 3) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

private theorem sqrt_rpow_four {t : ℝ} (ht : 0 ≤ t) : Real.sqrt t ^ (4 : ℝ) = t ^ 2 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc Real.sqrt t ^ 4 = (Real.sqrt t ^ 2) ^ 2 := by ring
    _ = t ^ 2 := by rw [Real.sq_sqrt ht]

variable {V T₁ T₂ : Type*} [Fintype V] [Fintype T₁] [Fintype T₂]

theorem holder_bipartite {ι : Type*} [Fintype ι] [DecidableEq ι] (e : T₁ × T₂ ≃ V)
    {σ : Matrix V V ℂ} (hσ : σ.PosSemidef) (b : ι → T₁ → ℂ)
    (hb : ∀ J K, star (b J) ⬝ᵥ b K = if J = K then 1 else 0) (w : ι → T₂ → ℂ)
    (hw : ∀ J, star (w J) ⬝ᵥ w J = 1) (κ : ι → ℂ) (φ : V → ℂ)
    (hφ : ∀ a c, φ (e (a, c)) = ∑ J, κ J * b J a * w J c) (x : V → ℂ) :
    ‖star x ⬝ᵥ (σ *ᵥ φ)‖ ≤ Real.sqrt (star x ⬝ᵥ (σ *ᵥ x)).re *
      (margOf e σ * margOf e σ).trace.re ^ ((1 : ℝ) / 4) *
      (∑ J, ‖κ J‖ ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by
  have hφ' : φ = ∑ J, κ J • tensorOf e (b J) (w J) := by
    funext y
    obtain ⟨⟨a, c⟩, rfl⟩ := e.surjective y
    rw [hφ a c, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, tensorOf_apply_mk]
    ring
  have hlin : star x ⬝ᵥ (σ *ᵥ φ) =
      ∑ J, κ J * (star x ⬝ᵥ (σ *ᵥ tensorOf e (b J) (w J))) := by
    rw [hφ', Matrix.dotProduct_mulVec, _root_.dotProduct_sum]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [_root_.dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec]
  obtain ⟨q, hq⟩ : ∃ q : ι → ℝ, ∀ J,
      q J = (star (tensorOf e (b J) (w J)) ⬝ᵥ (σ *ᵥ tensorOf e (b J) (w J))).re :=
    ⟨fun J => (star (tensorOf e (b J) (w J)) ⬝ᵥ (σ *ᵥ tensorOf e (b J) (w J))).re,
      fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.sqrt (star x ⬝ᵥ (σ *ᵥ x)).re := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (margOf e σ * margOf e σ).trace.re := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ J, ‖κ J‖ ^ ((4 : ℝ) / 3) := ⟨_, rfl⟩
  rw [← hS, ← hP, ← hK]
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact Finset.sum_nonneg (fun J _ => Real.rpow_nonneg (norm_nonneg (κ J)) _)
  have hq0 : ∀ J, 0 ≤ q J := fun J => by
    rw [hq J]
    exact (quad_real hσ (tensorOf e (b J) (w J))).2
  have hqd : ∀ J, q J ≤ (star (b J) ⬝ᵥ (margOf e σ *ᵥ b J)).re := fun J => by
    rw [hq J]
    exact quad_tensor_le e hσ (b J) (w J) (hw J)
  have h2 : ‖star x ⬝ᵥ (σ *ᵥ φ)‖ ≤ ∑ J, ‖κ J‖ * (S * Real.sqrt (q J)) := by
    rw [hlin]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun J _ => ?_))
    rw [norm_mul, hq J, hS]
    exact mul_le_mul_of_nonneg_left (psd_cauchy_schwarz hσ x _) (norm_nonneg _)
  have hsq : ∑ J, q J ^ 2 ≤ P := by
    calc ∑ J, q J ^ 2 ≤ ∑ J, ‖star (b J) ⬝ᵥ (margOf e σ *ᵥ b J)‖ ^ 2 := by
          refine Finset.sum_le_sum (fun J _ => ?_)
          have h0 := hq0 J
          have h1 : q J ≤ ‖star (b J) ⬝ᵥ (margOf e σ *ᵥ b J)‖ :=
            (hqd J).trans (Complex.re_le_norm _)
          nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1),
            mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1)]
      _ ≤ ∑ a, ∑ a', ‖margOf e σ a a'‖ ^ 2 := sum_diag_sq_le b hb (margOf e σ)
      _ = P := by
          rw [hP]
          exact (purity_eq (margOf_posSemidef e hσ).isHermitian).symm
  have hH : ∑ J, Real.sqrt (q J) * ‖κ J‖ ≤
      (∑ J, Real.sqrt (q J) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) * K ^ (1 / ((4 : ℝ) / 3)) := by
    rw [hK]
    exact Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
      (f := fun J => Real.sqrt (q J)) (g := fun J => ‖κ J‖) holderConjugate_four
      (fun J _ => Real.sqrt_nonneg (q J)) (fun J _ => norm_nonneg (κ J))
  have hsum4 : ∑ J, Real.sqrt (q J) ^ (4 : ℝ) = ∑ J, q J ^ 2 :=
    Finset.sum_congr rfl (fun J _ => sqrt_rpow_four (hq0 J))
  have he : (1 : ℝ) / ((4 : ℝ) / 3) = 3 / 4 := by norm_num
  rw [hsum4, he] at hH
  have hroot : (∑ J, q J ^ 2) ^ ((1 : ℝ) / 4) ≤ P ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (Finset.sum_nonneg (fun J _ => sq_nonneg (q J))) hsq (by norm_num)
  calc ‖star x ⬝ᵥ (σ *ᵥ φ)‖ ≤ ∑ J, ‖κ J‖ * (S * Real.sqrt (q J)) := h2
    _ = S * ∑ J, Real.sqrt (q J) * ‖κ J‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun J _ => ?_)
        ring
    _ ≤ S * ((∑ J, q J ^ 2) ^ ((1 : ℝ) / 4) * K ^ ((3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hH hS0
    _ ≤ S * (P ^ ((1 : ℝ) / 4) * K ^ ((3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hK0 _)) hS0
    _ = S * P ^ ((1 : ℝ) / 4) * K ^ ((3 : ℝ) / 4) := (mul_assoc _ _ _).symm

end

end B0031
