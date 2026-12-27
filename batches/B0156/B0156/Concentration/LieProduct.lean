module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace B0156

open Matrix Filter Asymptotics NormedSpace
open scoped Topology

lemma norm_pow_sub_pow_le {R : Type*} [NormedRing R] {X Y : R} {r : ℝ} (hX : ‖X‖ ≤ r)
    (hY : ‖Y‖ ≤ r) (m : ℕ) :
    ‖X ^ (m + 1) - Y ^ (m + 1)‖ ≤ (m + 1) * r ^ m * ‖X - Y‖ := by
  have hr : 0 ≤ r := (norm_nonneg X).trans hX
  induction m with
  | zero => simp
  | succ m ih =>
    have e : X ^ (m + 1 + 1) - Y ^ (m + 1 + 1) =
        X * (X ^ (m + 1) - Y ^ (m + 1)) + (X - Y) * Y ^ (m + 1) := by
      rw [pow_succ' X (m + 1), pow_succ' Y (m + 1), mul_sub, sub_mul]
      abel
    have hYp : ‖Y ^ (m + 1)‖ ≤ r ^ (m + 1) :=
      (norm_pow_le' Y m.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg Y) hY _)
    rw [e]
    calc ‖X * (X ^ (m + 1) - Y ^ (m + 1)) + (X - Y) * Y ^ (m + 1)‖
        ≤ ‖X‖ * ‖X ^ (m + 1) - Y ^ (m + 1)‖ + ‖X - Y‖ * ‖Y ^ (m + 1)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ r * ((m + 1) * r ^ m * ‖X - Y‖) + ‖X - Y‖ * r ^ (m + 1) := by
          gcongr
      _ = ((m + 1 : ℕ) + 1 : ℝ) * r ^ (m + 1) * ‖X - Y‖ := by
          push_cast
          ring

lemma one_add_div_pow_le_exp {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    (1 + C / (m + 1)) ^ m ≤ Real.exp C := by
  have h1 : 1 ≤ 1 + C / (m + 1) := le_add_of_nonneg_right (by positivity)
  calc (1 + C / (m + 1)) ^ m ≤ (1 + C / (m + 1)) ^ (m + 1) := pow_le_pow_right₀ h1 m.le_succ
    _ ≤ Real.exp (C / (m + 1)) ^ (m + 1) := by
        gcongr
        linarith [Real.add_one_le_exp (C / (m + 1))]
    _ = Real.exp C := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator in
theorem tendsto_exp_mul_exp_pow (A B : Matrix ι ι ℂ) :
    Tendsto (fun m : ℕ => (exp ((m : ℝ)⁻¹ • A) * exp ((m : ℝ)⁻¹ • B)) ^ m) atTop
      (𝓝 (exp (A + B))) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine tendsto_const_nhds.congr fun m => ?_
    ext i
    exact (IsEmpty.false i).elim
  set f : ℝ → Matrix ι ι ℂ := fun u => exp (u • A) * exp (u • B)
  set g : ℝ → Matrix ι ι ℂ := fun u => exp (u • (A + B))
  have hf : HasDerivAt f (A + B) 0 := by
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A 0).mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B 0)
    simp only [zero_smul, exp_zero, Matrix.mul_one, Matrix.one_mul] at h
    exact h
  have hg : HasDerivAt g (A + B) 0 := by
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (A + B) 0
    simp only [zero_smul, exp_zero, Matrix.mul_one] at h
    exact h
  have hf0 : f 0 = 1 := by simp [f]
  have hg0 : g 0 = 1 := by simp [g]
  have hu : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hlo : (fun m : ℕ => f (m : ℝ)⁻¹ - g (m : ℝ)⁻¹) =o[atTop] fun m : ℕ => (m : ℝ)⁻¹ := by
    have h := hasDerivAt_iff_isLittleO.mp ((hf.sub hg).congr_deriv (sub_self _))
    have h2 := h.comp_tendsto hu
    simpa [Function.comp_def, hf0, hg0] using h2
  obtain ⟨Cf, hCf⟩ := (hf.isBigO_sub.comp_tendsto hu).bound
  obtain ⟨Cg, hCg⟩ := (hg.isBigO_sub.comp_tendsto hu).bound
  set C := max (max Cf Cg) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hlim : Tendsto (fun m : ℕ => ‖f (m : ℝ)⁻¹ - g (m : ℝ)⁻¹‖ / (m : ℝ)⁻¹) atTop (𝓝 0) :=
    hlo.norm_left.tendsto_div_nhds_zero
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hbound : ∀ᶠ m : ℕ in atTop, ‖(f (m : ℝ)⁻¹) ^ m - exp (A + B)‖ ≤
      Real.exp C * (‖f (m : ℝ)⁻¹ - g (m : ℝ)⁻¹‖ / (m : ℝ)⁻¹) := by
    filter_upwards [hCf, hCg, eventually_ge_atTop 1] with m h1 h2 hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simp only [Function.comp_def, hf0, hg0, sub_zero, Real.norm_eq_abs, hk] at h1 h2
    rw [abs_of_pos (inv_pos.mpr hpos)] at h1 h2
    have hr : ∀ X : Matrix ι ι ℂ, ‖X - 1‖ ≤ C * ((k : ℝ) + 1)⁻¹ →
        ‖X‖ ≤ 1 + C / ((k : ℝ) + 1) := by
      intro X hX
      calc ‖X‖ = ‖(X - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖X - 1‖ + ‖(1 : Matrix ι ι ℂ)‖ := norm_add_le _ _
        _ ≤ C * ((k : ℝ) + 1)⁻¹ + 1 := by rw [norm_one]; linarith
        _ = 1 + C / ((k : ℝ) + 1) := by rw [div_eq_mul_inv]; ring
    have hXf : ‖f ((k : ℝ) + 1)⁻¹‖ ≤ 1 + C / ((k : ℝ) + 1) := by
      refine hr _ (h1.trans ?_)
      gcongr
      exact (le_max_left _ _).trans (le_max_left _ _)
    have hXg : ‖g ((k : ℝ) + 1)⁻¹‖ ≤ 1 + C / ((k : ℝ) + 1) := by
      refine hr _ (h2.trans ?_)
      gcongr
      exact (le_max_right _ _).trans (le_max_left _ _)
    have hgpow : g ((k : ℝ) + 1)⁻¹ ^ (k + 1) = exp (A + B) := by
      simp only [g]
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hk,
        mul_inv_cancel₀ hpos.ne', one_smul]
    rw [hk, ← hgpow]
    calc ‖f ((k : ℝ) + 1)⁻¹ ^ (k + 1) - g ((k : ℝ) + 1)⁻¹ ^ (k + 1)‖
        ≤ (k + 1) * (1 + C / ((k : ℝ) + 1)) ^ k *
          ‖f ((k : ℝ) + 1)⁻¹ - g ((k : ℝ) + 1)⁻¹‖ := norm_pow_sub_pow_le hXf hXg k
      _ = (1 + C / ((k : ℝ) + 1)) ^ k * (‖f ((k : ℝ) + 1)⁻¹ - g ((k : ℝ) + 1)⁻¹‖ * (k + 1)) := by
          ring
      _ ≤ Real.exp C * (‖f ((k : ℝ) + 1)⁻¹ - g ((k : ℝ) + 1)⁻¹‖ * (k + 1)) :=
          mul_le_mul_of_nonneg_right (one_add_div_pow_le_exp hC k) (by positivity)
      _ = Real.exp C * (‖f ((k : ℝ) + 1)⁻¹ - g ((k : ℝ) + 1)⁻¹‖ / ((k : ℝ) + 1)⁻¹) := by
          rw [div_inv_eq_mul]
  refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) hbound ?_
  simpa using hlim.const_mul (Real.exp C)

end B0156
