module

public import B0207.Block.ScaleFunctional

@[expose] public section

namespace B0207

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {n : ℕ}

def partialDerivative (Γ : (Fin n → ℝ) → ℝ) (k : Fin n) (v : Fin n → ℝ) : ℝ :=
  fderiv ℝ Γ v fun j => if k = j then 1 else 0

theorem fderiv_apply_eq_sum (Γ : (Fin n → ℝ) → ℝ) (v u : Fin n → ℝ) :
    fderiv ℝ Γ v u = ∑ k, u k * partialDerivative Γ k v := by
  have := LinearMap.pi_apply_eq_sum_univ (fderiv ℝ Γ v).toLinearMap u
  simpa [partialDerivative, smul_eq_mul] using this

theorem norm_indicatorVector_le (k : Fin n) : ‖(fun j => if k = j then (1 : ℝ) else 0)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by split_ifs <;> simp

theorem abs_partialDerivative_le {Γ : (Fin n → ℝ) → ℝ} {γ₁ : ℝ}
    (h₁ : ∀ v, ‖fderiv ℝ Γ v‖ ≤ γ₁) (k : Fin n) (v : Fin n → ℝ) :
    |partialDerivative Γ k v| ≤ γ₁ := by
  refine ((fderiv ℝ Γ v).le_opNorm _).trans ?_
  have := h₁ v
  have := norm_indicatorVector_le k
  have h0 := norm_nonneg (fderiv ℝ Γ v)
  nlinarith

theorem abs_partialDerivative_sub_le {Γ : (Fin n → ℝ) → ℝ} (hΓ : ContDiff ℝ 2 Γ) {γ₂ : ℝ}
    (h₂ : ∀ v, ‖fderiv ℝ (fderiv ℝ Γ) v‖ ≤ γ₂) (k : Fin n) (v w : Fin n → ℝ) :
    |partialDerivative Γ k w - partialDerivative Γ k v| ≤ γ₂ * ‖w - v‖ := by
  have hd2 : Differentiable ℝ (fderiv ℝ Γ) :=
    (hΓ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd2 x) (fun x _ => h₂ x)
    convex_univ (mem_univ v) (mem_univ w)
  have hγ : 0 ≤ γ₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ Γ) 0)).trans (h₂ 0)
  rw [partialDerivative, partialDerivative, ← sub_apply]
  refine ((fderiv ℝ Γ w - fderiv ℝ Γ v).le_opNorm _).trans ?_
  have := norm_indicatorVector_le k
  have h0 := norm_nonneg (fderiv ℝ Γ w - fderiv ℝ Γ v)
  nlinarith [norm_nonneg (w - v)]

theorem continuous_partialDerivative {Γ : (Fin n → ℝ) → ℝ} (hΓ : ContDiff ℝ 2 Γ) (k : Fin n) :
    Continuous (partialDerivative Γ k) :=
  ((hΓ.continuous_fderiv (by norm_num)).clm_apply continuous_const)

def coefficientVector (D : ℝ) (c : ℕ → Fin n → LTwo) (e : ℕ) (x : ℝ × ℝ × ℝ) : Fin n → ℝ :=
  fun k => scaleFunctional D e (c e k) x

def partialSum (D : ℝ) (c : ℕ → Fin n → LTwo) (K e : ℕ) (x : ℝ × ℝ × ℝ) : Fin n → ℝ :=
  ∑ e' ∈ Finset.Ico e (K + 1), coefficientVector D c e' x

def coefficientNorm (c : ℕ → Fin n → LTwo) (e : ℕ) : ℝ :=
  ∑ k, ‖c e k‖

theorem coefficientNorm_nonneg (c : ℕ → Fin n → LTwo) (e : ℕ) : 0 ≤ coefficientNorm c e :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_le_coefficientNorm (c : ℕ → Fin n → LTwo) (e : ℕ) (k : Fin n) :
    ‖c e k‖ ≤ coefficientNorm c e :=
  Finset.single_le_sum (f := fun k => ‖c e k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)

theorem norm_coefficientVector_le {D : ℝ} (hD : 0 < D) (c : ℕ → Fin n → LTwo) (e : ℕ)
    (x : ℝ × ℝ × ℝ) : ‖coefficientVector D c e x‖ ≤ D⁻¹ * coefficientNorm c e := by
  refine (pi_norm_le_iff_of_nonneg (by have := coefficientNorm_nonneg c e; positivity)).mpr
    fun k => ?_
  rw [Real.norm_eq_abs]
  exact (abs_scaleFunctional_le hD e _ x).trans
    (mul_le_mul_of_nonneg_left (norm_le_coefficientNorm c e k) (inv_pos.mpr hD).le)

theorem norm_coefficientVector_sub_le {D : ℝ} (hD : 0 < D) (c : ℕ → Fin n → LTwo) (e : ℕ)
    (x z : ℝ × ℝ × ℝ) : ‖coefficientVector D c e z - coefficientVector D c e x‖ ≤
      D⁻¹ * (horizontalEnergy mollifier * coefficientNorm c e) *
        (heisenbergDist x z / 2 ^ e) := by
  have hE := horizontalEnergy_nonneg mollifier
  have hd := heisenbergDist_nonneg x z
  refine (pi_norm_le_iff_of_nonneg (by have := coefficientNorm_nonneg c e; positivity)).mpr
    fun k => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  refine (abs_scaleFunctional_sub_le hD e _ x z).trans ?_
  have := norm_le_coefficientNorm c e k
  gcongr

theorem continuous_partialSum {D : ℝ} (hD : 0 < D) (c : ℕ → Fin n → LTwo) (K e : ℕ) :
    Continuous (partialSum D c K e) := by
  unfold partialSum
  refine continuous_finsetSum _ fun e' _ => continuous_pi fun k => ?_
  exact continuous_scaleFunctional hD e' (c e' k)

def derivativeCoefficient (Γ : (Fin n → ℝ) → ℝ) (D : ℝ) (c : ℕ → Fin n → LTwo) (K e : ℕ) :
    LTwo :=
  ∑ k, toLTwo fun z => partialDerivative Γ k (partialSum D c K (e + 1) z) * c e k z

theorem memLp_partialDerivative_mul {Γ : (Fin n → ℝ) → ℝ} (hΓ : ContDiff ℝ 2 Γ) {γ₁ : ℝ}
    (h₁ : ∀ v, ‖fderiv ℝ Γ v‖ ≤ γ₁) {D : ℝ} (hD : 0 < D) (c : ℕ → Fin n → LTwo) (K e : ℕ)
    (k : Fin n) (a : ℝ) (g : LTwo) :
    MemLp (fun z => (a - partialDerivative Γ k (partialSum D c K (e + 1) z)) * g z) 2 volume := by
  have hγ : 0 ≤ γ₁ := (norm_nonneg (fderiv ℝ Γ 0)).trans (h₁ 0)
  refine MemLp.of_le ((Lp.memLp g).const_mul (|a| + γ₁)) ?_ (Eventually.of_forall fun z => ?_)
  · exact ((continuous_const.sub ((continuous_partialDerivative hΓ k).comp
      (continuous_partialSum hD c K (e + 1)))).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable g)
  · simp only [Real.norm_eq_abs, abs_mul]
    have h := abs_partialDerivative_le h₁ k (partialSum D c K (e + 1) z)
    have h' : |a - partialDerivative Γ k (partialSum D c K (e + 1) z)| ≤ |(|a| + γ₁)| := by
      rw [abs_of_nonneg (show (0 : ℝ) ≤ |a| + γ₁ by linarith [abs_nonneg a])]
      exact (abs_sub _ _).trans (by linarith)
    exact mul_le_mul_of_nonneg_right h' (abs_nonneg _)

end

end B0207
