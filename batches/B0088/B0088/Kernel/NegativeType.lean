module

public import B0088.Kernel.Exponential

@[expose] public section

namespace B0088

open Matrix Finset
open scoped InnerProductSpace

variable {G : Type*} [Group G]

noncomputable def gaussianKernel (t : ℝ) (d : G → ℝ) : Matrix G G ℝ :=
  Matrix.of fun a b => Real.exp (-(t * d (a⁻¹ * b)))

def IsNegativeType (d : G → ℝ) : Prop :=
  d 1 = 0 ∧ (∀ g, d g⁻¹ = d g) ∧ ∀ t : ℝ, 0 ≤ t → (gaussianKernel t d).PosSemidef

theorem gaussianKernel_apply (t : ℝ) (d : G → ℝ) (a b : G) :
    gaussianKernel t d a b = Real.exp (-(t * d (a⁻¹ * b))) :=
  rfl

theorem isNegativeType_zero : IsNegativeType (fun _ : G => (0 : ℝ)) := by
  refine ⟨rfl, fun _ => rfl, fun t _ => ?_⟩
  convert posSemidef_vecMulVec_self_star (1 : G → ℝ) using 1
  ext a b
  simp [gaussianKernel, vecMulVec_apply]

theorem IsNegativeType.add {d e : G → ℝ} (hd : IsNegativeType d) (he : IsNegativeType e) :
    IsNegativeType (fun g => d g + e g) := by
  refine ⟨by simp [hd.1, he.1], fun g => by simp [hd.2.1, he.2.1], fun t ht => ?_⟩
  convert (hd.2.2 t ht).hadamard (he.2.2 t ht) using 1
  ext a b
  simp only [gaussianKernel, of_apply, hadamard_apply]
  rw [← Real.exp_add]
  congr 1
  ring

theorem IsNegativeType.smul {d : G → ℝ} (hd : IsNegativeType d) {c : ℝ} (hc : 0 ≤ c) :
    IsNegativeType (fun g => c * d g) := by
  refine ⟨by simp [hd.1], fun g => by simp [hd.2.1], fun t ht => ?_⟩
  convert hd.2.2 (t * c) (mul_nonneg ht hc) using 1
  ext a b
  simp only [gaussianKernel, of_apply]
  congr 2
  ring

theorem gaussianKernel_diag {d : G → ℝ} (hd : d 1 = 0) (t : ℝ) (a : G) :
    gaussianKernel t d a a = 1 := by
  simp [gaussianKernel, hd]

theorem IsNegativeType.nonneg {d : G → ℝ} (hd : IsNegativeType d) (g : G) : 0 ≤ d g := by
  have h := quadratic_nonneg_of_posSemidef ((hd.2.2 1 zero_le_one).submatrix ![1, g]) ![1, -1]
  simp [Fin.sum_univ_two, gaussianKernel_apply, hd.1, hd.2.1] at h
  have h2 : Real.exp (-d g) ≤ 1 := by nlinarith
  have h3 := Real.exp_le_one_iff.mp h2
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem isNegativeType_of_sum_norm_sq [Fintype G] {κ : Type*} [Fintype κ] {d : G → ℝ}
    (x : G → κ → E)
    (hx : ∀ a b, ∑ k, ‖x b k - x a k‖ ^ 2 = d (a⁻¹ * b)) (hd : ∀ g, d g⁻¹ = d g) :
    IsNegativeType d := by
  refine ⟨?_, hd, fun t ht => ?_⟩
  · simpa using (hx 1 1).symm
  · convert posSemidef_exp_neg_sum_norm_sq x ht using 1
    ext a b
    simp [gaussianKernel, hx a b]

end B0088
