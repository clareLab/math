module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0116

open Finset

noncomputable section

variable {G : Type*} [Fintype G]

def l2Norm (φ : G → ℂ) : ℝ := ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ G)‖

theorem l2Norm_sq (φ : G → ℂ) : l2Norm φ ^ 2 = ∑ g, ‖φ g‖ ^ 2 := by
  unfold l2Norm
  rw [PiLp.norm_sq_eq_of_L2]

theorem l2Norm_nonneg (φ : G → ℂ) : 0 ≤ l2Norm φ := norm_nonneg _

theorem l2Norm_add_le (φ ψ : G → ℂ) : l2Norm (φ + ψ) ≤ l2Norm φ + l2Norm ψ := by
  unfold l2Norm
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem l2Norm_eq_sqrt (φ : G → ℂ) : l2Norm φ = √(∑ g, ‖φ g‖ ^ 2) := by
  rw [← l2Norm_sq, Real.sqrt_sq (l2Norm_nonneg φ)]

theorem l2Norm_neg (φ : G → ℂ) : l2Norm (-φ) = l2Norm φ := by
  simp only [l2Norm_eq_sqrt, Pi.neg_apply, norm_neg]

theorem l2Norm_comp_equiv (e : G ≃ G) (φ : G → ℂ) : l2Norm (fun g => φ (e g)) = l2Norm φ := by
  rw [l2Norm_eq_sqrt, l2Norm_eq_sqrt,
    Fintype.sum_equiv e (fun g => ‖φ (e g)‖ ^ 2) (fun g => ‖φ g‖ ^ 2) fun _ => rfl]

variable [Group G]

def rightTranslate (u : G) (φ : G → ℂ) : G → ℂ := fun g => φ (g * u)

theorem l2Norm_rightTranslate (u : G) (φ : G → ℂ) : l2Norm (rightTranslate u φ) = l2Norm φ :=
  l2Norm_comp_equiv (Equiv.mulRight u) φ

def displacement (u : G) (φ : G → ℂ) : ℝ := l2Norm (rightTranslate u φ - φ)

theorem displacement_nonneg (u : G) (φ : G → ℂ) : 0 ≤ displacement u φ := l2Norm_nonneg _

theorem displacement_sq (u : G) (φ : G → ℂ) :
    displacement u φ ^ 2 = ∑ g, ‖φ (g * u) - φ g‖ ^ 2 :=
  l2Norm_sq _

theorem displacement_one (φ : G → ℂ) : displacement 1 φ = 0 := by
  have e : rightTranslate 1 φ - φ = 0 := by
    funext g
    simp [rightTranslate]
  rw [displacement, e, l2Norm_eq_sqrt]
  simp

theorem displacement_mul_le (x y : G) (φ : G → ℂ) :
    displacement (x * y) φ ≤ displacement x φ + displacement y φ := by
  have e : rightTranslate (x * y) φ - φ =
      rightTranslate x (rightTranslate y φ - φ) + (rightTranslate x φ - φ) := by
    funext g
    simp only [rightTranslate, Pi.add_apply, Pi.sub_apply, mul_assoc]
    ring
  calc displacement (x * y) φ
      ≤ l2Norm (rightTranslate x (rightTranslate y φ - φ)) + l2Norm (rightTranslate x φ - φ) := by
        rw [displacement, e]
        exact l2Norm_add_le _ _
    _ = displacement x φ + displacement y φ := by
        rw [l2Norm_rightTranslate, add_comm]
        rfl

theorem displacement_inv (u : G) (φ : G → ℂ) : displacement u⁻¹ φ = displacement u φ := by
  have e : rightTranslate u⁻¹ φ - φ = rightTranslate u⁻¹ (-(rightTranslate u φ - φ)) := by
    funext g
    simp [rightTranslate]
  rw [displacement, e, l2Norm_rightTranslate, l2Norm_neg]
  rfl

theorem displacement_list_prod_le (φ : G → ℂ) (l : List G) (η : ℝ)
    (h : ∀ u ∈ l, displacement u φ ≤ η) :
    displacement l.prod φ ≤ l.length * η := by
  induction l with
  | nil => simp [displacement_one]
  | cons u l ih =>
    rw [List.prod_cons, List.length_cons, Nat.cast_succ]
    have h1 := h u List.mem_cons_self
    have h2 := ih fun v hv => h v (List.mem_cons_of_mem u hv)
    linarith [displacement_mul_le u l.prod φ]

theorem displacement_sub_const (u : G) (φ : G → ℂ) (c : ℂ) :
    displacement u (fun g => φ g - c) = displacement u φ := by
  unfold displacement
  congr 1
  funext g
  simp [rightTranslate]

theorem sum_sum_norm_sub_sq (φ : G → ℂ) :
    ∑ g, ∑ h, ‖φ g - φ h‖ ^ 2 = ∑ u, displacement u φ ^ 2 := by
  have e : ∀ g, ∑ h, ‖φ g - φ h‖ ^ 2 = ∑ u, ‖φ (g * u) - φ g‖ ^ 2 := fun g =>
    (Fintype.sum_equiv (Equiv.mulLeft g) (fun u => ‖φ (g * u) - φ g‖ ^ 2)
      (fun h => ‖φ g - φ h‖ ^ 2) fun u => by rw [norm_sub_rev]; rfl).symm
  rw [sum_congr rfl fun g _ => e g, sum_comm]
  exact sum_congr rfl fun u _ => (displacement_sq u φ).symm

theorem sum_norm_sub_mean_sq_le (φ : G → ℂ) :
    ∑ g, ‖φ g - (Fintype.card G : ℂ)⁻¹ * ∑ h, φ h‖ ^ 2 ≤
      (Fintype.card G : ℝ)⁻¹ * ∑ g, ∑ h, ‖φ g - φ h‖ ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hn' : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
  rw [show (Fintype.card G : ℝ)⁻¹ * ∑ g, ∑ h, ‖φ g - φ h‖ ^ 2 =
    ∑ g, (Fintype.card G : ℝ)⁻¹ * ∑ h, ‖φ g - φ h‖ ^ 2 from mul_sum _ _ _]
  refine sum_le_sum fun g _ => ?_
  have e : φ g - (Fintype.card G : ℂ)⁻¹ * ∑ h, φ h =
      (Fintype.card G : ℂ)⁻¹ * ∑ h, (φ g - φ h) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hn', one_mul]
  rw [e, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  have h1 : ‖∑ h, (φ g - φ h)‖ ^ 2 ≤ (∑ h, ‖φ g - φ h‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h2 : (∑ h, ‖φ g - φ h‖) ^ 2 ≤ Fintype.card G * ∑ h, ‖φ g - φ h‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun h => ‖φ g - φ h‖)
    simpa [card_univ] using this
  have h3 : ((Fintype.card G : ℝ)⁻¹) ^ 2 * (Fintype.card G * ∑ h, ‖φ g - φ h‖ ^ 2) =
      (Fintype.card G : ℝ)⁻¹ * ∑ h, ‖φ g - φ h‖ ^ 2 := by
    field_simp
  calc ((Fintype.card G : ℝ)⁻¹) ^ 2 * ‖∑ h, (φ g - φ h)‖ ^ 2
      ≤ ((Fintype.card G : ℝ)⁻¹) ^ 2 * (Fintype.card G * ∑ h, ‖φ g - φ h‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = _ := h3

end

end B0116
