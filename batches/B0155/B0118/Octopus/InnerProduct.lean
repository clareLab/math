module

public import B0118.SwapEnergy.Basic

@[expose] public section

namespace B0118

open Finset

noncomputable section

variable {α : Type} [Fintype α]

def realInner (f g : α → ℂ) : ℝ :=
  (∑ c, star (f c) * g c).re

theorem realInner_add_left (f f' g : α → ℂ) :
    realInner (f + f') g = realInner f g + realInner f' g := by
  simp only [realInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib, Complex.add_re]

theorem realInner_add_right (f g g' : α → ℂ) :
    realInner f (g + g') = realInner f g + realInner f g' := by
  simp only [realInner, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]

theorem realInner_sub_left (f f' g : α → ℂ) :
    realInner (f - f') g = realInner f g - realInner f' g := by
  simp only [realInner, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib, Complex.sub_re]

theorem realInner_sub_right (f g g' : α → ℂ) :
    realInner f (g - g') = realInner f g - realInner f g' := by
  simp only [realInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]

theorem realInner_smul_left (r : ℝ) (f g : α → ℂ) :
    realInner (r • f) g = r * realInner f g := by
  simp only [realInner, Pi.smul_apply, Complex.real_smul, star_mul', Complex.star_def,
    Complex.conj_ofReal, mul_assoc, ← Finset.mul_sum, Complex.re_ofReal_mul]

theorem realInner_smul_right (r : ℝ) (f g : α → ℂ) :
    realInner f (r • g) = r * realInner f g := by
  simp only [realInner, Pi.smul_apply, Complex.real_smul, mul_left_comm _ (r : ℂ),
    ← Finset.mul_sum, Complex.re_ofReal_mul]

theorem realInner_comm (f g : α → ℂ) : realInner f g = realInner g f := by
  unfold realInner
  rw [← Complex.conj_re, map_sum]
  refine congrArg Complex.re (Finset.sum_congr rfl fun c _ => ?_)
  simp [mul_comm]

theorem realInner_self_nonneg (f : α → ℂ) : 0 ≤ realInner f f := by
  unfold realInner
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun c _ => re_star_mul_self_nonneg _

theorem realInner_sum_left {ι : Type} (s : Finset ι) (f : ι → α → ℂ) (g : α → ℂ) :
    realInner (∑ i ∈ s, f i) g = ∑ i ∈ s, realInner (f i) g := by
  unfold realInner
  simp only [Finset.sum_apply, star_sum, Finset.sum_mul, Complex.re_sum]
  exact Finset.sum_comm

theorem realInner_sum_right {ι : Type} (s : Finset ι) (f : α → ℂ) (g : ι → α → ℂ) :
    realInner f (∑ i ∈ s, g i) = ∑ i ∈ s, realInner f (g i) := by
  unfold realInner
  simp only [Finset.sum_apply, Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_comm

def IsOrthogonal {G : Type} [Group G] (ρ : G →* Module.End ℝ (α → ℂ)) : Prop :=
  ∀ g f f', realInner (ρ g f) (ρ g f') = realInner f f'

def IsSymmetricOperator (T : Module.End ℝ (α → ℂ)) : Prop :=
  ∀ f f', realInner (T f) f' = realInner f (T f')

variable {G : Type} [Group G] {ρ : G →* Module.End ℝ (α → ℂ)}

omit [Fintype α] in
theorem apply_apply (g h : G) (f : α → ℂ) : ρ g (ρ h f) = ρ (g * h) f := by
  rw [map_mul, mul_apply_eq_comp]

omit [Fintype α] in
theorem apply_inv_apply (g : G) (f : α → ℂ) : ρ g (ρ g⁻¹ f) = f := by
  rw [apply_apply, mul_inv_cancel, map_one, one_apply_eq_self]

theorem realInner_apply_left (hρ : IsOrthogonal ρ) (g : G) (f f' : α → ℂ) :
    realInner (ρ g f) f' = realInner f (ρ g⁻¹ f') := by
  have h := hρ g f (ρ g⁻¹ f')
  rwa [apply_inv_apply] at h

theorem realInner_apply_apply (hρ : IsOrthogonal ρ) (g h : G) (f : α → ℂ) :
    realInner (ρ g f) (ρ h f) = realInner f (ρ (g⁻¹ * h) f) := by
  rw [realInner_apply_left hρ, apply_apply]

theorem realInner_apply_inv (hρ : IsOrthogonal ρ) (g : G) (f : α → ℂ) :
    realInner f (ρ g⁻¹ f) = realInner f (ρ g f) := by
  rw [← realInner_apply_left hρ, realInner_comm]

theorem isSymmetricOperator_of_inv_eq (hρ : IsOrthogonal ρ) {g : G} (hg : g⁻¹ = g) :
    IsSymmetricOperator (ρ g) := fun f f' => by
  rw [realInner_apply_left hρ, hg]

theorem IsSymmetricOperator.add {T T' : Module.End ℝ (α → ℂ)} (hT : IsSymmetricOperator T)
    (hT' : IsSymmetricOperator T') : IsSymmetricOperator (T + T') := fun f f' => by
  rw [LinearMap.add_apply, LinearMap.add_apply, realInner_add_left, realInner_add_right, hT, hT']

theorem IsSymmetricOperator.sub {T T' : Module.End ℝ (α → ℂ)} (hT : IsSymmetricOperator T)
    (hT' : IsSymmetricOperator T') : IsSymmetricOperator (T - T') := fun f f' => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, realInner_sub_left, realInner_sub_right, hT, hT']

theorem IsSymmetricOperator.smul {T : Module.End ℝ (α → ℂ)} (hT : IsSymmetricOperator T)
    (r : ℝ) : IsSymmetricOperator (r • T) := fun f f' => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, realInner_smul_left, realInner_smul_right, hT]

theorem IsSymmetricOperator.conj {T S : Module.End ℝ (α → ℂ)} (hT : IsSymmetricOperator T)
    (hS : IsSymmetricOperator S) : IsSymmetricOperator (S * T * S) := fun f f' => by
  simp only [mul_apply_eq_comp]
  rw [hS, hT, hS]

theorem realInner_nonneg_of_mul_self {T : Module.End ℝ (α → ℂ)} (hT : IsSymmetricOperator T)
    {c : ℝ} (hc : 0 < c) (h : T * T = c • T) (f : α → ℂ) : 0 ≤ realInner f (T f) := by
  have e : c * realInner f (T f) = realInner (T f) (T f) := by
    rw [hT f (T f), ← mul_apply_eq_comp, h, LinearMap.smul_apply, realInner_smul_right]
  have h0 := realInner_self_nonneg (T f)
  by_contra hneg
  push Not at hneg
  nlinarith [mul_neg_of_pos_of_neg hc hneg]

end

end B0118
