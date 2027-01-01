module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace B0198.Arithmetic

open Metric Set
open scoped ContDiff

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : E → F} {ρ C : ℝ}

def coversByPeriods (f : E → F) (ρ : ℝ) : Prop :=
  ∀ x : E, ∃ t : E, ‖x - t‖ ≤ ρ ∧ ∀ y, f (y + t) = f y

omit [FiniteDimensional ℝ E] in
theorem coversByPeriods.fderiv (h : coversByPeriods f ρ) :
    coversByPeriods (_root_.fderiv ℝ f) ρ := by
  intro x
  obtain ⟨t, ht, he⟩ := h x
  refine ⟨t, ht, fun y => ?_⟩
  rw [← fderiv_comp_add_right t, show (fun z => f (z + t)) = f from funext he]

omit [FiniteDimensional ℝ E] in
theorem coversByPeriods.oscillation (h : coversByPeriods f ρ) (hd : Differentiable ℝ f)
    (hc : 0 ≤ C) (hb : ∀ x, ‖_root_.fderiv ℝ f x‖ ≤ C) (x y : E) :
    ‖f x - f y‖ ≤ C * ρ := by
  obtain ⟨t, ht, he⟩ := h (x - y)
  have hl := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => hb z) (convex_univ (𝕜 := ℝ)) (mem_univ (y + t)) (mem_univ x)
  rw [he, ← sub_sub] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left ht hc)

theorem coversByPeriods.derivative_bound (h : coversByPeriods f ρ)
    (hd : Differentiable ℝ f) (hc : 0 ≤ C)
    (hb : ∀ x y, ‖_root_.fderiv ℝ f x - _root_.fderiv ℝ f y‖ ≤ C) (x : E) :
    ‖_root_.fderiv ℝ f x‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro u
  obtain ⟨g, hg, he⟩ := exists_dual_vector'' ℝ (_root_.fderiv ℝ f x u)
  obtain ⟨t, ht, _⟩ := h 0
  have hr := (norm_nonneg _).trans ht
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : E) ρ).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ (g.continuous.comp hd.continuous).continuousOn
  have hmax : IsMaxOn (g ∘ f) univ z := by
    intro w _
    obtain ⟨s, hs, hs'⟩ := h w
    have e := hz (show w - s ∈ closedBall (0 : E) ρ by rwa [mem_closedBall, dist_zero_right])
    change g (f (w - s)) ≤ g (f z) at e
    rw [show f (w - s) = f w by simpa using (hs' (w - s)).symm] at e
    exact e
  have h0 := (hmax.isLocalMax Filter.univ_mem).fderiv_eq_zero
  rw [(g.hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv] at h0
  have hgu : g (_root_.fderiv ℝ f z u) = 0 := DFunLike.congr_fun h0 u
  have hh := g.le_of_opNorm_le hg ((_root_.fderiv ℝ f x - _root_.fderiv ℝ f z) u)
  have he' : g (_root_.fderiv ℝ f x u) = ‖_root_.fderiv ℝ f x u‖ := he
  rw [sub_apply, map_sub, he', hgu, sub_zero, norm_norm, one_mul] at hh
  exact hh.trans (ContinuousLinearMap.le_of_opNorm_le _ (hb x z) u)

private theorem oscillation_aux {G : Type (max u v)} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → G} (h : coversByPeriods f ρ) (hr : 0 ≤ ρ)
    (hf : ContDiff ℝ ∞ f) (hc : 0 ≤ C) (n : ℕ)
    (hb : ∀ x, ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ C) (x y : E) :
    ‖f x - f y‖ ≤ C * ρ ^ (n + 1) := by
  induction n generalizing G x y with
  | zero =>
    have hb (z) : ‖_root_.fderiv ℝ f z‖ ≤ C := by
      rw [← norm_iteratedFDeriv_one]; exact hb z
    simpa using h.oscillation (hf.differentiable (by simp)) hc hb x y
  | succ n ih =>
    have hd := hf.differentiable (by simp)
    rw [pow_succ, ← mul_assoc]
    refine h.oscillation hd (mul_nonneg hc (pow_nonneg hr _)) (h.derivative_bound hd
      (mul_nonneg hc (pow_nonneg hr _)) ?_) x y
    exact ih h.fderiv (contDiff_infty_iff_fderiv.mp hf).2
      (fun z => by rw [norm_iteratedFDeriv_fderiv]; exact hb z)

theorem coversByPeriods.iterated_bound (h : coversByPeriods f ρ) (hr : 0 ≤ ρ)
    (hf : ContDiff ℝ ∞ f) (hc : 0 ≤ C) (n : ℕ)
    (hb : ∀ x, ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ C) (x y : E) :
    ‖f x - f y‖ ≤ C * ρ ^ (n + 1) := by
  cases n with
  | zero =>
    rw [zero_add, pow_one]
    exact h.oscillation (hf.differentiable (by simp)) hc (fun z => by
      rw [← norm_iteratedFDeriv_one]; exact hb z) x y
  | succ n =>
    have hd := hf.differentiable (by simp)
    rw [pow_succ, ← mul_assoc]
    refine h.oscillation hd (mul_nonneg hc (pow_nonneg hr _)) (h.derivative_bound hd
      (mul_nonneg hc (pow_nonneg hr _)) ?_) x y
    exact oscillation_aux h.fderiv hr (contDiff_infty_iff_fderiv.mp hf).2 hc n
      (fun z => by rw [norm_iteratedFDeriv_fderiv]; exact hb z)

end B0198.Arithmetic
