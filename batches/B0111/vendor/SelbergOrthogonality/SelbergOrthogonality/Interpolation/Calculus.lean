module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

open Real Set

namespace Selberg.Interpolation

theorem mvt_le {g g₁ : ℝ → ℂ} {a b S : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g₁ t) t) (hS : ∀ t ∈ Icc a b, ‖g₁ t‖ ≤ S) :
    ‖g b - g a‖ ≤ S * (b - a) :=
  norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hg t ht).hasDerivWithinAt)
    (fun t ht => hS t (Ico_subset_Icc_self ht)) b ⟨hab, le_rfl⟩

theorem mvt_le' {g g₁ : ℝ → ℂ} {a b S : ℝ} (hg : ∀ t ∈ uIcc a b, HasDerivAt g (g₁ t) t)
    (hS : ∀ t ∈ uIcc a b, ‖g₁ t‖ ≤ S) : ‖g b - g a‖ ≤ S * |b - a| := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at hg hS
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact mvt_le hab hg hS
  · rw [uIcc_of_ge hab] at hg hS
    rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact mvt_le hab hg hS

theorem taylor_le {g g₁ g₂ : ℝ → ℂ} {a b S : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g₁ t) t) (hg₁ : ∀ t ∈ Icc a b, HasDerivAt g₁ (g₂ t) t)
    (hS : ∀ t ∈ Icc a b, ‖g₂ t‖ ≤ S) :
    ‖g b - g a - (b - a) • g₁ a‖ ≤ S * (b - a) ^ 2 := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS a ⟨le_rfl, hab⟩)
  have hφ : ∀ t ∈ Icc a b, HasDerivAt (fun t => g t - (t - a) • g₁ a) (g₁ t - g₁ a) t := by
    intro t ht
    have := ((hasDerivAt_id t).sub_const a).smul_const (g₁ a)
    exact ((hg t ht).sub this).congr_deriv (by rw [one_smul])
  have hb : ∀ t ∈ Icc a b, ‖g₁ t - g₁ a‖ ≤ S * (b - a) := by
    intro t ht
    have h1 := mvt_le ht.1 (fun s hs => hg₁ s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hS s ⟨hs.1, hs.2.trans ht.2⟩)
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hS0)
  have := mvt_le hab hφ hb
  simp only [sub_self, zero_smul, sub_zero] at this
  calc ‖g b - g a - (b - a) • g₁ a‖ = ‖g b - (b - a) • g₁ a - g a‖ := by congr 1; abel
    _ ≤ S * (b - a) * (b - a) := this
    _ = S * (b - a) ^ 2 := by ring

theorem taylor_le' {g g₁ g₂ : ℝ → ℂ} {a b S : ℝ}
    (hg : ∀ t ∈ uIcc a b, HasDerivAt g (g₁ t) t) (hg₁ : ∀ t ∈ uIcc a b, HasDerivAt g₁ (g₂ t) t)
    (hS : ∀ t ∈ uIcc a b, ‖g₂ t‖ ≤ S) :
    ‖g b - g a - (b - a) • g₁ b‖ ≤ S * (b - a) ^ 2 := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at hg hg₁ hS
    have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS a ⟨le_rfl, hab⟩)
    have hφ : ∀ t ∈ Icc a b, HasDerivAt (fun t => g t - (t - b) • g₁ b) (g₁ t - g₁ b) t := by
      intro t ht
      have := ((hasDerivAt_id t).sub_const b).smul_const (g₁ b)
      exact ((hg t ht).sub this).congr_deriv (by rw [one_smul])
    have hb : ∀ t ∈ Icc a b, ‖g₁ t - g₁ b‖ ≤ S * (b - a) := by
      intro t ht
      have h1 := mvt_le ht.2 (fun s hs => hg₁ s ⟨ht.1.trans hs.1, hs.2⟩)
        (fun s hs => hS s ⟨ht.1.trans hs.1, hs.2⟩)
      rw [norm_sub_rev]
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hS0)
    have := mvt_le hab hφ hb
    simp only [sub_self, zero_smul, sub_zero] at this
    calc ‖g b - g a - (b - a) • g₁ b‖ = ‖g b - (g a - (a - b) • g₁ b)‖ := by
          congr 1; rw [show (a - b) = -(b - a) by ring, neg_smul]; abel
      _ ≤ S * (b - a) * (b - a) := this
      _ = S * (b - a) ^ 2 := by ring
  · rw [uIcc_of_ge hab] at hg hg₁ hS
    have h := taylor_le hab hg hg₁ hS
    calc ‖g b - g a - (b - a) • g₁ b‖ = ‖g a - g b - (a - b) • g₁ b‖ := by
          rw [← norm_neg]; congr 1; rw [show (a - b) = -(b - a) by ring, neg_smul]; abel
      _ ≤ S * (a - b) ^ 2 := h
      _ = S * (b - a) ^ 2 := by ring

theorem secant_quad {g g₁ g₂ : ℝ → ℂ} {X H x S : ℝ} (hH : 0 < H) (hx : x ∈ Icc X (X + H))
    (hg : ∀ t ∈ Icc X (X + H), HasDerivAt g (g₁ t) t)
    (hg₁ : ∀ t ∈ Icc X (X + H), HasDerivAt g₁ (g₂ t) t)
    (hS : ∀ t ∈ Icc X (X + H), ‖g₂ t‖ ≤ S) :
    ‖g x - g X - ((x - X) / H : ℝ) • (g (X + H) - g X)‖ ≤ S * H ^ 2 := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS X ⟨le_rfl, by linarith⟩)
  set θ : ℝ := (x - X) / H
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hx.1]) hH.le
  have hθ1 : θ ≤ 1 := (div_le_one hH).mpr (by linarith [hx.2])
  have hsub : ∀ {a b}, a ∈ Icc X (X + H) → b ∈ Icc X (X + H) → uIcc a b ⊆ Icc X (X + H) :=
    fun ha hb => uIcc_subset_Icc ha hb
  have hX : X ∈ Icc X (X + H) := ⟨le_rfl, by linarith⟩
  have hXH : X + H ∈ Icc X (X + H) := ⟨by linarith, le_rfl⟩
  have e1 := taylor_le' (g := g) (a := X) (b := x) (fun t ht => hg t (hsub hX hx ht))
    (fun t ht => hg₁ t (hsub hX hx ht)) (fun t ht => hS t (hsub hX hx ht))
  have e2 := taylor_le' (g := g) (a := X + H) (b := x) (fun t ht => hg t (hsub hXH hx ht))
    (fun t ht => hg₁ t (hsub hXH hx ht)) (fun t ht => hS t (hsub hXH hx ht))
  have key : g x - g X - θ • (g (X + H) - g X) =
      (1 - θ) • (g x - g X - (x - X) • g₁ x) + θ • (g x - g (X + H) - (x - (X + H)) • g₁ x) := by
    have hθH : θ * H = x - X := by simp only [θ]; field_simp
    have hθHc : (θ : ℂ) * H = x - X := by exact_mod_cast hθH
    simp only [Complex.real_smul]
    push_cast
    linear_combination (-(g₁ x)) * hθHc
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ0]
  have hx1 : (x - X) ^ 2 ≤ H ^ 2 := by nlinarith [hx.1, hx.2]
  have hx2 : (x - (X + H)) ^ 2 ≤ H ^ 2 := by nlinarith [hx.1, hx.2]
  calc (1 - θ) * ‖g x - g X - (x - X) • g₁ x‖ + θ * ‖g x - g (X + H) - (x - (X + H)) • g₁ x‖
      ≤ (1 - θ) * (S * (x - X) ^ 2) + θ * (S * (x - (X + H)) ^ 2) := by
        gcongr
    _ ≤ (1 - θ) * (S * H ^ 2) + θ * (S * H ^ 2) := by gcongr
    _ = S * H ^ 2 := by ring

end Selberg.Interpolation
