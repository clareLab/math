module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

namespace B0142

open Set

theorem add_lt_add_of_strictConvexOn {g : ℝ → ℝ} {c T : ℝ}
    (hg : StrictConvexOn ℝ (Ioo (c - T) (c + T)) g) {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ < t₂)
    (h2 : t₂ < T) : g (c + t₁) + g (c - t₁) < g (c + t₂) + g (c - t₂) := by
  have ht2 : 0 < t₂ := h0.trans_lt h12
  have hx : c - t₂ ∈ Ioo (c - T) (c + T) := ⟨by linarith, by linarith⟩
  have hy : c + t₂ ∈ Ioo (c - T) (c + T) := ⟨by linarith, by linarith⟩
  have hne : c - t₂ ≠ c + t₂ := by intro h; linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (t₂ + t₁) / (2 * t₂) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (t₂ - t₁) / (2 * t₂) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; exact div_pos (by linarith) (by linarith)
  have hm0 : 0 < m := by rw [hm]; exact div_pos (by linarith) (by linarith)
  have hlm : l + m = 1 := by rw [hl, hm]; field_simp; ring
  have hml : m + l = 1 := by linarith
  have e1 := hg.2 hx hy hne hl0 hm0 hlm
  have e2 := hg.2 hx hy hne hm0 hl0 hml
  have p1 : l • (c - t₂) + m • (c + t₂) = c - t₁ := by
    simp only [smul_eq_mul]; rw [hl, hm]; field_simp; ring
  have p2 : m • (c - t₂) + l • (c + t₂) = c + t₁ := by
    simp only [smul_eq_mul]; rw [hl, hm]; field_simp; ring
  rw [p1] at e1
  rw [p2] at e2
  simp only [smul_eq_mul] at e1 e2
  have q1 : l * g (c - t₂) + m * g (c - t₂) = g (c - t₂) := by rw [← add_mul, hlm, one_mul]
  have q2 : l * g (c + t₂) + m * g (c + t₂) = g (c + t₂) := by rw [← add_mul, hlm, one_mul]
  linarith

theorem symmetric_quotient {f f' : ℝ → ℝ} {c T : ℝ}
    (hf : ∀ y ∈ Ioo (c - T) (c + T), HasDerivAt f (f' y) y)
    (hconv : StrictConvexOn ℝ (Ioo (c - T) (c + T)) f') :
    StrictMonoOn (fun t ↦ (f (c + t) - f (c - t)) / t) (Ioo 0 T) ∧
      ∀ t ∈ Ioo 0 T, 2 * f' c < (f (c + t) - f (c - t)) / t := by
  have he : ∀ t, |t| < T →
      HasDerivAt (fun t ↦ f (c + t) - f (c - t)) (f' (c + t) + f' (c - t)) t := by
    intro t ht
    have h1 := (hf (c + t) ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩).comp_const_add
      c t
    have h2 := (hf (c - t) ⟨by linarith [le_abs_self t], by linarith [neg_abs_le t]⟩).comp_const_sub
      c t
    convert h1.sub h2 using 1
    ring
  have hmvt : ∀ t ∈ Ioo 0 T, ∃ ξ ∈ Ioo 0 t,
      f' (c + ξ) + f' (c - ξ) = (f (c + t) - f (c - t)) / t := by
    intro t ht
    obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun t ↦ f (c + t) - f (c - t))
      (fun t ↦ f' (c + t) + f' (c - t)) ht.1
      (fun x hx ↦ (he x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, ht.2])).continuousAt
        |>.continuousWithinAt)
      (fun x hx ↦ he x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, ht.2]))
    refine ⟨ξ, hξ, ?_⟩
    rw [hξe]
    simp only [add_zero, sub_zero, sub_self]
  constructor
  · have hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun t ↦ (f (c + t) - f (c - t)) / t)
        (((f' (c + t) + f' (c - t)) * t - (f (c + t) - f (c - t)) * 1) / t ^ 2) t := by
      intro t ht
      exact (he t (by rw [abs_of_pos ht.1]; exact ht.2)).div (hasDerivAt_id' t) ht.1.ne'
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 T)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    rw [(hd t ht).deriv]
    obtain ⟨ξ, hξ, hξe⟩ := hmvt t ht
    have hlt := add_lt_add_of_strictConvexOn hconv hξ.1.le hξ.2 ht.2
    have hq : (f (c + t) - f (c - t)) = (f' (c + ξ) + f' (c - ξ)) * t := by
      rw [hξe]; field_simp [ht.1.ne']
    rw [hq]
    apply div_pos _ (pow_pos ht.1 2)
    nlinarith [ht.1]
  · intro t ht
    obtain ⟨ξ, hξ, hξe⟩ := hmvt t ht
    have hlt := add_lt_add_of_strictConvexOn hconv le_rfl hξ.1 (hξ.2.trans ht.2)
    simp only [add_zero, sub_zero] at hlt
    rw [← hξe]
    linarith

end B0142
