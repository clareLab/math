module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

noncomputable section

open Complex Metric Set

namespace Selberg.RadialEuler.ZetaLindelof

theorem exists_log_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hne : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c R) ∧
      ∀ z ∈ ball c R, (g z).re = Real.log ‖f z‖ := by
  have hcB : c ∈ ball c R := mem_ball_self hR
  have hfd : DifferentiableOn ℂ (fun s ↦ deriv f s / f s) (ball c R) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨g, hgc, hgd⟩ := hfd.isExactOn_ball.with_val_at c (Complex.log (f c))
  have hFd : ∀ s ∈ ball c R, HasDerivAt (fun s ↦ f s * Complex.exp (-g s)) 0 s := by
    intro s hs
    have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt
    have h2 : HasDerivAt (fun x ↦ Complex.exp (-g x))
        (Complex.exp (-g s) * -(deriv f s / f s)) s := (hgd s hs).neg.cexp
    have h3 := h1.mul h2
    have h0 := hne s hs
    refine h3.congr_deriv ?_
    have e : f s * (Complex.exp (-g s) * -(deriv f s / f s))
        = -(deriv f s * Complex.exp (-g s)) := by
      field_simp
    rw [e]; ring
  have hexp : ∀ s ∈ ball c R, Complex.exp (g s) = f s := by
    intro s hs
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
      (fun x hx ↦ (hFd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hFd x hx).deriv) hs hcB
    have hc1 : f c * Complex.exp (-g c) = 1 := by
      rw [hgc, Complex.exp_neg, Complex.exp_log (hne c hcB), mul_inv_cancel₀ (hne c hcB)]
    rw [hc1] at hconst
    have : f s * Complex.exp (-g s) * Complex.exp (g s) = Complex.exp (g s) := by
      rw [hconst, one_mul]
    rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  refine ⟨g, fun s hs ↦ (hgd s hs).differentiableAt.differentiableWithinAt, fun s hs ↦ ?_⟩
  rw [← hexp s hs, Complex.norm_exp, Real.log_exp]

theorem norm_le_of_re_le {h : ℂ → ℂ} {c : ℂ} {M R r : ℝ} (hM : 0 < M)
    (hd : DifferentiableOn ℂ h (ball c R)) (hc : h c = 0)
    (hre : ∀ z ∈ ball c R, (h z).re ≤ M) (hr : 0 ≤ r) (hrR : r < R) {z : ℂ}
    (hz : z ∈ closedBall c r) : ‖h z‖ ≤ 2 * M * r / (R - r) := by
  have hR : 0 < R := hr.trans_lt hrR
  have hmaps : MapsTo (fun w : ℂ ↦ w + c) (ball 0 R) (ball c R) := by
    intro w hw
    simpa [dist_eq_norm] using hw
  have hF : DifferentiableOn ℂ (fun w : ℂ ↦ h (w + c)) (ball 0 R) :=
    hd.comp (by fun_prop) hmaps
  have hx : ‖z - c‖ ≤ r := by simpa [dist_eq_norm] using hz
  have hzc : z - c ∈ ball (0 : ℂ) R := by simpa using hx.trans_lt hrR
  have key := Complex.borelCaratheodory_zero (f := fun w : ℂ ↦ h (w + c)) hM hF
    (fun w hw ↦ hre _ (hmaps hw)) hR hzc (by simpa using hc)
  simp only [sub_add_cancel] at key
  refine key.trans ?_
  have h0 : 0 < R - ‖z - c‖ := by linarith
  calc 2 * M * ‖z - c‖ / (R - ‖z - c‖) ≤ 2 * M * r / (R - ‖z - c‖) := by gcongr
    _ ≤ 2 * M * r / (R - r) := by gcongr

theorem norm_le_annulus {h : ℂ → ℂ} {c : ℂ} {R r₁ r₃ M₁ M₃ : ℝ} (p : ℕ)
    (hd : DifferentiableOn ℂ h (ball c R)) (hr₁ : 0 < r₁) (h3R : r₃ < R)
    (h₁ : ∀ w, ‖w - c‖ = r₁ → ‖h w‖ ≤ M₁) (h₃ : ∀ w, ‖w - c‖ = r₃ → ‖h w‖ ≤ M₃)
    (hM₁ : 0 ≤ M₁) (hM₃ : 0 ≤ M₃) {z : ℂ} (hz₁ : r₁ < ‖z - c‖) (hz₃ : ‖z - c‖ < r₃) :
    ‖h z‖ ≤ M₁ * (‖z - c‖ / r₁) ^ p + M₃ * (‖z - c‖ / r₃) ^ p := by
  set U : Set ℂ := {w | r₁ < ‖w - c‖ ∧ ‖w - c‖ < r₃} with hU
  have hr₃ : 0 < r₃ := hr₁.trans (hz₁.trans hz₃)
  have hn : Continuous fun w : ℂ ↦ ‖w - c‖ := (continuous_id.sub continuous_const).norm
  have hUo : IsOpen U := by
    rw [hU, Set.ofPred_and]
    exact (isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)
  have hUb : Bornology.IsBounded U := by
    refine (isBounded_ball (x := c) (r := r₃)).subset fun w hw ↦ ?_
    rw [mem_ball, dist_eq_norm]
    exact hw.2
  have hcl : closure U ⊆ {w | r₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ r₃} := by
    refine closure_minimal (fun w hw ↦ ⟨hw.1.le, hw.2.le⟩) ?_
    rw [Set.ofPred_and]
    exact (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)
  have hdiff : DifferentiableOn ℂ (fun w ↦ h w / (w - c) ^ p) (closure U) := by
    intro w hw
    obtain ⟨hw1, hw3⟩ := hcl hw
    have hwB : w ∈ ball c R := by
      rw [mem_ball, dist_eq_norm]; linarith
    have hne : (w - c) ^ p ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (hr₁.trans_le hw1))
    exact ((hd.differentiableAt (isOpen_ball.mem_nhds hwB)).div
      ((differentiableAt_id.sub_const c).pow p) hne).differentiableWithinAt
  have hA : 0 ≤ M₁ / r₁ ^ p := div_nonneg hM₁ (by positivity)
  have hB : 0 ≤ M₃ / r₃ ^ p := div_nonneg hM₃ (by positivity)
  have key : ‖h z / (z - c) ^ p‖ ≤ M₁ / r₁ ^ p + M₃ / r₃ ^ p := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hUb hdiff.diffContOnCl
      (fun w hw ↦ ?_) (subset_closure ⟨hz₁, hz₃⟩)
    rw [hUo.frontier_eq] at hw
    obtain ⟨hw1, hw3⟩ := hcl hw.1
    have hw' : ¬ (r₁ < ‖w - c‖ ∧ ‖w - c‖ < r₃) := hw.2
    rw [norm_div, norm_pow]
    by_cases he : ‖w - c‖ = r₁
    · rw [he]
      have := h₁ w he
      calc ‖h w‖ / r₁ ^ p ≤ M₁ / r₁ ^ p := by gcongr
        _ ≤ M₁ / r₁ ^ p + M₃ / r₃ ^ p := le_add_of_nonneg_right hB
    · have hlt : r₁ < ‖w - c‖ := lt_of_le_of_ne hw1 (Ne.symm he)
      have he3 : ‖w - c‖ = r₃ := le_antisymm hw3 (not_lt.mp fun h' ↦ hw' ⟨hlt, h'⟩)
      rw [he3]
      have := h₃ w he3
      calc ‖h w‖ / r₃ ^ p ≤ M₃ / r₃ ^ p := by gcongr
        _ ≤ M₁ / r₁ ^ p + M₃ / r₃ ^ p := le_add_of_nonneg_left hA
  have hzc : 0 < ‖z - c‖ := hr₁.trans hz₁
  rw [norm_div, norm_pow, div_le_iff₀ (by positivity)] at key
  calc ‖h z‖ ≤ (M₁ / r₁ ^ p + M₃ / r₃ ^ p) * ‖z - c‖ ^ p := key
    _ = M₁ * (‖z - c‖ / r₁) ^ p + M₃ * (‖z - c‖ / r₃) ^ p := by
      rw [div_pow, div_pow]; ring

end Selberg.RadialEuler.ZetaLindelof
