module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

noncomputable section
open Real Filter
namespace Selberg

def PB (f : ℝ → ℝ) (α : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T in atTop, |f T| ≤ C * T ^ α

theorem PB.mono {f : ℝ → ℝ} {α β : ℝ} (hf : PB f α) (h : α ≤ β) : PB f β := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [hf, eventually_ge_atTop 1] with T hT h1
  exact hT.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 h) hC)

theorem PB.mul {f g : ℝ → ℝ} {α β : ℝ} (hf : PB f α) (hg : PB g β) :
    PB (fun T => f T * g T) (α + β) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D, by positivity, ?_⟩
  filter_upwards [hf, hg, eventually_gt_atTop 0] with T h1 h2 h0
  rw [abs_mul, Real.rpow_add h0]
  calc |f T| * |g T| ≤ (C * T ^ α) * (D * T ^ β) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = C * D * (T ^ α * T ^ β) := by ring

theorem PB.add {f g : ℝ → ℝ} {α : ℝ} (hf : PB f α) (hg : PB g α) :
    PB (fun T => f T + g T) α := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, by positivity, ?_⟩
  filter_upwards [hf, hg] with T h1 h2
  calc |f T + g T| ≤ |f T| + |g T| := abs_add_le _ _
    _ ≤ C * T ^ α + D * T ^ α := add_le_add h1 h2
    _ = (C + D) * T ^ α := by ring

theorem PB.const (c : ℝ) : PB (fun _ => c) 0 :=
  ⟨|c|, abs_nonneg _, Eventually.of_forall fun T => by simp⟩

theorem PB.rpow (α : ℝ) : PB (fun T => T ^ α) α := by
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with T h0
  rw [abs_of_pos (Real.rpow_pos_of_pos h0 α), one_mul]

theorem PB.of_le {f g : ℝ → ℝ} {α : ℝ} (hg : PB g α) (h : ∀ᶠ T in atTop, |f T| ≤ |g T|) :
    PB f α := by
  obtain ⟨C, hC, hg⟩ := hg
  exact ⟨C, hC, by filter_upwards [hg, h] with T h1 h2; exact h2.trans h1⟩

theorem PB.of_le' {f g : ℝ → ℝ} {α : ℝ} (hg : PB g α) (h : ∀ᶠ T in atTop, |f T| ≤ g T) :
    PB f α :=
  hg.of_le (by filter_upwards [h] with T h1; exact h1.trans (le_abs_self _))

theorem PB.log {θ : ℝ} (hθ : 0 < θ) : PB Real.log θ := by
  refine ⟨1 / θ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with T h1
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  calc Real.log T ≤ T ^ θ / θ := Real.log_le_rpow_div (by linarith) hθ
    _ = 1 / θ * T ^ θ := by ring

theorem PB.pow {f : ℝ → ℝ} {α : ℝ} (hf : PB f α) : ∀ k : ℕ, PB (fun T => f T ^ k) (k * α)
  | 0 => by simpa using PB.const 1
  | k + 1 => by
    have := (hf.pow k).mul hf
    simp only [pow_succ]
    convert this using 2
    push_cast; ring

theorem PB.comp_mul {f : ℝ → ℝ} {α c : ℝ} (hf : PB f α) (hc : 0 < c) :
    PB (fun T => f (c * T)) α := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C * c ^ α, by positivity, ?_⟩
  have := (tendsto_id.const_mul_atTop hc).eventually hf
  filter_upwards [this, eventually_gt_atTop 0] with T h1 h0
  refine h1.trans (le_of_eq ?_)
  simp only [id]
  rw [Real.mul_rpow hc.le h0.le]
  ring

theorem PB.bound {f : ℝ → ℝ} {α : ℝ} (hf : PB f α) :
    ∃ C : ℝ, ∀ᶠ T in atTop, f T ≤ C * T ^ α := by
  obtain ⟨C, _, hf⟩ := hf
  exact ⟨C, by filter_upwards [hf] with T h; exact (le_abs_self _).trans h⟩

end Selberg
