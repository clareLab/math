module

public import B0189.Spectrum.Value

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

namespace SemiringOrder

variable {S : Type} [CommSemiring S] {R : S → S → Prop}

open Filter Topology

variable (hr : Cancellative R) (ht : ∀ a b, R a b ∨ R b a)
include hr ht

theorem exists_approximation (x : S) :
    ∃ u v : ℕ → ℕ, (∀ n : ℕ, R (u n) (n * x) ∧ R (n * x) (v n)) ∧
      Tendsto (fun n => u n / (n : ℝ)) atTop (𝓝 (value R x)) ∧
      Tendsto (fun n => v n / (n : ℝ)) atTop (𝓝 (value R x)) := by
  obtain ⟨u, hu⟩ := exists_bounds hr ht x
  have he : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hl := (tendsto_const_nhds (x := value R x)).sub he
  rw [sub_zero] at hl
  have h₁ : ∀ᶠ n : ℕ in atTop, u n / (n : ℝ) ≤ value R x :=
    (eventually_gt_atTop 0).mono fun n hn => lower_value hr hn (hu n).1
  have h₂ : ∀ᶠ n : ℕ in atTop, value R x ≤ u n / (n : ℝ) + 1 / n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [Nat.cast_add, Nat.cast_one, add_div] using upper_value hn (hu n).2
  have hx : Tendsto (fun n => u n / (n : ℝ)) atTop (𝓝 (value R x)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
      (h₂.mono fun _ h => sub_le_iff_le_add.mpr h) h₁
  refine ⟨u, fun n => u n + 1, hu, hx, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hx.add he

theorem value_add (x y : S) : value R (x + y) = value R x + value R y := by
  obtain ⟨a, b, hx, ha, hb⟩ := exists_approximation hr ht x
  obtain ⟨c, d, hy, hc, hd⟩ := exists_approximation hr ht y
  apply le_antisymm
  · apply ge_of_tendsto (hb.add hd)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hu : R (n * (x + y)) ↑(b n + d n) := by
      rw [mul_add, Nat.cast_add]
      exact hr.sum (hx n).2 (hy n).2
    simpa only [Nat.cast_add, add_div] using upper_value hn hu
  · apply le_of_tendsto (ha.add hc)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hu : R ↑(a n + c n) (n * (x + y)) := by
      rw [mul_add, Nat.cast_add]
      exact hr.sum (hx n).1 (hy n).1
    simpa only [Nat.cast_add, add_div] using lower_value hr hn hu

theorem value_mul (x y : S) : value R (x * y) = value R x * value R y := by
  obtain ⟨a, b, hx, ha, hb⟩ := exists_approximation hr ht x
  obtain ⟨c, d, hy, hc, hd⟩ := exists_approximation hr ht y
  apply le_antisymm
  · apply ge_of_tendsto (hb.mul hd)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hu : R (↑(n * n : ℕ) * (x * y)) ↑(b n * d n) := by
      rw [Nat.cast_mul, Nat.cast_mul, mul_mul_mul_comm]
      exact hr.product (hx n).2 (hy n).2
    simpa only [Nat.cast_mul, div_mul_div_comm] using upper_value (Nat.mul_pos hn hn) hu
  · apply le_of_tendsto (ha.mul hc)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hu : R ↑(a n * c n) (↑(n * n : ℕ) * (x * y)) := by
      rw [Nat.cast_mul, Nat.cast_mul, mul_mul_mul_comm]
      exact hr.product (hx n).1 (hy n).1
    simpa only [Nat.cast_mul, div_mul_div_comm] using lower_value hr (Nat.mul_pos hn hn) hu

omit hr ht in
theorem exists_character (hr : Cancellative R) :
    ∃ f : S →+* ℝ, ∀ x y, R x y → f x ≤ f y := by
  obtain ⟨T, hT, hle, htot⟩ := exists_total hr
  refine ⟨{ toFun := value T
            map_one' := by simpa using value_cast hT 1
            map_zero' := by simpa using value_cast hT 0
            map_add' := value_add hT htot
            map_mul' := value_mul hT htot },
    fun x y h => value_mono hT (hle x y h)⟩

end SemiringOrder

end B0189

end
