module

public import B0184.Continuity.Variation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B U : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

namespace Divergence

def residual (x : ℝ) := x * log x - x + 1 - 3 / 2 * (x - 4 + 9 / (x + 2))

def gradient (x : ℝ) := log x - 3 / 2 + 27 / 2 / (x + 2) ^ 2

theorem residual_deriv (x : ℝ) (hx : 0 < x) : HasDerivAt residual (gradient x) x := by
  have he := hasDerivAt_id' x
  have h := (((Real.hasDerivAt_mul_log hx.ne').sub he).add_const 1).sub
    (((he.sub_const 4).add ((hasDerivAt_const x (9 : ℝ)).div (he.add_const 2)
      (by positivity))).const_mul (3 / 2))
  convert h using 1
  · rfl
  unfold gradient
  ring

theorem gradient_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt gradient (1 / x - 27 / (x + 2) ^ 3) x := by
  have he := hasDerivAt_id' x
  have h := ((Real.hasDerivAt_log hx.ne').sub_const (3 / 2)).add
    ((hasDerivAt_const x (27 / 2 : ℝ)).div ((he.add_const 2).pow 2)
      (by change (x + 2) ^ 2 ≠ 0; positivity))
  convert h using 1
  · rfl
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

theorem gradient_mono : MonotoneOn gradient (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun x hx => (gradient_deriv x hx).continuousAt.continuousWithinAt)
    (f' := fun x => 1 / x - 27 / (x + 2) ^ 3)
    (fun x hx => (gradient_deriv x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hp : 0 < x := interior_subset hx
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hp]
  linarith [mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ x + 8 by linarith)]

theorem residual_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ residual x := by
  have h1 : gradient 1 = 0 := by norm_num [gradient]
  have h0 : residual 1 = 0 := by norm_num [residual]
  rw [← h0]
  have hp : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := one_pos
  rcases le_total x 1 with h | h
  · have hm : AntitoneOn residual (Set.Ioc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
        (fun t ht => (residual_deriv t ht.1).continuousAt.continuousWithinAt)
        (f' := gradient) ?_ ?_
      · intro t ht
        have hh : t ∈ Set.Ioc (0 : ℝ) 1 := interior_subset ht
        exact (residual_deriv t hh.1).hasDerivWithinAt
      · intro t ht
        have hh : t ∈ Set.Ioc (0 : ℝ) 1 := interior_subset ht
        exact (gradient_mono hh.1 hp hh.2).trans_eq h1
    exact hm ⟨hx, h⟩ ⟨one_pos, le_rfl⟩ h
  · have hm : MonotoneOn residual (Set.Ici 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun t ht => (residual_deriv t (one_pos.trans_le ht)).continuousAt.continuousWithinAt)
        (f' := gradient) ?_ ?_
      · intro t ht
        have hh : 1 ≤ t := interior_subset ht
        exact (residual_deriv t (one_pos.trans_le hh)).hasDerivWithinAt
      · intro t ht
        have hh : 1 ≤ t := interior_subset ht
        exact h1.symm.trans_le (gradient_mono hp (one_pos.trans_le hh) hh)
    exact hm le_rfl h h

theorem scalar {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    3 / 2 * (p - q) ^ 2 / (p + 2 * q) ≤ p * log (p / q) - p + q := by
  rcases hp.eq_or_lt with e | e
  · rw [← e]
    rcases hq.eq_or_lt with h | h
    · simp [← h]
    field_simp
    nlinarith
  have hq' := h e
  have hh := residual_nonneg (div_pos e hq')
  have he : residual (p / q) * q =
      p * log (p / q) - p + q - 3 / 2 * (p - q) ^ 2 / (p + 2 * q) := by
    unfold residual
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ mul_nonneg hh hq)

end Divergence

end B0184
