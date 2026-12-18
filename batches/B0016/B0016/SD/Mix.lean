module

public import Mathlib.Algebra.BigOperators.Field
public import B0016.Defs.Distr

@[expose] public section

namespace B0016

open B0016.Statements

def pick {α : Type} (p₀ p₁ : α → ℝ) : Bool → α → ℝ := fun b => cond b p₁ p₀

noncomputable def sideMix {α β : Type} (p : Bool → α → ℝ) (q : Bool → β → ℝ) (c : Bool) :
    α × β → ℝ :=
  fun x => (p false x.1 * q c x.2 + p true x.1 * q (!c) x.2) / 2

theorem sideMix_sub {α β : Type} (p : Bool → α → ℝ) (q : Bool → β → ℝ) (x : α × β) :
    sideMix p q false x - sideMix p q true x =
      (p false x.1 - p true x.1) * (q false x.2 - q true x.2) / 2 := by
  simp only [sideMix, Bool.not_false, Bool.not_true]
  ring

theorem sum_prod_mul {α β : Type} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    ∑ x : α × β, f x.1 * g x.2 = (∑ a, f a) * ∑ b, g b := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem tvd_sideMix {α β : Type} [Fintype α] [Fintype β] (p : Bool → α → ℝ)
    (q : Bool → β → ℝ) :
    tvd (sideMix p q false) (sideMix p q true) =
      tvd (p false) (p true) * tvd (q false) (q true) := by
  unfold tvd
  have h : ∀ x : α × β, |sideMix p q false x - sideMix p q true x| =
      |p false x.1 - p true x.1| * |q false x.2 - q true x.2| / 2 := by
    intro x
    rw [sideMix_sub, abs_div, abs_mul, abs_two]
  simp_rw [h]
  rw [← Finset.sum_div,
    sum_prod_mul (fun a => |p false a - p true a|) (fun b => |q false b - q true b|)]
  ring

theorem tvd_mix {α β : Type} [Fintype α] [Fintype β] (p₀ p₁ : α → ℝ) (q₀ q₁ : β → ℝ) :
    tvd (sideMix (pick p₀ p₁) (pick q₀ q₁) false) (sideMix (pick p₀ p₁) (pick q₀ q₁) true) =
      tvd p₀ p₁ * tvd q₀ q₁ :=
  tvd_sideMix (pick p₀ p₁) (pick q₀ q₁)

end B0016
