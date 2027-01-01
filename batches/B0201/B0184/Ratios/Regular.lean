module

public import B0184.Ratios.Bilinear

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

namespace Ratios



theorem regular_hypercontractive [Nonempty A] {D : A → A → ℝ} {d s : ℝ}
    (hr : ∀ i, ∑ j, D i j = d) (hc : ∀ j, ∑ i, D i j = d)
    (hd : 0 < d) (hs : 0 ≤ s)
    (h : 8 * Fintype.card A * s ≤ d ^ 3)
    (hD : ∀ i j, |centered D d i j| ≤ 1) (hS : SpectralBound (centered D d) s) :
    Hypercontractive (regularLaw D d) := by
  intro f g hf hg h1 h2
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hu := interpolate hs hD hS (deviation f) (deviation g)
  have he := numerical_bound (mean_bounds hf h1) (mean_bounds hg h2) hs hd hn h
    (moment_bound hf h1) (moment_bound hg h2) hu
  rw [form_centered hr hc] at he
  have eq : ∑ z : A × A, regularLaw D d z * (f z.1 * g z.2) =
      form D f g / (Fintype.card A * d) := by
    simp only [regularLaw, form, Fintype.sum_prod_type, sum_div, div_mul_eq_mul_div, mul_assoc]
  rw [eq, div_le_one (by positivity)]
  linarith

theorem hypercontractive_mix {Q : Table A B} (hp : Hypercontractive P)
    (hq : Hypercontractive Q) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Hypercontractive (fun z => t * P z + (1 - t) * Q z) := by
  intro f g hf hg h1 h2
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  have h := mul_le_mul_of_nonneg_left (hp f g hf hg h1 h2) ht.1
  have h' := mul_le_mul_of_nonneg_left (hq f g hf hg h1 h2) (sub_nonneg.mpr ht.2)
  linarith

end Ratios

end B0184
