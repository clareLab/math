module

public import B0116.SpecialLinear.Height
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace B0116

open Finset

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem card_rationalHeight_lt_le (T : ℕ) :
    #(univ.filter fun a : ZMod p => rationalHeight p a < T) ≤ (2 * T + 1) ^ 2 := by
  classical
  calc #(univ.filter fun a : ZMod p => rationalHeight p a < T)
      ≤ #((Icc (-(T : ℤ)) T ×ˢ Icc (-(T : ℤ)) T).image
          fun uv : ℤ × ℤ => (uv.1 : ZMod p) * (uv.2 : ZMod p)⁻¹) := by
        refine card_le_card fun a ha => ?_
        rw [mem_filter] at ha
        obtain ⟨u, v, hv, huv, hu, hvL⟩ := exists_rationalHeight_rep a
        have h1 : |u| ≤ T := by
          rw [Int.abs_eq_natAbs]
          exact_mod_cast hu.trans ha.2.le
        have h2 : |v| ≤ T := by
          rw [Int.abs_eq_natAbs]
          exact_mod_cast hvL.trans ha.2.le
        refine mem_image.2 ⟨(u, v), mem_product.2 ⟨mem_Icc.2 (abs_le.1 h1),
          mem_Icc.2 (abs_le.1 h2)⟩, ?_⟩
        show (u : ZMod p) * (v : ZMod p)⁻¹ = a
        rw [huv, mul_assoc, mul_inv_cancel₀ hv, mul_one]
    _ ≤ #(Icc (-(T : ℤ)) T ×ˢ Icc (-(T : ℤ)) T) := card_image_le
    _ = (2 * T + 1) ^ 2 := by
        rw [card_product, Int.card_Icc]
        have e : ((T : ℤ) + 1 - -(T : ℤ)).toNat = 2 * T + 1 := by omega
        rw [e, sq]

end

end B0116
