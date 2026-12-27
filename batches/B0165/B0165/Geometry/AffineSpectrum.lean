module

public import B0165.Geometry.AffineGraph

@[expose] public section

namespace B0165

open Finset Classical

noncomputable section

variable {k : ℕ}

theorem exists_ne_affineSpace (hk : 1 ≤ k) : ∃ v w : AffineSpace k, v ≠ w := by
  refine ⟨0, Pi.single ⟨0, by omega⟩ 1, fun h => ?_⟩
  have := congrFun h ⟨0, by omega⟩
  simp at this

theorem card_affineLinear_pos : 0 < Fintype.card (AffineLinear k) :=
  Fintype.card_pos_iff.2 ⟨LinearEquiv.refl _ _⟩

theorem singularValue_ratio_imageIncidence (hk : 1 ≤ k) :
    singularValue (ImageIncidence (k := k)) 1 ^ 2 /
        max ((Fintype.card (AffineLinear k) * 3 ^ k : ℕ) : ℝ) ((3 ^ k : ℕ) : ℝ) =
      ((4 : ℝ) ^ k - 3 ^ k) / (4 ^ k - 1) := by
  obtain ⟨v, w, hvw⟩ := exists_ne_affineSpace hk
  set c := codegree v w with hc
  have hb := isBiregular_imageIncidence (k := k)
  have h4 : (1 : ℝ) < 4 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  have hL : 1 < Fintype.card (AffineSpace k) := by
    rw [card_affineSpace]
    exact Nat.one_lt_pow (by omega) (by norm_num)
  have hd2 : 0 < 3 ^ k := by positivity
  have hsv := singularValue_one_sq_of_codegree hb hd2 hL c fun x x' hxx' => by
    rw [hc, ← codegree_eq_of_ne hxx' hvw]
    rfl
  have hsum := sum_codegree v
  rw [← add_sum_erase _ _ (mem_univ v), codegree_self] at hsum
  have hrest : ∑ x' ∈ univ.erase v, codegree v x' = (Fintype.card (AffineSpace k) - 1) * c := by
    rw [sum_congr rfl fun x' hx' => codegree_eq_of_ne (Ne.symm (ne_of_mem_erase hx')) hvw,
      sum_const, card_erase_of_mem (mem_univ v), card_univ, smul_eq_mul]
  rw [hrest, card_affineSpace] at hsum
  set G := Fintype.card (AffineLinear k) with hG
  have hGpos : (0 : ℝ) < G := by exact_mod_cast card_affineLinear_pos
  have hcR : ((4 : ℝ) ^ k - 1) * c = G * 3 ^ k * 3 ^ k - G * 3 ^ k := by
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have := congrArg (fun n : ℕ => (n : ℝ)) hsum
    push_cast [Nat.cast_sub h1] at this
    linarith
  have hmax : max ((G * 3 ^ k : ℕ) : ℝ) ((3 ^ k : ℕ) : ℝ) = G * 3 ^ k := by
    push_cast
    have : (1 : ℝ) ≤ G := by exact_mod_cast card_affineLinear_pos
    rw [max_eq_left]
    have h3 : (0 : ℝ) < 3 ^ k := by positivity
    nlinarith
  rw [hmax, hsv]
  push_cast
  have h41 : (4 : ℝ) ^ k - 1 ≠ 0 := by linarith
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  field_simp
  have hc' : (c : ℝ) = (G * 3 ^ k * 3 ^ k - G * 3 ^ k) / (4 ^ k - 1) := by
    rw [← hcR]
    field_simp
  rw [hc']
  field_simp
  ring

end

end B0165
