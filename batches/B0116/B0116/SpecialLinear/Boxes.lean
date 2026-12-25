module

public import B0116.SpecialLinear.BoxCount

@[expose] public section

namespace B0116

open Finset

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem image_val_box (m x : ℕ) (hm : 0 < m) (hx : (x + 1) * m ≤ p) :
    (univ.filter fun t : ZMod p => t.val / m = x).image ZMod.val = Ico (x * m) (x * m + m) := by
  ext k
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 := Nat.div_add_mod' t.val m
    have h2 := Nat.mod_lt t.val hm
    rw [ht] at h1
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have e : (x + 1) * m = x * m + m := by ring
    have hkp : k < p := by omega
    refine ⟨(k : ZMod p), ?_, ZMod.val_cast_of_lt hkp⟩
    rw [ZMod.val_cast_of_lt hkp]
    have hlt : k / m < x + 1 := (Nat.div_lt_iff_lt_mul hm).2 (by omega)
    have hge : x ≤ k / m := (Nat.le_div_iff_mul_le hm).2 h1
    omega

theorem card_box_eq (m x : ℕ) (hm : 0 < m) (hx : (x + 1) * m ≤ p) :
    #(univ.filter fun t : ZMod p => t.val / m = x) = m := by
  rw [← card_image_of_injective _ (ZMod.val_injective p), image_val_box m x hm hx,
    Nat.card_Ico]
  omega

theorem card_box_le (m x : ℕ) (hm : 0 < m) :
    #(univ.filter fun t : ZMod p => t.val / m = x) ≤ m := by
  rw [← card_image_of_injective _ (ZMod.val_injective p)]
  refine (card_le_card (t := Ico (x * m) (x * m + m)) fun k hk => ?_).trans
    (le_of_eq (by rw [Nat.card_Ico]; omega))
  simp only [mem_image, mem_filter, mem_univ, true_and] at hk
  obtain ⟨t, ht, rfl⟩ := hk
  have h1 := Nat.div_add_mod' t.val m
  have h2 := Nat.mod_lt t.val hm
  rw [ht] at h1
  rw [mem_Ico]
  constructor <;> omega

theorem card_box_preimage_le (a c : ZMod p) (m x y : ℕ) (hm : 0 < m) :
    #(univ.filter fun t : ZMod p => t.val / m = x ∧ (a * t + c).val / m = y) ≤
      #(boxPairs a ((a * ((x * m : ℕ) : ZMod p) + c - ((y * m : ℕ) : ZMod p)).val : ℤ) m) := by
  refine card_le_card_of_injOn (fun t => (t.val - x * m, (a * t + c).val - y * m))
    (fun t ht => ?_) (fun t ht t' ht' heq => ?_)
  · rw [mem_coe, mem_filter] at ht
    obtain ⟨-, h1, h2⟩ := ht
    have e1 := Nat.div_add_mod' t.val m
    have e2 := Nat.div_add_mod' (a * t + c).val m
    have r1 := Nat.mod_lt t.val hm
    have r2 := Nat.mod_lt (a * t + c).val hm
    rw [h1] at e1
    rw [h2] at e2
    have l1 : x * m ≤ t.val := by omega
    have l2 : y * m ≤ (a * t + c).val := by omega
    rw [mem_coe, boxPairs, mem_filter, mem_product, mem_range, mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show t.val - x * m < m
      omega
    · show (a * t + c).val - y * m < m
      omega
    have k1 : (((((a * t + c).val - y * m : ℕ) : ℤ)) : ZMod p) =
        a * t + c - ((y * m : ℕ) : ZMod p) := by
      rw [Int.cast_natCast, Nat.cast_sub l2, ZMod.natCast_zmod_val]
    have k2 : ((((t.val - x * m : ℕ) : ℤ)) : ZMod p) = t - ((x * m : ℕ) : ZMod p) := by
      rw [Int.cast_natCast, Nat.cast_sub l1, ZMod.natCast_zmod_val]
    have k3 : ((((a * ((x * m : ℕ) : ZMod p) + c - ((y * m : ℕ) : ZMod p)).val : ℕ) : ℤ) :
        ZMod p) = a * ((x * m : ℕ) : ZMod p) + c - ((y * m : ℕ) : ZMod p) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    show (((((a * t + c).val - y * m : ℕ) : ℤ)) : ZMod p) =
      a * ((((t.val - x * m : ℕ) : ℤ)) : ZMod p) +
        ((((a * ((x * m : ℕ) : ZMod p) + c - ((y * m : ℕ) : ZMod p)).val : ℕ) : ℤ) : ZMod p)
    rw [k1, k2, k3]
    ring
  · rw [mem_coe, mem_filter] at ht ht'
    have e1 := Nat.div_add_mod' t.val m
    have e2 := Nat.div_add_mod' t'.val m
    rw [ht.2.1] at e1
    rw [ht'.2.1] at e2
    have h := congrArg Prod.fst heq
    simp only at h
    have hv : t.val = t'.val := by
      have r1 := Nat.mod_lt t.val hm
      have r2 := Nat.mod_lt t'.val hm
      omega
    exact ZMod.val_injective p hv

end

end B0116
