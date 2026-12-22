module

public import B0018.MeanSquare
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0018
open Finset Nat

abbrev LatticeMap := Pair → ℤ × ℤ
def box (W H : ℕ) := range W ×ˢ range H

def ResidueInjective (f : LatticeMap) :=
  ∀ m : ℕ, 0 < m → ∀ u v : Pair, u.1/m = v.1/m → u.2/m = v.2/m →
    (f u).1 ≡ (f v).1 [ZMOD (m:ℤ)] → (f u).2 ≡ (f v).2 [ZMOD (m:ℤ)] → u = v

def DividesAt (f : LatticeMap) (d e : ℕ) (u : Pair) : Prop :=
  (d:ℤ) ∣ (f u).1 ∧ (e:ℤ) ∣ (f u).2

instance (f : LatticeMap) (d e : ℕ) (u : Pair) : Decidable (DividesAt f d e u) :=
  inferInstanceAs (Decidable ((d:ℤ) ∣ (f u).1 ∧ (e:ℤ) ∣ (f u).2))

def divisibleCount (f : LatticeMap) (d e W H : ℕ) := ((box W H).filter (DividesAt f d e)).card

variable {f : LatticeMap} {m d e : ℕ}

private def res (m : ℕ) (x : ℤ) := (x % (m:ℤ)).toNat

private theorem residue (pos : 0 < m) (x : ℤ) :
    res m x < m ∧ (res m x : ℤ) ≡ x [ZMOD (m:ℤ)] := by
  have p : 0 < (m:ℤ) := by exact_mod_cast pos
  have nn := Int.emod_nonneg x p.ne'
  rw [res, Int.toNat_lt nn, Int.toNat_of_nonneg nn]
  exact ⟨Int.emod_lt_of_pos _ p, Int.emod_emod _ _⟩

private theorem multiple (pos : 0 < m) (dv : d ∣ m) (x : ℤ) :
    d ∣ res m x ↔ (d:ℤ) ∣ x := by
  rw [← Int.natCast_dvd_natCast, ← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  have eq := (residue pos x).2.of_dvd (Int.natCast_dvd_natCast.mpr dv)
  exact ⟨eq.symm.trans, eq.trans⟩

private def tag (f : LatticeMap) (m : ℕ) (u : Pair) : Pair × Pair :=
  ((u.1/m, u.2/m), (res m (f u).1, res m (f u).2))

private theorem unique (hf : ResidueInjective f) (pos : 0 < m) : Function.Injective (tag f m) := by
  intro u v eq
  simp only [tag, Prod.mk.injEq] at eq
  have same {x y : ℤ} (h : res m x = res m y) : x ≡ y [ZMOD (m:ℤ)] :=
    (residue pos x).2.symm.trans (h.symm ▸ (residue pos y).2)
  exact hf _ pos u v eq.1.1 eq.1.2 (same eq.2.1) (same eq.2.2)

private theorem full_image (hf : ResidueInjective f) (pos : 0 < m) (x y : ℕ) :
    (box (x*m) (y*m)).image (tag f m) = box x y ×ˢ box m m := by
  apply eq_of_subset_of_card_le
  · rw [image_subset_iff]
    intro u hu
    simp only [box, mem_product, mem_range] at hu
    simp only [box, tag, mem_product, mem_range]
    exact ⟨⟨(Nat.div_lt_iff_lt_mul pos).mpr hu.1, (Nat.div_lt_iff_lt_mul pos).mpr hu.2⟩,
      (residue pos _).1, (residue pos _).1⟩
  rw [card_image_of_injective _ (unique hf pos)]
  simp only [box, card_product, card_range]
  exact le_of_eq (by ring)

private theorem residue_number (pd : 0 < d) (e : ℕ) :
    ((range (d*e)).filter fun x => d ∣ x).card = e := by
  have eq : ((range (d*e)).filter fun x => d ∣ x) = (range e).image (d*·) := by
    ext x
    rw [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨lt, k, rfl⟩
      exact ⟨k, mem_range.mpr (Nat.lt_of_mul_lt_mul_left lt), rfl⟩
    · rintro ⟨k, mem, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left (mem_range.mp mem) pd, dvd_mul_right ..⟩
  rw [eq, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pd h), card_range]

theorem divisibleCount_mul_eq (hf : ResidueInjective f) (pd : 0 < d) (pe : 0 < e) (x y : ℕ) :
    divisibleCount f d e (x*(d*e)) (y*(d*e)) = x*y*(d*e) := by
  let m := d*e
  have pos := Nat.mul_pos pd pe
  let R := (range m).filter fun r => d ∣ r
  let S := (range m).filter fun s => e ∣ s
  have eq : ((box (x*m) (y*m)).filter (DividesAt f d e)).image (tag f m) =
      box x y ×ˢ (R ×ˢ S) := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
      obtain ⟨mem, hdiv⟩ := mem_filter.mp hu
      have inside : tag f m u ∈ box x y ×ˢ box m m := by
        rw [← full_image hf pos]; exact mem_image_of_mem _ mem
      obtain ⟨a, rem⟩ := mem_product.mp inside
      obtain ⟨b, c⟩ := mem_product.mp rem
      exact mem_product.mpr ⟨a, mem_product.mpr
        ⟨mem_filter.mpr ⟨b, (multiple pos (dvd_mul_right ..) _).mpr hdiv.1⟩,
         mem_filter.mpr ⟨c, (multiple pos (dvd_mul_left ..) _).mpr hdiv.2⟩⟩⟩
    · intro hz
      obtain ⟨a, rest⟩ := mem_product.mp hz
      obtain ⟨b, c⟩ := mem_product.mp rest
      have inside : z ∈ box x y ×ˢ box m m := mem_product.mpr
        ⟨a, mem_product.mpr ⟨(mem_filter.mp b).1, (mem_filter.mp c).1⟩⟩
      rw [← full_image hf pos] at inside
      obtain ⟨u, hu, rfl⟩ := mem_image.mp inside
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨hu,
        (multiple pos (dvd_mul_right ..) _).mp (mem_filter.mp b).2,
        (multiple pos (dvd_mul_left ..) _).mp (mem_filter.mp c).2⟩, rfl⟩
  have rs : R.card = e := residue_number pd _
  have ss : S.card = d := by unfold S m; rw [Nat.mul_comm d e, residue_number pe]
  rw [divisibleCount, ← card_image_of_injective _ (unique hf pos), eq, card_product, card_product,
    rs, ss, box, card_product, card_range, card_range, mul_comm e d]

end B0018
